import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s38742 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3227927) (lf 1044950573076250706) (lf 2113540)) (node (lf 22542605918217) (lf 711652312464211992) (lf 111061009776666) (lf 22542605918217)) (node (lf 178126521466884) (lf 1134999473530830888) (lf 178126521466884) (lf 178126521466884)) (node (lf 14967038159) (lf 1107974028146950152) (lf 14967038159) (lf 14967038159))) (node (node (lf 43433863553039) (lf 3178821) (lf 7748371176069194350600) (lf 43433863553039)) (node (lf 6936768500368374268044) (lf 7600770212876601507868) (lf 8781559997477323096102) (lf 6936768500368374268044)) (node (lf 1062963875027697804) (lf 7527172397661583638574) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 136905372803241) (lf 1125977980355747854) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 118208171548823) (lf 3449251) (lf 127552744914956) (lf 118208171548823)) (node (lf 103915996881045) (lf 7527028273677414498334) (lf 1062958371496099910) (lf 103915996881045)) (node (lf 119861130461395) (lf 9150485880549023481910) (lf 119861130461395) (lf 119861130461395)) (node (lf 974965) (lf 1157562553523453978) (lf 974965) (lf 974965))) (node (node (lf 8117414157133615939724) (lf 6346436645261274316816) (lf 6272640663966070390804) (lf 8117414157133615939724)) (node (lf 4094009373) (lf 7822194198753371848744) (lf 4094009373) (lf 4094009373)) (node (lf 1794139) (lf 1135019264740130892) (lf 1794139) (lf 1794139)) (node (lf 138555311210682) (lf 1107978977626996778) (lf 138555311210682) (lf 138555311210682)))) (node (node (node (lf 1368207) (lf 3490077) (lf 1071986464491683948) (lf 1368207)) (node (lf 128105521160357) (lf 7895981166252251250712) (lf 8781713113267584204826) (lf 128105521160357)) (node (lf 1646665) (lf 7896044227642150830124) (lf 1646665) (lf 1646665)) (node (lf 1827037) (lf 1157518572118163468) (lf 1827037) (lf 1827037))) (node (node (lf 9346855575561) (lf 3342667) (lf 115457848393736) (lf 9346855575561)) (node (lf 97318524510351) (lf 6641602571436743295004) (lf 909820591002435626) (lf 97318524510351)) (node (lf 100948774286038799349235726) (lf 8855392014166615818286) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1639378441399271468) (lf 1157552657516003348) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 101715094462613) (lf 3441023) (lf 81373390077966) (lf 101715094462613)) (node (lf 1107989974287310998) (lf 6862999530218191224862) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 121510330785941) (lf 7527172404258653405242) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023543) (lf 1062939679260966945) (lf 2023543) (lf 2023543))) (node (node (lf 87421577519247) (lf 7896026197850478526480) (lf 129752305074196) (lf 87421577519247)) (node (lf 4228309039) (lf 7379517376979811090472) (lf 4228309039) (lf 4228309039)) (node (lf 138003542139035) (lf 9298239996915272777818) (lf 138003542139035) (lf 138003542139035)) (node (lf 115457138711704186634616894) (lf 15570575464) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 11342585993) (lf 3408169) (lf 5460866824533992112136) (lf 11342585993)) (node (lf 102266259734699) (lf 7379517368183718068248) (lf 130852890460196) (lf 102266259734699)) (node (lf 1044953874766045320) (lf 8855364991469339918380) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1884388) (lf 141296640360460) (lf 1884388) (lf 1884388))) (node (node (lf 114908697043081) (lf 3408225) (lf 9076743914961557405704) (lf 114908697043081)) (node (lf 8781505959783715618958) (lf 7822230220953321111580) (lf 13288505414) (lf 8781505959783715618958)) (node (lf 8781587041621250719886) (lf 7379535397975390371892) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 69826572574799) (lf 1157536164975558678) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1270064574955225115) (lf 8043465042451602014224) (lf 93468018163726) (lf 1270064574955225115)) (node (lf 12416622761) (lf 7822257243650597011486) (lf 12416622761) (lf 12416622761)) (node (lf 135804653068499) (lf 9298239979323086733370) (lf 135804653068499) (lf 135804653068499)) (node (lf 1117028512710705334) (lf 891803996489564198) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1319069) (lf 927820696531877904) (lf 90170020102166) (lf 1319069)) (node (lf 516129) (lf 7822320299542938452008) (lf 516129) (lf 516129)) (node (lf 6241869901) (lf 10805583988) (lf 6241869901) (lf 6241869901)) (node (lf 3260675) (lf 909835981346619425) (lf 3260675) (lf 3260675)))) (node (node (node (lf 42334217805837) (lf 3457327) (lf 8559928836122088685576) (lf 42334217805837)) (node (lf 97318390292645) (lf 7896125281440327368728) (lf 7453250308979743342630) (lf 97318390292645)) (node (lf 5167996941) (lf 8043591159733843034158) (lf 5167996941) (lf 5167996941)) (node (lf 1908841) (lf 17248141326) (lf 1908841) (lf 1908841))) (node (node (lf 117110136348821) (lf 3244399) (lf 84671790792716) (lf 117110136348821)) (node (lf 16174686383) (lf 8043681221830785957916) (lf 129757942218856) (lf 16174686383)) (node (lf 16174948559) (lf 927840487741177908) (lf 16174948559) (lf 16174948559)) (node (lf 62129856946281) (lf 1157516374034399258) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 33537051025421) (lf 8855139796094808195088) (lf 8707809036785230168078) (lf 33537051025421)) (node (lf 138001528610971) (lf 9150512888952648220702) (lf 138001528610971) (lf 138001528610971)) (node (lf 5973385289) (lf 9150666034429723279432) (lf 5973385289) (lf 5973385289)) (node (lf 2056315) (lf 11408850977) (lf 2056315) (lf 2056315))) (node (node (lf 125356406571173) (lf 9150287705672744402968) (lf 945838392905187350) (lf 125356406571173)) (node (lf 1548465) (lf 9150512894450206359592) (lf 1548465) (lf 1548465)) (node (lf 16980353229) (lf 9127075848) (lf 16980353229) (lf 16980353229)) (node (lf 3244301) (lf 1157562556476244038) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 73733) (lf 3408153) (lf 1157555960211685458) (lf 73733)) (node (lf 57727112224777) (lf 6862945483724127797272) (lf 130852219371546) (lf 57727112224777)) (node (lf 179225630408775) (lf 7527055302971760164908) (lf 179225630408775) (lf 179225630408775)) (node (lf 778329) (lf 725157614727577612) (lf 778329) (lf 778329))) (node (node (lf 1216014783430770703) (lf 3342661) (lf 91268592222216) (lf 1216014783430770703)) (node (lf 8707709974640019669132) (lf 8855148809891132719132) (lf 8707908129171172032550) (lf 8707709974640019669132)) (node (lf 1695823) (lf 9150485876150976970798) (lf 1695823) (lf 1695823)) (node (lf 9150666052579048063144) (lf 725164212334313492) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 12282224791) (lf 3187075) (lf 135249326424076) (lf 12282224791)) (node (lf 101167217803412) (lf 7527046288075924013086) (lf 8707908153360427843666) (lf 101167217803412)) (node (lf 14631485651) (lf 8855364996966898057270) (lf 14631485651) (lf 14631485651)) (node (lf 974931) (lf 765702107411333156) (lf 974931) (lf 974931))) (node (node (lf 34636696870935) (lf 7822176171160722800656) (lf 8707610881700160389140) (lf 34636696870935)) (node (lf 12685107373) (lf 7379481348182792060968) (lf 12685107373) (lf 12685107373)) (node (lf 52232909840411) (lf 9150666037728258162766) (lf 52232909840411) (lf 52232909840411)) (node (lf 68727329366109) (lf 13288128545) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1630375) (lf 3490079) (lf 1157560360003092588) (lf 1630375)) (node (lf 8560118009301034123428) (lf 7379481339386699038744) (lf 8560036937906308562980) (lf 8560118009301034123428)) (node (lf 4899528713) (lf 837764097147093036) (lf 4899528713) (lf 4899528713)) (node (lf 1826977) (lf 891801246301208588) (lf 1826977) (lf 1826977))) (node (node (lf 44531361898505) (lf 3490127) (lf 9127755784) (lf 44531361898505)) (node (lf 96218744414351) (lf 8043555121041219354652) (lf 9076843012845057409066) (lf 96218744414351)) (node (lf 114912858300559) (lf 8855419035764380090414) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104396091597) (lf 1157560354097512468) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 119309428007061) (lf 5756068777307456864272) (lf 666610817961197582) (lf 119309428007061)) (node (lf 3825655833) (lf 7896017198347805163550) (lf 3825655833) (lf 3825655833)) (node (lf 120960776315028) (lf 9298059835337991585850) (lf 120960776315028) (lf 120960776315028)) (node (lf 69827109511223) (lf 1157555957124677668) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 122606218076303) (lf 8043618164838932889616) (lf 137448886583316) (lf 122606218076303)) (node (lf 8523341871) (lf 8855256902879259574312) (lf 8523341871) (lf 8523341871)) (node (lf 138003676356811) (lf 9298276037806919712880) (lf 138003676356811) (lf 138003676356811)) (node (lf 1056895) (lf 15972810785) (lf 1056895) (lf 1056895)))) (node (node (node (lf 13490266249) (lf 3522857) (lf 7305541231908302716936) (lf 13490266249)) (node (lf 12483674283) (lf 7896026202248525037592) (lf 7453376408669798318116) (lf 12483674283)) (node (lf 181425459003467) (lf 954857687458938924) (lf 181425459003467) (lf 181425459003467)) (node (lf 129757943210148) (lf 725164211931660302) (lf 129757943210148) (lf 129757943210148))) (node (node (lf 7674638256168252850312) (lf 3514795) (lf 1107960283043627016) (lf 7674638256168252850312)) (node (lf 3288719401) (lf 8043600157037493141532) (lf 127556905664586) (lf 3288719401)) (node (lf 5436465229) (lf 8855274923874838855732) (lf 5436465229) (lf 5436465229)) (node (lf 1648379043718479918) (lf 1157554856673509398) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 120407194837147) (lf 684626316653428752) (lf 765690009763528718) (lf 120407194837147)) (node (lf 16711622825) (lf 9297996769550045495326) (lf 16711622825) (lf 16711622825)) (node (lf 135804116066455) (lf 7822338331533634011208) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528440393833) (lf 945847192018108454) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 29140078370853) (lf 1134986279391297552) (lf 8781415873493153955862) (lf 29140078370853)) (node (lf 466993) (lf 9150485872852442087464) (lf 466993) (lf 466993)) (node (lf 8389369941) (lf 1157503178686709768) (lf 8389369941) (lf 8389369941)) (node (lf 3350935) (lf 1157540566243360838) (lf 3350935) (lf 3350935)))) (node (node (node (lf 95118293082253) (lf 3359035) (lf 8781316786604770230280) (lf 95118293082253)) (node (lf 95119232770189) (lf 954846692342661144) (lf 108862791794726) (lf 95119232770189)) (node (lf 6241755149) (lf 7896026214343152943150) (lf 6241755149) (lf 6241755149)) (node (lf 66527500509225) (lf 909815644944941070) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 116560313417877) (lf 3375473) (lf 90169349013516) (lf 116560313417877)) (node (lf 11879653521) (lf 8043708243428550230044) (lf 137454523727976) (lf 11879653521)) (node (lf 14027432081) (lf 981883683269722164) (lf 14027432081) (lf 14027432081)) (node (lf 111225898279995991730552880) (lf 17248239642) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 85837127663781805736230924) (lf 6346391609265000529936) (lf 9076870019049658892302) (lf 85837127663781805736230924)) (node (lf 1126004373065261210) (lf 8855419026968287068190) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973286937) (lf 1135017065716875336) (lf 5973286937) (lf 5973286937)) (node (lf 8389615707) (lf 1157533967294447658) (lf 8389615707) (lf 8389615707))) (node (node (lf 161631833489447) (lf 6346391613663047041048) (lf 738675009069023258) (lf 161631833489447)) (node (lf 1515681) (lf 954855488435683368) (lf 1515681) (lf 1515681)) (node (lf 6376087631) (lf 1157533965012746248) (lf 6376087631) (lf 6376087631)) (node (lf 3244303) (lf 1157552661139882058) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 2483200005) (lf 3522841) (lf 1157554862176436328) (lf 2483200005)) (node (lf 97318121824421) (lf 7895963151853741735960) (lf 8560181047596826542106) (lf 97318121824421)) (node (lf 127007486189767) (lf 783720901618548780) (lf 127007486189767) (lf 127007486189767)) (node (lf 761937) (lf 1157507577001721868) (lf 761937) (lf 761937))) (node (node (lf 96217938927759) (lf 3293511) (lf 7453250292487068925960) (lf 96217938927759)) (node (lf 61026184060967) (lf 6346436651858344083484) (lf 115460130095146) (lf 61026184060967)) (node (lf 61028197556295) (lf 9298077843139431333934) (lf 61028197556295) (lf 61028197556295)) (node (lf 9150666052578913616040) (lf 765700457271476244) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 963870386419859607) (lf 3416479) (lf 945832895347048460) (lf 963870386419859607)) (node (lf 34638307581975) (lf 774706005782396958) (lf 9076861049233799479378) (lf 34638307581975)) (node (lf 5704933397) (lf 8855401025763917086774) (lf 5704933397) (lf 5704933397)) (node (lf 8121131061) (lf 17248321572) (lf 8121131061) (lf 8121131061))) (node (node (lf 52231030431771) (lf 7600833256674315042832) (lf 7748398204264028389396) (lf 52231030431771)) (node (lf 12685058205) (lf 8855220874082240544808) (lf 12685058205) (lf 12685058205)) (node (lf 104576584825608357357961290) (lf 1135020364251758670) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852675792886373586534460) (lf 13556596769) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 22541666230281) (lf 3309861) (lf 1157560360137310318) (lf 22541666230281)) (node (lf 8560118009301034107016) (lf 7895990173451506008088) (lf 7305676355290286866468) (lf 8560118009301034107016)) (node (lf 99135754527527676485877768) (lf 900814491930394668) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1810593) (lf 1044923633632083980) (lf 1810593) (lf 1810593))) (node (node (lf 82209907429036952849072140) (lf 3424597) (lf 8560199052099731406856) (lf 82209907429036952849072140)) (node (lf 131403384971407) (lf 6862972507520915324956) (lf 9224434979833511772202) (lf 131403384971407)) (node (lf 113813078204559) (lf 9298239972726016966702) (lf 113813078204559) (lf 113813078204559)) (node (lf 130307497500845) (lf 747686058896179222) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7969822190145161576584) (lf 6420151563962208682000) (lf 7305604285601620901902) (lf 7969822190145161576584)) (node (lf 8120639541) (lf 7600878300367170224158) (lf 8120639541) (lf 8120639541)) (node (lf 65426780905495) (lf 8043708259921224646714) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975031351) (lf 1107975679092113444) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8191210140627843104910) (lf 7896107262643771342864) (lf 9076707892761608142868) (lf 8191210140627843104910)) (node (lf 12819325087) (lf 7896044225443127574568) (lf 12819325087) (lf 12819325087)) (node (lf 138003407855771) (lf 88519813898248) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105597) (lf 1319028) (lf 2105597) (lf 2105597)))) (node (node (node (lf 110512261243017) (lf 3309867) (lf 8781280757807751200776) (lf 110512261243017)) (node (lf 24741897609229) (lf 7896044216647034552344) (lf 8707773020082839044132) (lf 24741897609229)) (node (lf 119860593524939) (lf 1116987274044571692) (lf 119860593524939) (lf 119860593524939)) (node (lf 15638257831) (lf 1157515273717448718) (lf 15638257831) (lf 15638257831))) (node (node (lf 46731190542357) (lf 3309929) (lf 7748272099076415275020) (lf 46731190542357)) (node (lf 3288702993) (lf 7600896313666168111132) (lf 135253487173706) (lf 3288702993)) (node (lf 5436448841) (lf 8043681235024925491252) (lf 5436448841) (lf 5436448841)) (node (lf 132507191861423) (lf 88520753315862) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 119857371906203) (lf 6420169578360718196752) (lf 127552879132686) (lf 119857371906203)) (node (lf 67623924883483) (lf 8043681222930297585694) (lf 67623924883483) (lf 67623924883483)) (node (lf 9076770979996205891734) (lf 9150512912042392404040) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 113643749955257345633878072) (lf 1071947981584711718) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 99517413531813) (lf 6420169582758764707864) (lf 127553416003606) (lf 99517413531813)) (node (lf 1056817) (lf 7822338313941447966760) (lf 1056817) (lf 1056817)) (node (lf 8389369885) (lf 1157507576733286408) (lf 8389369885) (lf 8389369885)) (node (lf 3514795) (lf 1062958374515998790) (lf 3514795) (lf 3514795)))) (node (node (node (lf 94568470151309) (lf 3350935) (lf 84671522357256) (lf 94568470151309)) (node (lf 130303739125901) (lf 6198817663272125448220) (lf 129753513033766) (lf 130303739125901)) (node (lf 114912724082829) (lf 7527109347266800336942) (lf 114912724082829) (lf 114912724082829)) (node (lf 1621361843598065704) (lf 1157552657113350158) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 47830836387863) (lf 3482023) (lf 8707610877302113878028) (lf 47830836387863)) (node (lf 64325255864357) (lf 9150566931048665137180) (lf 137454792163436) (lf 64325255864357)) (node (lf 8855378520966094717072) (lf 1116991672091082804) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507191877809) (lf 945844442769276954) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 103914386186381) (lf 7379409277394614468624) (lf 675621315750838292) (lf 103914386186381)) (node (lf 1548349) (lf 9298239963929923944478) (lf 1548349) (lf 1548349)) (node (lf 14564384921) (lf 9298086866831360507980) (lf 14564384921) (lf 14564384921)) (node (lf 8523833403) (lf 1044928582843695146) (lf 8523833403) (lf 8523833403))) (node (node (lf 12282306727) (lf 7379409281792660979736) (lf 93468823470106) (lf 12282306727)) (node (lf 2105505) (lf 9150566937645734903848) (lf 2105505) (lf 2105505)) (node (lf 8523604055) (lf 1044923633363648520) (lf 8523604055) (lf 8523604055)) (node (lf 3440913) (lf 1157555959674814538) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1237129) (lf 3293467) (lf 1157560359734657128) (lf 1237129)) (node (lf 128104447402121) (lf 7379472332187444281368) (lf 945840591928442906) (lf 128104447402121)) (node (lf 15503794375) (lf 819749698637578284) (lf 15503794375) (lf 15503794375)) (node (lf 729121) (lf 738678858970333196) (lf 729121) (lf 729121))) (node (node (lf 13892968591) (lf 3162443) (lf 8781415865796572561416) (lf 13892968591)) (node (lf 61026049810447) (lf 7527028272577902870556) (lf 11409457194) (lf 61026049810447)) (node (lf 52232104501263) (lf 9150512897748741242926) (lf 52232104501263) (lf 52232104501263)) (node (lf 62129722466349) (lf 909815645347594260) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 84628054252200188107210772) (lf 3539325) (lf 1125976880844800012) (lf 84628054252200188107210772)) (node (lf 135802505322663) (lf 7895990176750040891422) (lf 9076870070726705397868) (lf 135802505322663)) (node (lf 64327672045589) (lf 9150666024534118629430) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727597867093) (lf 909817295487451172) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 86440483642843358226989070) (lf 7600842263873569800208) (lf 108861583835156) (lf 86440483642843358226989070)) (node (lf 16980091037) (lf 7527082322370501181480) (lf 16980091037) (lf 16980091037)) (node (lf 121510733439179) (lf 9150666042126304673878) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060608667254972) (lf 14093533217) (lf 1153060608667254972) (lf 1153060608667254972)))) (node (node (node (lf 9740205143287027277828) (lf 3227943) (lf 137447141703713) (lf 9740205143287027277828)) (node (lf 163830319906859) (lf 7379508360984463310872) (lf 111061680865316) (lf 163830319906859)) (node (lf 972891882211819656) (lf 9150503889449974857772) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 2105553) (lf 1071945231396356108) (lf 2105553) (lf 2105553))) (node (node (lf 97316511015053) (lf 3490139) (lf 9076707886164538376200) (lf 97316511015053)) (node (lf 7010555477762724118670) (lf 8043564128240474112028) (lf 115462009143366) (lf 7010555477762724118670)) (node (lf 131406606491847) (lf 7527091336166825705524) (lf 131406606491847) (lf 131406606491847)) (node (lf 1080994217999302828) (lf 10805755926) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 50029859676187) (lf 7526956208386795044880) (lf 90169483231246) (lf 50029859676187)) (node (lf 12416639157) (lf 819742002056183838) (lf 12416639157) (lf 12416639157)) (node (lf 119311441748119) (lf 9150566947541339553850) (lf 119311441748119) (lf 119311441748119)) (node (lf 135805189939383) (lf 1157518573862993958) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 270365) (lf 7600977371862391160848) (lf 1044916485195890708) (lf 270365)) (node (lf 860289795624386718) (lf 9297996775047603634216) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 9224371956933029675162) (lf 111061479989322) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3187075) (lf 17248993398) (lf 3187075) (lf 3187075)))) (node (node (node (lf 24740957921293) (lf 3440941) (lf 6272532570977943535624) (lf 24740957921293)) (node (lf 90671650296583557193433100) (lf 7822320290746845429784) (lf 1125990074984333348) (lf 90671650296583557193433100)) (node (lf 1679437) (lf 7527082325669036064814) (lf 1679437) (lf 1679437)) (node (lf 16577781959) (lf 1157518572252381198) (lf 16577781959) (lf 16577781959))) (node (node (lf 10182981059645553156100) (lf 3244397) (lf 81373255860236) (lf 10182981059645553156100)) (node (lf 7583703057) (lf 9150422815860589019164) (lf 130855977467986) (lf 7583703057)) (node (lf 5436416017) (lf 7896125296833490157620) (lf 5436416017) (lf 5436416017)) (node (lf 1080995317645164718) (lf 1125988427595989014) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1286173) (lf 7600761199080276983824) (lf 135249460641806) (lf 1286173)) (node (lf 138001394393259) (lf 8043699237328807100446) (lf 138001394393259) (lf 138001394393259)) (node (lf 5973401685) (lf 8855401035659521736776) (lf 5973401685) (lf 5973401685)) (node (lf 1153058410315186360) (lf 1107976778603741222) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 98967590600869) (lf 7600761203478323494936) (lf 135249997512726) (lf 98967590600869)) (node (lf 1564849) (lf 9298077839840896450600) (lf 1564849) (lf 1564849)) (node (lf 14832853149) (lf 747686057956655112) (lf 14832853149) (lf 14832853149)) (node (lf 3211529) (lf 108862456627270) (lf 3211529) (lf 3211529)))) (node (node (node (lf 918828892453732493) (lf 3473729) (lf 6125057697579801018376) (lf 918828892453732493)) (node (lf 103915460010125) (lf 6715326497336932417564) (lf 137450094542886) (lf 103915460010125)) (node (lf 130306155323533) (lf 8855274920576303972398) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789388489) (lf 1157555955648282638) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1252047977422454807) (lf 3252619) (lf 9076563773175485513740) (lf 1252047977422454807)) (node (lf 11363464596172608667668) (lf 1116978477951549468) (lf 16509747316) (lf 11363464596172608667668)) (node (lf 6107603027) (lf 9150422830154240180278) (lf 6107603027) (lf 6107603027)) (node (lf 9445818464107210014896) (lf 1157554856941944858) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 121506572181645) (lf 7895918111459421437968) (lf 7748371182666264117268) (lf 121506572181645)) (node (lf 8389107771) (lf 6641602578033813061672) (lf 8389107771) (lf 8389107771)) (node (lf 16711885001) (lf 9150666036628746534988) (lf 16711885001) (lf 16711885001)) (node (lf 16913490138) (lf 1071950180607967274) (lf 16913490138) (lf 16913490138))) (node (node (lf 1035927981531660455) (lf 8043492068447412797464) (lf 8781415875692177211418) (lf 1035927981531660455)) (node (lf 178126521466952) (lf 9298239969427482083368) (lf 178126521466952) (lf 178126521466952)) (node (lf 8523603999) (lf 1071945231127920648) (lf 8523603999) (lf 8523603999)) (node (lf 3178773) (lf 1107996569813041226) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 872488965) (lf 3277079) (lf 1157552661676752978) (lf 872488965)) (node (lf 57727112241189) (lf 6346436649659320827928) (lf 115459056353306) (lf 57727112241189)) (node (lf 1630279) (lf 6641611587432091074604) (lf 1630279) (lf 1630279)) (node (lf 14967038111) (lf 1157560353292206088) (lf 14967038111) (lf 14967038111))) (node (node (lf 43433863667727) (lf 3195205) (lf 8560027915313891016712) (lf 43433863667727)) (node (lf 8707709976289488486564) (lf 7822131141761518780444) (lf 8707809049979369701414) (lf 8707709976289488486564)) (node (lf 8707854109071898132620) (lf 7600959373956556062766) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132506789159081) (lf 1125988427059118094) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 12282175639) (lf 3473785) (lf 129751768203276) (lf 12282175639)) (node (lf 846777897163456660) (lf 7895963155152276619294) (lf 8707908148962381332554) (lf 846777897163456660)) (node (lf 119861130461395) (lf 900819989488533558) (lf 119861130461395) (lf 119861130461395)) (node (lf 1007733) (lf 747687700647411745) (lf 1007733) (lf 1007733))) (node (node (lf 8117414157133615890572) (lf 6420223621556246741008) (lf 7305658332095684329492) (lf 8117414157133615890572)) (node (lf 8389107757) (lf 7895981175048344272936) (lf 8389107757) (lf 8389107757)) (node (lf 51133398278219) (lf 8855401038958056620110) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846110906) (lf 1157560355573907498) (lf 16846110906) (lf 16846110906)))) (node (node (node (lf 1630351) (lf 3522845) (lf 1157555961956515948) (lf 1630351)) (node (lf 128104447385737) (lf 8043555118842196099096) (lf 91270471270436) (lf 128104447385737)) (node (lf 5436416071) (lf 8043618180232095678508) (lf 5436416071) (lf 5436416071)) (node (lf 1827033) (lf 10805673996) (lf 1827033) (lf 1827033))) (node (node (lf 26939175854093) (lf 3391821) (lf 127552476479496) (lf 26939175854093)) (node (lf 131403519221931) (lf 6862963500321660567580) (lf 945849388021465130) (lf 131403519221931)) (node (lf 100949364644900102929432590) (lf 954858786970566702) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104396091621) (lf 1062938032678469652) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 119307280507029) (lf 3473791) (lf 7748299121773691174926) (lf 119307280507029)) (node (lf 9076653869361651826838) (lf 7527082316872943042590) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120960776315090) (lf 8043681238323460374586) (lf 120960776315090) (lf 120960776315090)) (node (lf 8523817079) (lf 1157554857613033508) (lf 8523817079) (lf 8523817079))) (node (node (lf 105014032031895) (lf 9150404794865009737744) (lf 130851816718356) (lf 105014032031895)) (node (lf 4228309023) (lf 7527091329569755938856) (lf 4228309023) (lf 4228309023)) (node (lf 122610245066955) (lf 1080983765792981082) (lf 122610245066955) (lf 122610245066955)) (node (lf 115457138711704186097745982) (lf 17248878696) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 13490069641) (lf 3424553) (lf 6051162634893771505672) (lf 13490069641)) (node (lf 102266259734699) (lf 7527091320773662916632) (lf 11006804004) (lf 102266259734699)) (node (lf 1663051) (lf 9298086849239174463532) (lf 1663051) (lf 1663051)) (node (lf 15906709733) (lf 1125988426924900364) (lf 15906709733) (lf 15906709733))) (node (node (lf 6493974569610265067656) (lf 3440993) (lf 9076861008551869251592) (lf 6493974569610265067656)) (node (lf 8781505959233624260750) (lf 6863008536317934354460) (lf 135253218738246) (lf 8781505959233624260750)) (node (lf 8781650092566125297806) (lf 7527109350565335220276) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826572574767) (lf 1044923634303172630) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1270064576834273307) (lf 8855121781696298680336) (lf 7453250295785603809294) (lf 1270064576834273307)) (node (lf 12416622745) (lf 8043618172535514284062) (lf 12416622745) (lf 12416622745)) (node (lf 135804116164807) (lf 1080966173606936634) (lf 135804116164807) (lf 135804116164807)) (node (lf 1117028512710705334) (lf 1157533967026012198) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1319065) (lf 9150548910053085855760) (lf 8781388851895389683734) (lf 1319065)) (node (lf 499769) (lf 7896107275837910876200) (lf 499769) (lf 499769)) (node (lf 8389369947) (lf 725156514947497992) (lf 8389369947) (lf 8389369947)) (node (lf 3293443) (lf 909835987185123398) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9887652997286160605188) (lf 3391797) (lf 639585921662042120) (lf 9887652997286160605188)) (node (lf 97318390292621) (lf 918817895323631640) (lf 7748398214159633039398) (lf 97318390292621)) (node (lf 59928551710733) (lf 810743598894448686) (lf 59928551710733) (lf 59928551710733)) (node (lf 66528037642313) (lf 891790796242821134) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 98966516727957) (lf 3285391) (lf 7748326142271943819276) (lf 98966516727957)) (node (lf 11879686313) (lf 900805695837372444) (lf 130857453863016) (lf 11879686313)) (node (lf 14027448465) (lf 7896161325630509187124) (lf 14027448465) (lf 14027448465)) (node (lf 111225898279995991999184976) (lf 765700457674129434) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 51129237069837) (lf 9150287701274697891856) (lf 945833994858676238) (lf 51129237069837)) (node (lf 138001260044443) (lf 927828393113272350) (lf 138001260044443) (lf 138001260044443)) (node (lf 8120901717) (lf 9298239987019668127816) (lf 8120901717) (lf 8120901717)) (node (lf 8523849851) (lf 11409825834) (lf 8523849851) (lf 8523849851))) (node (node (lf 1368103) (lf 9297861658262689251352) (lf 9076743922658138800150) (lf 1368103)) (node (lf 1548449) (lf 927833890671411240) (lf 1548449) (lf 1548449)) (node (lf 14832738461) (lf 10805641224) (lf 14832738461) (lf 14832738461)) (node (lf 3293453) (lf 945866983227408458) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1409392645) (lf 3424537) (lf 115456506216481) (lf 1409392645)) (node (lf 89462576903014139050622984) (lf 7379454317788934766616) (lf 10335715354) (lf 89462576903014139050622984)) (node (lf 179226167279687) (lf 7600842279266732589100) (lf 179226167279687) (lf 179226167279687)) (node (lf 778321) (lf 1157503178955145228) (lf 778321) (lf 778321))) (node (node (lf 10671497359) (lf 3162439) (lf 8707610875103090622472) (lf 10671497359)) (node (lf 8707709976289488437388) (lf 9150296715071022415900) (lf 9076861025044543668262) (lf 8707709976289488437388)) (node (lf 44535523139655) (lf 900815591442022446) (lf 44535523139655) (lf 44535523139655)) (node (lf 8855486620552901755048) (lf 738678859507204116) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14429708439) (lf 3219847) (lf 137448349712396) (lf 14429708439)) (node (lf 103366241058964) (lf 7822194193255813709854) (lf 8781695129655400267858) (lf 103366241058964)) (node (lf 1744981) (lf 9150512902146787754038) (lf 1744981) (lf 1744981)) (node (lf 1007699) (lf 1157518573728776228) (lf 1007699) (lf 1007699))) (node (node (lf 52228882915351) (lf 6420241635954756255760) (lf 747678909788897300) (lf 52228882915351)) (node (lf 12685107357) (lf 7527055300772736909352) (lf 12685107357) (lf 12685107357)) (node (lf 67626072694859) (lf 9298239990318203011150) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727329366077) (lf 13288874054) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 891803995751956616) (lf 3178789) (lf 1126029660020228204) (lf 891803995751956616)) (node (lf 8560081976655523119240) (lf 7527055291976643887128) (lf 8707610890496253411364) (lf 8560081976655523119240)) (node (lf 57729259986953) (lf 7527172396562072010796) (lf 57729259986953) (lf 57729259986953)) (node (lf 1810649) (lf 1157533965281181708) (lf 1810649) (lf 1810649))) (node (node (lf 26939175837705) (lf 3539279) (lf 135249057988616) (lf 26939175837705)) (node (lf 131403384971431) (lf 9297933718055750565916) (lf 8781713122063677227050) (lf 131403384971431)) (node (lf 131405666967751) (lf 9298140893534214635566) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104396091565) (lf 1125988427461771284) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 6789122479188201341064) (lf 5829855753602429288464) (lf 82472901722126) (lf 6789122479188201341064)) (node (lf 8120639543) (lf 8043591150937750011934) (lf 8120639543) (lf 8120639543)) (node (lf 1761367) (lf 900822188511789114) (lf 1761367) (lf 1761367)) (node (lf 66528440148023) (lf 90167738400801) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 7010483411371519295630) (lf 7527172381168909221904) (lf 7453376399873705295892) (lf 7010483411371519295630)) (node (lf 8523341855) (lf 9150404808059149271080) (lf 8523341855) (lf 8523341855)) (node (lf 138003676356763) (lf 1117024657439916144) (lf 138003676356763) (lf 138003676356763)) (node (lf 1056893) (lf 15973228654) (lf 1056893) (lf 1056893)))) (node (node (node (lf 92919001391241) (lf 3162411) (lf 7748263089678137262088) (lf 92919001391241)) (node (lf 1417261) (lf 819738703521300504) (lf 8560181053094384680996) (lf 1417261)) (node (lf 181425459019851) (lf 9150666019036560490540) (lf 181425459019851) (lf 181425459019851)) (node (lf 16040927463) (lf 1157509776159227918) (lf 16040927463) (lf 16040927463))) (node (node (lf 7674638256168252833928) (lf 3539297) (lf 6124958620587021942796) (lf 7674638256168252833928)) (node (lf 3288719377) (lf 819740902544556060) (lf 129755928952906) (lf 3288719377)) (node (lf 5436465225) (lf 7527172400960118521908) (lf 5436465225) (lf 5436465225)) (node (lf 1648386740299874350) (lf 1071945232067444758) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 120409073885339) (lf 5829873768000938803216) (lf 108861181181966) (lf 120409073885339)) (node (lf 16711622809) (lf 837756400565698590) (lf 16711622809) (lf 16711622809)) (node (lf 9076798002144061571270) (lf 8855355999663247949896) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528306077753) (lf 1157540564095877158) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1315075283132653572) (lf 5829873772398985314328) (lf 108861718052886) (lf 1315075283132653572)) (node (lf 466977) (lf 9298059825442386935848) (lf 466977) (lf 466977)) (node (lf 6241820701) (lf 725160912994074632) (lf 6241820701) (lf 6241820701)) (node (lf 3416479) (lf 1044943972181000225) (lf 3416479) (lf 3416479)))) (node (node (node (lf 112710479126669) (lf 3473723) (lf 666607519426314248) (lf 112710479126669)) (node (lf 130303739125925) (lf 1080947481909264408) (lf 111061815083046) (lf 130303739125925)) (node (lf 7315496973) (lf 9150404811357684154414) (lf 7315496973) (lf 7315496973)) (node (lf 1621361844068098120) (lf 1157536164438687758) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 954862087519273109) (lf 3408241) (lf 6272640659568023879692) (lf 954862087519273109)) (node (lf 16174686377) (lf 8043735265026314502172) (lf 130857722298476) (lf 16174686377)) (node (lf 16174948553) (lf 9150666023434607001652) (lf 16174948553) (lf 16174948553)) (node (lf 111225898279994892218925104) (lf 891801247240732698) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 86322065875085) (lf 6420178585559972954128) (lf 1107963581578510350) (lf 86322065875085)) (node (lf 9224227824150619963546) (lf 9150566932148176764958) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8120901657) (lf 8043708269816829296716) (lf 8120901657) (lf 8120901657)) (node (lf 8389615675) (lf 909820594022334506) (lf 8389615675) (lf 8389615675))) (node (node (lf 161631833538599) (lf 6420178589958019465240) (lf 9224110711864247484442) (lf 161631833538599)) (node (lf 2105529) (lf 8855401018067335692328) (lf 2105529) (lf 2105529)) (node (lf 8523604059) (lf 909815644542287880) (lf 8523604059) (lf 8523604059)) (node (lf 3293455) (lf 1062960573539254346) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 172037) (lf 3195163) (lf 1157555961688080488) (lf 172037)) (node (lf 101716168335525) (lf 6420241640352802766872) (lf 8707755000186771390490) (lf 101716168335525)) (node (lf 13893181639) (lf 7379508371979579588652) (lf 13893181639) (lf 13893181639)) (node (lf 761889) (lf 725164211797442572) (lf 761889) (lf 761889))) (node (node (lf 113811198713999) (lf 3342663) (lf 7748398197666958622728) (lf 113811198713999)) (node (lf 25841409253391) (lf 6420223628153316507676) (lf 127554758180906) (lf 25841409253391)) (node (lf 43435743043599) (lf 7822347324439237607470) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941613) (lf 1157518572655034388) (lf 1941613) (lf 1941613))) (node (node (lf 1253401) (lf 3441021) (lf 1071933684913651724) (lf 1253401)) (node (lf 65424633159703) (lf 6862972508620426952734) (lf 1071972167820623954) (lf 65424633159703)) (node (lf 64327135158293) (lf 9150548930943806783542) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389566549) (lf 891802890870751265) (lf 8389566549) (lf 8389566549))) (node (node (lf 34636696838159) (lf 774698309201002512) (lf 8560054943508725055508) (lf 34636696838159)) (node (lf 16980091061) (lf 9150368779262130241576) (lf 16980091061) (lf 16980091061)) (node (lf 104575551798932480008470554) (lf 9298239993616737894484) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 139105067180253) (lf 13557309514) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 40133852274697) (lf 3326245) (lf 1126030759531855982) (lf 40133852274697)) (node (lf 1400875) (lf 8043564126041450856472) (lf 8560054952304818077732) (lf 1400875)) (node (lf 128107668906183) (lf 7600977387255553949740) (lf 128107668906183) (lf 128107668906183)) (node (lf 1777873) (lf 1157552656979132428) (lf 1777873) (lf 1777873))) (node (node (lf 82209907429036952849072136) (lf 3359063) (lf 8707773004689676255240) (lf 82209907429036952849072136)) (node (lf 131404458746023) (lf 7527055294175667142684) (lf 1071950177588068394) (lf 131404458746023)) (node (lf 131406606491851) (lf 1080959576537169966) (lf 131406606491851) (lf 131406606491851)) (node (lf 139104127393965) (lf 1157516373765963798) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7969822190145161560200) (lf 6641512492847125954576) (lf 7748326143371455447054) (lf 7969822190145161560200)) (node (lf 3825541145) (lf 7896026205547059920926) (lf 3825541145) (lf 3825541145)) (node (lf 103366625961301253300994070) (lf 8855364999165921312826) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905775440087) (lf 1125990077601628196) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 8191210140627843072142) (lf 8043681215233716191248) (lf 8560235087493820203028) (lf 8191210140627843072142)) (node (lf 12819292335) (lf 8043618178033072422952) (lf 12819292335) (lf 12819292335)) (node (lf 138003407790235) (lf 88520082333708) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105593) (lf 1056884) (lf 2105593) (lf 2105593)))) (node (node (node (lf 900812294652559497) (lf 3326251) (lf 630578722407284744) (lf 900812294652559497)) (node (lf 59926403964965) (lf 8043618169236979400728) (lf 945846089486581796) (lf 59926403964965)) (node (lf 13826097355) (lf 1135001672554086444) (lf 13826097355) (lf 13826097355)) (node (lf 16577847527) (lf 747686058359308302) (lf 16577847527) (lf 16577847527))) (node (node (lf 46732801155093) (lf 3342697) (lf 639588120685297676) (lf 46732801155093)) (node (lf 7583703085) (lf 7822257242551085383708) (lf 137452510462026) (lf 7583703085)) (node (lf 7583965261) (lf 900818889976905780) (lf 7583965261) (lf 7583965261)) (node (lf 131407143362735) (lf 141297311449110) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 981886983952629915) (lf 6641530507245635469328) (lf 129751902421006) (lf 981886983952629915)) (node (lf 11585104751533025091610) (lf 9150485867354883948574) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 9076798002144061472918) (lf 9298086864632337252424) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775456473) (lf 1157555957258895398) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 125905692598437) (lf 6641530511643681980440) (lf 129752439291926) (lf 125905692598437)) (node (lf 96718788214909369626001440) (lf 7896125290236420390952) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853205) (lf 725164211529007112) (lf 14832853205) (lf 14832853205)) (node (lf 3547567) (lf 1157554859894734918) (lf 3547567) (lf 3547567)))) (node (node (node (lf 112160656195725) (lf 3375425) (lf 7305604282303086018568) (lf 112160656195725)) (node (lf 97318390243469) (lf 6346391615862070296604) (lf 130853024677926) (lf 97318390243469)) (node (lf 130306960629963) (lf 7600896323561772761134) (lf 130306960629963) (lf 130306960629963)) (node (lf 132506789404841) (lf 1062938032275816462) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 47832447000599) (lf 3506545) (lf 93467883945996) (lf 47832447000599)) (node (lf 33538661720085) (lf 9298140883638609985564) (lf 15972860014) (lf 33538661720085)) (node (lf 1728595) (lf 7896044233139708969014) (lf 1728595) (lf 1728595)) (node (lf 132507057856721) (lf 1157540563290570778) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 121506572230797) (lf 7526983229984559317008) (lf 84672327663636) (lf 121506572230797)) (node (lf 4094124085) (lf 1080950780444147742) (lf 4094124085) (lf 4094124085)) (node (lf 14564368585) (lf 8043735291414593568844) (lf 14564368585) (lf 14564368585)) (node (lf 69827243499579) (lf 1157552658992398378) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 15503532199) (lf 7526983234382605828120) (lf 7305676349792728727578) (lf 15503532199)) (node (lf 9445588753034933305504) (lf 9298140890235679752232) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376054815) (lf 1157552656710696968) (lf 6376054815) (lf 6376054815)) (node (lf 3457297) (lf 111058459639841) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1368201) (lf 3391773) (lf 1126027460996972648) (lf 1368201)) (node (lf 97318121808009) (lf 7527046284777389129752) (lf 9076743924857162055706) (lf 97318121808009)) (node (lf 127008023109831) (lf 7527109346167288709164) (lf 127008023109831) (lf 127008023109831)) (node (lf 1056849) (lf 1157515273583230988) (lf 1056849) (lf 1056849))) (node (node (lf 113811198828687) (lf 3195211) (lf 765686711228645384) (lf 113811198828687)) (node (lf 61026049777679) (lf 7600815248872875294748) (lf 135251339690026) (lf 61026049777679)) (node (lf 61028197523471) (lf 9298086850338686091310) (lf 61028197523471) (lf 61028197523471)) (node (lf 68726792233005) (lf 945837291111456788) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 84628054252200188107210760) (lf 3359103) (lf 9224479999337111142412) (lf 84628054252200188107210760)) (node (lf 135801968320663) (lf 8043564129339985739806) (lf 1108016358136643694) (lf 135801968320663)) (node (lf 7852433429) (lf 1080963974583681078) (lf 7852433429) (lf 7852433429)) (node (lf 68727597867061) (lf 1157536165915082788) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 86441664234464075638292494) (lf 8855220860888101011472) (lf 111060607123476) (lf 86441664234464075638292494)) (node (lf 4228341807) (lf 7822230227550390878248) (lf 4228341807) (lf 4228341807)) (node (lf 138003542139091) (lf 1080981566769725526) (lf 138003542139091) (lf 138003542139091)) (node (lf 69827243729007) (lf 14094180434) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 9740205152083120300036) (lf 3260711) (lf 141304022384756) (lf 9740205152083120300036)) (node (lf 163831125213227) (lf 7527082313574408159256) (lf 115459727441956) (lf 163831125213227)) (node (lf 1044949476249747592) (lf 9298077842039919706156) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1712289) (lf 1157555955514064908) (lf 1712289) (lf 1712289))) (node (node (lf 114908697059469) (lf 3539291) (lf 8560235080896750436360) (lf 114908697059469)) (node (lf 8781505959783715651750) (lf 6862999529118679597084) (lf 127556637229126) (lf 8781505959783715651750)) (node (lf 131405532684431) (lf 7822239241346715402292) (lf 131405532684431) (lf 131405532684431)) (node (lf 1135039063399170220) (lf 17248206870) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 50031738724379) (lf 7600743184681767469072) (lf 7748371179367729233934) (lf 50031738724379)) (node (lf 12416639145) (lf 7379535385880762466334) (lf 12416639145) (lf 12416639145)) (node (lf 135804250415303) (lf 9298140900131284402234) (lf 135804250415303) (lf 135804250415303)) (node (lf 136356019618006) (lf 11141390374) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 270361) (lf 8043708236831480463376) (lf 1062930883705405460) (lf 270361)) (node (lf 516157) (lf 837761898123837480) (lf 516157) (lf 516157)) (node (lf 9224371956933029609626) (lf 141302814277665) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195139) (lf 16778215457) (lf 3195139) (lf 3195139)))) (node (node (node (lf 42333143965709) (lf 3457325) (lf 78074452492296) (lf 42333143965709)) (node (lf 90673421238059478307651620) (lf 7896107267041817853976) (lf 9224480012531250675748) (lf 90673421238059478307651620)) (node (lf 5436448843) (lf 7600869301964008489006) (lf 5436448843) (lf 5436448843)) (node (lf 16577781927) (lf 9529729038) (lf 16577781927) (lf 16577781927))) (node (node (lf 99516339658901) (lf 3309933) (lf 7453151215494289850380) (lf 99516339658901)) (node (lf 11879702701) (lf 9297996768450533867548) (lf 14093811794) (lf 11879702701)) (node (lf 7583965201) (lf 8043699249423435006004) (lf 7583965201) (lf 7583965201)) (node (lf 131957436039342) (lf 738675003700289562) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 15944730714125) (lf 7822122127965194256400) (lf 137448483930126) (lf 15944730714125)) (node (lf 138001394393243) (lf 9298077834343338311710) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973401673) (lf 9150548940839411433544) (lf 5973401673) (lf 5973401673)) (node (lf 1153058410315055288) (lf 1157560355305472038) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1026919682631073957) (lf 7895909108658213191704) (lf 137449020801046) (lf 1026919682631073957)) (node (lf 1564833) (lf 918826691416653864) (lf 1564833) (lf 1564833)) (node (lf 14832804045) (lf 1157516372826439688) (lf 14832804045) (lf 14832804045)) (node (lf 3293449) (lf 141300532674630) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1171471) (lf 3506497) (lf 6272631650169745866760) (lf 1171471)) (node (lf 130304812884133) (lf 6862900449926877265948) (lf 7453376409769309945894) (lf 130304812884133)) (node (lf 130306960629901) (lf 9150422825756193669166) (lf 130306960629901) (lf 130306960629901)) (node (lf 136904835899593) (lf 88520216444942) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1252047979033116695) (lf 3375481) (lf 108861046964236) (lf 1252047979033116695)) (node (lf 11363716799950966136852) (lf 6715371534432717832222) (lf 16778215540) (lf 11363716799950966136852)) (node (lf 6107619411) (lf 7600959378354602573878) (lf 6107619411) (lf 6107619411)) (node (lf 9445818464107209818288) (lf 1157555956453589018) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 6936696433977169445004) (lf 8043492064049366286352) (lf 8781388850795878055956) (lf 6936696433977169445004)) (node (lf 4094074925) (lf 6715389554328785485864) (lf 4094074925) (lf 4094074925)) (node (lf 14564270233) (lf 9298239989218691383372) (lf 14564270233) (lf 14564270233)) (node (lf 16913490106) (lf 1157555957527330858) (lf 16913490106) (lf 16913490106))) (node (node (lf 1384489) (lf 8855148807692109463576) (lf 765696606833295386) (lf 1384489)) (node (lf 1459212463857270788) (lf 1080956278002286632) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 14967070935) (lf 1157555955245629448) (lf 14967070935) (lf 14967070935)) (node (lf 3277077) (lf 1157560357721391178) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 1409359877) (lf 3326231) (lf 1157554860700041298) (lf 1409359877)) (node (lf 57727112241161) (lf 6420223625954293252120) (lf 127553684439066) (lf 57727112241161)) (node (lf 47834058006599) (lf 6862972516317008347180) (lf 47834058006599) (lf 47834058006599)) (node (lf 14966972575) (lf 1125988426656464904) (lf 14966972575) (lf 14966972575))) (node (node (lf 1215997190170869775) (lf 3227973) (lf 9076536749378697986056) (lf 1215997190170869775)) (node (lf 8707655931444491223180) (lf 7895918118056491204636) (lf 8781596026274342125606) (lf 8707655931444491223180)) (node (lf 1062970472097464460) (lf 7822320302841473335342) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 136904835670185) (lf 1157562552718147598) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14429659287) (lf 3506553) (lf 130851279847436) (lf 14429659287)) (node (lf 103366442524836) (lf 8043537107742221467678) (lf 9076861044835752968266) (lf 103366442524836)) (node (lf 14363033811) (lf 918834387998048310) (lf 14363033811) (lf 14363033811)) (node (lf 958547) (lf 747687708901818404) (lf 958547) (lf 958547))) (node (node (lf 1302559) (lf 6862945479326081286160) (lf 7748380189865518874644) (lf 1302559)) (node (lf 8389107741) (lf 774711503340535848) (lf 8389107741) (lf 8389107741)) (node (lf 51133398212635) (lf 9150548944137946316878) (lf 51133398212635) (lf 51133398212635)) (node (lf 2072701) (lf 1125993376136511530) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1368215) (lf 3359007) (lf 129750157590561) (lf 1368215)) (node (lf 128105521160329) (lf 774702707247513624) (lf 7305658340891777351716) (lf 128105521160329)) (node (lf 5973286983) (lf 8855274919476792344620) (lf 5973286983) (lf 5973286983)) (node (lf 1827025) (lf 17248124940) (lf 1827025) (lf 1827025))) (node (node (lf 44531361898509) (lf 3457357) (lf 129751499767816) (lf 44531361898509)) (node (lf 131403519221927) (lf 7527046286976412385308) (lf 9076743933653255077930) (lf 131403519221927)) (node (lf 114912858300615) (lf 9150548926545760272430) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507057823949) (lf 81371645354004) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 101715094446217) (lf 3506559) (lf 8559955861018387841038) (lf 101715094446217)) (node (lf 3825655861) (lf 7600869293167915466782) (lf 3825655861) (lf 3825655861)) (node (lf 990910679573217428) (lf 8855337977568157040698) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 8121147447) (lf 1071946878649925665) (lf 8121147447) (lf 8121147447))) (node (node (lf 122606218076311) (lf 819734305474789392) (lf 9933062164) (lf 122606218076311)) (node (lf 8523341879) (lf 7822239234749645635624) (lf 8523341879) (lf 8523341879)) (node (lf 138003676356819) (lf 9298276025712291807322) (lf 138003676356819) (lf 138003676356819)) (node (lf 115457138711701987074490430) (lf 15839010924) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 11342651529) (lf 3457321) (lf 6272523563778688778248) (lf 11342651529)) (node (lf 11678351531) (lf 7600878297068635340824) (lf 135250937036836) (lf 11678351531)) (node (lf 50033081294923) (lf 927836089694666796) (lf 50033081294923) (lf 50033081294923)) (node (lf 15638241445) (lf 725160913396727822) (lf 15638241445) (lf 15638241445))) (node (node (lf 7674566190327676371080) (lf 3473761) (lf 1071931485890396168) (lf 7674566190327676371080)) (node (lf 1450033) (lf 7822239228152575868956) (lf 137452242026566) (lf 1450033)) (node (lf 8781650092566125265038) (lf 7822257255745224917044) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856700463) (lf 1157552657650221078) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1270064576834289691) (lf 9150269686876188377104) (lf 7748398200965493506062) (lf 1270064576834289691)) (node (lf 16711622837) (lf 8855274911780210950174) (lf 16711622837) (lf 16711622837)) (node (lf 118211661586583) (lf 9298276008120105762874) (lf 118211661586583) (lf 118211661586583)) (node (lf 135805122822326) (lf 909818394999078950) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1319057) (lf 1080943083862753296) (lf 91269531746326) (lf 1319057)) (node (lf 499761) (lf 8043681228427855724584) (lf 499761) (lf 499761)) (node (lf 6241869853) (lf 1157502079175065608) (lf 6241869853) (lf 6241869853)) (node (lf 3318163) (lf 1157536168196784198) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9887797121270329483268) (lf 3424565) (lf 81372987424776) (lf 9887797121270329483268)) (node (lf 130304007577771) (lf 7822347312344609701912) (lf 8707628905994274553894) (lf 130304007577771)) (node (lf 7315529805) (lf 6863008546213539004462) (lf 7315529805) (lf 7315529805)) (node (lf 66528037642281) (lf 891801246435426318) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 116558702772373) (lf 3309935) (lf 6125057699778824273932) (lf 116558702772373)) (node (lf 11879686289) (lf 7822338307344378200092) (lf 15570206824) (lf 11879686289)) (node (lf 14027432137) (lf 8043735278220454035508) (lf 14027432137) (lf 14027432137)) (node (lf 111225898279995991999184944) (lf 1157518573057687578) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 85837127663781805736280084) (lf 702640715162943504) (lf 9076743918260092289038) (lf 85837127663781805736280084)) (node (lf 855787295844155546) (lf 8043744273325080887326) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 5973385241) (lf 1080973870188331080) (lf 5973385241) (lf 5973385241)) (node (lf 69827377979483) (lf 17248370730) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 30239724216359) (lf 702645113209454616) (lf 1107967979625021462) (lf 30239724216359)) (node (lf 2105533) (lf 7896161319033439420456) (lf 2105533) (lf 2105533)) (node (lf 16980353181) (lf 9127862280) (lf 16980353181) (lf 16980353181)) (node (lf 3326221) (lf 1157540566511796298) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 2483134469) (lf 3473689) (lf 141301337981010) (lf 2483134469)) (node (lf 89464347826477860678582280) (lf 7527028270378879615000) (lf 135250265948186) (lf 89464347826477860678582280)) (node (lf 179226167328839) (lf 7822203208151649861676) (lf 179226167328839) (lf 179226167328839)) (node (lf 778273) (lf 725160913262510092) (lf 778273) (lf 778273))) (node (node (lf 11745239183) (lf 3211591) (lf 93467615510536) (lf 11745239183)) (node (lf 1433647) (lf 9297870667660967264284) (lf 108863060230186) (lf 1433647)) (node (lf 61028331806795) (lf 7600977388355065577518) (lf 61028331806795) (lf 61028331806795)) (node (lf 9150634525732254580904) (lf 747686058761961492) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 118209782210711) (lf 3375485) (lf 8781541968785162420236) (lf 118209782210711)) (node (lf 846777897163456660) (lf 8043555122140730982430) (lf 9076843034835289964626) (lf 846777897163456660)) (node (lf 6241820755) (lf 927841587252805686) (lf 6241820755) (lf 6241820755)) (node (lf 1666398940256174162) (lf 11006148641) (lf 1666398940256174162) (lf 1666398940256174162))) (node (node (lf 34636696870927) (lf 6862963493724590800912) (lf 9076545763175022510100) (lf 34636696870927)) (node (lf 16980091067) (lf 7600842277067709333544) (lf 16980091067) (lf 16980091067)) (node (lf 50033349713947) (lf 1080977168723214414) (lf 50033349713947) (lf 50033349713947)) (node (lf 114852675792889672658288700) (lf 13288611910) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1122313) (lf 3195173) (lf 1157562559026380908) (lf 1122313)) (node (lf 8560118005452542083208) (lf 7600842268271616311320) (lf 747687705881919524) (lf 8560118005452542083208)) (node (lf 7047159881) (lf 7600959372857044434988) (lf 7047159881) (lf 7047159881)) (node (lf 1810641) (lf 945844441829752844) (lf 1810641) (lf 1810641))) (node (node (lf 44533509398537) (lf 3342675) (lf 137448081276936) (lf 44533509398537)) (node (lf 105015105904783) (lf 774704906270769180) (lf 1062942978333311018) (lf 105015105904783)) (node (lf 122609439695047) (lf 981880384734838830) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507057627309) (lf 738672804677034006) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7969714099905612644488) (lf 6198790635077291409424) (lf 6272586617472006963214) (lf 7969714099905612644488)) (node (lf 3825639465) (lf 6863008537417445982238) (lf 3825639465) (lf 3825639465)) (node (lf 65426781003847) (lf 8043699252721969889338) (lf 65426781003847) (lf 65426781003847)) (node (lf 8523800631) (lf 90170758955044) (lf 8523800631) (lf 8523800631))) (node (node (lf 8191075032088930599054) (lf 7600959357463881646096) (lf 8560199058696801173524) (lf 8191075032088930599054)) (node (lf 12819325111) (lf 819747499614322728) (lf 12819325111) (lf 12819325111)) (node (lf 138003407855819) (lf 1135039055949430896) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056889) (lf 15972966510) (lf 1056889) (lf 1056889)))) (node (node (node (lf 110511187435657) (lf 3195179) (lf 8559919828922833928200) (lf 110511187435657)) (node (lf 26941055131685) (lf 7379535382582227583000) (lf 891802893958037540) (lf 26941055131685)) (node (lf 120410416455883) (lf 9298239971626505338924) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577798375) (lf 738668406630522894) (lf 16577798375) (lf 16577798375))) (node (node (lf 1220629) (lf 3178857) (lf 6272532573176966791180) (lf 1220629)) (node (lf 7583703087) (lf 7379535384781250838556) (lf 130855440597066) (lf 7583703087)) (node (lf 7583965263) (lf 7600959377255090946100) (lf 7583965263) (lf 7583965263)) (node (lf 132507192058063) (lf 1157555956185153558) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 120409073901723) (lf 6198808649475800924176) (lf 111060204470286) (lf 120409073901723)) (node (lf 9150418326558640242840) (lf 7600959365160463040542) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8191327264458147414166) (lf 918844283602698312) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 113643749955258445950812216) (lf 1157552658723962918) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1315079681179164676) (lf 6198808653873847435288) (lf 111060741341206) (lf 1315079681179164676)) (node (lf 1056825) (lf 900812292907139112) (lf 1056825) (lf 1056825)) (node (lf 8389369933) (lf 1157506477221642248) (lf 8389369933) (lf 8389369933)) (node (lf 3449251) (lf 1044943976006484038) (lf 3449251) (lf 3449251)))) (node (node (node (lf 112711552868493) (lf 3506491) (lf 82472499068936) (lf 112711552868493)) (node (lf 103915460059277) (lf 1116976278928293912) (lf 115459861659686) (lf 103915460059277)) (node (lf 100344827939109294114947084) (lf 819750798149206062) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1621361844068098088) (lf 945844441963970574) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 1237015) (lf 3441009) (lf 91268860657676) (lf 1237015)) (node (lf 16174686353) (lf 8043744272225569259548) (lf 15838642284) (lf 16174686353)) (node (lf 14027399313) (lf 9298239976024551850036) (lf 14027399313) (lf 14027399313)) (node (lf 132507192107241) (lf 1157533966220705818) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 103914386186389) (lf 6641539514444890226704) (lf 7453160227091591118868) (lf 103914386186389)) (node (lf 1126003273486385306) (lf 9298140884738121613342) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 14564384981) (lf 8855365009061525962828) (lf 14564384981) (lf 14564384981)) (node (lf 68727731871803) (lf 1157536166317735978) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 100617059377319) (lf 6641539518842936737816) (lf 6272640667264605274138) (lf 100617059377319)) (node (lf 1450145) (lf 9150548923247225389096) (lf 1450145) (lf 1450145)) (node (lf 6376087583) (lf 945844441561317384) (lf 6376087583) (lf 6376087583)) (node (lf 3375377) (lf 1157554860163170378) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 303109) (lf 3244315) (lf 127554154299496) (lf 303109)) (node (lf 92919941079177) (lf 6641602569237720039448) (lf 8781541976481743814682) (lf 92919941079177)) (node (lf 127008023060679) (lf 7527082324569524437036) (lf 127008023060679) (lf 127008023060679)) (node (lf 729169) (lf 1157509776025010188) (lf 729169) (lf 729169))) (node (node (lf 11745353871) (lf 3490121) (lf 8560054936911655288840) (lf 11745353871)) (node (lf 61026049810471) (lf 6862945485923151052828) (lf 129753781469226) (lf 61026049810471)) (node (lf 61029271330891) (lf 7896134300734210031662) (lf 61029271330891) (lf 61029271330891)) (node (lf 68727060930637) (lf 10805739540) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13745439023113) (lf 3473789) (lf 9224443970540092112908) (lf 13745439023113)) (node (lf 93696104730989123407757334) (lf 7379481342685233922078) (lf 9076870056433054236754) (lf 93696104730989123407757334)) (node (lf 7852466261) (lf 9298122883533751631926) (lf 7852466261) (lf 7852466261)) (node (lf 8389566517) (lf 891802896977936420) (lf 8389566517) (lf 8389566517))) (node (node (lf 52228882882575) (lf 7379481334988652527632) (lf 8781415872393642328084) (lf 52228882882575)) (node (lf 12684992669) (lf 783718702595293224) (lf 12684992669) (lf 12684992669)) (node (lf 104576584825608357357961242) (lf 1080980467258097748) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609606779068) (lf 13557047370) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 40134926016521) (lf 3162407) (lf 1157562559160598638) (lf 40134926016521)) (node (lf 32438747504683) (lf 6715425574329711493144) (lf 8707628904894762926116) (lf 32438747504683)) (node (lf 128106595147913) (lf 7822338316140471222316) (lf 128106595147913) (lf 128106595147913)) (node (lf 2105561) (lf 1157554856002420748) (lf 2105561) (lf 2105561))) (node (node (lf 82209907429036952849055752) (lf 3359067) (lf 8781559980984648679432) (lf 82209907429036952849055752)) (node (lf 131403384938639) (lf 7600842270470639566876) (lf 1107978974741299242) (lf 131403384938639)) (node (lf 122609439694991) (lf 1116988373556199470) (lf 122609439694991) (lf 122609439694991)) (node (lf 1135039063399366860) (lf 765700457405693974) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 1269787) (lf 6862873421732043227152) (lf 6125057700878335901710) (lf 1269787)) (node (lf 8120639529) (lf 8043600158137004769310) (lf 8120639529) (lf 8120639529)) (node (lf 119311441748167) (lf 927843786276061242) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775440055) (lf 1157562554194542628) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1318945) (lf 9150485859658302554128) (lf 8707809040083765051412) (lf 1318945)) (node (lf 12819292319) (lf 8855274917277769089064) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956933029675210) (lf 88520753422358) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105585) (lf 2105460) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1155085) (lf 3375405) (lf 9076428662987640897544) (lf 1155085)) (node (lf 59926403964941) (lf 7527172385566955733016) (lf 1071946879053185060) (lf 59926403964941)) (node (lf 14631403723) (lf 6715425586424339398702) (lf 14631403723) (lf 14631403723)) (node (lf 16040911047) (lf 1157516373229092878) (lf 16040911047) (lf 16040911047))) (node (node (lf 46732801187861) (lf 3178861) (lf 5534689831825006821388) (lf 46732801187861)) (node (lf 3288670225) (lf 8043618171436002656284) (lf 127557442535506) (lf 3288670225)) (node (lf 5436448785) (lf 7600977391653600460852) (lf 5436448785) (lf 5436448785)) (node (lf 131957436235982) (lf 1107974029086474262) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 119859250954395) (lf 6862891436130552741904) (lf 130851414065166) (lf 119859250954395)) (node (lf 94905178124558541550600218) (lf 900806795349000222) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076798001593970114710) (lf 927851482857455688) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775325369) (lf 91267250044961) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 125906229469349) (lf 6862891440528599253016) (lf 130851950936086) (lf 125906229469349)) (node (lf 1564861) (lf 8043699242826365239336) (lf 1564861) (lf 1564861)) (node (lf 14832853197) (lf 738665108095639560) (lf 14832853197) (lf 14832853197)) (node (lf 3383707) (lf 1071965573770756166) (lf 3383707) (lf 3383707)))) (node (node (node (lf 112161729937549) (lf 3408193) (lf 7748326140072920563720) (lf 112161729937549)) (node (lf 130304007577765) (lf 6420178592157042720796) (lf 11141021734) (lf 130304007577765)) (node (lf 121509793849485) (lf 7822257252446690033710) (lf 121509793849485) (lf 121509793849485)) (node (lf 128108608430249) (lf 1157554856136638478) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 47832447049751) (lf 3539313) (lf 7453250294686092181516) (lf 47832447049751)) (node (lf 64325524299813) (lf 981870489130188828) (lf 135255903092846) (lf 64325524299813)) (node (lf 50033618231379) (lf 8043618185729653817398) (lf 50033618231379) (lf 50033618231379)) (node (lf 132506789224625) (lf 1044923634571608090) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 121508719730843) (lf 7600770206279531741200) (lf 6125057704176870785044) (lf 121508719730843)) (node (lf 4094124077) (lf 1116979577463177246) (lf 4094124077) (lf 4094124077)) (node (lf 16711885013) (lf 8855392030659290234956) (lf 16711885013) (lf 16711885013)) (node (lf 8255135803) (lf 1062942981353209898) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282355879) (lf 7600770210677578252312) (lf 7748398207562563272730) (lf 12282355879)) (node (lf 5704884297) (lf 981877086199955496) (lf 5704884297) (lf 5704884297)) (node (lf 8523604047) (lf 1062938031873163272) (lf 8523604047) (lf 8523604047)) (node (lf 3490065) (lf 111061479882826) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1630345) (lf 3440925) (lf 1157562558757945448) (lf 1630345)) (node (lf 128104984289445) (lf 7600833261072361553944) (lf 8707908122574102265882) (lf 128104984289445)) (node (lf 14430101703) (lf 7600896322462261133356) (lf 14430101703) (lf 14430101703)) (node (lf 663585) (lf 747686058225090572) (lf 663585) (lf 663585))) (node (node (lf 927837191354318991) (lf 3244363) (lf 108860778528776) (lf 927837191354318991)) (node (lf 91277957943850287122137102) (lf 7895963154052764991516) (lf 137450362978346) (lf 91277957943850287122137102)) (node (lf 61029271330831) (lf 927837189206294574) (lf 61029271330831) (lf 61029271330831)) (node (lf 1639378441600868396) (lf 945844442366623764) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 84628054252200188107194376) (lf 3383707) (lf 6124985643284297842702) (lf 84628054252200188107194376)) (node (lf 855785096552431766) (lf 8855220868584682405918) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 102762974726248130400632852) (lf 1116992771602710582) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528305913909) (lf 1044925280483049505) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 86441664369572614550798350) (lf 7527082309176361648144) (lf 115458653700116) (lf 86441664369572614550798350)) (node (lf 4228341791) (lf 810740300359565352) (lf 4228341791) (lf 4228341791)) (node (lf 121510733439131) (lf 1117010363788755030) (lf 121510733439131) (lf 121510733439131)) (node (lf 69827243663423) (lf 14093918290) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 9740205152083657170948) (lf 3309863) (lf 1157562559697469558) (lf 9740205152083657170948)) (node (lf 163831125229611) (lf 7822230218754297856024) (lf 127554355527716) (lf 163831125229611)) (node (lf 1044953874296258696) (lf 918828890439909420) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 9445732885817342951584) (lf 76973598842892) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 97316511015049) (lf 3318163) (lf 8707809033486695284744) (lf 97316511015049)) (node (lf 8781442908838841073806) (lf 7379508363183486566428) (lf 129755660517446) (lf 8781442908838841073806)) (node (lf 8781650092566125297862) (lf 7896026217641687826484) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1135037413527748780) (lf 1157533965952270358) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 50031738740763) (lf 7822104113566684741648) (lf 91268994875406) (lf 50031738740763)) (node (lf 12416639129) (lf 7527109338470707314718) (lf 12416639129) (lf 12416639129)) (node (lf 135804250415255) (lf 981886981804605498) (lf 135804250415255) (lf 135804250415255)) (node (lf 136356019617974) (lf 17248337958) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 270353) (lf 8855364976076177129488) (lf 9076861015148939018260) (lf 270353)) (node (lf 516153) (lf 7527172394363048755240) (lf 516153) (lf 516153)) (node (lf 1810525) (lf 141303082745889) (lf 1810525) (lf 1810525)) (node (lf 3227907) (lf 16778535034) (lf 3227907) (lf 3227907)))) (node (node (node (lf 42334217707533) (lf 3506477) (lf 7453124191697502322696) (lf 42334217707533)) (node (lf 90673421238059478307651596) (lf 900803496814116888) (lf 93469628776486) (lf 90673421238059478307651596)) (node (lf 6241755211) (lf 7822230230848925761582) (lf 6241755211) (lf 6241755211)) (node (lf 15503777959) (lf 10805690382) (lf 15503777959) (lf 15503777959))) (node (node (lf 117108525703317) (lf 3342701) (lf 8781316788803793485836) (lf 117108525703317)) (node (lf 11879702697) (lf 837755301054070812) (lf 135254024044626) (lf 11879702697)) (node (lf 14027448525) (lf 918833288486420532) (lf 14027448525) (lf 14027448525)) (node (lf 131407076245678) (lf 1157515274522755098) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 33537051025429) (lf 7895909104260166680592) (lf 891790799330131982) (lf 33537051025429)) (node (lf 105015911211163) (lf 8043708244528061857822) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120901719) (lf 9298140907827865796680) (lf 8120901719) (lf 8120901719)) (node (lf 9445854497302006923448) (lf 1125991177113255974) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 125355869667493) (lf 8043483061248158040088) (lf 8707773012386257649686) (lf 125355869667493)) (node (lf 2105535) (lf 7822347321140702724136) (lf 2105535) (lf 2105535)) (node (lf 16980353237) (lf 765700456466169864) (lf 16980353237) (lf 16980353237)) (node (lf 3326217) (lf 1157560357452955718) (lf 3326217) (lf 3326217)))) (node (node (node (lf 25840603766799) (lf 3522881) (lf 90169080578056) (lf 25840603766799)) (node (lf 130303739076749) (lf 7379409283991684235292) (lf 8707755006783841157158) (lf 130303739076749)) (node (lf 1062970472298815690) (lf 9297996778346138517550) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 128108474212521) (lf 141296774578190) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10671562903) (lf 3408249) (lf 111060070252556) (lf 10671562903)) (node (lf 93091568025198314593222676) (lf 6862945487022662680606) (lf 137455463252086) (lf 93091568025198314593222676)) (node (lf 1522266157846528083) (lf 7896107283534492270646) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 9445818464106941382832) (lf 88521021751322) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 8117288054694580748428) (lf 8855148803294062952464) (lf 738671710534139924) (lf 8117288054694580748428)) (node (lf 4094074909) (lf 7379472340983537303592) (lf 4094074909) (lf 4094074909)) (node (lf 16711884953) (lf 9298276018015710412876) (lf 16711884953) (lf 16711884953)) (node (lf 138555311210682) (lf 93469293838378) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 26940786663461) (lf 9150296712871999160344) (lf 9224137733462011756570) (lf 26940786663461)) (node (lf 178125984563204) (lf 9298275998224501112872) (lf 178125984563204) (lf 178125984563204)) (node (lf 14967070927) (lf 88519813791752) (lf 14967070927) (lf 14967070927)) (node (lf 3326229) (lf 1126010965704917025) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 2483101701) (lf 3375385) (lf 1071972170840522834) (lf 2483101701)) (node (lf 57727649128485) (lf 6715371531134182948888) (lf 129752707727386) (lf 57727649128485)) (node (lf 1468220762757857351) (lf 7379481350381815316524) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 778333) (lf 639588115115261964) (lf 778333) (lf 778333))) (node (node (lf 1216014783430656015) (lf 3293509) (lf 6272640657369000624136) (lf 1216014783430656015)) (node (lf 8707709976289488486540) (lf 8043492070646436053020) (lf 945847188998209574) (lf 8707709976289488486540)) (node (lf 1062970472298815628) (lf 8855337970971087274030) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 9150666052579048063176) (lf 725162013311025172) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 118209782161559) (lf 3539321) (lf 9396191244) (lf 118209782161559)) (node (lf 103366442524820) (lf 6862963501421172195358) (lf 1071967769774112842) (lf 103366442524820)) (node (lf 14631469267) (lf 7896134305132256542774) (lf 14631469267) (lf 14631469267)) (node (lf 1007735) (lf 1157516374705487908) (lf 1007735) (lf 1007735))) (node (node (lf 17044242358287) (lf 7379454313390888255504) (lf 8560036929110215540756) (lf 17044242358287)) (node (lf 12685107381) (lf 6862972514117985091624) (lf 12685107381) (lf 12685107381)) (node (lf 67626341195851) (lf 963883578411368526) (lf 67626341195851) (lf 67626341195851)) (node (lf 68727732084845) (lf 1157562554597195818) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1630359) (lf 3408159) (lf 141303082811500) (lf 1630359)) (node (lf 6789194545579406164104) (lf 6641611576436974796824) (lf 7748380198661611896868) (lf 6789194545579406164104)) (node (lf 7047028807) (lf 9297996777246626889772) (lf 7047028807) (lf 7047028807)) (node (lf 2105567) (lf 891789696731193356) (lf 2105567) (lf 2105567))) (node (node (lf 26939175854089) (lf 3359055) (lf 130851011411976) (lf 26939175854089)) (node (lf 105015105904807) (lf 7822194192156302082076) (lf 1044928579823796266) (lf 105015105904807)) (node (lf 131405666967755) (lf 963865986225324078) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057823917) (lf 141297177231380) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 119307280490633) (lf 3539327) (lf 8781316789903305113614) (lf 119307280490633)) (node (lf 3825655849) (lf 7822230222052832739358) (lf 3825655849) (lf 3825655849)) (node (lf 990910679573217428) (lf 9150485882748046737466) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 69827109511255) (lf 1071946882073083940) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 105014032031887) (lf 7379535378184181071888) (lf 135249863294996) (lf 105014032031887)) (node (lf 4228243487) (lf 7896026211044618059816) (lf 4228243487) (lf 4228243487)) (node (lf 122610245066907) (lf 1117012562812010586) (lf 122610245066907) (lf 122610245066907)) (node (lf 2105473) (lf 17248911468) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13490135177) (lf 3506473) (lf 76974940848136) (lf 13490135177)) (node (lf 12483657899) (lf 7822239225953552613400) (lf 137449960325156) (lf 12483657899)) (node (lf 181424653697099) (lf 8043735273822407524396) (lf 181424653697099) (lf 181424653697099)) (node (lf 15906676901) (lf 1157507577135939598) (lf 15906676901) (lf 15906676901))) (node (node (lf 7674638256168252850316) (lf 3490145) (lf 9224443968341068857352) (lf 7674638256168252850316)) (node (lf 3288719405) (lf 7896026204447548293148) (lf 115462277578826) (lf 3288719405)) (node (lf 8781650092016033906830) (lf 8043618184630142189620) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826438094895) (lf 1062938032812687382) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 102815008792731) (lf 9297843639466133225488) (lf 8560054940210190172174) (lf 102815008792731)) (node (lf 12416524441) (lf 9150422816960100646942) (lf 12416524441) (lf 12416524441)) (node (lf 135804116164759) (lf 1116994970625966138) (lf 135804116164759) (lf 135804116164759)) (node (lf 2039929) (lf 1157536166049300518) (lf 2039929) (lf 2039929))) (node (node (lf 1351717) (lf 1116971880881782800) (lf 93468555034646) (lf 1351717)) (node (lf 499745) (lf 8855337967672552390696) (lf 499745) (lf 499745)) (node (lf 6241820749) (lf 725157614459142152) (lf 6241820749) (lf 6241820749)) (node (lf 3326211) (lf 945864784204152902) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9887797121271134789636) (lf 3359031) (lf 7748299118475156291592) (lf 9887797121271134789636)) (node (lf 103915460059301) (lf 7896161310237346398232) (lf 765703203903062054) (lf 103915460059301)) (node (lf 5436448781) (lf 7600878309163263246382) (lf 5436448781) (lf 5436448781)) (node (lf 62129453998121) (lf 1157533965415399438) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 116560313385109) (lf 3342703) (lf 6272631652368769122316) (lf 116560313385109)) (node (lf 16174686381) (lf 8043699236229295472668) (lf 135255500439656) (lf 16174686381)) (node (lf 16174948557) (lf 954862085505450036) (lf 16174948557) (lf 16174948557)) (node (lf 111225898279995991998988336) (lf 10805788698) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 85837127663781805736280076) (lf 6198817656675055681552) (lf 1071934784425279502) (lf 85837127663781805736280076)) (node (lf 1126004373065261226) (lf 9150548917749667250206) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 8120901705) (lf 1117002667207360584) (lf 8120901705) (lf 8120901705)) (node (lf 69827377979451) (lf 891806195512819754) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 161631296618535) (lf 6198817661073102192664) (lf 90170288537626) (lf 161631296618535)) (node (lf 1515697) (lf 8043735271623384268840) (lf 1515697) (lf 1515697)) (node (lf 6376087639) (lf 891801246032773128) (lf 6376087639) (lf 6376087639)) (node (lf 3211535) (lf 1044946175029739594) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 106501) (lf 3490073) (lf 1157562557281550418) (lf 106501)) (node (lf 89464347826477860678565896) (lf 7822176175558769311768) (lf 137449289236506) (lf 89464347826477860678565896)) (node (lf 118211393167559) (lf 8855220876281263800364) (lf 118211393167559) (lf 118211393167559)) (node (lf 761945) (lf 725162012774154252) (lf 761945) (lf 761945))) (node (node (lf 13892722831) (lf 3227975) (lf 7305676339897124077576) (lf 13892722831)) (node (lf 26941189349391) (lf 711654511487467548) (lf 111062083518506) (lf 26941189349391)) (node (lf 52232104534087) (lf 7822338317239982850094) (lf 52232104534087) (lf 52232104534087)) (node (lf 9150666052579047833768) (lf 1157516373631746068) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 14429905047) (lf 3391869) (lf 8781596011980690964492) (lf 14429905047)) (node (lf 1499191) (lf 9297933719155262193694) (lf 1062964968565866578) (lf 1499191)) (node (lf 7852433491) (lf 954863185017077814) (lf 7852433491) (lf 7852433491)) (node (lf 8389599349) (lf 11007172644) (lf 8389599349) (lf 8389599349))) (node (node (lf 52228882915343) (lf 7379472327789397770256) (lf 93468420816916) (lf 52228882915343)) (node (lf 12685058221) (lf 7822203205952626606120) (lf 12685058221) (lf 12685058221)) (node (lf 67626072629275) (lf 1117005965742243918) (lf 67626072629275) (lf 67626072629275)) (node (lf 114852675792889672121417788) (lf 17248600134) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 13745036271621) (lf 3227941) (lf 141303217029230) (lf 13745036271621)) (node (lf 8560118009301034123400) (lf 7822203197156533583896) (lf 93469494558756) (lf 8560118009301034123400)) (node (lf 7047028745) (lf 7822320301741961707564) (lf 7047028745) (lf 7047028745)) (node (lf 2105565) (lf 1157540562351046668) (lf 2105565) (lf 2105565))) (node (node (lf 82208726765350394861289480) (lf 3391829) (lf 7453376393276635529224) (lf 82208726765350394861289480)) (node (lf 131404458746027) (lf 6641611578635998052380) (lf 9076861027243566923818) (lf 131404458746027)) (node (lf 131405532717255) (lf 9150666020136072118318) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104127590573) (lf 738678859641421846) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7969822190145161576596) (lf 6346364587667236257808) (lf 84671925010446) (lf 7969822190145161576596)) (node (lf 3825639449) (lf 7379517371482252951582) (lf 3825639449) (lf 3825639449)) (node (lf 47834326425623) (lf 8855355991966666555450) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986667575) (lf 141298250973220) (lf 7986667575) (lf 7986667575))) (node (node (lf 8191210140627843104918) (lf 7822320286348798918672) (lf 8707773011286746021908) (lf 8191210140627843104918)) (node (lf 12819325103) (lf 7379535391378320605224) (lf 12819325103) (lf 12819325103)) (node (lf 120410684874907) (lf 1135043453995942008) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056881) (lf 17248927854) (lf 1056881) (lf 1056881)))) (node (node (node (lf 110512261177481) (lf 3244331) (lf 8707493781512778776584) (lf 110512261177481)) (node (lf 33538124898341) (lf 7600896311467144855576) (lf 8560199067492894195748) (lf 33538124898341)) (node (lf 119860593524939) (lf 1080958477025542188) (lf 119860593524939) (lf 119860593524939)) (node (lf 15638257863) (lf 738678859104550926) (lf 15638257863) (lf 15638257863))) (node (node (lf 29139004497941) (lf 3211625) (lf 78074720927756) (lf 29139004497941)) (node (lf 3288703017) (lf 7527109337371195686940) (lf 13556940874) (lf 3288703017)) (node (lf 5436465169) (lf 7822320306140008218676) (lf 5436465169) (lf 5436465169)) (node (lf 132507192058031) (lf 82471156981782) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 102265185861787) (lf 6346382602065745772560) (lf 115458251046926) (lf 102265185861787)) (node (lf 1531963) (lf 7896107270340352737310) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571222) (lf 8855365006862502707272) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113643749955258445145505848) (lf 1157554857747251238) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1315079681447600132) (lf 6346382606463792283672) (lf 115458787917846) (lf 1315079681447600132)) (node (lf 401441) (lf 7600977385056530694184) (lf 401441) (lf 401441)) (node (lf 6241755165) (lf 725162012505718792) (lf 6241755165) (lf 6241755165)) (node (lf 3482023) (lf 1157552660871446598) (lf 3482023) (lf 3482023)))) (node (node (node (lf 112711552966797) (lf 3522875) (lf 7453160220494521352200) (lf 112711552966797)) (node (lf 130304812884139) (lf 1134990677437808664) (lf 127554489745446) (lf 130304812884139)) (node (lf 130306155323595) (lf 7379535394676855488558) (lf 130306155323595) (lf 130306155323595)) (node (lf 1621357445551554600) (lf 1044923633766301710) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 30238650343447) (lf 3457393) (lf 7453232280287582666764) (lf 30238650343447)) (node (lf 1482805) (lf 8855419025868775440412) (lf 135255768875116) (lf 1482805)) (node (lf 16174948497) (lf 1080962875072053300) (lf 16174948497) (lf 16174948497)) (node (lf 132507192107217) (lf 909815645750247450) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 121506572230805) (lf 6862900443329807499280) (lf 7748308132271480815636) (lf 121506572230805)) (node (lf 1126004372998013082) (lf 981871588641816606) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16711885015) (lf 9150512914241415659596) (lf 16711885015) (lf 16711885015)) (node (lf 8523833435) (lf 945849391041364010) (lf 8523833435) (lf 8523833435))) (node (node (lf 11745435815) (lf 6862900447727854010392) (lf 91269800181786) (lf 11745435815)) (node (lf 2105521) (lf 8855419032465845207080) (lf 2105521) (lf 2105521)) (node (lf 6376054863) (lf 1157540562082611208) (lf 6376054863) (lf 6376054863)) (node (lf 3408145) (lf 1071967772794011722) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1171593) (lf 3277083) (lf 141302814376040) (lf 1171593)) (node (lf 128104447402149) (lf 6715389545532692463640) (lf 8707809043382299934746) (lf 128104447402149)) (node (lf 14430052551) (lf 7822230229749414133804) (lf 14430052551) (lf 14430052551)) (node (lf 1056857) (lf 738667307118895116) (lf 1056857) (lf 1056857))) (node (node (lf 13892837519) (lf 3539273) (lf 8707628889501600137224) (lf 13892837519)) (node (lf 34637770743823) (lf 7379454319987958022172) (lf 130853293113386) (lf 34637770743823)) (node (lf 61028197556239) (lf 8855364992568851546158) (lf 61028197556239) (lf 61028197556239)) (node (lf 68727060930605) (lf 891801246838079508) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 84626873552489231146975240) (lf 3506557) (lf 1107962482066882572) (lf 84626873552489231146975240)) (node (lf 135802102669479) (lf 7600842271570151194654) (lf 1071984262448529512) (lf 135802102669479)) (node (lf 7852499029) (lf 963870384271835190) (lf 7852499029) (lf 7852499029)) (node (lf 7852433461) (lf 1157533966891794468) (lf 7852433461) (lf 7852433461))) (node (node (lf 52231030431767) (lf 7527055287578597376016) (lf 765693308298412052) (lf 52231030431767)) (node (lf 16980091053) (lf 7379508369780556333096) (lf 16980091053) (lf 16980091053)) (node (lf 104576584825608357357895706) (lf 1135023662786642004) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872513899808129212) (lf 17248632906) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 40134926082057) (lf 3211559) (lf 141303753916532) (lf 40134926082057)) (node (lf 1342104577880981547) (lf 6862999526919656341528) (lf 108862657576996) (lf 1342104577880981547)) (node (lf 1044953874766045382) (lf 8043699245025388494892) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1777825) (lf 1071933684510367756) (lf 1777825) (lf 1777825))) (node (node (lf 79724190736521) (lf 3391835) (lf 909801899304763400) (lf 79724190736521)) (node (lf 131404458745999) (lf 7822203199355556839452) (lf 111063962566726) (lf 131404458745999)) (node (lf 131405532717199) (lf 1135002772065714222) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135039063399366828) (lf 1157518572789252118) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 32437673631771) (lf 7379382255796850196496) (lf 6272631653468280750094) (lf 32437673631771)) (node (lf 8120639513) (lf 9150404802561591132190) (lf 8120639513) (lf 8120639513)) (node (lf 135804250415315) (lf 8855419042361449857082) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775308983) (lf 765703206922960934) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 270367) (lf 900799098767605776) (lf 8781695095570539806740) (lf 270367)) (node (lf 12819226783) (lf 9150422822457658785832) (lf 12819226783) (lf 12819226783)) (node (lf 8191345281055680184474) (lf 91270270689318) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3162371) (lf 16510099574) (lf 3162371) (lf 3162371)))) (node (node (node (lf 15944059559941) (lf 3391789) (lf 5682236760618164142088) (lf 15944059559941)) (node (lf 59926403915789) (lf 7600959361861928157208) (lf 1107975676206415908) (lf 59926403915789)) (node (lf 14631420107) (lf 7379508373079091216430) (lf 14631420107) (lf 14631420107)) (node (lf 16040911015) (lf 765700456868823054) (lf 16040911015) (lf 16040911015))) (node (node (lf 10182981059645284720644) (lf 3195245) (lf 6124985642184786214924) (lf 10182981059645284720644)) (node (lf 7583703081) (lf 8855274910680699322396) (lf 129756465823826) (lf 7583703081)) (node (lf 7583965257) (lf 7822338320538517733428) (lf 7583965257) (lf 7583965257)) (node (lf 131957436235950) (lf 1157560354231730198) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 119859250970779) (lf 7379400270195359711248) (lf 9530408974) (lf 119859250970779)) (node (lf 103916399583387) (lf 7600977379558972555294) (lf 103916399583387) (lf 103916399583387)) (node (lf 1777753) (lf 954873080621727816) (lf 1777753) (lf 1777753)) (node (lf 1153058410315186392) (lf 141298385190950) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 125906229502117) (lf 7379400274593406222360) (lf 10067279894) (lf 125906229502117)) (node (lf 1564857) (lf 8855355982071061905448) (lf 1564857) (lf 1564857)) (node (lf 16980353243) (lf 738678858701897736) (lf 16980353243) (lf 16980353243)) (node (lf 3178761) (lf 1157555959406379078) (lf 3178761) (lf 3178761)))) (node (node (node (lf 112161730035853) (lf 3440961) (lf 8781343808202534502408) (lf 112161730035853)) (node (lf 130304007577741) (lf 6641539521041959993372) (lf 135251071254566) (lf 130304007577741)) (node (lf 130305886871693) (lf 8043618181331607306286) (lf 130305886871693) (lf 130305886871693)) (node (lf 136905372803301) (lf 1071945231530573838) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1252030385236410391) (lf 3473779) (lf 765688910251900940) (lf 1252030385236410391)) (node (lf 64324987297813) (lf 1080949680932519964) (lf 137454926381166) (lf 64324987297813)) (node (lf 5839167571) (lf 8855274924974350483510) (lf 5839167571) (lf 5839167571)) (node (lf 9445818464107210014928) (lf 1157552657918656538) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 103914386137229) (lf 7822131135164449013776) (lf 90169885884436) (lf 103914386137229)) (node (lf 4094124061) (lf 1134993975972691998) (lf 4094124061) (lf 4094124061)) (node (lf 14564368537) (lf 9298122895628379537484) (lf 14564368537) (lf 14564368537)) (node (lf 139105067032763) (lf 1157554858015686698) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 15503581351) (lf 7822131139562495524888) (lf 8560054946807259938842) (lf 15503581351)) (node (lf 5167980549) (lf 9150666016837537234984) (lf 5167980549) (lf 5167980549)) (node (lf 6375989279) (lf 1157554855733985288) (lf 6375989279) (lf 6375989279)) (node (lf 3522833) (lf 141300801110090) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1237135) (lf 3473693) (lf 1071986461069115425) (lf 1237135)) (node (lf 101716168319113) (lf 7822194189957278826520) (lf 8781695098869074690074) (lf 101716168319113)) (node (lf 1035945575865450695) (lf 7822257251347178405932) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 106390194915959185433296928) (lf 765700456734605324) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 1187857) (lf 3293515) (lf 111059801817096) (lf 1187857)) (node (lf 97318524510375) (lf 8043537106642709839900) (lf 891806192492920874) (lf 97318524510375)) (node (lf 100949364644900102929465414) (lf 8043735274921919152174) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1639371844329504812) (lf 1044923634168954900) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 84122774184073) (lf 3408255) (lf 6272559595874242691086) (lf 84122774184073)) (node (lf 1107989974287311014) (lf 6715425577628246376478) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 119311307530389) (lf 1135007170112225334) (lf 119311307530389) (lf 119311307530389)) (node (lf 68727329169461) (lf 1157552658589745188) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 86441664369572614550765582) (lf 7379517363785671557136) (lf 127553281785876) (lf 86441664369572614550765582)) (node (lf 8523341883) (lf 6863008542915004121128) (lf 8523341883) (lf 8523341883)) (node (lf 138003542139083) (lf 1135024762298269782) (lf 138003542139083) (lf 138003542139083)) (node (lf 115457138711704186634747998) (lf 17248698450) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 10268844169) (lf 3326247) (lf 5239505895649074839560) (lf 10268844169)) (node (lf 102816082665643) (lf 7896017195049270280216) (lf 129753378816036) (lf 102816082665643)) (node (lf 8560262142083443769480) (lf 7822347323339725979692) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1892581) (lf 88520082227212) (lf 1892581) (lf 1892581))) (node (node (lf 97316510998665) (lf 3375457) (lf 945830696323792904) (lf 97316510998665)) (node (lf 8781505959783715651726) (lf 7527082315773431414812) (lf 130855172161606) (lf 8781505959783715651726)) (node (lf 8191291231262545068174) (lf 819754096684089396) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1957999) (lf 909815645481811990) (lf 1957999) (lf 1957999))) (node (node (lf 1270046982769180699) (lf 7895891089861657165840) (lf 7748380186566983991310) (lf 1270046982769180699)) (node (lf 16711622839) (lf 7600896314765679738910) (lf 16711622839) (lf 16711622839)) (node (lf 122609976631495) (lf 9150666026733141884986) (lf 122609976631495) (lf 122609976631495)) (node (lf 136356019486902) (lf 891803990382395425) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 1319071) (lf 9150512881256066826256) (lf 84672461881366) (lf 1319071)) (node (lf 516145) (lf 7600959370658021179432) (lf 516145) (lf 516145)) (node (lf 6241869909) (lf 17247928353) (lf 6241869909) (lf 6241869909)) (node (lf 3252619) (lf 17249026170) (lf 3252619) (lf 3252619)))) (node (node (node (lf 42333143932933) (lf 3359023) (lf 7748272096877392019464) (lf 42333143932933)) (node (lf 90673421238059478307602444) (lf 7600977376260437671960) (lf 7305676356389798494246) (lf 90673421238059478307602444)) (node (lf 7315497035) (lf 7896017207143898185774) (lf 7315497035) (lf 7315497035)) (node (lf 9076870068535266164902) (lf 9530515470) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117110136316053) (lf 3211631) (lf 82472767504396) (lf 117110136316053)) (node (lf 11879702673) (lf 7822320292945868685340) (lf 137453047332946) (lf 11879702673)) (node (lf 14027448521) (lf 7822347327737772490804) (lf 14027448521) (lf 14027448521)) (node (lf 1974385) (lf 747686059164614682) (lf 1974385) (lf 1974385))) (node (node (lf 51129237069845) (lf 8043483056850111528976) (lf 8560235084195285319694) (lf 51129237069845)) (node (lf 138001528610987) (lf 8855364983772758523934) (lf 138001528610987) (lf 138001528610987)) (node (lf 5973401625) (lf 981894678385999944) (lf 5973401625) (lf 5973401625)) (node (lf 1153058409375531192) (lf 1157562554328760358) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 125356406538405) (lf 8855139800492854706200) (lf 909809595886157846) (lf 125356406538405)) (node (lf 1548473) (lf 8855364989270316662824) (lf 1548473) (lf 1548473)) (node (lf 14832803997) (lf 1157518571849728008) (lf 14832803997) (lf 14832803997)) (node (lf 3178765) (lf 1126008766681628705) (lf 3178765) (lf 3178765)))) (node (node (node (lf 43432789811215) (lf 3547567) (lf 7305649318299359805448) (lf 43432789811215)) (node (lf 130304812884109) (lf 7526983236581629083676) (lf 8781541983078813581350) (lf 130304812884109)) (node (lf 990906280989769868) (lf 837765196658720814) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 136905372803273) (lf 1157560353694859278) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 100615985504407) (lf 3424633) (lf 115458116829196) (lf 100615985504407)) (node (lf 101716973625493) (lf 7379454321087469649950) (lf 909835984165224518) (lf 101716973625493)) (node (lf 120410953392339) (lf 8855337975369133785142) (lf 120410953392339) (lf 120410953392339)) (node (lf 9445818463007429755056) (lf 141297579884570) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 8117414157133615939732) (lf 9297870661063897497616) (lf 9076536755975767752724) (lf 8117414157133615939732)) (node (lf 8389107765) (lf 7527046293573482151976) (lf 8389107765) (lf 8389107765)) (node (lf 9150562459341049888920) (lf 1117004866230616140) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 138555311210682) (lf 141298653626410) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 31338833174565) (lf 9297870665461944008728) (lf 108861986488346) (lf 31338833174565)) (node (lf 178126521434116) (lf 1116985075021316136) (lf 178126521434116) (lf 178126521434116)) (node (lf 14967070879) (lf 141296371925000) (lf 14967070879) (lf 14967070879)) (node (lf 3211543) (lf 1157562556744679498) (lf 3211543) (lf 3211543)))))))
set_option maxRecDepth 524288 in
private def p38742 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x347468f83eb202e1c6ca46d411197d522e3da8d1b0f6634743318d030cca2eb433094898c7218d4024844090231f4c408548783062b2a754cea90e923a82a42c3e507d60c1aa41c3eb07ca0c12a40c707207551fe38d8305197d51f67bb8e3504a23c8aa3dc63507e20fac0978019026551e61f283dd0f720da2a3bcf7720460a547a754759fc2124481a547386ce055aa38c6530da951be41a87d792121f5aa36c7b10ef216c43dc546b907e4ee69dc840aa8d30fbc1ee802900460ae29a8d35120514d1617b9344a8cf1ed43d886b4a8cb1a043af432587420c941e9546385c607441134aaba8c60de41ba8aaaa8c72a8c1c18adaa8c3139421c5435a86a05a2a1ec6272879517e1ee86270361516e30f945b0f41517630f93e528b7246c45f545990c60bf2a0dc7b32835515e0e0838b075a0fcaa1cc3b32871515632281dea8a7020403f89eaa8a307bc113544f8c4e18a41f9544d8bb611faa25c6750cfa190237fc7b50dfd512622684be93eb27d403e8a2ca88f21d41e954458dc21b22a21c27903c12c56a21808100fe2c52a21cb4d00fa320aa14d42907a551060e88230a7eb4fd439e543f90420d4c3e8886ca87b1b5c262543b8fa6232aa1cc1ed063950de3e688fea86b187c40d8911118150ce43a94319222215aa17c1c10bc601bc0c048af922222ba463c7d1118e187aa16c623097d50ae192873107a64f94a14c8731237247448d542790261ffe48587fea84b0bf41e98863122221d2a11c5790eb9205647c8814a8430f54183541f8cba1902a0ec35f0491506e342875ea83327fc38d89fca82f386c70c83f29e673ccc79a83f2a82b070c9fd863507e5504e4808864a8230744a05540f8ca21902a06c6430c81502e1c783049d1f191c23e412b838604aa0d5c1bf03553a367468e8f07e550267b28f6307e53cde79b8f3907e5501e1d68364a80b0bfc10981dea803038ca0080e8a8071e043d885e10f3150062bb93fa9d273a4474983f2a6db111c9b6823aa7ff195c32053fd838615ec09853fb838604c23f3c7e71216226a9fac65b27e94fe604493f7a7d6223a9fac65900554fce996889aa7e3195432053e3870a4f8a9f7c6530c814fb641c93eb91f21fa23d2c7a90be21e929f4c89b088d4f9e329874490d32474434469da7be1a729f2c7a90f494f8e3d585d107a605a443a93e19222206a9efc7af0dd24f761e988ef11e221e245ac61f116a247445f53db84d201c2459c91d11654f6642588d5921223529ebd36d08914f56149937d109a08e241dc83b1007238c40153d38f6a1ec46c886c31b154f4614a829b1cb14f3e31c83f107de01b40634bb58f6a1ecc5db8baf0cc62ed29e6d3af08114f2e45e8890a7934e0c22547bd8f7a00029e3c1e7039a36669c5883490a71ed43d98d988f931f2442953c590a21f1600087c38f8a1f0a9e1c44b26da08f23dcc7b90f621de40f187b50f6618bc31393970ca64e2436a86d70e761cf42db8489051a14ac18784af03d64eec7c753c188964efe9b18408a77b1f2441f53bb907e10349dcc7c911254ede0c381450112204c9dac90b0fcd4ece31c86270b5a009c25f53b18f6a1ecc3438689084207ec20481e7275f224445e883c9a331ed43d986670cd234626ccc6670cd2366244ec8f911391ee63d887b90ef1213e00a87bf909e072c3df882ea74f4e9c80448338f9220ca9d6c705204d4eae0e793a9a716212a9d3c705205d1ee63dc9324a7431ed43d893a0a69300049a481ce8ff324243fc53a58d8e1b0c68453a3803208ba9d0c26b0d6d4e7e14a8238a7270a6c0f547b98f724e4a9ced03109223f729ccc42708114e4e0f1939727131ecc1f583dd0e761cf42a3831c9103220422447b98f621dec2d693430b021ed431f8faf1f2e4e247d386b50d6e1164125826b04e211247888e25113200347da87b91056072c10187011f4619347dc538983c61a4c9c993891f6a4e649cdc7011f714e667888f9703c61ed431c862707de0fac32c864d097a3e3c7d1822909221b841018bdea7274e4c9cbcfb90e023ed29cac15b001603629c9cf971c4a118c349862f0c72120c3da86270cb2193425e8f8f1f4612443708d6ca7231c0473e538f8c7e1ed43d986390c6a193c21c8690a71b012411753898c7218bc23e9388a7172424415538987de0f741348075048a4e1e04682c08fbf24243ef538588924e0e000889d270323e43de537f808603229bed32d03cd4dee3269030a6f31cc465a53778e56363a9bac01503954dce3878d8aa6e3227c225488191321ee44158881039a1c5c200536fa6be0ff29b6c851113f22f444f536b88be11229b4c70f1af14d9e2259365881a4d8e99f889aa6c31124200935f91324d764848880a6b71c0481753598f66150c39d53578e020c4c7695355861e07aa9a9cffb0e023fda9a8c701204d4cf699e902ea6734ce47ed534f862607a29a6c1cd269700049a4c82b12121eda9a3c45f08014d1600881cea6870f941ee8364a68307ac997823ca67f242c446533d8e0240c299dc8f9109d4ce63808fdca66f1ecc3d88c5b19321c6c64d53358a8a1422999cfe50e0a3fda998c1eb265f2134996c90b106d4cae248840ca6533b3414a8eb6a64f1ed415586d6a64b3e7c3828fb4a6470a5411e53219ee60a54809531f89ae0b5c33386e8a63b18e431a840f086d) (ReplayFast.packedGroup 6 0x306434b90270e3632fc06f85289a2f088c0ee4b3980aa1ed468d87b31a3a013c68186630ace135c3d383370ea223fc3e6843503761fc45658069134a0b6405a443580aa1ed468d87b31a3a013c68186630ace1ec468f87a7270e10d434a89a500da3412372c7b11a3e1ecc68e8d0f0e321ed468d804f1a06198c14886390c5e0fac1fa8d05090e01548138697183201b403789a51596522c19a8331291a2eb2027c04f005a18e431a84390f6a346c3d88d1f0dca341434a804f005a0a4431383f107de0fac1f283dd0046009c20b81b3282a3b2468b8b3901e2292a372c04f005a18e431a83f107de0fac1f283dd0dca2eb4a308023004e0324a0a89a50062292a372c2910dca409c027802d05221ecc68e87b11a3e18e431a862f07e20fbc1f587190e36343c65f94610a520384243802300520324a3180708dcb013c01682910f6634743da8d1b0f62347c31c86350c5e0fac34b86e5183252444d28487088210e402a806f0cc22b2ca4d84350e3632fc0149462a9371ecc68e855d082e345a21ac7b11a3e0e142e887b51a36136c16c81bd0f6634743d383f10869522e3d88d1f070a17443da8d1b09b60b640de87b31a3a1e9c1f887190ac610d63a888fd11fe1f2c3e6881b0fe2230c0b380b10c3e04d40c7807b28be2ce2027c2910f6634743da8d1b0f62347c1f783eb009e19843328bad086a37dc11886971832074465f871b1bfd10d63da8d1b0f663474027866500922eb20cbc0ed0f62347c3d3862707e20f742e883850c3e059c1e98197026a06bc59c404f85221ed468d87b11a3e18e431784350d2e1a5460c8d050dca013c243805500da01bc4d28acb037a0b642e883850a4e1fbc3e5881b1a1b51fc0b446e58f6a346c3d88d1f0d2e30643d98d1d0c6a0fac19a83370662522c5d68a4b197e518c01293fa809f1ecc68e8d0f0f62347c38c8dff0f66347468785630f62347c38c87a70ea223fc3e687f10f6a346c21a86951a0a1a5c60c82910c7218bc02784870a4f015403689a5037a149a21ac2910f6634743da8d1b0f62347c3d38df7202210d402786e511da1f3447f948b1a1a343c38c85630ea134363d98d1d052237dca459011086a1ed468d804f0dca23b43e688431fa610842858d0d0aba15ac5258051175a083c00a94998816525e1ff9493a6ba222aa45c335066e2eb40288a4a9a1b0a446fb9011086a1ed468d804f0dca23b43e688ff101636f43d98d1d0f62347c3d386350c5e1d443a7871b291614a465f811b01be292a372c2910f6a346c3d386390c5e189c37586e509a6133426d86bf1a0a34344d28487016e1312027c2d705b22eb402789a4a91703b439082910c6a189c80884351fa6154c2988d16a8ff18d4317938f819a14a2293c4db01690a463d98d1d0f62347c1f583e529160a44323864328fe405a148c7b31a3a18d431782910a4e158c9c7452785221ec43d98d1d1a3e18d431785270e324e3e2918d0e8a4f149c066948b0d261ecc68e87b51a361ec468f87a70c720fc41f7938f159606e42e88385270e1e441e48335066e243c48b8bad14961f2c3e888eb10421bac0b484d709b6015468189a500a2032a9c7c527019a1ed43d886b50d6e522c34987b31a3a346c3d3938f0ea223f447f89050f961f343e8890f11da203ca498a4b037604740169491134a525616c84db0dd5524e3d88d1f0f4e037406d8d0f197e1724a43c37f0f214e3e19b83311496036c65f452785221ed43d886b50d6e18bc1f883e50a4e4e3c565806f03054e3ea4586930f6634743da8d1b0f62347c3d3863507e20fac2e883850f224e1c48783c9066a0cdc3e58bad149623ac09986eb00a2135c68145278f6634743d88d1f0c6a18bc38c85271a1d4e1e1c285d10ea21e44457c8fd0c2b244448742918f6a1ec435a86b729161a4c3d98d1d1a36347c3d3862f07e20f941488bad066a0b5c30a80cd115e4e1c3a888fd11fe1f2c3e6890f11da1bac30884db0f2226941c2806d290d4e1e30a80cd0f66347431a862f0ac614a468748af8f621ecc68e870f1a3d18563d98d1d05222eb419a84f30f6a1ec435a86b72916347c3d3863507e20fac4578d0f270e524c30a87510e3632fca4a938f292226940188a4b01be04caa48c63907e20fbca48538f8f6a1ecc6f9938f0d1152563da8d1b05ae1ecc68e833529161a4c3d3802d041e210c42287cd0f9e23b440686eb0c3a135c26d811d1a0626940268a4a8c2b1e9c3d88d1f0f663474a4584f305222eb419a88af270e1ed468d82d70d2618e431a86150aba159c3758d171a0623b43e6864110861054107802d0871524e3da8d1b05ae1ecc68e83350f621ad435b948b0d261e9c31c83f107de23fc48187cd0f9e23b442286eb041e136c01689a5292301b406548af8e32158c2e487510a3a22bc47e538785221ed43d886b508b21adc125948b0f66347468f9387202e1c6ca47c015291e10029c3c7b31a3a11643d88d1f0f6a1a24328864d0d221084a48871b270d52461fc8015291f222441981cea90320c4443c8bd110d0a46a4787b50f621adc1f5829129194e1e7ab903728da5202148c7b31a3a340c2b387b51a36135c3d8948b0d26347c3d383ef07ba1c6c19890170ea21a1c328864b11fe3d5c81787cd11da1bac14882d918da4e1c4d2548fa91e19d4320548f8f6a1ec435b948b0f66)) (q (ReplayFast.packedGroup 6 0x10e42c980cd0f6a1ecc1f883ef052235946b38d5711d636ec80b871b19a6038406f8ae3294e0cdca588bcd05ae29b44db80cb019201549f1808b011a2d541d38c8aa9630a4431a863908721ecc6b388eb202e1c6c66987b50f620fbc1f5823116ea191c35b48eb8c6a18e421c82910f66359c3da87b107de0fac6288231045e191ca5886b50d6e52445ba827d136e334c38d88eb1c8152c632387b31ace31443da87b11bfe1c6c66981d10d6d52be7e78fe90922404aa51c3dd07de0aec7ed8fd71e863da438d829518c5521e01082baa8830e140b44d9d8f6a134c2648d8c9a0b1c6ca4345938b261c647da4c518f6a314433194b098a31ed4a578d6496eb0fbc1f5944094db199468245e78f6a1ec4a5c4593a966172428587b50f6636aca5b859314da159407280e7296a179c02a847700de01ac0b58c51138e0b4ca5187b30f4e18e431383f128be12fc5ba8d8f0bee01fc30f80b10fa623122f3d4b50f661e9c31c862f07e20fbc1f2847f030204d4a5185e7018e115c6c789c70292052c5ba8d470bee01fc1ce861f033a209445f45e78f661ed46d587a70c72189c1f883dd089a369c57c89c705b2131435f86e711de1f3c462861f0bce17b46ce8b75021606caa51c7b50f620fac00b80212946065ca3194b98c861ada57cc63907e20fbc57c54b58f661ed46d5863907e20fbc26684db296a363c4e3847715f3023c06348bb8c3e1fce40589011185164ea5b87b32966172406694bb15f20e142c994b88fa71f3c3f945938f662be43da8dab0f4e18e431a83ef07d60f941ee882316ea22ec21c94151ace04142b084d71b3a17cca1a80550fa6164a45dc7b310462dd457c86390c4e005ca5f8d8f097e113423b81510b25208e31a862707e20fac1ee80fd27f6005c0d947d38c7218bc23f87b3030a53040a8844d1b1d164e31c862f08fe110c3d994bd16ea53046c7844d1b4e04e42f681650a1e208c2c987d3117553063d986390c6a0fc41f783eb07ca0f74a5f8439019650546b389c7020a007c03f8d9d080a399aa5fc7b30f6a36ac01f8017008e01144e38d6717fe10d403f86671ce152f631383f107ba03f40d754bb8f66036c678871f29733f6c31c86352972011c21c54b98f6a1ecc6b38429084e37fc80b8045086952de3d981b903762be453680db1b7e1c7c6784825923a2092a5ac7b30f6a36ac31c8627099a136c6c789c7011e12fa9dfd3bf088d52cea5a8b390c7218d41f783eb28ce191c321843729661c6480b83f50cca2eb45e654b596721ed431c863507ea359421b864328cd52ce3d986390c6a0fd421b8d66a94b047434881688a931ecc2a4549f8f66196439e45498a921cea148c291085e5292629c7b50f62527c6298daca96319a45fd54af8cca2f32a53c6390c6a11043da87b314d629b4a538a5ca95b1ecc3d88daf0e56367aa55c61f0ea250dc4614c538d32314aa4fc7b5293d52a61f783eb07ca0f7400d80252829529e3318291294b10a47e754a38f6a1ecc31a8639087210d46b38a6d17fe00dc14854a18f6a1ecc21a8dab14d62fec6b28669006e37caa4fc6950d36313aa4ec7b50f6618e431a83ef07d6089c21c86510d0d526e1b482488a4f18e41f883ef07d601042938226a91b1c6c1bf82fb0ea2218c48888fca8b310046c0d481039935fe3da87b30ca208643444d1d802e031a3fbc7d30fed346e00c831c9a0b00c46f94c1987de0fac5d6c231003608a259cc7b31afe1ec46c0870f1f692b2e3d88fa71e7a1e1c7df877b06c61ee2525c6450f6a1ecc32882170d112696387901691d702840108e7c8dcb0ff4371d48103951a4640d891110111a3e3e788ee8a4f008406444358d2218fc34742919bd2109c6f9419787de0fac00b822e809f1ed43d987b10f4e18d43178d1f1a3634740278d0309ae159c33186e5086a292c0dd83370a4e306416986970dd623b43e6880b28b2065c02a84351496013c681863907e20fbc0168033019626920cbc7b51a36013c68184d70f66347433187b11a3e149c60c86970f4e0b4c37588ef0f9e231443c88ed0f9a202c47587cb10ae206c14890270e3632fc1c1843514960cdc0dd86e50ace0fac1f2825f038e0c3406680e10232065c5654527886a292c37287b51a361ecc68e804f1a06198c14887b11a3e18e41f883ef07d60f9459c871b197e149c682869520225234186828b01c21b8c039802d006e03245d6802128c552363da87b303ae074434846e385221ed468d87b11a3e1a546fb87b31a3a013c6818663202210d452583370dca159c26b87a707de0f74a4686eb0dc60b3416b82d90d7e31b45d689a5043202dc160548d837618d431788ed0f9a202ca2cd38f0239149e3d98d1d086a292c19b81bb009e340c2b387b51a36135ca2c948d00aa01bc0368acb134a0b6429387ef0fe21fcc3e587cd0f9e206c4058879118a065c08d548d8522522e31c862f090d21263e98848967310d452587b51a360a443d88d1f0c7218bc81386951a0a516459c8486a8b310d4525804f1a0600b40199491134910d637287b51a361ecc68e804f1a06198c2b382910f62347c3d383ef07ca522ca46947b019a037c06e8cbf15960dfc1988751086a23f414587cb038e5162a46c6e50f6634743d88d1f07d60f9438d8cbf01be0c1aa45c6e50f6a346c3d98d1d05221ec468f86350c5e) (q (ReplayFast.packedGroup 6 0xfc400c81b316e6006c00e802d015a29ac1f783eb0452096415c8cb300fa0e0c72a8e4727a2164c3298e7887071ed46e8801b07de0f7400b89c5005a02bc0248d6509b20fac1148259057232cc00e94a70bcd09660e387b5015a29ac0dd80550f6236b41198269189e0e0c1688259016a215c48887eea94f1ed431c943d0db5374605787b5138a02b45358417294e35940198dd129660a44a28c7b50f660fbc1f5864b0d0e1914a2886d6a96737246f487b50c72189c2628dfb093636326e8c7b50f660fbc1f5801f0042065c6e882270b2619143268686a963518459c54a78f6a02b453589c5015e105ca46c6350c7210e2678c7b507de0f740f786d50581105e3da87b30c4e0fc41f783eb07ba009c0118029036608bc1138b730c9e191420b86871b36104c0788d8d00fe391a057c7b5138a02b453581bb00aa2fec01882d5291a5284a5187cd0fe202d405784cf00f636342098cf0a9470b5401887b30f6a36ac19b856b03761e9c31c86351016210c47f811b01da524421f8661041a1d3c0f187210b2552463da862707e20f7420980231b1a37240d9807f16e552363da89c517f60b540568a6b00620c9408787b31b560cdc2b581bb00aa189c1f883eb07ba005c00c801d0036014c0d98b73291a02d43f887cd1016367408d548d8f6a02b453587b30c7218d4317862707d60f942678d8d098a10dc32586890c8a4f8e186852919de034c6ca43258f6a043c3d98dab0f6236b431a862f1d4e1c640c9c5291b29043e3d987b51b5602b453583370ad601543d88dad07d60f94066810f078a0e141bf838315ee33bc627816b285e01a459c89c509aa380c0168033006235945fd948928c6074433e80292939043e06687b30f6a36ac0568a6b066e15ac02a87b11b5a1e9c1f8810f0c2217442e485cd15ee365459c816b01c201bc0358cef189e271438d82d1064a517c5b981930ea21984701803300623594a448bfa9c0706ec08e80b51b77202c48087f0832706ec47f89050f9a1f443f88877101e02c41e9819302310c963d887b51b5a1ecc6d580e119de1c6c53586350046005ca308d65006637fa087c7b30f6a36ac0568a6b066e15ac3d3810f064a008c00b80210bee19846dd874f0e42164c9f14dbb819a1ecc3da8dab015a29ac19b856b037601543d88dad0c4e0fc41f583dd11fa24143e587d11036203ca20811915ee05ac0d78b731b3b03bc18e804e94db36540708cee8bef18e431a83ef07d608bc21f94a08b271ed431a862707d60f742a983231b3603cc0274325821e03343d987b51b5602b4535856b037601543d386390c6a18bc31383f107ba06cc5b985f71b764f8c0788d9b082e12fc2a685531b1a1c84192859309fe368c23e8b39088a36747f68e6b286a314c03f8af700d227122c9c0ad0f621ed46d687b31b563654072871902d63bfc0c38e7c864b03343d987b51b5602b453583370ad606ec02a87b11b5a1e9c34983250b2600b45368d949b771ed4313810f07ba0fc40d98b73015a29ac6dd8d9b01e24f8a6ddc6270c6a1ed40568a6b07ba0fc40d98b73082e154c390854d019a1ecc6d583370ad606ec02a87b11b5a1e9c31c93e301de013c6dd87390a0e115ca1e81f5005600b4536c11d14da202438d8e02882f1ed431c83f107de107400e84171b1a03246b289c5006601fc6e453e3819a1ecc3da8dab015a29ac19b856b037601543d88dad1da6046438c871b10123654701ccef0f96038440d944115ed36ee3da862707ba0fc40d98b730f6236b43d98dab0c6a153427f85af1b2a1c6477f8e7d030e3b4a2fbc7b50c4e0f741f881b316e61ec46d687b31b5618e431a85ed0bee17cc6d18d8d1b3610742a684bf09fe16bc6ca87191dfe063c73e410f819a1ecc3da8dab015a29ac19b856b037601543d88dad0f4e18e431a862707e20fbc1f580ed004a006400f802702320324404880b138a1f2c3e6881b10ee230ca208af702d6517c5b98cf10c3e17dc2f98d8d1b361314087804f07460f4c21c82cb1aca52846598291044e1b4c322868699e31ed431c83ef07e203244e2863509b210e46b240ad80aa1ec43da8dad0f6636ac3d3863907e20fbc678947b104600640818105003e36ec0668b73009e1cfc6cd80c915ee06dc19583a30aba17cc39589c50ba20e149f19435015a380a990c7b10f6a36b43d98dab0e321c6c6ca80df19dd377e14c8f5290cf24744334dbb8f621ed46d687b31b5651ec06e8d950e3236ea678c3ef07d60f941ee8cf1282936ee3d987b51b56040c082804f0e7e366c395903699e301543da87b11b5a1ecc6d5863507e20fac09780cd008a011c411803f002e2fec21a8c5116e6271419a8dbb1d8a39c416a8193030e4f8c77b816b15ed2d567ed8ed30f6a18d4313900d0a9a2b8e2978d9a94db0cdc3a6811d120a23ae464880e8f9f0b3437545e78bce109c9908f4c8bcf3d0c7b482951fad0c9606687b50f661ec43d386390c6a0fbc1f583dd087223ac33086430d0e10d42f3864b0ca21934a4e826b0d6a518c15d949114da2b8c6d589c719e232d426b81bd05b20dfc37588ef0f9e21e4192831f009d2b8e31a86390872192c3288a6d07ba0fbc15d94a30ace2b8c63184291bb637ec14a8dde95c719843d38331291929b61ee83ef05761ecc6b38cd319161c6c7bf8f57052a40ba475c6350c72) (ReplayFast.packedGroup 6 0x368c09c819b0ef23c020cdc7b10f6a36b41f283dd0ec21db412c40a5814603b43da863507e20fac052819b14d604bc9908efe83371ed43d98dab014a1ec46d681331b2a1c6477f41338f6a0f7431380a301da0fc40d78b730c6a18bc0788d9b09fe148a052c7b507ba189c05180ed07e206bc5b98187015a0fbc1f583e50336029459c845315f2271402d8e0b002e0084a0a8dc5044e04cc53540a588861ed422680a51b19066e051819b0146061c730419b81da1ed41f783eb07ca0f7400b80230042505453585f70b26066632280a98c9a1902052c7b507ba189c05180ed07e206bc5b9818b030e02b431c83ef07d60f94052890d121e244c3ea87cb0f9a229c46080a9002e00840659415044e27145358bfb29465282054c7b10f6a36b42e881b9015a1ecc6d587a70c720fc41f780c71c1639444e2800d099e000430f84a10f8e15742b393b8814b1ed405687b11b5a1ecc6d583ef07ca0294349828b189e520c677871b1e5e095c72040a58f621ed405440a38f621ed46d685d101461f2c05287a70f6636ac4878199033602b4a4540a99b5a17443d98dab0f4e02a20cdc0a5015a1ed41f783e51672066c1458c4f18a6018471a419b814a028c3e5890f0f621ed46d685d10f6636ac3d381998d2602a6682948319dd02963da87b11b5a1ecc6d5838501461f2c48785d10f4e02a434987910e3236543c787610c8e029440d81b90c6a18bc1f283dd0a524e84066836702ca350c00c83511d6d02a605686390c5e121c05480a51672066405280ad003238420ccc7b500b6010c4e240a981461f2c48787b10f6a36b41c285d1015a1ecc6d587a70c7218bc6b280a91b2a1c643c88693090e0fd459c41938906314c59c40a98f6a02a4066819319de033ca3d8a6a832702a4081c0cd290902a605281c701461f2c431881b0f621ed46d683850ba206e405687b31b5618e41f883ef2882040467780a91a3a2712054c7b5013e01640548c4e82031c6c19882fc8153074402980df28f5029605187cb10361ec43da8dad0ba206e405687b31b5618e41f883ef019627140548d9502021c6c67781032882016462781d1014a3594a5080df032502963da863901461f2c0548d950c6a0292081c7b5015251fc6ca41018f6a028c3e580a91b2a18e4487881b0f6236b41c285d10f4e18d43c8869302060404052c0a5088104ce0188bfa82031ed41f883eb0c6a03340998a6b019e33bc31c83ef015a032c4e28d65294204040e88059189d040e3da863907de0fc405680cb138a1ec46d685d1037218bc08141938f6a18e41f783f1015a032c4e2863507d604cc6e6803314d502a63da863907de0fc405680cb138a243c40d87b11b5a0e142e881b90f6636ac3d3862f0e321e4434980a90207510402d8487167102a63da863507e20fac06680d1015104063da863907de0fc405680cb138a1ec46d683850ba206e431a83eb02d237140668033015304cc53540a58c8a1ed431c83ef07e202b406589c501461f2c487881b0f6236b41c285d10f6636ac3d386350c5e10e43278689014a016402d8c4f167207442438cef0d263412052c1b91a19028e3da81b90f6636ac31a862f1012028c535856b066e046406680d10325028e31a83f107d6028c09793211da5028e47e80ad0f661ed46d587a70c720fc41f781051b36157405189c5019632cc08f804b009a2fec21a83351c663a843a7815b0335028e3d987b51b5604146cd855d1182209c3d88dad0ba206e405687a701460ef4195804f28f603fc08f8b730be6187c0cf80a9014a3712051c8fd0f6a028c67787b31b5604146cd855d0f4e5214990874d0e56040c02740a390ea209c40487b10f6a36b41c281b9015a1ecc6d587a70c720fc41f7871b066221dc53581990c1215742b38d9b1aca3b4c080810716e6013c1d183d3033e01ec06389c51b3a1ed431a83eb077e0b540518bfb033e01445b9810127f536763da87b31b5606642b38d650aba366c304880910ee29ac1988875104e1ec46d68385037202b43d38e110202041c5b9804f07460f4c0cf82d5014e2fec0288dc483331ed43d98dab0f6236b438d80ad03323902659c04b009a31420ccc3f107d61ed43d98dab101221dc53586351966033409783310f6236b438d87a711fa1d3443a8827070a06e4056863907de056c0cd8d9b0202041c5b9804f074606641e9807b014636720cdc8c1104e1ec43da8dad0ba206e405687b31b561e9c31c83f107de1cac02780ff16e617cc30f819b00f602946cec0c7138932ce3d987b51b560cc43d88dad0e361e9c47e8751101221dc5358ea70f621ed46d687b31b561c6c76986610f661ed46d583ef07d6047c6598c51004a08ba659c6390c6a110243bc331037215ac067811890af06ec2e880cf288121167548ea6901723c442245e7837652921c1c90110150c9643b83d284b30da46a1410f8c8a1902057d43307a502b63da80ad14d602bc0878023003e0084046808f1966363436d82591d7a3acc766932909223b04122806d08a509663da80af015a29ac087808b16e6008400f83eb07ba3672087c7b30f6a36ac31c862707e20fbc1f583dd0192006400d8043008206cc628843516e6367476240af821e1ed40568a6b0c6a18bc1f583e5064a02bc6e8825904464f8a12cc7b5138a02bc6e880491aca1364313801707ba)))) (q (q (ReplayFast.packedGroup 6 0xbb4064443b887618cc21e48a787321e5a43bc4dd289121d627285d50c791ba63d786e890cb13b40634863859a1b9a0c1c1c10305209e17282868a3b0e143c74107820e0cf428e48238abe03c408c4821837a016c2e78168903706e41c0805902d1203e17b91988fe70cdc2b5861f0fe6046228ec571025d06560ca8017032a1ec43da87b307e218e431a862707de0fac0118021003e10e40988d6914de0a4421a82270c8a1a1c32685530a391f4680982951e991b8ea3581e88d231b8c1ff46759cfa39c43a48e7e8bef191c9d04519866a083a266c65926b1105e06885cb0bcd104e2d7854a832b1ec43d98daf01461e9c1f886390c6a189c1ee84131ad2135c3318567082e00b400e801903662ddc2fb90171ce23f3c76281950a3229bc01f80451392300416c807f066a364426286bf0dd223bc4788903099a1d3a28cc1b70f621ecc6d785670146198c26b87a70c6a18bc313833701e2367c2a987210e9e23fc48289011192230c407861f023a146406685291b2d17de3d8862707ba0fc420b801903662ddc0db801b003a00b405187b31b5e104c6b4866309ae1ed43d3863907de1f3421a89c9008a0b6453785f70dd21afc26282c10ce917de3d887b31b5e0cdc2b380a30cc6135c3d386350c4e23bc47988f11192240c40688950e9e046c21884cd8e4214c42fb441781461ec43d98daf082635a433183f10c7218d431383ef07d60f7406489c9099a00a40138131036629bc5bb80331b9237cc03e8417058232da266c4cd0f6218e41f783f10192272420987b50f66189c1ee8435082e131433a81ef058119d63d88d91014632dc362881a899b1ec420982911ad1105e3da87b328a210d2209c4170826523420b87d10d7e104c05187b10faa272426d82d9037a1ecc6d787a707e218d431383dd005a00640248047036630045378b770cca0cd42b586e911de23c4481880d0e9e046c3908690882f1ec43ea89c90f6a18e431a83ef07ba364420b84cd0cea009c012843f10360b0432586d490371ec46c887b5196e1b6c0408e788ceb1ec46c884cd082e1f544e487b507e218d431383eb07ba04c40d98a6f16ee01fc6e48e7900621b6c60094890cea33c2266c417014613343d887d513920b640de87b31b5e1e9c1f8862707ba00b400c8049036630045bb866500fe1ba405988f30feb23243fa47d587e218e41f7937e882f1ec405187b30c6a189c1f783dd0d7e1b1465b82c1295207d4012801b005229bc68f93f5082d1f4631c8627082613123e6c7b50f660fc431c83ef0192010c02084348f970b6426d80b08d2303c42fbc5531b3d164e3d9864d0e7514763d883eb07ba147220bc553082d14761908d1f082f1ec4a5684171b3d1286464882089071ed43d9864f0d11105e0798ed68207040c57a8add027a2a3a081c103169604e469e43319df61b8477b432b9c663bdc0ad8ea085fb3ba47df83511ec9066e09e8f0083274f74375413381461ecc6a386651775040e09d813716dd04061a8823a815b195436a40a5814a25940308992814b016c02e8aac81473ed41f280ad0c5e0fc43da80a315ee060c3d88dad0f6636ac38c871b14d9028e05687b10f6a36b43d98dab0c720fc41f783eb07ca0f7405180ed0202032ca0a89c514d6029459c805b1b8a00cc0188d6517f6390438d8cef02061aec6298e3482070fbc1f28b7503a219f4a33828a814b1ecc3da8dab0c7202b405287b11b5a040c38c944d1b29040e31c80ad014a18bc24186930f661ed46d583ef07ba0f941f580a301da0404a0a8a6b066e15ac1f880cb138a05643d88dad0f4e37fc9c38e41022a00c433080591d4e2fec627944d16ea03aa080c7b5005a066c6ca810114d61ec46d685d1070a04cc3d98dab0ad60cdc0c980cf020633ba0c9c1b905f9040609980a5014603b43d887b51b5a0e142e881b9015a1ecc6d587a70c7218d431783f107de0fac1f2812f2642037c0668cef02ca207441087cd0fa2219448b81010f22071c349828b032504ce05280a301da02b43da86390c6a18bc31383f107d60f7409a81af16e604e46d1813314d604bc9908e411fee11fc2308b388337029405180ed0f621ed46d683850ba21ecc6d587a70c6a18bc31383f107d60f7438c8563065604d40d78b730272368c2dd85b70ec213cc3c689130f9a22c428e80cd01a2066a195c7b30f6a36ac3d88dad0e32029405180ed070a17440dc80ad0f4e18e431a862f07e20fac1958a6b025e03340b288210fa2245c3c8847f167211ac720432b8ac606e419b80d105fb04743488164814b0cac05287b505fa368c2d780a301da1ed431a862707e20fac1ee8017003a06cc2a68b731b3603c4535812f26422d52195c7b507de0f741f283eb014603b4a0a8a6b0c720fc405680cb138a029417e8da30b5e18d43138331094200c45fd9489082e19d42a6832b1b3603c45b944a18f6a18e41f783f1015a032c4e280a301da18d46e2949100b652c2198c7b507de0f741f283eb01da5054535863907e202b406589c50c6a189c6b294a10066105c6f7854d15c637a217ec58105f90cae31380ed07ba0fc40d987b50f6618d44118023004229ac2a6873b0b250bf605280a301da056431383f107ba115c0a88097036509661f583dd063a196c190419b825e29aa052c0a301da1ed43d8862707e20f740d78b73014a) (q (ReplayFast.packedGroup 6 0x238444745918b221e8445c88c9124931be6378fe0994b1ed44e44c6ba79a07aa5f7ccff111d238647c88e097bf056c5634b1da65a220a556c695167126e63348d88832f096473089b9032e3efc415c70b1f3d065e7c7864d0ca61ecc6358197194a2ab439f8fbf191220ac79e4acb8f6a1ecc58e482b9f5e14ac65281970c7e1ed43d88fa317fe2f7c5f7882b047e1adc7d386e117f22b2c7da482b97fe1ed43d9824510562c725f7cbff048e20ac6284bdf8f6a18e43138af517de079436185af097a2f7a644cba91f4531ae3d98c6b155a1cfa3e1c0010f8620f2635c64d0ca63ebc79e83dd0a560f941b482471f7e3e8c644882b18d61d9c0cb8ca517f120ae12586c10dc210347d3888b0bee09c44848f111c4a20ac1018d01801a072a644cfa307de0fac05186e11f4e17dc1148ca517fd31ae3d98197194a2ed462886670cca349a4dcce6118d60f741f5831f192a350c644804f0f3626e267fc8f911c21b2a64acc53206931ae730864b07ba0fac18f8197194a007c6388ba9175531a66c78c990a971b0c6c444138f6a31a464a42599ad20fbc1ee854b0cb6194c15d86590c9a1ec4209877b069e1de43d986350c4e0f941b285b30b6231ac00f82590a9a1cfa635c6390c4e12f43da8e551ce239e47338e6b052a12446358c969957341c3948d8497d71ed45f5454b8a9632aa677c52f1a1932ae2098e6100461ec43bd8779195633bc1f783dd05761ed431c862707d60f9418f83650b6612f400f8c71009e4e946a38c67273a3fea677cf5328da4e9a656c5ad0e123d2a655c6550c960fac1ee831f194a065c7d18ba91913007c638cd951e7929b65ff8fa28827104c5364c5197fe1ed43d98bf90ece2ed469f86691a492fe63da87b30f6232b25f7c7b50f6207943618bf90eca2fba5f5cbeb10a635625ffc7b3014631445ff86671acd31be3858fc8970f19943338c88963b32bc5c88669190d1f462d785088827104c0118e608827104c2a5c0211cc1104e677854b07ca0f741b383ef05763ebc7df84130c9a3e8c3da87b30c72189c63887d118fe31ec63c86650d822e1c639819709891f4631f87b50f62313c3e88767196232ac36086e119363e9c22686b48fa31ecc31c8635014632d43318c6e882733bc2a587d107ca0f741b383ef05763efc7d783eb063e347c7dc86350c4e1e6c4588413163931be21b8c8a955b007c12c47d1955a1f4432d8c52955b1f4432d8aac8fa3152c3e883ef07ba0aec33083e506d61ed43d983eb05fa31c463d8c790cca198c5c3938d18dd31c62a58d3c973f2bd43da8d330d8634d23e8c7d10ca2196c5d547d187ca0f741b5854b0f6a1ecc1f782bb18e2193432c901d20263bdc3e88f4d1f9e0d4411e8b9f18fe31e4426830f0d82242c39f888d196531c61f783dd0a960aec1f2836b19de0bf45568cff18e2340479e4d0d881a31f6000888d12161eea638c63f0f6a1ec463f8c7d18f21d9463b844d0d6a31c434a8fa69a03343414a935a99ff0f741f5831f1a02343467f8f530f362bd469a4d018f6a1ecc6398c7f18f631e463287290d8240c267fc2951f5d152e677854b1b052ea63da87b31752346467f86651a012e7e80e8ef706a24d022a5c4b708ae195c1f283dd06ce365c2d7801f1e7a194c32a8d951f1e192c3298fa3155a194c32a86350c4e152c32b83dd07d60c7c3d8804f173e1d9c7dc8f9f0a5a34526cbc65707ba194c1f5831f07ca0d9c32582fd17562e7c6cb8c531ebd2e7e32b864b0f6a1ecc67b8cf90cca065c5cf4d978ca6007c6cad3571f712eae629901c97531ed43d98ba91756198c5d04d839d0a194c3838e7e99df33bc6b4c3ef07ba0fac1f294089a2334445d386651a2533be6778f969a8f18d431383eb07ba007c2a98323116133be67786390c4e32dc326865b0cb212f46a38d691b05364663c8767196136363b387652785360e1f783dd19de196c15d86390c4e196425e864d194a3ebc7d18ca709223e3a5f0cbdf17c2198c5df4bff8f6631445ff4d698cb634f26a3c3ef07ba0aec3da87b11d0a39e47388e551cce4f442488c9d1936325c3b38c6b8dc231ac73a48b18f6622c26a1cc532079329e3da87b31932325c3318c8298d3361c3618d82916322c465387290e4e31a2653c7b31162013c3958ca69a7b3ebc68fc2951e79237e48588de9a3b12242254d0da0620a547ad4cf1a77607aa5f6c66317d933be3298cb798a62ab2659c52b081932b66d48bf90cd2358a652c6390c6a005c21f4c6b8c7e1ed43d886b50d6e1164125936c98a71c1c7dc4c4f8ee61db40ca4c0f8ee21dac0ca4c01a04612447e94bfb8f0e1d246a24b778ec634ea58ec195195a1db463f499b8d82266c03f8b1c96eb303c3608c0a96e7306c551805b13192d5621383fc95f338ec12a902295ef4f5c11d4af58d8e1b140514ae39df60d4481a4adda72239fa556d03d13731c0481d4997932e26e4041897294df1ed45b18b5f0d862c5a536cf870e063dfa535cb390f6a1ec46b686c118661a5c6b849658c72189c4b28655097d27266418d550d86353a4e2cb151359264e0c387e9811200049c087e892cb1ed41f783dd0db61b5432b82b8921f06e406883330239240e01982d100b2380a16bc7af05ae199c37548ff85ca031a47ec6c9088e23be44f88e4916331ac9bc8ca482630114098443d89de) (ReplayFast.packedGroup 6 0x198c4de49c396be198c5a649c19eb60a6c81849bf96c601f44e0484596c201f44df47d587ca0fc4317817f0f661f544d187490e4e211477f8bdf1c811f56394873116ce01fc4e144158f6610549bb804e882b1c9c3988d0a84b3065c03d83ef07ba096420a86510cae0afc5c987d51b452e4e20a86570ca209640cb8b93082a19743138639032e01ec32b84c5264a2ea46d587d515ba10425d4c3e507ba09645a98367082a19743138639032e01ec32b84c50cb60bf45cf933c97273dcc14c9012882b0964992819700f60fbc1f583dd057210545a988b10caa193c32c8c8910a6356a5a9d3250f620f941ee877b0ef216c41b248b1832e2d4c42986270c7201ec26283ef07ba0ae499287b107d60f941b388b11b562b7464e8c9b18e629b43b3864d1b5a40f2458c3e507ba0d9c0cb8b5310a6189c31c807b098a0fbc15c87b50f660bf46398c7918f631fc6ac88b10d821ca46d04b538c963e8a536cdc51e9922c60cb8853170e07ac41bc837121621344588fe1093640d2458ca6d07ca0f741b588b115c60d4424d8eec94db3da424d8f7a9163214c1f783dd00f60ae43da8c7918fe1b0411e8f7a882b105445886591f7122c61f783dd04b2065c03d82b9082a197c4298acb0cc2369a32fc6531f7110561f783dd04b2065c03d82b907d61c8418f865f0caa214c56584151161197e390866104b2065c03d93250c6a189c32f89651a7a367c53682fd0fa216bc2a98b378216055a536c259032e01ec33087210cbe25946cf8d3d07ba0fac18f83ef05721ecc0998b3717262b2c5d48bb514da1ca462886671a4d2cde099872107ba0fac18f87b30c6a189c638855319f21c9c6884a6d9f0e0a4c7af49b586c61dea12cc2590ca23e8c12c81f704b21f541f8819700f64c9412c865d0c4e18e432b84c508222b746d5945f08a61ed41228acb279e0204041897d12e2199c4b347d58cba194431c8635003610fa12cc2591e7915162498ffa84b3065c03d83dd07de096416086530a8a4c94a36819700f60f741f782590582194c3258bab032e01ec1ee83ef04b20b0432983eb063e4c94a3686550c961b4c3d987b107e20f943ea8a6d08222ea43948fbf1f1e124c7cb84531b560da4a2f824718a24f3c4da866717d62eda3eac19700f60f741f782590582194c1f5831f0caa192c36987b307e218d43138b930aa631c40d987d51a22013c3938d0b13472cdc03f89a2936b2d4c03f89b488231ed45f084110cd219946a744118f6a1ecc6c486671aa10966992819700f61ed43d983f1048a096469986550c9e19647ad901920620a6c5658411192e125c7fd84531b564f3ca2f899b1b0934ce12c819700f618e43138d331b5e3d6c329864d098a2e1c64b8f4c9b5f34cc12c8249264a065c03d87b50f661ec431c862728da51e46d784c51b562b7464e8c971936371432684351fba40f47fd84210eca4f026e2c19715ba4c94a3687b30cbe3f3c809901d1fd21d94225889b1216223441b840d272614ac187873e9b5f065c03d87b50c7218d4313864b0ca61b6c80c84bf15962fdc5c985529b4f18e431a84369a6734cc79e4da18c964dea6c3c20503d134ce12c8da10ca61516992946d1a85096699282591b4e193c69988b10a8a1054a368acb1e9934ce3908d868a8b193c32a9325116210542a28acb202634cc80e4dad863e2f126d3cf3d04b21c841249325032e01ec31c86350c4e0fac1ee831f28f222c42a98da70c9613145e28add1b5716bc22b4da79726368e5658fa2978b319c3d98c9d0e52326212cc259178a3cf26b4c7b107ca0f741b487791b3e16042258f46978b192c992819728da0a6c4dcc7072069106631c862f0bee09a424342598e422f1432a8da31ea63d3457a8259083226e212cc4111ad209626d1c6551b43065c14d8fae978b1c84124819700f61ed431c86270cbe1b6c25f8bc51e79367e9928d9d8f62366e2d6877897ef4c941f283dd0a121f442d68368978b1c841ee83eb063e4c9431a862728da51e42d787d10aa62e4c5368fa30f6a1ecc3d88ba903ca1ca45fe8bf7178a1d947df4d978e0e3d7a6cac0150801361e1f583dd063d325e3da87b3171a32643328c969b0b028c65a866517292f8e3d98af505363d347ad8f5f0f36028c6c7866517c535a61f583dd1e9a3d6c5ff87311ad1360e2d987b89ab7356c80c49b9994a1ed43d989b917fd35a618f8ba884b3065c03d865d07ba0fbc32a82c10cb2193c1f58411083609647a6901320320a6c6adc31f116126e65f089b9194d35667e7849b202532ae6558d869a8f1b0c8184acb8f662b2a4dcc6c313712f863da87b317c134463da87b31a2134f63d883e507ba0d9c1b28d158b661de25f8c3ef07d64e8a5c9c6390c6a006421f4b879e86126c7a94add9a2a2b747eb4acb95962e1c5c9866317112f165f886631789214e429829305363dea429cddf1e7109663d9885304b134d62068d1fa67e213268ac49709363f125f6c7871fb52fae3b38bfc90a71ecc5f5885317d92b762498ff0832f065c32d8add0042065a12ccbeb1ab619945e1419784b21ec468a8d1f032d322632c83dd07d60c7c32784150a8a31c46444d338f36013c5ff8f4d06263b125fac7b30146369c3328bf49a3f196465b4d198f6a1ec40518da10ece34da0cbc2590f62065c68ac77b06c633fe3dc8f3c9173))) (q (ReplayFast.packedGroup 6 0x21ee460861e90f322fc30f43d390f60f4a3dbc87907a500063db80008f8f1f1c00047bb8f76000256ec7b502621b522c8c7ab0bd61d942e18590833b06dc0ce40b3837a02ca0cfc1b7033d0b5e26b82d690ef17f443b4ac78f66508a453c7b1114d23fe0e288fe90cb071443247cb837a1f2a537c7af292929b609894a68a9304c42a44a458ae651824dfc34128c524061a09410911b2bd49e940cb838a032a062c1c50189030e0e280c281930714064417f838205fa063c1c5018d05f60e0817c82f707040bd4181838206020d9c1bf036506be0df81ae8dfb1ed437e46fb8f6a1bea37cc7b50df11bde3da86f690fb1ebc98f412d838604b2097c1c3025d1e663d887988ebf1ecc3af475d8f661d723adc7b30eb51d663d987588eaf1ecc3ab41ad837e06b20d8c1bf03611e5e3d887968f2b1ec43ca443d838a10f2083c1c3020d21ce1ca942e90870c6c7b4483f8cae4c9a2c9c901108515161e9861f287621f2263c3d306a621a443944c190e60f4a20ac3d310fe21f2209c0b700e90b0e263862509810af615e83d905850c6e7c79325107e10543d887790b5a0c6c09884130a8a4e242c980210b0214ac4464415a67232dc992946d1e7a00949928cb728da1ec43bc85ad1e7a18e42a28627097a18d41f583dd0aa60c840108a45137e10547dc4a4b949604c43da87b30d1235fca4e4a458c4e18e426290311cf22b7420a49bd8c862fb47e9491d830e2c5a42fc91d10bd20b67dc87091f3d204e99f882c86370c6c7c744138a8a3eba18dc31b08261ecc098873b0a8e14ac2a287b1107e1fac3bc9389069e0d8c2c085ad0042204c446c9bf081a2234485889b08963e5a409cecd1df639e456e8187081a0514446890b102520fe7df854b8e063ed218dc413107e04c43d986350c4e1cf439d854d06363cf2209c7b10a964c946cd93250a96314c41f85450c7218d431383ef07d60f941ee903d206a40747af89bd06d2092412382a9098a3a14229849b086e10642098f330a560054686454b907e151431c86350c4e12f479e8a6d004226fc7dc854b004a154a2a5cda71f46104e20a87b50f66104452281ed0826329c393854a94db151499e4415882a1ecc6554a458f66028c6c786631aa9270e1388246938339fc2988e46937f2b742488e6a937b151431c86271b5600842624891881a160444849a3a926102a448d36308951f063e08000907f224441f8fbe92cb1c3c38a8cea91630d8c124489183c604c462993891055214ea4b8408908b00541ff483f8f7220de1b187eb8f621dea3eac7032019151609893270faa1514369c131271115162a286d28eff1ec468a46d382624c9c79e45458a8a04c431c87b50daa189c36b82b1097e1dfc63781310f6a1b5436b86d30fa91d0e09887b30c6a189c1f583dd063a15343a147d582624c9c79e863902621ed436a86270dae0ac425f8545196e1dfe3d883631b061dfa3e6c1310c81151609893271e7a3e3c09887b50dae151436a86d3851a122432fc1310f661cf439d830f0a5633c22a2c63902621ed436a86270dae0ac425f93270a8a3d6c3d88d97195a1de22a2c7b9196d0fc600a8992865722f43f54259884e222c9ae83f882630fbc1f582590262193c32e8197803a08ba098c25903e609640fd9325032e01ec31c862707de0f941ee813105722d4c1b3832b098a214c1f88add170e36ac41b81e687e31ec46398c9d19361d9c7df432b82622d4c458866106560f941ee8367264a065c03d86350c4e194c32f89650aa60c7c3e882fc86572fc412c431f87ba0fac18f87b30c6a189c6388553009e33cc3938cf882634c940cb807b0c72189c1f783dd02621314160824906562b745c38dab28f10cae0cb807b07ba0fbc09882c10492189c31c84c5264a0fc419585451b560d8c7c787cd0da606cc0a6810b0a111f36326819700f60f741f782c104b207ec3d889c11eb63fec81e8c9d1936079c3b2883f089621c445046d387ba0fac326831f082a103444888bd107a0f741f5864d063e065c03d83ef05822f1412c81fb0f6a1ecc36989bf108a1ca49d281e91ea51b4e0cb807b0f9915161ee83eb0656193418f819700f60fbc09882c10492189c31c84c528f23d0c7ad8d69082a4d92195c19700f60f741f781310582092412286270c72131412c93250f620fc41f58229045e2cc42fb826903a2031c19594791b5601242a28c9d1936329c53645458f6a1ecc422829b1386404a195c07b07ba0fbc16087b51ea63d347a78f5714de1b8499b807d137904c612c9325032e1ecc31a862707de0fac1ee864b0ca608bc18f86d3166229140988dab17e231c42a98041009e268c19587270a8a3f72195cb3300fe2682098c64b0ca61b4c5988a4507de09641f58229045e0f7418f9325032e0fc431a862707ca2fc463885530262010428487d508a6367c5fb824704d20744a1780e306551f5699281970c5e189c5af946d0b750cae6a187b31346013c1f283f10c5e05fc3ea872706562b1a5afcf4309263d1a598c259032e01ec1f8862707ba2fc40d94a4587de09641f5822f07ba0c7c3da87b307e218d43138bf118e2154c09880491a1634245988a451a0e33ec07886631d891b4e329864b04b24c940cb807b0c7218d431383e507ba12fc3698d9f04920da43e88bf10aa52d367b484271ee5270e4e1807d135a) (q (ReplayFast.packedGroup 6 0x31ce63f8c7299431ed46518ca10d82324a63fc7b51f8a31fa269c3ef07d60f941ee93d109a63cda7c1cf870f363e0a7e2c6c118f13d4e01482269c57120c8094df389224efa269c299052a3952024c4d30f661ed409886430d121a1c31c8635009210e25bac7b516e9329e347892291932bd43da87b3195e1b0465a44d38c72161c31384d3097a18d421b8df3194a23247f484271f8923266f986350c7210dc2c3862709a612f465282910f661ec47158491194e005c4648c9b134a3262653c6350c7210dc2c3862709a612f46f98ca50522329c00b88c89c5718d431c84370b0e189c26984bd1be632941488fcf1ea638ac6535337869e1dea464c6350c7210dc2c3862709a612f46f98ca511920a647a984271ce138ae24b8e2a9ea718d431c84370b0e189c26984bd1be632944648291053238ae00b8e668ed31da43b781949be7161c7d744d38636161c3da87b107de0f946f984d30f9a191c99482810d76116471590131e524cdc719c20304123d4c00d8dfa9c570f9418d83ef050218d431c84370f6a32944648e2b1c6609445bad33916ea3042719cf1f084e3c5a715ce33084e38aa99ccaf50f6a31043618c44a66f0c6c7bd8fd720263ca471d82512663005421386e4a65311dc2294acb95962bd42084ca58f6a329457a8c870d82322a6f9c31b02621ed43d987b10c7218d41f783e50c861a1c35b86b50d1210e423b82230501134e26987cd0c8e30623f7c42707fa1e76a49840889a718d431c843709a6189c2c384c5063604c4010801705221e743f78ddb8c8e19025e4cdfb202608147a9479d8b0e1ed41f783e5038e1e745de8b89179a2f1c23b86c3050238ec7bd825116f9134e31386390b0e131418d87b50f6218d422c86b50c8e10dc2698c190042005c3ce87ef9e0e3c7c7948f0b052a2b2a3cec79d1be6080c6ed479d840208247a6458782621ed436b44d38c6a18e421b831b0f6a1ec422c86bb0d261ecc1f783e5088612dc35a86470502306426980b70522520c5c48bcd17922f2c5e38b970d861c6c81744d380aa18d431c843700f6134c00b829089a71ed43d88bc71796261c26985cd0f9611b445187ee8907190c24145678b9a1e9c3b285870146134c46380150ace158c1ff474b85b2136c1c285d10372245c479878f0f221b9c375874b0f3a0f4a993c33f0eb94c860de88c1117e1f4c1c180b30792047298fc17d03020e44073518b8bbe0e2c0c051778ba616ea83cc1af003e06c27f0c5730ada107a7eec52b0a093f262d885069ee731f42044f6988421a2a762c491088d3b0e7628ec307e53d9630a94469ebf117c20084491eb7142c2c085069e974f1411d4f438fc21ef279cc52b1e23142c2824ef78c961902779c50b0a013bc62d8850897d7092c5f54e2f8f82205c0a04da38f061dec2eb8da29c5b38bc71683f29ddb3bcc77883f29daf1d243384ed3a78a08e2760c4e70dfd3af6287918a9d5300049ae93469d4f0b9c37d48b58852416a2cac8b50b293a8636f866e9c8f14b42054e41a8521e8a712c42f16c537be44e84489bd30d041174ddf89d223fa6e8c0130a364d1a6e6c25500c933e667c88a09b93002483c4dc5880236be28585069b5b1e0c3bc838d0f31369e2df84009b470e4c3cc4da1867e1d6a6cbc01322ed361609e80889b07142c6bfcc6f080135a629085069ab716046acc52b0a1116962cd85a50c79353e9c58b529a8702e403849f582d6243c0a880e501d20d6c1b081bf13e934f663783fc9a6700143e04d1d8dc219ba688c151038205cc31e4d0b8eb610d2684c32b10a1341e21083f89a0b1f944444cfb862607aa67cc7c904712d4e1008b5299e70a6411c4cb7800e1f12414c82907a532b62c0844a99570a4c0f54c89a66208e263dd3a9047131be9ae800097ef002c3e24bf1852608e25f6c42b08152fae0fd81dc97c3124c9b2844697bf200c3e04bc5800a1f1a5dac35b17692ede27480c8976b0d841f94bab8afa039a5d4c30103c12e4e2f2839903052e1e1a7823a96cf0ed40d94b6388be00241fe4b61814201925afc25304122d4e00381ca969b1f8c4284b33851a1b7c36c4b318142000c3de87e100c927d61a183f29337231c49249118f764cfc205490f82d60552485c6dd0b023472484c4930819240e34788c091f30e94a1548f7837250d2478c4d91205238e363899a8fe706ec3f948d9867650e220bc565082d233ea2989f4919b04c4a1e474382624ec2369c6d30e85232618d8b4c917b159448748638f5e218a411c1bb104514763d5851c91531eb468247cf8f5e1f3a43fc7b328c91d463d687508e9f1eb43a741678372059a0b2c1b902c905a60dc81688f431ea43d047a38f521e8a3cfc7a90f3d1d363d6874c816b06f405a40b1837a02c2375c7af0dd504760dd811c823306ec08c41178376045a08dc1bb02351e363d5878c8f231eac3c8478f8f561e3a373c7af0dcd21be43f886e912b2324454487191922252414c8c910511f1e43887c6900b21c440247fd90e21ff23f2c8710fc91f7643887dc903322f440c47e3917a1f8a3edc8bd0fb5229647888a490c323c4430485b91e2216a45bc911116d228e48888a2902f238c40b47fb91c61fea465c8f911b11f8647c87e0918b242c46747d992161f62461c90911991c3647b870c8c3f232c30f48c1918a187a45fc8c30c3d) (ReplayFast.packedGroup 6 0x2fec5cf8add09052fee56e8d9d09e640d44c687071c352f2602490230f661ec4322902f17f6404a4c6c04920460c6c7bd898d1e52094c00a8f4a931b012481187b10c7218d4322902f086e32843c38d28809f36741f783e507ba013c56e8dab004e0c6c1b5898d05fa007c15f8b9f00323f5c02490230c7218d421c8dfb085200246b18d3c973f2e7c639498d9b3a013c6d5802707ba0f9418d836b05fa007c31c86350092006421c831b15ba189c1f783e507ba06c415f80c9131a0a0c0e98645052200946528bc9175d26365838b75180a263403e8e78863f309461386951835013e18f8547009d31c60248fd3085237da632c31b05fa0f941ee836700921ed43d987b11a4a34a46958d271a421a543919028863f04c43d9873b009f1ed431c8027009e009418d8c971199013e6ce831b02621ed431a862707d60f941ee8021003e325c19185530dae14242d7836b18e20bf418f804f19ee351c6324bfd8d7e110c5fe4e2190860c6c02487b50f661ec41f783e505063c5c1298c4d0e1e312a343c0490e021c143434e1ba06213348044d8989264efa5fec6390c4e12f47da8f970bee3e3c7d787b50f661b842488bfd1b11358e3da87b10d321a6c6b14da584d207724dac049136a13349a849b5809226d2657c0490f6a1ecc1f783dd057651dc65749a5934a1cf26aec7230f41354602483ef07d60f941ee902d1e66094c7c34d198e421e8267fd47d19fe3c2c12a8e1a99ff094c12b8e2098ff1c8c81b4bff8c720124317847c97fb1ed43d893729497133499949b5a75a401241bc76301451a1e80284cd205117de0248fa682671e1c7fb4049906e0124a34813318fe17dc34383ef07d62ff441f8229149610845ff89b519fd2fce3d88bf299ff1d8c67f8fbe936b1ec43b189b51f7d33e610181e698ff20dc343882a97fb20dc241804897e71de43bd8581069e4f0a525c4210f661ec45fc86670cc62ff241bc04907de0f7418d883715ba366a41bcc7f009218e43138743813212fa343c133084204c43da87b30c861a1a32fc2f7039904ce09987430cbe20ae80b87eb8e021c1480c84cd2005197e099874318fe012414686390c4e3f3c3f59017106e12f425f82b51e9a197c415483782661d0c3f590170c6a18e421b87b30f6235443878d528fd731fc2448add295d1d0e3f58049051a04c43da87b30f6218e431a83ef07ba190c344868703f620dc52584390576088c56e94670d6e122422c824b0dca3c1c3a18f1695970ff49ae884a8dcb00543724837809251a43f5cc7f0f6a1ec431c862f0fd6190c41b86b68fd704cc3f59016906f1ad4138847e8fd704cc3f5882b8e0240623f5c133063613344154133a72e04cc565831a8da70c6c266862f0c4e16d441b85b682670f941ee813306ce1ec43bc83e507ba0d942c5c5b1264904ce9cb804902621ecc1f783dd0fd63efc099858b057607b439e458ba72e1fac7df813318fe01243d9862f0c4e2b743698bf3099a07b42da8f9f0e7e3e5c2c5840f1ab91b4e56e93970fd63efc099866118fe012409886390c4e0fbc1f584bf056a376c11441338fd631fc02481310f6618e43178627026616d4266873b0a8e33e456e84bf056a1b4a67ccd9f0091313e9de88d297eb0d8c4e14bb999f2111a099cbb902652fce02481310f6a0fbc1ee82bb057212ec36a41338266313c5fa4bb98f6a1ecc3d88bf3189e1d946a08d450cca2ee25f9c7b11a3236943328bf30ece2eca6d2c7b30f6236943b38d389b3f0fbc1ee8d9ba90e0afa6afcf831ef535763d88d231abe1d9c6ae4d6b994e1b9a650d013084e3f5a64bc1310f6a0fbc1ee82bb057212dc36a4c7f8a96367c7df4be387ca0f743f5877f06c92e560c38088972307ec9ba48c982621ed425786d489070fbc1ee802300520b02024c0490906232456590370f621c1c384903b1b364032565c4cd2649232624180490f621c143818fc50ef216b47cf4587840607a2269c29b03cd120e024858702621ed43d886390c5e120c2fb86410c86220423f86bb0496134c71d8ff11e52404c00784611c56072c418888707fa10bc00e8dfa89a7012424188810052134a440c2710489134e2698af5090617dc02481310c82190c1f783eb0452161c31c862f0c4e11fc01184c3119222344408acb05361ee47428e6b1c96382c2dd858f08c235aa565c70f1ead22061f583dd11622204a4f89a58a920c72440cbe31cc1213e1f283dd06d120ae382900289a7012424181310c82190c2fb858700460fbc1f582290c72189c26184d31e36394478f8497192d134e26988c90f6220ac64b89a5193520ae41582031e8e125c72a482b9fd2125c73844d38f6a2e545c886c11719120e02485870c7218d4317862707de0fac4278881201e20ac79e822709061104291903d0986134c5658c7f194140f601180489e7b0074024482ba01e20aca368f3ca01f00a4024482b90563efa7e2c7010e0a40f4266900e910304c46ed484f9056161c09887b11fe23dec81a877b0ef20d3c2c0884f1bb63ca2427c5871c562204125884f0475220600a87b50f621aec22c8881205d38ce9ba88311f8a20ba715c0490b0e07ec7198e2a9b231ed43d88d90a67b185443d4c69a6e22142415cc530092133441548c991921ed43d98c6899631b046584fc5913e4cec2258c4f047531fe801850f202d))))) (q (q (q (ReplayFast.packedGroup 6 0x12f42fb87b50f621d346a88f871886310434a8bb88e9b0c6c1f783eb07ca0f743b48c0f2786502231ac01508420ffa208c50f07fd0fc6024804f0c8a0fc48138687009240447f686390c6a189c25e8437180210421f8c639009e18bc74786451f5e1ed43d9874d1fee3fa437083f10efe1a6c38787151896075c675477f9fd23fdc3da87b30f6218e431a862f1b522fe43a484371ff613347f285230a1e364a1f8c7b50f664da41f8474d8c8a3ebc3a68763a02e117c3f58639009e18bc7478645202e1ecc3d88627097a52bc6b8870f1add1d3622f86e1014618e4027862f1d1e191409887b50f661e9c31a83f11af22f5c19a86691a9610dc2c88dbf0cea35d42b185c90e4640dc3a6873b120a4c746b685f5091a231a33ac6350c5e148c2668c7e8b231ed43d993688a931ed43d98d790e3235d21f8c7b50f661ec46bd8bd90cca35f2198c16b00ed07d61f783eb003a3d4a0cdc1950f6a1ec46588c9a809f013c0cd81f50fa90bf60b580e88523232c34f41f58e16066e3d8819b0ef23efa0cdc19b009e20b20cdcfbf0f6604c439e873b0a5616043d8877b0efe0d3c0cd83dd061e0fac18e8ebb00423ba47308187028a509c07d419b8a920c6c5f1404f80923e9c02486390c6a18bc19881850ec607d402786e107e23674148819b05fa1b0c37085910e063dfc7978675047916463228fa285fb36740fa83f1009e1b84148819b07ba0f941b58331030a2b7402483ef032a1a5434b8787167230a4226828700de040c77f419b87ba0f941b5804907de407441b86450d860a0c6a88c28809f0cc40c281f507e22b746ce83e507ba27041b5804f089a066c0c289c1052336741f882fc8337028c02487b50f661ec431c863507de0f946a08d3f1a5e1a6c612828303a619140eb8cc90e3640ec80b879b18a240dc2668436809f06144e080a30756013c6ce83dd07e20f940c289c106d6028c0fa86bf15ba1ed41f784cd0962357c15f82910532364463c819b1951013e2848d9d07ba0fc41f2836b009e13cc22186350c4e154c39082fd01461ed43d88d410b2234da3b1c5af083a0544283884f090d0cc656e804f0c4e0f743b188c9066223341f88d9d07ca0f744dc87b50f622dc41f283dd06d63c043b38b4486631d8c1f881f50d7e367402487b107de0f944c68a6d1e023b9419886451dfe0a0c76e878704a62c3a536c98d13830fc46ce83e507ba26e62d79472931b2b74027862707ba2332464c76307e207d435f8add009e189c1ee80a3032a1a5459c844d1192233604b81b29193028c0ca869516721a5c02483ef07ca2c44141828700de19140a883308ec70fc40278d9d0c4e0f941ee8135035e0dac3b182fd16951d8e6ce83dd07e20f9409a836b009e189c0d781f50f6a1d8c17e8b448ec70f741f2813506d6189c0d787b10d861b8441b876307ba0f941b587b1180a2d243c38f7e8ec70d443b18b48906f3e1c80e86451aa23cd411c8675802a4f121f8cd9d1f7e1c1c18d84cd1f710c7e37088368523012473a8e851cfe1e6c0ca87871cf907d656e81f513822b740fa83f1083a367409887b505221b5c7bd8e7915c612c44c64291863e2b741f88d9d00920fbc1f28c9717920a4414189b9096e3252148cadd07e210746ce8291096212dc81a8efb1ef60d444c642918c8a36741ee83f1083a0f941b581f500921ecc3d88e751d0a29b473e86750f0e35120fac31f15ba0fc420e8d9d09e6012409887b30c7218d41f783e507ba01ec46488cd192e0afc25789b90506191421b81f500361cf41488c64937318e41f7807500360322466c07b02621ed431c86d713722332536c3f1083a367417e431f95ba2e7c2c083f1083a12240278d9d07ca0f7418f807b11920dac57c84af14da0a3417e83ef07ca0124143863900f6031c317818118424edc77c8e1516e63b92610c3ef07ca01241438ec91d6e38445b9c25516e52be61f783e500920a1c1ee836b0c4e06bc7668efb1ef62be40c38ae3160d23266ce84f3063623244dcc9b91c350c7e56e831f13830c6c46484b11cf10c7e1f8841d15ba013c6ce80490c6a189c1f783e507ba0dac143831f192a12dc2578e4b1cb2399c73a8e851c16154c1a889c104aa308218fc3ef07ca01241438d9d07ba0fc420e836b02621ed43d882fd184e325c36b90231ef62be418f4c2782621ed45e486d71f5d2f263d9813103ea1cf25cfc3f108a910762d7845487e32b7422683f10a0e107404b86390c5e0124243863502a2213e0b58528883b18e456e844d0a12013c09887b50f6618d4313841d0636154c466873d03ea325a1f8cadd089a12240278d9d0f6a1ec431c862707ca0f740d783f106360dac17e8b9f00f623341468bc91f0e3b9475b8187109d2fee0c3823d1a1202225e4cebb047a21349da8089030e3ba25cfcd9d07e2263456e84b71cc126361ee83e506360dac4c6903487e3013c31383dd035e2b742268d9d07ca23242588ecd1df639e40c383f106d240d43d882471ef62b8c427cb43169210663b28b4a87e3232456e84b11cf23bec6ce9035009e3b342798e1b091201241f783e5109e0fc41418f7b15c62f221f8c24908320a341f88f2895bb36741f283dd1b560da456e8d9d173e2fec602831b09060922602cc0f1f0d2fee5cf8dab1b3a08cc17e4b9f97f62e7c1ee8add07de301418d8d9a980b) (ReplayFast.packedGroup 6 0x1f361ca817e8f730cfc6d0875f0e6a50323dac7371b411ece2b7875c8f63151c28247a78692506a0b3c5d10c2a4f84a18878f02ce0d4412e477f81fe04ba3b4c2ed01951d8e0bb80e28e9b09546e68b4d04711d0e2be875e8e1f19140ed46d38b5a1152343c2ab110119f612283af048d19d632586ed0db1197e316862b0c420084014854d0c7a18e42ec85df0a0d18f62ea85db0a0d18e603b807305ca0322317c62b02f2189e29085f781d203941a193fa8b6f1bb435c4049809227d22d2c0491a21164602485a48b1f01245da458b809221d21f9c04928ad0dbe024863c86db01241f9430b86da0f541b7430986160f7c184456784ca09122b1cc6f07fd157639886ca8a971de43bd85b306c9152668f84088a4f11642448452899b013c5b6449582722b6a246d38b0395116e6c083fe87e317e41d5945a87df0eac3d143eb900603da1f2cae716b204dc69643dd8b62054219acc1b154a04dc584431f94e62c3409d8b06863701fc03e8bb8849b0d8c12342378ba205a210ac53106261b8a0fac4210811075622f844683372d4c098c0072695012602487cc809f34ec09b8af28093013c3d8877b00923efa027c049009e3efc1b1819a8093013c024883f063604c43d983eb07ba269462941d38b1e0d449e1404f8f6a04c402486d70daa013c31c862728d21d0a0cdc7b10ef60f941ee83650c5e1ec43bc804f0c4e16dc3dc877b069e16043da813100921b5c14686d5091220fc1588ee11caa4edc9d98eb2814709545dc40498146012433e9488832b094c22f86e48093028c027804907de0f940ca819b03a60a0c3a6831a8337066c18d81950929066e0278049032a3fb47f880a3033619140ea8ff71fd21b8410a419b809e06547b68049009e06547f68f1b04a6028c0fd8ff726ea20bc99d831f009e3fc43d886390c4e12f499c8237069e303c3bd8ffe832b028c0fd804f009218e4317862707de0f941ee81950c8a11f40cd824d05060cd429381f500ea12f467f8b7503de0aea19ac3e507de012414187b30f6240bc7948f7b08be094c61d83f1187109360ca8645014607d418d419b832a191402483ef07ca409c0cd824d0505066e024902703360936343831a8337028c0ca8645066a0124811804f0f6218e431383ef07ba09344da84bd1aa62234638819b04320aea19ac04903ea3002126c04f0092408c7bb80a303f6065432286390c5e11f481383350a92123479184cd00aa19843d9824d28ee08643878d670d0e31c2126c04920463ddc246845b002a36f405181fb17e640b4719824d0dd623cc3fa854b0e3607344188887113e159c225454b8f660fbc1ee8cb51b1e0afc03d80930f96271a246c0490d861b046c6848c8a93028c02481950c8a409c3da87b30e1e3584657821903ea31c2266c7b50f661ec459c84cd1af60fc46bc44cd80921b0c3608703091b2fcc81643f1802a1c6c38c9458866b012479180150f661ec467f8e3526ea11844188c3b1872221c38c8400832b012419a81950ec640420cac0a3066a07547d781951f6a01243818705042a1b84816900528da3d3a10ac7b50f661ec42468ced0e2236a20cacfaf0c72013c31783351d1e028c10a819500921ed48138dff0dc2117c2178d4a866b306405141958e024c947dc84cd17f904ce008865e814717dc051845f0ed1028e7d783f1032a152436185f70dc2028c099804f0f661ec431c86270ac6162c6b88c9117b235f4261840f01360cd46bb8b5b0e4e15742f883ab0e9e23ec48d854b0f41162e0278bfe8ac71ed43d984351f5e17dc2a486e1105604ca2a4c639009e189c3d887b507e2028c6c584c3004604ca24ac495009e4d4a24ac04f14950fc67da85f702661e1c7e287b10ef20fc42c587b126861dea246c7b50f6625921f8c7b10ef2013c369939a814701241f880a30c91120e00a83fc814718e4027862f009211f43b481330bee3ebc33084830efe123424a8639009e18bc024847d0f6a028c2a4845f17ad028e0518639009e18bc024847d0f6a1ecc22f8d790b2219d22a4c7b50a92117c6ba45498f6a1ecc3d385c908be35e42a483350ac636fca55448395ea1224241819a8eff1b045564769809e04cc3a6cff7063f1c143808fe5099a3fea099c5f707e201240278faf0f620fbc1f2831b050604cc3bc877b0b020d3c18f8af50ed21dfc129874d046e2144425889f27161f5400a81cf0e2a3fda3eac3e507de012418d8283009e1da43bf82530e9a124422486951c423f6a3bfc31b1eda124442147699e36124478b431f87e20f941f7804906360a0c02786390c4e12f42fb87b50f6218bc18f8c431b161a6423e8d70863f0fc41f283ef00920c6c141804f0c72189c25e85f71f5e18bc3b483f107ca0fbc024831b0506013c31c8627097a3ebc6cf8b7482670fc41f283ef00920c6c141804f0c72189c25e85f70f620f7418f8f1b1eda3ffc1298133188631143b38367183904ce2fb804f06360c7c7b683f11e36094c7ff83e507de01241418faf02661d363da87b10efd0c7e1f883e507de012418d82830bee3ebc3da87b10e9a1244a3a88431e2e094c18f877f832a1b04626431f809e17dc7d789bd063e52ba3a6c3f107ca0fbc024831b0506013c31c8627097a17dc7d7862f0e9a4ce444687698d3611f4535474d87e20f941f7804906360a0c02786390c4e)) (q (ReplayFast.packedGroup 6 0x6d431d83ed0f520e7c3c4841507a6056c49387f5016a182c26d87a316d21afc37d43bd837e1e1409b81c512f627e441481b503820f8c318890713360ef41948337166a2dac5bb8b6909b6040c71087210e6e2d942f887a1124a231c3cc8dce9c4318dc6d0499b837e07044cd8e1b873e040a595c3e30c621e624cdc785026e241c0e281bf12f620a40da81c107c618ec31883ed16560b2c16c8b1b16d21bec70a86bf0da22d445ae81030f0613642fa87970f46373c4cd4b2b8f0a04dc48381c5037e25ec1bb89f90c6e06d419283d307061fd467b8b5116561e9c5b54b2b8f0a04dc0df89f9038a25ec0da890706ee0c941c183d30fea33dc5a88e1516d2105448c83e30c621e643c28377026e20a40df81c11b9e2db428e878d0e361a5c5958901063d385631d83ed0d061bfa67bc03309b22bce08e8af182b602d2483c1bf0f5e1eb45b48b7716d51e160e083e30c621e143cc8af28f1300c416a8cf702391e160df81c1150e0e744fc83791c2a2bc419b856b0f121e143c047898f5607040e2895f037e2a1c41481b50c760fb481581030bf21e2433086ff15de0b643708e408f1306fc0e08a870bf21eac0e2895f036a386c57782d909b610542a289070f121d4270dc1bf03822a1c2fc87ab038a257c0da863b07da1bec35f87a3124224944939437082a1d4416587891572231c36884cf15d138563c289f90c6e0fa43be875f105207040e2895f037e2a1c7088e05006600c45708685153d384600b80191d06061c76c4e0b80a600c47024dff838a06fc4b782d9168937ee0df81c1168e04e456c4495837e070424a49d5837e07040e189d5027227ba6fbc7cb02b604626f3caf1026e2daa6e7c1370ba22db24fcc1bf0382070c4fc813713b92dde31d83ed0d021bfa414c1bf0382040c31883e30ec21e5c6df8dbd16ed067e07783291052067a6dfc1bf03821dcc3b384cc9b7b06fc0e08765092b12545a44dbb802603542004da985b60a2a6cfc50f0a2245f26cec5d90f99366e12881ca809b06e40de81b71296013453e4d998bf615326c9c2990d9136460a48d8f8bb206026c6c06f16e9362e1a2875e81970b940654d818aee148a6bec2b1049135ee9da80868fcf125c14d87e69af3061c07b4d77a92e101a6bac45509ba115a6b8c6cd09c21bf257cc00915f135be28580e8855b0ab4150836c9057191c5da463d89ba18f4284882b0a0d35b610b868a9acf18ec318847d1191358e12b8d009ac31c1471f4d5f8e0a39ea6a9c427085e38a400e8dc29aa307140df83ed07b6521c04e4d4f8e0a3ec26a5c63b0c62190432184869a8f4f2c2044d45838a06fc15884b70139350673685af1c912eb600e8637038a18ec0e18437175a014a69fcd99039534be2148d2b84021b92694c76b0d41349e0e281c100e122361ee888c9a4b150c2824d219b9e08047574d1f9f0a1c0c7be4d119ece10a46ee4cff838a06fc0e0809d089a01ca5d6c3e907da2eb267bc383064906762fc83ab033933b61c2878c99d71c2c7554cc98fae000265ac6370c52196c32e855299634d749c583ff01a60732657c1c5038607ec01880531b85116e06880cf08b5267e0e281c317422904018899e995310bc2138de68127138c0494c53885e1d241ff8c530ce1329613e81e0994310a410a42899e8a0c4c75f4285850a0f841444c9b8c863bda64bc4931a1932561f383df0672077c0ec8647050d324624d939898ff0b6426d86e898f30cdc2b5811b0aab36ec05945518aaa188c2a84c7386760b740f6822e84f709ec13a836c98e309cc13c836c98cb117c47e4c53910e2342628c6510d15313632d8640989712dc22947fd8ffa2222622c4e30bfa1312621c47704fa01d2620c269048d30a66148c3b9876125c24d92b698774b3424992be984b09846124c39848e09241338261054e0db2614d155229612448a64c27842e19141a281de984b099c32882170c8a08fc0fc83ad03be0ce41b644858c8a1212607c269181d3086270883f048a098413586fe98330cfc1b648d791be235a607c245048e19f45cf409385be024c0634c0584d209ac2434c018daa2ffe36e8bfd85c21bfa5fcc46107f92fce19e831c973f09a46d28b4d173e07825f1d33d0f192f661468244976b091c12281dd03c22dcc1c38bb4973f0e1c5cf4bd786c605525e4c247048a2ed61d78b9f85ba0db25bac5e303052dce0f0834103b92dc610f81de96b710bc1fe4b4d84d236941a081e09697028401d4b3989d61bf2588c42925751d8e1808762961f07741c781de890b085c0ee4481890a18b42404b0d8e7a1d142b7875e960f1f744444af988520ff257ac115007920de41b867095c718042844add884e0ffa56dc5ad0a112ab61248389048929b614f82e7048929ae32b86dc9497125c22549f5855622c24e3c33f0ebd27061ac8246937b09c403a42e384920b8c122410d876a04344dcc603036526d624b87e788961f9c04449a5851a0222171c2e307120db24c6c51b07fd259610b86510d1923ee0ad8dca919b144420048c9838a0704039488d86ce053a43ac20103ce353c41a484f837e07043858ee71ec63ef4421c363029d20fe27086d105c21bf241bd3cb11a120b630181ac900b2014449482b8ada1fae300836e8fab194c39d414d876217fc0a681ae8e574cb499f840b0e5607a2348c0150d21) (q (ReplayFast.packedGroup 6 0x1e0c1cf87970f462a34491891b0b861a3c43c86e90ad619843af8a8a8a33182c1df81c1009e026409e81c5037e04ec4a583bb1512136c16c87af0386272c414863707d20f8c3188799151a1e0408185c306f240ac819839f0dc2146480d856b0c9a1d6c545460b877e07040278099027a07140df813b12960eec54484db05b21ebc0e189cb10520f8c3188799151a170c1bc81030efa0e7c81590330dc2406c28c85690ad629f4545867b0c8114660df81c30382272c31b81b510f2151448d8329066e1e8453c8a8b0e4236821dfc04f077b07040df87848777013c0df81c10f0a013c04c813d02760ef41dd81bf03822cac54683790b861eac0e2894b0386272c41481b5118e187c48b884710221e341df8a7d006614645458b7700a61df47024519837e070c0e089cb0c6e18c419b8719023a4e3c54143bf877a06fc0e0863b07da1bfc5958a8d0cc207144a581c313960fa41f186951c2a2a2c53883370e3600c416a851914ee04740e380cd06190ef60df81c30382272c2b4856b14fa1a5454543bb813206fc027813d0276070431d83ed0df62cac54683790f561afc0e2894b0386272c41481b50c16133c26c8a8114fa1b4434a810314ea2a2c1cf82cb066e390204cc04f105207140df81b503820f8c31d863107da27541de8a7b12de1b0c04c8dfb066e0eec30584db099e2d1459f86fb0da21e6435f8103162612541d482cb070a39021ddc04f13aa02646fd856b066e1b0c0df81c1077a29ec2e281c512de20a40da863b07da040c2f588c70c3e24943fb881107761bec35f87a3077e33dc11b8b3b0062385457e43bb809e275404c8dfb0ad606d40df81c1077a29ec2e286c3020617ac4638917120a249419b882907c618c439186970d7e1e0c3d1879f0f2e0eec3a4878d09291c8e391874e8d2f06fc0e283bd12de013c4ea81c114f602646fd856b0d8617140da81030bd62d14463882907c618c43cc81bf0382040c24a877d0e961b84819423790221fdc57940998d8606fc1de804f03821a5c04c82370f0b17ac08146c3837e0ef41f186310f561e1204cc1bf077a070402789d50c6e0fa42b48b3b020624843af86951bfe06fc5a28697038a25bc1f683db0cc21a1457e8031066602d43f887f50b2623cc10686e903c61afc36186c116262cfc04c82c0924306fc0e2896f038229ec31d863100aa016c2438b3c8d2b18ec1f686948d2f06fc0e2896f0c760fb426d84d9168a2cec34ac67f0dfd08de02781bf03820ef453d85c5038a25bc4ea81b50c760fb4463887b0c3e245c9f087f7102208dc5a286ff16ee19fc57e8b3b05aa0ccc67b4237809e06fc0e083bd14f617140e2896f13aa20a41f1863b0c620b643cc84950a3a1a5434b8b3d063e08dc590885700aa121a11bc1bf038229ec1c281c512de0fa41f1892100aa08dc05a80cd00620c340e88afc924318ec31884868f0b1e645a443bd87c618c43cc8921038a0704027813912aa1e1456b84db05b206fc08187a9077a17b44ea8829036a12543be85c3205640cc370901b1bee37ec19b856b0a8a231c3c589050ea137de0e281c112aa3844702803300622b343428a94924307140e0804f027225543c28ad709b60b640df81030f520ef42f689d5105218dc1f481b507c618c435f87a31246249434786e90cc21e0c3cb84950b86231c2b5875f1bf51e160df81c102061ea41de81c5009e04e44aa85ed13aa20a431d83ed03861bec37f86bf0cc22cac3d184950efa248449289270b8640aca1b87851bf62ddc33f8e0b15291e160e281c112aa06d419b856b0ea2231c3c584cf082a2b4416586d115610ef60e081bf1c75013e0df81c1077a2d0c71d81c1077a2b540df8b430c760fb46fb8d370df62cac02783850ba21afc0e18a530f0a34e42b583371c5607144d48829036a040c2fc87a3124a249c4638415099e0b2c69886d118ed0fbe2fc83ee9bef070c1de8a530f0a34e471581c115aa07144d481bf168606d41f186310fe638ca0c8c19109b60b642a283d302be058c3fa88eb0f96061c08c419185b206423f9c2d90ad60cdc1c287f3032306440c7818b07a61fd44758df68fe70e142e884db05b215ac19b85450c3e06340c487f70f96056c3f947859c560ef40e18a5303822b540e289a9037e2d0c414863707d206d41f186310f0a0ccc5d98b771a6e040c26d87990eb61e9c02787211a4617442b483f09c570ef40df8b4303820f8c31887ab1c651e161de8e491c6a1e140e18a5303822b540e289a9037e2d0c414863707d206d41f1863107da0f4ca2383250fea2dac30a85931a4638ac5d980310f321d7c02786610cfe174428e820f1a6e071c26d8697016a308c02a828a9c570ef47248e350f0a38aa724c1bf1686070471dc3ab020538d60e083bd15aa06fc5a183e30c620e14719c799009d38ae0e18a5303822b540e289a90c6e06d41e98b6b0f4e348a5b5c8eb0fea15a467b4785838a26a416a82d917662ddc69b43bd905207140df81b5038227e43c2813706ee25ec1de86090c2e15a42b58b5116d6241c0818af11c36105416a82d9160a38545b44e1b8c6e06fc19987a716092bc631b83e9124e266e3d087210eb5241e0df81c11c350ef60df8785026e20a40e083bd160a241c081478986660b5401883d30f121fd4578490793f20ccc0e281bf026e25ec16a803106ee) (ReplayFast.packedGroup 6 0x7040df8a87038a257c03f8ae900fa2ae40a981030322057c56a804f0d261afc36883ef1ad624820b3c64327dd05760e0809915aa13340df815302ba059a0c8c1bf0382054c266809902ba2b520b3c1c101322b541bc87ab037e2a1c1ce81c313ba054c02786930c6e0fa40da878f121a246448d8415066e1e7c08185f91335057e0e0809915aa06fc543839d038627740e2895f02a6013c3498637036a186c30884d509b60f9449086ad0d521334555815f0f1e246420a833306520cdc54f8ac90f3e1a044e3415f82a606fc0e0815d8ece040a04cc15302ba02640b3890702bd059e0e281bf02a6057409b897b009e07043d787ab12422db435486ab16b201e402d8db2813307140df815302ba04dc4bd82d91242013c0e082d1063e1ab45ac805b0d56133435382cb16361df404c8e4313861b0c320415f837e054c0ae813706ee27e40da81c107c618c40af86090ad615a43cf8b511c36040c20a8af10ec21e546df415f837e054c0ae813713f2013c34981c102be0ca419b8b350f3e040c0b184cd1b9e1df46df851d122e243448d81670be22d9439b8e2082cf07140df815302ba04dc4bd81b5118e136c3d089210e421e6a0b1c3e30c6205863c1879482bf07140df815302ba04dc4bd837713f2013c3498637036a070431d87b7082a511c1e9885b0d1e24649f088eb16d62d440b1878902c2059c2a28dcf0b9e057c1f2811d0d5200b449084410cc2064a0b3c15302ba04dc0df8b5106ee013c349860703221b9c4908167038a06fc0a9815d026e25ec1bb89f9009e1a4c0e086ab063e016412f881b002a116a0c8c07b037e054c0ae81370c52070431d86bf093a2d74262840f16ca17c40814161836a05741bb944702c6105448c87b70fa607140df8153026e25ec027869303820584058860700b2016c18f83e50d66059e26680990f1d058e0e281bf02a6057409b897b06ee013c34981c109aa136c1f289210d521ab4266831f00b2059a0b0c7b70a8a1f4c0b180b082bb070c529860f0f3e15ac3d684a102ba07144d481bf1686054c0da81611a6e0b6426d8191031a06241d383a318f231dc3a7802d006200cc5d98d23289631ca0b0c1bf1686054c0e08e3b02c105a6326940c82c3183c3cf87ad094205a40ae81c51352013c34981b50382058420a83c31232308c02c8e3f00f21aa426685d10f2105860e18a530c1e1e7c2b587ad02d205740e289a9037e2d0c0a9804f0d2606d40e082d11846058435684cd1a5a040c2e8879109aa17e499e460f894205a40ae81c51352070c5298153009e1a4c31b83e9036a39246e0875f0cc2064c69b887f0cfe2ecc02980311bf912860e18a53066e1e7c194874f009e18dc3dc41698386294c027863702d20ca419b874f0f721e7a0b4c3e30386294c1f48169019a033c3e54169838a26a40b48c2305a205740a981b50e36185c307881b094239241e9471b838a26a40b48c2300b20b440e18a530c6e18ec4788d230e361844701802d00622ecca2584408e3707144d481c314a605a461188f11a460164168815d037e2d0c0a98637036a206c2f3881d094200c41c18bb302321e9c0c4879f0f5a0f4a0b4c15d038a26a40e18a53037e2d0c0a9804f0c6e0fa41f18161099a1eac2e883c307920b5416c8bb31a6e21fc356879f1a5a1c6c2b584d500b6331c0e8830d019a05a447b881d03160e0c08c43c382c213342e881c5135206fc5a1804f0d2618a431d83c31a6e1ab469684d500b61fcc3e988a5016211b403d807d00fe110c63b8d310da2130a3f9c1c51352013c0b084cd078634dc3568d2d00b605740e18a5307d20f8c40f882110ae03343e5c307198d0f0e2e887ab038a26a40e18a53037e2d0c0a9804f0d2618dc1f481b503821fcc26d879f0ebe39243308a6f11e623d434787f5120a2ecc3d38d23020615a42fc88c082c305740e289a90386294c02786ab0d6634dc696805b0b9e058440f8169019a0f0c0678cc687870fa41f1830682c307144d484db05b2013c34986290c761f4c452868f0f9611b4373807b092e110c35f84c31a6105760a9804f07860f141c0816106fa05741c28c23198e34ec3558d37136607144d484db0386294c02786930c6e02d470187f50ad623cc3cf86eb0cc2362a4d9cc23198e07144d481c314a60fa41f6802d006200cc5d98d2303a2512c118419385b2136c0c94923838207144af8ad502a6013c16882d915521aac490490389b6240c5374921837e0704577813716d11e6e0df81c102a6040c31b83e90eba27e402781c503861bb4340867f00a624843cd8031006e26ca490c1bf03822a7c09b8b04920b00c419980b502c210523cdce051c021e6c6fc479f82a61e7c69c44cd82a606fc0e084cc91af0e7c3d0482984d6090a3fcd3950ff200023cfc1bf0382379a3a7c153037e070467a8b2d02722b0a3a5c6ed0c961b5a3a4c5430a111c8e25b84568e330fb41ed82b90cae0afa361c63b07da0f6c36786fd0ca20aea34bc47708a9054e0df81c102a63b9a027c1bf0382054c0278ee68d2b21a41a9467ba706111a305c6e1288a235c34f451984064cc220cc493077f0a4c5dc43bb892e0a645dc409981321db43b38b6e813310645a1404f8c6e0fa40e281bf036a07041f18631038620a40278099027a04ec4e5894b07762a243d782d909b60efc28c86bf0206)))) (q (q (ReplayFast.packedGroup 6 0x2a2418f82d906ea064c20a86610cc6249c53e87a30f421b0439384371502103c542415d809e054c04c80ab027604f40ae839f0bd61dcc05381bf038607044e5856b0f5a06d443c891b1ab905760e081c5037e252c26a84db14fe1aa454440ab82a6026405585c302c61252055c1c5038202640a9815d027225540b08ad709b60b642f680a713aa0cdc2b587ad009e1a4c31b83e9036a18ec1f6818d1206187c54a86610cc61fdc56680ab005a057a055c0ab016505860e0809902a6057409c85ed014e27542b587ad009e06fc0da8191046e2a540b0861f118e1fdc408891705e62a8c16a8acf0d52063c15a849485e706440e281c112aa275419b856b0d260fa41f183ed0d5612544548abb03a20c34066811d005a00cc118868315990b560e281c112aa18dc31d82d100ba02d40168033159a1a0c220418f83221a4c0e086ad0d522aac3c7849482c302640a9815d027207040e28955014e275419b87ad009e06fc26a8acf0d5a2a8c16881030756063c0b04237809e054c04c8139032207140e089550bda029c4ea83370ad61eb40df81b5031a135456786a9092a08dc15ac765020508de09c81c1038a25540da89d50bda06440c684d5159e1aa424a86ad155600c416a869302c21e3c0c489130706046a0c8c1c10b86170424a86a9159d063601882d50156187c3fb80b282c307140e089550d2606d430884d5159e1ab43548aab092a105448c878e82bb029c0a9809913aa0cdc2b5804f0c6e07140df81c10c6225bc53d85c502ba2bf4018816109aa136c59e8b450d5a0c7c1c08059082e179c9c78b4082bb06fc0e2896f02a6013c0e0815d1bfe0b4418f86ad167a13540b0415d813206fc0e08a7b0b8a07144b780a702a6275419b856b0f5a013c34981b5020617ac0c68b3b02ba063c0b084d509b6133c59e8b45167e1ab4354883f063e125458983810f1e0ea47b2416182a602640df81c10206063c2f58a7b0b8a029c4ea856b0f5a013c34981b507c618c446389170a3a058424a418f87c618c43b087951b7905760df81c512de06d4330868302b9063601984d9046e187a0aec9031689045e32d8dda814f02640a9804f0d2618dc1f481c5037e06d40e081c3014e04e42e2813b12de27bc5a3815d0f4e1d7c43f8b3b0cc2045c5a285690f5e29bc4798785118d057604c8153014e04e40df813b15fa054c04c80a70276070c0df813913de07144b7803105aa2d1c02786930c6e0fa43ad875f0c9a045c0ae80b500aa016c6a58b3c82bb06fc0e2896f07d218dc3af81170cc2070c4f7803105aa0ccc31887f10fea0e0c47988bd0dd62d045a2867f167615a49c7811c822f136c26c8b450cfe2cea053c09902a6013c349863707d207140e0818f0ebe029c0ae89d512aa045c0c684db09b22b5c33f8acc831b07140e08955152a00c416a81910165045e0e281c112aa2a5401882d5066606fc53d83e90c6e1d7c3308693036a0f8c03d818700fa01fc0c68ab115a20ad456b87af14de064c47988f511d6212408b820f019a071c179830d15750ad6314863b07da0f6c37682c1005213120c8c1c50382255454a803105aa0ccc0df8a7b0bda0fa431b875f0cc206d431881c30fe21fd43fb838311e61bac56b867f00a62b346d885690c3e04742df80cd0a522b4a0aec3e90c6e02643af866102ba1c840a9804f038a06fc0e083e3038604f44a589cb032229c419982d500620ad4544867f0dda014c53e8df91bfa15a426c83a7108e083c10681c7077a02cc3f88383023a033417b830d14ed0ef60f181bf03820fb41ed807b05360b0453a43a7838207140df894b09b2070c4e585690c5218ec3fa8871016610c403d84030936131454042b5837e07040a98099027a07144a5804f0d2629bc474891b02061dcc46b40a782a602640c783e90c6e1d7c330804f0d26029c3d382b5038a06fc0da81c113aa255453d8ad7159a17b43d782d909b629bc2b4803311e61fd446380b50b8216fc1cec00f1afd0ad61f4863701321d7c3308153009e1a4c0e281bf036a07040e1813d1296272c5448a7d0f5e0b6426d8a6f0ad200cc479868f0fea02d400787c71112064446085c11b4d064604c83bd02a5063e0df81c11bf604f4545415d8c6e0fa43ad40a78c6e0fa40e080a710fe2b62053c09902a618dc1f481bf038204f443f8a8a8133054c31b83e9038a070404c8ad512be057416a82d9153e2484053887f0f3d029e027809902ba054c0e08ad5038a257c16c8921014e0b4455486a705aa2a7c1658ab9079206fc54381c313ba0fa41ed856b031e046c07680ef01e22b2457681ed06461ce4320418f8132057449184cd038207144af82d11552013c0a98ad505b224843568ae70b9a0f1434988090c2a06443c740ab830e063c45d811a814f07040e2895f05aa2a7c1658ab905a22aa40e189dd07d218ec1f6802d006602ac0538ae10d0608c411786fd04fa0ad4704415f887e08bc118865d1bb505760b1815f0382026456a8153037e2a1c1ce81c512be13340ae86070b9a064408183a707ca02cc3f683c3123634621f2c1c3038227740e2895f006600bc69e43c38382026456a84cd06f21eac0df8a87073a070c4ee863707d206d43fa83d3066e1d6c3cf43a78efa06fc0e081530322026454381c512be18a431d807b030e01fc76c8ae9074e009c26243a78132) (q (ReplayFast.packedGroup 6 0x76223dc0150ff911e623c847a8ffb0bdc28d87fc9c07094c11c47fd88c21ff26ffc51b232137ee14c89929bef10bc57a4def8a864f9a6f3c2990479373e3e184d29b8316cc34b4dbf87b20a0a6dec29319f136ce2d984549b6305640754da78e0a4a6263cc01308d6056c63c84009b430a442004955872e1dea47ec49711f9248649085a90b3e25526cdc2991da5365e38292c09b1b205c0a2492188ae248422a4d8b87660ae26b5c2571661357610281e69aa716349b54d3f8e0a4bb269dd2cb0c864b2269ccaa3247534de22f8d318026146c6bf4d2d89264f22691c705259d34663a289c70e75341628d8ea899ef124c9b34cf58c4606ca676c4931325331e21389c0997b331c3238cbc998f4c0c322925098fb31f44e04cbd8c86493a659c8a11d891ff69ca87fd080132c600784271a7932968f38647240d325612a823a9687061c5a14c799a0a019a63bd2ed0c864b92629c00d04a24d22627c4891965308e10184169833080c69f8cf88ff30bdc3fc4bff88d635fa5fdc705220d2ede12b9344976705ec1c58395048d2e7e32385b3049a0d8c22a826728052da62888b6896ef144428791ba96df144428791b896db0b9c37f48f5909223d25b5c46b16a92b762878adc96d3143c8cb4b658e0646a25b0d3f9081122ee45d811c96bb11646c14b59845e07625a8c703241d2d1e24d829b13252d1600a8d96968714c407d4b41802a004c8ba4b3f884e2cf637082050cde313c0f3453d8ea614f259dd2db0e064b7a59ac49b05322fea596c5b308ad2b262148ac89657002469e4b2988b234f2593c42711262224590c4090a4e064258fc25316371f144288bf0960b126c6864afd84a62fc2579c7470ce12bc625b82b10db92bbe1018831107a2bb60e586c319f12ba610f8ae185fe076256cc70525c92b5e38291d695ab1c148d24ad18e0a482a29ec53d0fa92b3e38290a895931e7457c4ac3884e420a55dd23d040a488a55cc703248d2ac692a851b22f52aae38190ac955310bc10486e491af235c34f4aa38e0a490a54fd14f152b1c148ab4a8d8e0a4932545c005085226324eac4290a222752543c42908112a1628d930e95071c1485b42918522221253ec3511e9529ee213879d032129e6214885294ef0b7c1b64a6b8c7e2ffca384a538a5e103251fcc6f046d104e13884128c23184436e4a359bde22124fcc511084e004c4eac3ff2926270234cc42727164d74461937503221a6433749c18a5e102a4dec52d081926ce2b6852493531884315854c933701c403a85e302fd11ee23d836e92cb17f48bb495f82d603924aac5e706de129422949238c5a176c31c4921895a179a03bc071176e01da48cc38f0505245e182839101c9241e21389108eff11dc3bf9328920b094c9a44903868615c49fd482187220e3c41083e107220e3c064807091f315b429448f7870e0c12479c38f070e091a478c4e908f9235e465882e914f030403a487f82ee09b4038487188be219e2148d3c90af18cc423c47d0c7120ae0a5881a904301dc2748070903f0eb41b645e788e2179a40ec42908151f363e6807490370e2c0bf47778eee0e343ca47eb88ae35d43f547f78c5a18cc29447f38c7e1b5435187788fe332f458f80f114691fb62ff81ac8f731ee459480ef147d1f2e19e812e8f7303d407989ec8f6b01cc1ca80748f5f28f40788b268f3f14143cf850887cb006c1f247ad876e06ca3d5c1c30382038a3d3c2df01911da63b491568f3f174c294479b83f607e23c8c07705ca01ca3c7c15900ed1e261558aac8f0b09fc13b836c8eff17f434389bd09c613123b4c2f722411d3e31f873c8e871cac2914739852a33e239bc35126451cc614a9144815f02bc12e472b8ba6176c22a471b8aea1d5a33cc63f0cf21b52373c42708151b46253847108a514e629c85048d87092c5ec46818b5a1b4c331c63d08ad197e3a387d48cbb4f9c2f58c190fa9186e2c693848c230a3467c460fa29a117c8a94609838607040758e448c0f18fc36a86770e7917b63a9873a8b9b1a5c2e684548bd709b44e045e788ea0dba2e8c2df00e1173623a8dac8b874fec9fe856b8ae2107a28ec4211a79133e13182a30489067e0dd819e899b002462944a18f5223e21f8c7af12050c9e0db83f0814f0c9c053449d9aa638c224ac0151961116e1d78b9e8327192c0c94417801a366a207c33b19290fbe0018b6087cb009432f422d8ba233b2115c22d07ce08aa1e4c26b10550f1619e877e8787095411c43bd8c8a25921d3c2ab14d5054e3238152866f0e546c6431f8c8e329218ac34b0e850bce2b787b485ab13bc3b442cd8bca229a15ac72b0ce108de004842f07fd07b627180c683271bb43444191884e120a0c7c49b053633c20c6c3d907ce0c720b1c531081505863ca862b0ebd057e16d82b882bb06ec197944682a709f40ee413b859a1ba2081c2dd076607b415c40ab803a21da053c3a90abe03cc39881e502360c544338806813350343cc404f837e07040a98103014e054c04c80ab027606fc0e181c1027a272c19b856b038a252c3d6804f0d2606d43b985eb073e057454685c306f21e3c48b8919118e105426a84db05a229fc54486ad063d0576055839f013217ac3b980a702a604ec0df81c3038204f44e58337038a252c3d6804f0d2618dc0da863b02ba170453f86a90d66) (ReplayFast.packedGroup 6 0xf1c0dd81b9036a06f40168929125e051c1c583f3103e0cfc19d8933128a24b40e4825b10b2216c2c98915041e22a4332894712861794354807503010a860dd81b9037a0b7c15089290c2b051c166c019035509761e28f61037606f40db892b059a1a6c81a825d0d2606ec1e281b9036e272c1c581bd12563d840da83f3103e0cfc19d89ed13fa279c3be89e9047e09ac4f586150ea219a4332820313e227ec43286ab004227747aa4751837606dc4fe89ed0d26186430983cb0f9e27fc4ee88a9115e1d423e7c1bb037206dc4e585e5030222c43ca4615837606dc4fe89ed0d26187430983cf079600b4434820f1082164c30a88ed11521f3c4ff86ab13f521a60dd81b713fa19944fd86ab13ba3caa3bec1bb036e06f449583cf07960f1c01681c904b621642c9877d041d097634981bb078a06e40db89cb071606f44958f61079e0f2c1e381b5061e00b402a80b7017e01a444083f3103e27a4146833b13da0c7c12e89e710b207242c98e4d041607ac9f680848d3706ec1e281b9036e272c166838b207206ec1e281b7059a06f449589ff10d21a6c4f984e90032005c00d818d018d1a6e1e282cd036e06ec4ff88690372272c1c581bd125606d434d89e905ca0fcc40f833f13ba40942358e3c8d370f1416681b7037627fc0dc89cb071606f44958f61036a092c34d824505be0fcc40f833f13ba4092434c1bb037206dc4e5838b037a24ac0da80bf00d601a41f9881f13e627a419d89ed03b21a6c4f381c91e411df63348767808627c2166c1bd078a06dc0dd892b036a3d840dc89cb206e27bc50082cd1386091c5f98395067e0ce419d89fd13da279c3be9017036e06ec19f83390ecd1df60dd81b9036e272c1ca869313de184c1e383c10ec240ec4ff877d1152363c486813510d140ee0dd81b9036e272c1ca86930c3a0f3c1e383c10bca1aac0c089fb026a1994375901d06a90b360dd81b7078a28040da8f610372272c0de892b206e27bc1238bf3072a0cfc19c82cd0ef640e62f28798859b06ec0dc81b713960b343b3c9ff13ba1d9a1e2cf61078a40de1d983ad04911d9e3b39038a06b0b9416f824497e7092412382df072a0db21e2c01b078a047c5f9503380360c721e2c33d20620ed41e280ff0c4606cc010831ca0630cf48188577025f0064097500f89de403a818c1bd036e40c401f8976a063041c2828e9aa05f00fc4a54ea5820e05f42ec85029d373a9474d851b20153a9628785111d492f7e130821b03b9278e1c5940681ef2f7c07b49dd837606dca0c89ec8ecb06ec0dc89dd13c61d944f2502d802a109c7b9486385a6216c347825d052a218a40fc339103d40ae14a81e68fb71f6c443803d07fe044c814c50b01cd37de6c3820528de37da813c0e301ce177c0c047f18c9e19023dcc7b90fe1400e0038201278d3f161578fc48e571cac80150238d5a3a9a80ec68f10d53af680e8ebd2309407628d8511250d40461b99010a03317940c050178bca1e52809c2cd0bca22040c05011865a1302807c2ed018d4036130829f0489125600987d70402125401e500987660b841b6500580e6138c047863881af045400280d68cc7198c22a50038ada1faa7ffc42b1ee53fee23084489fef0ec41b34ff186ce0ec40a84fed85260a649424dff8a1e37fa2bdc2db0af53fa6149829b252d1b0e1008b530d86079a7f2c25116353f6e2588b2c874705ac03b419f8746067a250c5f109412dae0078b6a93ab004c4ea43f1837a0fc2193c7a9064d064e32181928af7055c1db82c08ad715ec2b540b18fea02c2219c4330b153f5e0b5814e9fa70d0c1824fcf8b66243a610cc210dad3f16151836c9f7f0a341244fb9885e08245a54fb580ba00ea7d7c4eb1d4d3e9e9fd862b03013d1e7a38f4c9f47109c97348b9a88a22e42044f4da67e4cb42048f4d03cd2c862138aef2796221c5904f9f88c235fa7cbc31319553e3e0c3829b16c121a643483549f0f15b43a04f8383be07841098c7081ef06dc0dd80f69e373c6c8844f6d8e163db27bfc00f0f8d1dfe3bf869695db4ef45764f7b84de0d5c1234f77a6fa1eea7b6c70525f53d5e2718f5385d203227a7c6ed0d153d360fd8f689bef004c6fb4f478dbe1b2279ec7c327253cd63e18caa9e673be4a02836c9e5f11848784f298bae1ad20a2c18702893c8e22a804f08e60dba78fc821060d3c6e0fd81529e2f116435c4f0ba4ee1c2493648d791ae072a783c24b051a3062576c20315d93bee0c38efb0f8136360c38d8d0f813c0640889269dff003c3e24efb900603ea77cc26717513ba638592469db30a543e2883d10a23b62772d12f241a0c4c9c94af5802610bc1028237160e2bd2770c00f17fd3b7614a8ed984722fac0f34ecd84d20782764d20f0e06482a75dd2e70e024b9275bd15b0e06455a759c5e1090d303e60782691a4d3aa639585009d0b4a9438092a29cff39fc380870725f539fe97e870325f139f696e870125b539e638093129ceb49e438392769ce34bd4735c70125e5399e97a870725ed39869688e598e024b3a72ad2d30e064b3a728d3c52645392e6cb92b89c93117c9b04e438e121c1497c4e418e0a49d271fcbc5111138ee1018dce9c6b0a6c0444e33870e0c1a715c7010a864bba710c2931325386e0048e0a9c2b49d4708c70124ed382e2178d3c9c0b1c048ac47fd860e))) (q (ReplayFast.packedGroup 6 0x258207bc04301ee041c1da80ff0c0a06ca083c1b900a206dc02181bd205d03de0218051037206f40db80f7007e252c086895c81ef010c02880bd046606e40de81b7003a006c023803f1296255c4ac8071076a10140af8e6312a20216149801b1e7d010e0dd8051037206dc4e58017076a006405e810d13b606cc3128605010a06f449480bf13b208cc02182cd13a1010e0dd81b9037a24a400d801d0086275c2028e63016f0a4c79f4085837206ec4ec89e5037a24a480780c711fe277c17482df139e1b0436d8e3704a20954792901f00d3191c0ee4051816e02140348051076a02f411981bb037a006c00c8017036606ac3128147063a0f9c6c580c7126224bc11a8934816f01a402883b5017a08cc1ca80b701b9036e31f86b4816f0f9c2078280810b01441da833d01fe40ca034c01b003206340288019076a005c0d5816b0366188c3e58171028e04d430285ff021a006c05e82330c260f0430681bb037a362ca278339067601a44a0893b126a252449887730d8e08d43d1892f123e01bc45b8939088a165a034c01d037601a4035804303b2114406d8085145628b45188a33016e28a206dc1bb144628745108a1b143202de22284051f8102160dd8235149a282451b8a51149e07240b64051817a08cc0dd81b5037a06dc02880db125602140b88069016e02fc4f4801b1b1627ac11a89ef103e01040db81bb13da27a44f381d904b902160de81b70376036c49580bd046602140e380f713d20e54413869302f206ec0db80db037a010449540f7837a06dc0dd80db125601041258085017a08cc20781bd036e06ec06d892b036a07641c8812f003627ac11a89ef07e600640c64085836e06ec06d80bd046603dc0bd89e9010a0e2c1c889ef13da08d44f5817d020e279a0bec103003e2362042c0bd01b606dc0dd823301ee05ec4f48085037a24ac0da826507e6207c0be4265817a036c0db81bb046603dc0bd89e9010a06f449581b513de08d44f5812f067205f619d89ed13ce07240bcc767036e06ec4f381bd125600b40bc89fb002e403a0bdc395050105b62028f1281ef0f641f380dd8036346a06dc03f02da40c406e80db023e01440b581bd036e0c3c4b6897712fe1c7c71e8ecf001e03da0b6c047037a06dc01f817b12d240c406e897701b601440b6816f02d602f4119897102fa01140d8c1df0d5e1e620bec2850d660fd44b9417ba06200fc08f833d02f60eb4819417b849606f481881b701b625b408f805102da05ac19e80bd036a00b44b7823512d6402446c897d12ce07640e4808502f2011c4b84179879e0f2c33382d711ea083a097c3b314ed041e0e48f0c80a3005c028408584a6095470b405184ca00fc13281bd036e05e4028810702f605f44bc83990722177c2ec897f12da25dc752897b0e3e13d4805405182f206f40db812f12d2099405e8233061e047c06d80dd010a040c4b5823512de0e2c0c080510bc625ca042c1b7037a25b44b481bb0372259c0ec81c91db639347568d7910024fac40a8085046a04fa0bcc1bd036e04bc4b48265017a06ec1878179023e036c4b6801b008a259c0ec81c91db639347568f03052607ac41d8d7882f306f40db817912e6178c0978969017a08cc4cd881b07aa0f844b78235059a25aa028c1bd036e25dc02882fa82f304bc22c8074825f099419e80bd072a21cc0d882db066e18ac0bc812e866f06f40db897302fe03744bb804705f70fd44b842db846606f40db817b1b1e060406680db01ba25ec2f2896d12ee25fc16d940712dd0b6e38f861307960f1c3b6878d1226504c17d4265837606f40db892b04ca06c61ca8069036218b40c04265837a06dc0dd892b017a08cc4f4826513de08d44f583b305be0b3600d82b884cb02f411989e284bb072472682931e0506c603488fe817b005c0d883c5017a099412e83b51ec20a840dd81b90c4217fc302815513b2115c1b183570f2e1d947408ffd092600747ef41b18d36097205ec35505b609741da83c51ec206d41668337071605ec0c090270c42207c05e81b0859b09741aa82db016e0b321aac2db04ba3d840a3833700d2091a19bc3b504920b7c0488665018d0b6e12e83b51ec20b6c00c80170356051c12342db84ba0ed41e28f61037606d40de8395066e098c1b68019002e0cfc0d5894502920b6c4a04337872a09741e28d910036005c00c81bb037a25041da82db128a0cfc18e42db876a0f1c1e0860d037606f408681ab127e04d40a38949126a1dcc39383550e3a1e82132c25d076a0f147b083c7078218340dd81b5037a09944e18249048e0b6c137836d067e0ce43a88d910c2a24d44a08019066e006c00b9027058204d435f89490ee60d543d1871d90de249a19bcd91037606f44a0894512660cdc0c1893908aa18842ef81b3127a026c38e893b088a3fca3a8c3b5037606e40de89290c2b024430a46658c4a0a8600c81b284cb3d8412e83c5037606e40da81bd054209bc1388265103e1d4433289288ea3051c5d9918b01cd1a6e00b82cc8ccb09741da8f61054209c400b8615803223fc31281b285433d84349825d076a0f141e783cb078e06ec0dc81b5005a09141508665012218544e782cd1ef6207c1b689d3067e0cec4f089cd0392096c42c8593041e19a402189d6859b0ed4166461581220ed430a46658d260f1430983cf0796) (q (ReplayFast.packedGroup 6 0x2d5480a433780360fa40e283e307da0f6c0e18e911d1a34f43e28421107a014c00b81fb03a2182417dc29303cd07b6009800f1c19043e08781c50382070c3d580e51202142c6838052821f222400d824b002e3d8c0878f7f1c39043e442933b17e23972083c24b08b218dc0e281c10c760f6c0e1810704fa359c08781ed002e057c106844d05f616b419b87ab01ca007448081d70a16014c3208421086e192c32683f9110a4cec68f82391cce39d414d8e5c866f359c2d785ad09e6005c1ed83e306d616041f483ed00320cdc7ba8e931dc63e1472b8eb500261f146c688db1a510cde19b80130f8a214419d8edf02023d7219dc33b17e23a0a19dc1011636350219bc3e9037e0f8c1f683db1c8a3a347558e871d120a4c1a8818716250bee6b380170c6e18a416d8019003a153419d82fb066e0d540098b2d19d50bee1f483e307da0f6c749801305f50d561f481bf07c60fb41ed8337002639147468e871d123a5c149852f030e2c6219dcf6f1d3a004c19d41ed820e043c13e824b08b206fc0e083e307b607b41aa83b3009e0efc1ee8364877f013c1f183db06cd0ece13e824b1ace16b42d78d1f041e0e567738a7d1f790d5622c81c103860394285835487233ec43818fbc86ab378c0048d7e83db07b416d820f05f60cee19b8f49163639b219bc7c70f7a222499d88cd07d20f8c1f683db1c8a2fc474642fb87d20f8c1f683db1ede3a4c16bc5111afd07b66b381c5037e008c16b84b7013a0a3400f82db041e1f14428823903da3dba16dc637038218c40e1852301c90b5e6b383ed07b60aec67f820c83db0fa41f183ed07b63d9c6ee8eb513aa3a4a087c02103da1c64083810f03da041c38c801b08b200a4166864103ae1eac1078d3c83db00a4083801b03da19140eb87ab08b2083c69e82cd995237c42148fcc841f00240098dca83db18ec083827d03da4ffc81141ed8c7618dc00d84390c524ffc26282cd0c8219440f682d71cde37c47e6849b0852083a16bc63b0c6e10e465486e11392321c3638d64859b18ec31484c50c6e10e40e281bf1faa37e473b842904bb2c541078995010625c2107c1c5037e27120f6c63b0c52131431b84391ce637d47e890210852126c4e4410783da11641f183ed050611dc35886ad020d07b612584590c5218ec318844308fa11fc13e82710d621ab40f6941f041e3c2478a802104ba393c25f849317720a3432b86d8850b16041a7804e841f507c00a84430c5218ec32086510cae12f45d68d51004a32d4142820f1afe34f428782cc850b360c282420fa00e3dbc1dd8e6c841b18dc31481bf07c618ec1ed804f0b4a0d920f6c6310c76110c23f847d0d5a09c413e824b08b20f6c0f6820f02be083424482851e0a3c241df8e4e850b092c00a844711324e2c9ae81cf08021c5c7d8420d8cea1b6432a8bad050a005410682db04760d3c027858108924d8444c938b26ba073c16b83fc85b70054428884b110e4e2c1fe8401039e0b5e38b82cd99524052142cf051e12393c20c8f14841f18c431d844308fe11f4138827d049611640e281bf041e005c04e828d00460a147848dd7047200249e24285802a3b4c106420f88b218ec318844308fa11fc13e827103da12ec2448459002e083c6eb8f1504cb10a49df420f8912116400a867a83db110c31481c5037e18ec1f683db057607b404e8023097907b6221824b07d20fb412e81ed044e083a12ecf091e4e0eec727420f8c5218ec22184c307da0f6c15d83e907c6083c7bc8ddd1e6e395c24b829b04022e32107c20f077637e47a88b5327522fc2107ce771b8e394c14a8c7b16a508361f483e307da0f6c6ee8f371a2234aa0f6c24b0c5218ec1ed8019003a005c5d6815f097e19d40d5c1ab1faa39941dd8f6683570fa40df83e307da0f6c0e1817d1ef23cdc72b8eb5092e0a6c5f08a2d01e22c5a0bec1791cee394c0bdc29509222ee20bcc49307762ee41498f50820f092c78c8f6b020e005400d80171e8a2c6c73441079e32041ca0f8deb0c6e18ec21c8fc308521b940fd820918a23f9a083cdeb1e320fa41f682271e8a34ac210842f08523f9c0838fc282e304a4073416d8bca060a097c575175504362139498820f193c34540ff8aee044207bc75d0f6602f62ba8504816f126c36540938ae215dc2824085842e5152028c35123cd01363228d16809715b42ee836e808f0e4c3ca4043802e010a022c4050945010e0218051017a18741e781b9037a06dc01680f7008a252c026804b201e29c45448667008e2a040f6809305ca29d453980850b2623b443e86eb053209547034085879e0f2c106820f052609447034047836e06e454786670c3a0f3c1e0860d0d82021437488e912361c1c9f24045808601440dc81bd008a011a042c61d079e0f0430686c10dd2329c3d14045808600fc022804301fe0ed40d9810d0c0a007407b8051017a08cc30e8619079e0f2c0dc81bd005a25744ac84051c4e398c7e58431112e212405b894d010a083c00d895104a2057c4a740b79cc6014405e8233037206f40818219016e2542022c043008a010c02881b9037a041c023c03f008e255a083c10d008603fc1da81b30c0a007431280f700a202f40dc81bd020e253454e8a9b018e101416f8e63010a2a4a083c661008603dc02881b9037a199c3348107201e0c544b14107807e) (ReplayFast.packedGroup 6 0x10e421489a7159a016453e44518032378a083cd27020e2322226c3e307b616b402783cf06c910fe31b83e90c760fb421f822f133d0f2e27f8110878f06fc0e081508783001c100934c866f07040e180e4863707ec02942bb8a0a14ac488428988c234c2051c4630526028a140cff51a623a620d5c1c5037e06ac140828900c225a4041898a851307140df81c112a2020c4a54281837e070402e807f00b629ca0d5c28100b606aa140c1c503822644030895883eb370c2148e2880af015c0fa865b079509760df81c304ba29044f880f514b5097612e8cfd01e22cba12ec0f301de2d3a0fac0570042015c0128057005207d438c83ca83eb0f6c1f483210502015c00d820d1f1607d472e420d842e19440fc41f59bc63e8431b86290c76100c21584bf087e09720bec3131f6d05e622c8af6826f2fc49978caa80af015c00f8f3b05123e2c02b8017051205e431b862907d218ec1f683db0796192c329822f087e1d7419185531f6e3ae40e18531062629245d38cfd1a2600dc3348df080af015c734817d1e8a0a4c125823900ae39a40be8f4505260a247e183db02be07140df81c3109a4cfc9968cab03ce0c3c0fd81371bd600ac088852b081600dc01a8930826f07140df81c300a6108400c840b1d7e03cc07a89ea80af0a0414483db02be18a431d84bf02fa015c72e405f837e07040a8833680af092c0e281bf038204dc2498f4117e20a4c428889f00ae25ac4a8805f0892160409c81511dd5017e1258459119238a402f8b1a80af2fc4428889f0526124c0df81c100fe29d402b844908b2016c4648e2880af160458d8057041a38a209bc24b026e06ac0fa936d1772111c18d837707360a4c147889b113a3d0499f82bb00ae1ef215dc1bf0386233c2048db7038a06fc0da81c3084200cc26c8dd9016a014c3fa81d107a60cbc59241f58356070c0df88cf04961164464805b1c3a38a45f88293109a4cfc99681f4835706fc0e08ab500fa2a0209bc24b038a06fc0e0899912ea2564149813708b223242308e1c826f06fc0e0936d069e04dc0a78ede82fb0a24314863b097e0f6c0af817907d207140df81c107c60fb40e18f6b1e6e3d9c72b8493035625d449d817d00e611646c48be1088e108429580f111363ad49968111061e07a40fd803700a637720bec1c5037e0f8c1f682871c3e05f42308996835706ac24981bf03820f8c1f681c3119e01f454082bb050e387c02d817d16ad0aee24981c50382070c03984591b122f8422384210066226c6ee932d00a600640fd8eb501e607a20d5c493038a06fc0e081c3145a266458b81ab00e611646c48be1006603c46ee80191d6906ae0e2899903822ad41f183ed050e387c02d8c8d02fb1ab436d417985120a04125862907d207140e083e30c760fb41ed84bd057635440bc827d02fa3dac7bc8f371cae387c1e0829b156a266402d81aa82fb0a040bc827d0c5218ec14484bd1aa20fb41ed82bb049607140e0844d02fa0f1c7ea8f511cee38e4249829308a10f1e0be83ed07b60aec0e281c107820f1c7298e09052a114655a805b13310f1e1f683db057607140e081c3078e08e455a8a2d1332213402d933f265a387471481f583ce07d4657444d8c5218ec25e844d1fdd05e6314863b051212f46a883ed07b60aec12581c503820f8c143807308b205e40d5417d82fa39941dd8fd483570fb41ed82bb0c5218ec25e83e9038a0f8c0e18f6b1ef23cdc7b38e57078206ac14d8d89003228b44cc80331bb905e62288fd51fde05e473b44518c5218ec25e844d077605f4732444d838a06fc0e18fc31e8a39a424d829b163628b44cc8b17191200bc0778deb00323afa144c2891f5619541e544319abe39b2144c2890833008c72e43cf837e07041f183db11190a26144865907970a041f183ed1bb6359c14342898c761afc14083ed004e0a2437e8ea70c9e376a144c3db0c521afc1e3863b00f6130c1f682bb0c6e0fa40df81c306460a245168b17193a319c0778ed50e521d6c64c43c787d20f8c1f683db078d0a261f483db064607140df849711c63fe41448c6c878f0a6414d8f36878b3b443808ed48783124424b8e64877f31a411c4281821e0fb41f188c905010ece73d851b1c890e561498c1886d737f43808e00867718a40df81c10c6205440a783630b69043e087863b0c623014125845906760fa41f183551e5a34c474583050f550d5600a81c5038634f4000842127162e44029433b821e18ec3188c050496116419d8de300520024787934b16a63cea19dcde3001234f42148f8a866f013c1f183db06c907b601b893c821f043c1f683e3020e0a0414386b103da0cdc010802906760b3431b863b0882376c01081f704ba397219dc6290c764ffc262433788b2041c08783371656370c0078d3c84bb07140df825c866f0f8c1f68107050e1ac414083e903da043c11781df08b2127400783e903820f8c0e18307041f360c07241ed820e0f8c1f682870d661ab4087828104960cec0e887ab0c6218ec23f820f07c60f6c2a581ec841f18dc3188529041e141c2d685af066d0cee31b83e90c76376c327864d0872342a19bc3951ec507b631b8629037e07041f1863b0c620f6c1b38f23029e16e2087c10708b2043c31b86310a5207b41f683e305020cdc28e81c50386014c00e82231afe1f1c28d88891fb2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a7a09fc057005e043c15d85070b0216b400b901b1cde05141a78351048e3dc203ecb29005d015e01786310c760b6423f404f85761f0440b813e805f00bc00788c91c4500be1c882bb07c60f6c02b8db3031200bc03e818b036a0d940278581066a056c16d8e94836b11341c8418b8722015c6d98ee680fb0e4402b86d308a612240c58e6d00463f1c3e38893081210a403e418b88320aec0c5852f1f15062e02b8453091234347c5402f8722015c6d9845508a600bc2c085ad091210c415d805b07b60f8c1f483ed1dda08cc42741898722015c16c83e907c60fb41ed84550b5a062a02dcd8d13260d3c7df405780b6015c0c482d91c25062e6b08e2c8313015c1c881c50382152c0df81c10315015e1c881bf0382015c0c4818b87ba0cea0c4c05b1dcd015e02d83e307b606d43e388a100ae3bbc24e844880af06d41c880571b063f2202bc2db00b60e4431b863100ae118477785291fea3f243828fe280af016c02b8e951a623bf401783ce80fb005c6f6405780b60e440c582271d12062474c80571d221f1c450807c844f062c69887c71142089c02b8f7d050201f622384490912160403e804f051a0d3c1e342278722016c6988efd031306fc0e0884280b714943de8815031200bc113828508c20bc402d818b9c8a34c473d405b88c20aec7bf8889114206fc0e08187031629fc02d815b04d63a8c6a98f5f1d390a1615d8e991cd2056c09fc187027e0a1419a42f19efe22241788e4f07663652178c2bb037e07040c3818b14fe2cc40ad8dcb06aa3a2a113c5251f2611840e081c3041d081e4808052831707140df81c1031629fc02c8972831707140df81c100c201744a5418980ae14940c4818b0c6e18c429481c503823a647fa828102b6146c113895a83173dfc450813507c60f6c24e8ffa83130cdc02b85251efe22242858ee10312062c6ca81b588c23e4a0c5c6611afe118478c8feb197a376c22881dc83133b8402b8f7f111206247cf8f191fd63f9c32383ff147e109c0ee8deb1f86006c0cb418980ae0aec77f88311efe22240da8d9507fe118423384691ed636e47fa8fe704a2314c20b842d00b60bd41788207031606242a2454b80ae01e4711452585b2388a25dc6591bb512762c08365009d114633986b880b707140df81c1161229cc02d8968887f10a47b9443985320f1e9e2823c878b4eac5f84335830e38ba191c85111b634a411d43038556091216cc1d1119109760069348844f017455341d1821e349a0cfc42f08d62caa034c26b00d1065e1f483ed032d00be00b8023005d05f63e28aee805f378c0e2802100be0fa40e083e30c760fb41ed8f8b02fa074412e8eb1044e08bc76183350856081476586fd130e2a5c5e386e11d8e00bc75793db04d6383c02c8b7c805f378c7c583ed07b60fa402f83e304ba089c761842b038a05f40e881bf004208bc7588205130e18ec19a86fd178e0b640e18a0b005e2bfc7658db500f62bbc9e5831d0816102421f85f30d8a067c801837b1831089e02f81c5037e008412e8eb11b6a05f40e88f8b1bc601ec1f483e30c7618c41f681c30c9a0c0c0cc940d1a42089c768809908523b1c4c38a0b15fe2e845e5878b078e351419186fb078a2f1c2f982d9033d0f1e02f8ec70c7618c475f847d08be2ef212ecf8b1bc610a412e43c5838a070c4d88a5b00622f0a19ac63b07da0ac412293ef0ca61b5c35386fe84bb0744181825d064714ac6f18f8b0816224c00487c68607008402f83e907b60c720e8c6370c7610e20becde31f16008402f86370c52154c0e8883d06060c8c0be8f3a86470c0c01083e907b6017c1918fb7038a070c29889a114923cec01881e88607017c1e241d183a2378a15dc05f1d71074600487c48273332401d405f8032378c09c8e95000a009c7c5842900be06ae285856280bf017c0138f8b0032378c21481391d2a001415d405f804e18ec00c863708723e2c6f1842902723a5402f83e9038a07041f1863103863e6c292851115be26bc52c80cf0062333c5e0830303a24f6c61780591c4504e619a80191bc6009c02f81390c520f8c31d83db00120f1c2d785ad03561eec1b4830f265a0924123828d021e07ac2288452878f009c7c580191bc610a4004813907c60f6c02783c708ae0da42448adb0a56141c2858d7688a33cec01082ab098906ae0df81c10386044427f80e48273114402f81391c4607140e080271f1601cc22c8f93003e39742498d27088e22649c593db1e1e092c5a981aa827312ec09c85811f2618a40e281bf0c76070c03d80271f1612fc249849d0896044444d830f004a006499f932d1e76378c0f480a10a9610220d5c0251e7504e61e38ee71f2618a431d80271f16007c72e84bf092604e40508450827307140df81c112b225d409c89ba820f2e244c180331409017e083805e80fb07140df81c10356265c03e8c0900b22aca03ec07d01022d5a2a5c0371275147600987c6820f0f3c083449d8a56009c67b8f8a879f0f3c19a4107820e0cd66a78f9a820f0f8c1ed83651dce3d8c2c080271f16041c711849d00ae0cd225dc01f1cb9128e55089cf01a62a9a19acf931c4606fc0e0863b0c6211fc0078461066a1124128825511323c3c7d2935d1bb6191c5aa86b91f4219cc0ee449d804e3e2c7738637038a070431d85ad1f7a0d4400780191bc6) (ReplayFast.packedGroup 6 0x99c80688f5036a0c6410688ec91eb196c109831703f123b632d81b511c70c6458641ef83de238c134824491c7002484641ef801207bc134908c83df002424288cf11c642541468029004207bc847905902a60764213909705fe20844749099054a0acc0da48e9893622e2471d00d054e0aa403b8177036a07bc57048cd84d2233412248cf8026002483248cd849a17ac4cd808d05be01dc064862d02fd2326323932908ee09f462184b7087a1ae245bc013001e00248204321a8420c82459c49b1bf522be382929e915318cca1648798a861e7a2f7cebd0402179a2afc2cf06f60f4a194c38b0296406208cc32901e604621b7c38706dd14ce2f7855f0376132c2028879116614ca44bc5fd09ba06fa446c5790eb5086616e83e707b2086243ec645281d21ce2ba8f8690df15d43ea486987aa0f8415c48658ca61b5a427c46b04aa1a82424c0131319210e28385050b3214dc0df45398a3e14e2420c6030fa120ee0ab815107162dd2413ccf30a93126c2a4481f892e1184223403b8076079a40dc31706320b32378d47118021bc4760481996e600bc1224815849a3c1c4584801903a524c57c47eb922e039a3e7c15101ea05523e5c16b05fa006c3a847bf8a563c441ff47ab8b0237123b6c247048a0d741ab876c8f170f841f383048f0b0d8c6be478188be36223bed3cb110e102429383fc8ee716cc5eb43c98b5e0f24284476d853e06d23b3c59d1ad11d9698f80e48ea3240c07243c98b5e0f24283472b884e268c5b547298ae2039201dc08100751c9e0b590048e3b16b428343eb87d61f02084c10916cd011626580448e33404c18546af80660ca42b4811a898717f426144a386d20c2c1d7824480b3128c357806100b22672251c4a312a6017455f4555875a06d21e8c38d03690f3699083cd07a2155408e4287871206d41af82868e2f0c2c1b483af11011ba62fa84cb118d1a0e1758683167119fe33f8ac68dab1a8c32046b18cee1a8c37f46af81aa28540688c1681ab03540678a1e8b8b17143578ae50b7e2b9a357c5c10b8e2baa2e2c5cb0b9e17146b943b1869615f49fd40f5876206ca078c5db09ca06fa065c4e9019503be35780ef142203d450340ef81de03c45d346af9606279c0798afa808b17bc022458f865e163a353c0f102351a6e2a085088d0344fc7f692628cf70e1c1d781b48ceb1bb436a4669839a0ffc17790288ccf098410781d88ccb16cc1b187808cc7124414a93c28cbb002400790428c7b192c3218f4e89bf15e426f81be8c770c4c8554637a48a1c049214631a1521c04855452da39614b48e7462995760804104926e8c3b42ac38490a08c33109c84e4615958641fa309c60d213a109c851460d885e2c42304c427255112ae25581be8be708040038f768bcf367c929851b22f116e62cf84548b4b1c148ce4597802a4d1a0a1c8511032050a2c8d19f05ee4b922c7c0d30239162e5bb91b48a971bb435a45258e0a49b224ec25325e111fe23092ca88f30d141824469840a3752233c3e107ce0c1a22dc00b02b60cd2228c15107160d9a226c5e5073205fa219d07d21520bdc8324431869e1e0c856442d8a0a259428444198f7e08ea1f6c3df0682409a1f4d3bb03cd0f8e368859f037d0f6e10284cc879f002453c402f805e3f12025c02f00950f26017872a876700bc3f54391805e198a1b7c02f103d0db6017843286d700bc7c14355805e3cca19dc02f08f10cde017892085e300bc34042e3805e179a16dc02f0cb90b660178784859b00bc63842bb805e30e213dc02f04f50ab601783c8850b00bc1564281805e3092113c02f0c79086601782e2841f00bc5e441f5805e2ed20e8c02f08b507160178590838700bc2c741c1805e162a0dfc02f06dd06d6017836c832f109c9e040cb80da032a0c5c6530db906263e38893080d05161bd8414827f196439d410f8a863bc203ec493088d017e327940c80af125c223404f913e3b12017c057005e06fc0e081510b660e42017c057005e017c03e8477009e193c6a5404f80be007415d810f00ae017c011804f1cde00bc03e84771c62061c31b81c5037e18ec0e184411be202844b8892b006e259c0148196809f043c02b802f00fa11dc02f802308b2386c00e8dc31b8e003c02788fb00be007401784591c36015c03e84770382070c6e1800f041d043e02f810f003a374a087c05f005e116470d8ef50c9e015c0c5807d8c6218ec01781d1090d017e017810f0c7618c402f8d27090d017e7c58057005e11dc15d8ee7021e116402f86370c5207140df81c3027e05143e387bb0f8a224c444932d1062062403e81b50aa601340fa842100a607ec10c8017044e14c49a78f051ca60d540c3804f00b225e2113c02f021e3cc47ac841703ce2f647c041f5857600bc22c848302c63cc203ecee700ae00bc23b813f028a07d403e842906d507d6773813f036b015c326802f031711dc6a5418980ae00bc23b813f028a11640c481f51a79062602b802f08ee04fc0a287c510621f1c4448145005e043c22c83e9038a07041f183ed07b6070c026941709063654210850b00a607ec0728017039a38347048dbb009d0516017810f002a003c0048e19009a370a09fc057005e11dc09f800f1c4504fe01784590f8e22245aa8d3d0f7a205401784590382070c1668d7f0a1604fc800851101ca)) (q (ReplayFast.packedGroup 6 0xcb41bd81c904be217442c885b282601ec6ab80d305f101ee0dd87a90f6e0ea46428c81190615942e384c90bea231a02ec32d1452286452e8a5714aa0b241d4837b03921ea402e893705aa10f402a807b04be2154a18885f288e0a742348f1c80bb1324164832d037a020402e80b10abd06be02c892c82c30cb401880d3136e26544c787a907520dec0e4942481ef0cb45318a1b14560ea42af40d18f520ea419240a580b224b402c81070e36035407780a502c2046437f86fd1ae21aa435586bf0d9e1d5c31586230ade06bc1148bd117d2283c5c78b9b17ba2e045f284d10f520ea42f882c7065e10141bd84150942034449388ab174a24c43d1849f067e1d8422180f70b6908a6083871b035e058408c83f517322e2c5068bcf16fe2f6c5e9832f01a60b1c265837b0f520ea406884a1064a172c5d1838315320cfc4118399160207b61da81b4835f06ec50783f5141905862b08569141d03be02c85790cfe0f9c37e8655086d035602c81190c7e0bac37f86fd0d56195c07740a580b204640838a0b172e06ec19780a5177a1aa47608bfd0dee0b141f082e717121afc3668b7d179a2efc1bd87a90752130448d85e10f2e17d43b087a2814b01640838a0b0e362f042b281bb0232171c06a86ff0dfa35c435586cf014904661a28758820f15f41a5875c81df0d240f08228814b2df45df8bcd17122e5c50585f509921ea41d482c7065e029206ac2c507ce0b9c17082ed05d61ecc3ae867f17122df45e185570afa2e5c4c38a0b065e0dec0de84d5179a03463d483a90be2151202cc6530dfa01640b040a7a452109c91240a586f6151202cc6530dfa0bac17682e105ce0f9c39a87330e4218fc3b083150ebe15d42bc8059014a2f945d28be9141e2f045c789890be203cc1d086af1e021e82052c5750af201e402983e103ba11e4097843319c628f465d8ce7014e317203cc07903da26ba03cc0350062296203acbe903ca343a02cc6530dee1aa437e82eb05da0b8417387350cb2196c39987210dbe01641f3875f0aea1e4c3bb863f0af20c5431183e107b21d1c0ee8479048a14041b28db3097a1fac0298ebd0d62179c03a81830b8a01e414a892f0a2617bc33680d511a2094444390dd22262a2c886407980a601e42198c61014a289c62a8c5f18ae316c27a87a901e614ca03cc5ef020d016632986f70d521bf41f3875f0aea18fc2bc85570c460c5417582ed05c20b9c39a87330e8e1b7c02c81dd062a1bf41f3875f0aea0f8423c80e680c31c1496c40598f06090c02983e707c20b141ec86590cb6194c3908933061a04647e487b10b5a11340d784bd013a01644978ab124e6034410087a501aa03bc11a91c880b301e4029862908f6016403084330b220824083447ba2ea146c916405980f2016414c847b24c1016603c911d21961da402c447ba3da4604875847b24cd18a603c80d1052a0a6c8969149226e447c866847b2285034603c805300c210cc314810680c3300c55787b9144e316403080d121a9046612180531d7a1ac436a8119052a31641fa8c56926718fc23381da82333a6c029892f0a26081408c81068a274c5c8db85132615046608c87a5046a2e0a497d0690a36431208cc7a5046a04645be803313011e965d78a090066261236ace9b0c7e0bbc0ed85e70866164400382050cda234c41993bd039607a40f3837b052a08d45dd84a117611ac66ff8b69254515662ac83e107ce1d7c31586d50f31156649786b127de1bf21d2d19d0a1e469208cca17144a286c50f8a190f5217c41d285c709a2517206acb79170a2dec5c18a9114062e0406a85590f4a3c0408c47a5874a1e920b0c3e107ce0582052c079173a33746748cbf18c6338405281e5088a43ba497c92f0c8124c649885c10b8e2f9a498cbd50b7e2f42497c6b1125b0f9c3ac43ab87561e822a6c6250c661532424c427109102f63ea93ef017a4f9a33ac64b0ce902f632182f3017a271a495c16b01c524a60398d9d00e903c632a841f01e2114a490c3d707be0d9a48fc58d1a59245e21387bf0dcd101e2148009080e112c29585811de60ffa476c60301e912e640180f889572bcc3a04431897212aa1b5c5df0a4507ce38090a8808f005402381ef801241f2023c8ed0e0a011a0d6c3150e9d065ea02836a808f0024023802520d9011e00480470042416a023c8ed001223fc023891700120aa4014909d032e428c213878103e642920cbc0090052427424982a911da07bc242824b04fa429422f870308624db2023c0090552233c014909d123e03b431788ed03de1604023909f0926065c22590a31142121418587c9049633cc853404785e2011c0d641978926065a185c6451ded06b6856807b01da08cc2d185af035a41c4185818706a22d2459a8787214e2324852491f801200a4154909d11da0c7c04290a52146109c3c08917a13e244e1788aaa905b20b428441f382a607cc6ed49039d1e07721d6c3ad076a053a33dc67b076e053a47fc00921410dae1b588fb860206d2476c00921510aa6004800f208d07be004800f03de0aa401490488553002400781ef208a414c15488ed0e024152154c009001e07bc822848505520ab482742a9a09a109c1819051048a0a3415488e9207d23b680688cf0012003c135904f11da0a3415582a7055241441aa903f0c8a413421388e891db) (q (ReplayFast.packedGroup 6 0x95c5a9421b857a0b7c33e82c08157005c055420b87c205fa0f6c56d0e510796235874c83a3138436e41c984ae0944955406180c24bca0ded1670e0245a20d7c51b07490676960880f246d063e25b8b2c8307124c7b9416d84a201ea0b0c3130a5905761d7886906c9052e1019124829317542fd81be828f0b4c26b86ea828b19642a1841e8287169c0df412b86320c5c0da411d8ea2141208dc009023310a4083c7c7122222243df40f78b5a113a079c4971b0a292a077c6590a861cec07785991d5103be25684a5037e15d442140eb82020d440a140d584960132069c1530082310a068c42909223dca067c21b03b1031e32389c303a22202058c35f036902be2138d1c814f2a2ca408132814b0d1c095408382d601c203dd02b00f34cbc9cf40758a620c4c0c7405d80121f5c9c5935d007a044c3344059909a237c3b786ca80ab1b4c2d6845908ae12243f7404386c622c40ab80950085014e3ef935d00ce10040ac8d6e808b095c23183ee80870edc4dc4037806e45c428891e0806f143c28d916e80630b9c35586fe805b156431f805902321c6c06a80ef014a06bc37f86fd1ae21a4c35486ab0d7e1b3c32a865703b600b4018804300a600dc60a83f5182d00de08c871b008a00dc2b4833303761a4c03a80790f520ea403d8c35187e13442fa80830a8a23041be8373114a2a9c60f85e5172620ac02a805d188d020e1d487a90b7a17042e78c47154e20ac2268c1f026a05248088b0b104a020c0ce407b8f5215a40dd80d311d620441e9837d06e60fd46198aa51836132c0a285e5105616fc61b40758ad206ec38d8119020e0334075811d100e0e0c408891b00ea01e661e83f5189101d61d480d106e601d403c8c1b183a13442e3814480f301e41fa8c3280f30e6426585f5028a1e8c2e385bf0ec203cc61b4075873230d461f8c1f09a217d40a287a30b821d840798c4680a71a4c02181190e36011401b8569066606ec03c81c906f6029c30a81e500a601d4068807b0706033408e40758e3601d419f875880f70dec0dd87a9075203440ae83832862047412f825b019e015411a8b9315a62b141c6833f0aa901e601b8569066606ec349871b0232041c03c8cd719ce337c26887a9075217d405880af028a1514408838106ea046c5608cc501da113403d81470f5e338a057c5bd0b82173c6728ac110562e4c662805506ea08d405740b18f5206ec06680eb023a0e6440388eb0706246c1e988bf0f460dd42e08761198a03cc67240798ad20ccc0dd871b0232041c03c88070706204448d80c701d60e6405883a901a20dd41fa8cd51986132c0a285f50b7e1e8c66d876101e7052c38c40c7816203441c0837507ea335455f8cc3099605142f2882b0b7e336a03cc037066622f42b4811b01da1c6c08c8079073201ec1fa8cd901e61a9c65c8b23067e07b2058c3f519b901ee2b785530aa217ec283407987ea2afa021c1190e36011401b804300f231741fa8c5880f300dc2b4833303761c6c0e4837b0c2a014c6478ca3192613443d485f500f2047406680cf156e0e642f2818300aa097c42e94310dd2511c2e0839f193e20ac63a40798f520dec0e4880911d60e0ca18855f117e097c1cf85c10b9e015463a8c9f06522ada029c10700a60dec0e480d3101250c4063825e808715a40dd8042808b00dc2b481bb059e0b24021cc0d1812302c6018c1101a613442e38811028900c60838031059e0b2450940318e36041c0188a2f07ea28aa018c71b0232041c01880790086072402240798c2a10bc214924a80631c6c0838031008b286c1fa8a1e80631c6c08c81070062010e51e83f5147500c6083832d06f6072405381e5008a0fd45348a4714ca1ea41d4833f00861054a2387b3115650c40188a66808b07940e4837b065a041c5318a5f14861ea41d4833f008603dca2387b3112a50c45308031808a0a4c12d402d81aa18fc02c8119035e1bfc35581db01de1c6c35486fd0cae195436786bf0d2635c405281070e8e00c40168079065a02c403d8a291432296452e8a5714aa0dec0e485c70bea13240b68f03008605820b6c3a90f52041c06885450b26155c105932702c3079452040b1859e0b24603407b8376041c08c871b005a01e4196807b1a9230ac6a68c8101a60dec1c180d080f706ec08381190e3600b403c832d00f6034c1c180b119063554616837b01a102c606988110b8e15940dd84c90162051464540b181a62034405856503760cb405881451862072410581e50eb20cfc68141458f5217d430f407b80a630bc03d80c780aa005c06340b18376204405880d31aae30bc1d4814481a715942c740b18f52185c2c78d5680f3333c51c8c5719a6304c6668ccb0aca06ec19982c907521ea426485f50b8e21ec30f8545114620441b8838106ea047455e8cc1019a17940b6882b00aa334402ec44508d900c60188ccf1472315c6698ccd199615940dd80b080631a4c36f805d037a00c41678078806330bc4c78c31180e30b4615856501a600c404084c90bea171c1e6407986f6072403c9085210641fc33588d12796391c2058fdd210101e60dd832d00f200c40b08565136e26544d689ab0a2e1ea41d484c90bea15120dec69305aa01540de82cf00f506f60dd8c2f1862301c6168c2b0aca02c63d483a9099217d42e3945d118e249438387a280f7) (ReplayFast.packedGroup 6 0x12a435d455987c20b022a7c8430b46141a254c643107d1136254844c8a771afc340829b0e6103c631280f0895f114c22a84a70301127e85c8115236111ce2ea85db0a0511be27487a6888b2dcc71942bf87ae0afa220d1cb2296061c8ff43fd9142222422484f9268d0fae450849e86fb20f46ae403780fe00dc7b6437b801e11ac1bd429188d60a441fe436d8c8a303a03fc07f006e2cea1aacd5d1666160a078c6230bf6110420f40c580122c745ad407f80fe12bc32a8fe108ae168c27f80f080ff12bc062807f08a5031606285068303168c1be40c58b46166406240ad88e602b2062c1bf0a6a1412056c46f037d01fe27380ac806f0d54257845308b20bc40138181006e45bc69891e0806f0d5401b84af08ae1604178801d03022cb4011807f20be41d485e906708b64ca4825407f803a06044678355006e195425784570b3e16a401382f108a6153c0df856b08b2160459680230fda1584014836d2652156406283eb00fe1904352947087d7382c8d9407f822a15c403f844522c901fe03f851b2222116c90c436d86da485c8b09311236a4a0c0c38313022a0faa1aac355003a0604257853b08a501fe4fb8a6500fe24f21aac181006e12bc22b859f0b52009c17884530a9e06fc384835506da46f21aac01d0302233c257845308b2156469e8d7f0e0a2dbc217906a806f1954257845308b200740c080370a56107c2108354888b457c1898df686ab233c69e4037895e114c22b859f0b52009c178854f037e1a4c1b68355165a008c00e8181006e111429dc459119e0b5a222d0c12436459422291e286db195418a853b0bd900de257845308b20bc400e802703020db446780371afd15c60148d31250d0db6384835505e200742578b2d00461c0485f9219088a458a1aac693095e115c2cf85a9004e0bc4229854f037e00740148181165a195401188cf06aa0db420f852b0a76469c8b9857122e21c148b745718e124614891856986263bea1b6c1c70caa0db42b3c6490c810d56257845708a61a4c01382f10b52153c32a835506da30021aac4af165a0604229802705e2115c2d4854f0d26167c2438655083e15a400e83550ae206fc29d85670c8a4fc22b8cec116da0f844cd4569895e02b22b3d17f0e1245e22a7c6550c66139c27294710a9e107a2b2c58b0a222a121bdcacb07850606257818108a50cde007837a830312bc2b393290ae2159c19b853b095e2cb40c08655003a009c2b2856101ca0564011845705e216042b488ff239e480c19a914e8ad3164400485688b23164438491d88b231c24382916b066a48322c7c709256915c62578655003a159c22b83370c460bc422c841f08420db418a85708b070814337457da11a416c14990888ae32cac30e45698e1242aa2b3c655095e060400e80270aca2cb42b084570b3e1d922b2c3430b850606257865503020f7c2b080e70ad6009c00e93fa8ac319542578560830312bc32a81810ac33f8417887428abf174c2914181895e2cb407380e90ad60cdc0c08d8f0bc6113a2acc64327e1155e1498d5c89b3084410981b48377117c35040338ad206ec26c80331175154e128914081ff15b407f40cf84c2033a289c553222d06de88181b70c7e376c87441b7a20e144c0db85550aae007482345578aae005451f45578a16143c69290fe8aab442438091068aa71c1c88c44cd841213322a6c05d1069144e88385130e0a43fa27ad3cb110e13d42054513802a144c0db90fb084e31bc42245458e2219c2289c50b002a144a299d1070a5b1c0c88545138a0a14ac0db890721f514062b381b4895714ac25544f58a563c44422416382c60c4c4028b4289af126c69a8de689ab080481540fb830e14bc07d44c9862a114a0dcc0bd28e214dc3f986ef038906de8818643220105060db81b90281131e3e388a10896356c68644c1992e3ce46bf44bd80021eec9c5932d0d8512e6418883d0d8512b600a84a18f7a1f1c44e849f91123d7a0a4c57102910f461d783d0814b0d1c00f9401014909b6136824680db01b46ef4397872e1acc6d440c589d2031224ec6430b6d11ee3918c4b096e35f4158814d048a032c04e4479885e2d2a236c2931eed11a653686fe82f301c4039824b02f1118e6ba845508e606fa226c4b5037d11160c38115097234ca21bc701258510ce6848086882b4bb41f7c70125dd0f8e702915687a7348c96343cd95b24b521dac5a523490eae720926c826304c419443a990662bb21d0c30f0e89097612b825c871b0d3c2c0878281af34cc3fd80d687070d3c3c143818946091a08ec11d01d10df62cc81be86f711ac69e4373853623f21aac02308790d2e2158205118a0ad21a4d0d104a244ea199c2490bd60a12197c4611c350ca6104800703990c961ec867a86430d4424e40998bae0262021c5b1008503c625780f0862b194c378430d86720c8217cc00910cd0bb61f3866685c310bc30c41b18362076216dc4cf05b50b7e2d483e282e30bfc0b842d58ca235b2169c5f907550b3e00a865c8593175444b42c78bae1dda162c00b0ff10a7e806835484b70a7c2b341cf802a094c418885126ea073c11d8239065a0b2417a839b098d090e00a845f04a64d849a38583110a222499d88cb106608ec11c86a126ea073c1cd82c906f21e341968f64846b1d1439e89a90a9a180c2b781be8453)))) (q (q (ReplayFast.packedGroup 6 0x15a2019c2f10cc21bf43ac864d015250340198719002a000487f92d704ae11ac398825c80671c1463b91570e0a1dbc0668019002a1ef43f087bb0ffe1f1441887c71126475c8838fb30a5e2704529818704ae11ac7708d63093203e4032850d03fe00ca3b7c705234a441c3b2c5111dc11d66721914f002a1eec3ff801925ba473c1898b428c13005437e82fb0c12154c38d47518ca61b0a15ac7c70f76234c15a460985f6005437e86090c9a50343998553002a453c3a6c7c50e8721441498e0325ad1cce00a85532521182617d80150dfa18242a9914e8c13005437e85530c120bec14980150f8a20f43998019239d1cce67d92dc8c130bec37e858f802a3a142a9cadb0e3a14ac2858d0d1afe03de244845901ed0bee00a86fd0f8a1f1c41888890b1e0bec2a9915118462b748694553802a1f1441890cd228e080c2a98d0085f7163c00a87c510a220f4304873305f6080c3a187050eba4fba3a1c74304a24402399c6090b1e1bf400a87c711121eec3a6873315ba4a4a399d2a70e66080c361474d8c12163c00a86530e0a1cce3a892a68c13163c00a87c70c1200543e2883d05f6080c38492e68c13222437e86090a1e4a62304c7090c1221122c7ca950cc200543e28851107a1ccca06858f0e9a02a22c7c0150f8a21442c782931c061c24977458f802a163c28787091afe4abc23590f88e67192c32680150f8a21443828709222e4ad4399931a8e9b1c1400a800118ee1d7487b8bff08d6095c5b493490e630bbc02946fd8e62008c3a68731006e1bf43ac8a948437086c122475f82fa2b623acc70525e61bfc85444d58f8a20f4382875922ce1354831475d8526380c67c8c768eb3198442882931c0631dc32047578e0a426c8a486ff25651d4671d92b28e9b0074398474399e64b8a39cc70526024a7c12987388e6b4af494682530e691ce694f8b1b22b91cd69468b1b22951cce128939e8e63365c37e4729a576452c9468725840611b2391d14b0dfe427238dd2d521fe453c37b92908a6b2b6c388853f0a6a02b2162c51b05891bf637e82f12572008c00e914f0dfe428238cd0ff25b606bc162919c8e231c742d685dc8dff001c1008dce8dfb0bc495c803725b117766d685dd0ef11bde006825107291abe15882448bf3124468684fb2791159e900856723ce17e430186590ca61aba2fcc5f924091bc624886d48ddf32dc194434b86961eea2fcc5670bf2193490646eb840205b22e7cf350e5e1cb42e746e988521b52234c2ab074e2194270846887a30f4437686b681af0bdc06b43fd88be0ff22b3cad10ace480a372c49114f519ee24884c68c2f4cfc54345678ace479c33d9201005248148ff8427002a13d430b84930dab1024429888f0a16227465685068c2f482c19486168d9f124499585459ab6112a194c209106223442a283288b37166c6b443f387e65002366c4590939159e2b391ee8d874cb499f81e903ce0c3c14693e7189e1b72331c2010cc5045608a812d1415159e2b38ec88d7b1f1c65944958852125235dc0150d7503c62a18749085a03c428246bb8f861ce2078d177003a03c2358d1fd0e0647ea354c30f18d51a9e27b89108acf2b442b346998b2e073e44381ce8c530a54248866a8c33117c30c45678ace480a30ac427032229ec4418489118a3a84a384611817a06e4295853709120fa43518595851a21922b3d2010c0616548f385670d52185400a86b10406481c22f91ff0d321fbc41a84890c21185600a86150d621a9c31486b3884e13d4577462988be080c00a92150dc2235c1b9824b0c52091414685e08d6312b490e46a98c821ac405e853703721a8c432828d240a1aa467c46a38d4613840e287788d63480490286afa4121a948ff46a9802a20f49e58887122e47fa30ac0150d52117c30a82030d5e094c37288d7084e1b8490a46afa3e647e4355c4910fdd18568fb921f0c2a4842354d21d0d4f488490986a5892240b22b3c6030b2a479c2b380150a86141428587490b02008c00e9201017a1a949028aef110e227c11b90771496415a352d20523e2482483882950bc901e612980790e7119fe23085e9801e1fba2cac67b2405145632186ed0cea1d2c244828d1e9a213444d823d071a112a265c45f039e221c44f85970906075422485150a2e132c2f485948cf750348f39207095a4802336c52b265519ae46f8f468cd3044c3b246678402199a331c29520564cbc7014059852a124402c87710eea1b2c477844a80b3124414a866300b208f2333c7c32055197622f807c8c5344c400b90728c3f1184658461d88be005430cc7c707f9185e8388017225d1856129817a873b11841ce4603a41a17e6380920a8beb08040ca45f189360a6c1f445ef87be50022f6c4291089179e28594988bcb08dc58e8d5c8bc70bfc5b845e1885e2cf22e7d32b09222fba2e5c29b11d1171e21383368b8b109c3c045c389120d522e0d1eb0e0647a22dfc6530faa15d468c45bd89220a542b044f991264ef444588c3040a361c392867087f313e420584f709f628d41fc44f99116223c9ae889d07f213e422445b788aa35d475945a589fe26ca228c4932785055e22881568b3f0f641f083668b2709440068f4a8b231fb4416458b84a6094488145718e0646922b5cf6d25bd158621593cd1ab904b6049812c87330e6480c44a98d7a) (q (ReplayFast.packedGroup 6 0x89c23d855302fa4b522a9d2910e4a4b5223dc6430fe24ae2113ca9508f6089a258c17d2575089e3e388a1044e354c69f447b88ea11ec3af8da688f71f1441e829319f22b6223ac05f1b2d0bee40f93f309a509767dc8b0716b5089e0198d22831f1bfc966403385e200cc0c7923a80ff005c23d40338066063c17d85b3165a36cc11384b1257211642448ac90b1d00ce178807f0066063c8a7825d002a480c6e0874c84bb480c379929080ff063c12e8475072e36cc2d98b2d044e4a4424491cf0e36453c87f829300fe4ae42db92dd0a620c4c678407f80fe007496c86eb214111d623a80150066063c2a9920288eb097400a8033031e480c8df85ad08ae16e48ff80ef0f8a20f4772425d831e11d412e8b2d1b6616cc2448459044e2b243a1425d8066063c12e82f10ad244ca12ec4750066063c17891f504ba006483a42fb8066063c17d4475831e11d42d98b2d1b66089c01392b88ad300547f290e288eb00cc0c7920323fe16b499a42fb85e2480a0c7caa30ad211d40c785cd1b661164596848915920bea2e6cb2d0912370437985cd1b4e2a5400a8cef163e474a2e6c6f31b8200646d98459165a1224564908d165a12246d984591592005482d8b1f2149063e2b484750b9a2cb4258818f1b82005c03788af257a427433192be8b9b15a423a86650de637042e6801d002a2b3c100846d15291bce2d983630f05199623a856900de369a2e6c0150e7101be6d9877300de09322dcd1ff006e48222b4c569154511ee00f847a8b6f16cc05486430b5316dc3bc456997f611d41cb8da704a200346d984590f7a1f8403381590f8a21442d98b8702a911d623a8ad089330a4c3f443979b6622c412683970cc911d6279849887674fbc9f3874f0ade0b7c22a84750765153632c8640893300cc69c406b88521df2019c2f1006601ac37e8499096b001c2c744998b1e10a4226c2f90a4e3dca066c0cd08a6115c2d482e2819b12d422682e30b7100ce03580330dfa1264178854d019a4b522a6c2f1229e17ac00a825d214200648e786f30c961c642e6449980d6126437e80150f8e2c9c2b4453b8f8e2c9a24cc015093201ac01986fd05e214ec2a69291229e38843e28065091220f442892dd26521ccc054454d85e2473c948914f00320a4c8508201085215340f3453b85e20054379853b05e2473c3a1c01921411266019806b0dfa005424c82f1252246748a792db1c42149c6984733852638847cb8cab1c061224187860726211bce8a78b4725b1126624c80150aa6473a24cc01509320804214877d106220f40e681e70ed20a4c17892908a77080400a84290efa20f40f381e305e214ec96c46bb8de6131224cc01909320bc482f9093163e42f224cc6970b5a4282035c6fd00d6126435d46c3a79612e2338c00705f5197e32f86708d7701ac37e80cd15b21bf4019806b002a17ac361801915ae1aec32587050b9a455c38cc58101324cdc6c646c384ba2b3a35dc6fd002a1c149798b4722ad082e32986c30f75052e31c820b019101ae37e814b00d6005463e8705002e10a4854414b829601ac37e801f002a000400b906d040210a402e453d8032416a18dccf91c064b82035c14b00661bf4035831a89ab1b449948a6a8637005418d86fd0f764cb43ec87c711262c9c8a891d100760064851431b829600cc37e8da709aa01ae00a806a81cb1224303406b8a5e03b420181e30f8e31f43e28d0d115a1084418848908a6115c23a84710b0216a40df84fd0a1600ac09380e701ca0bbc035831b0399135600a87c510a21eec99687d90f8e1c24449870509aa02a43ae915689ab47648ac8019007642aa0a5c14b15aa004437e8511002e1f1c44485ed159d029e8468201014d052e26a86fd00661c240a580110a2214f435d86530e321eec36187318406454238cd3ef0f8a1c1441e88510eba4a6235dc403026a35fc22c845508a616a438c453d8f8e22247d188448297135437e8709234e005429e8653231e1eec99686c30e62052a29ec0150a7a1eec9968731224a1aec8934731852633e48cf453da23e464c71d919489ab1bf426a853d002214bc3e38893115a294c24484570b02144427e453d8e12469c0548643002a1c148949197163e46ea26ac6fd15aa00443988ad70c9a00cc00c84d50b9a14f416f44d589aa1d5a398cad50e1200443e388890a221c142f690c90032479238cc4c509c624a22c7c017214115a62a992d48a1b005c851449984ba0bee3828017215103de0548e42806700cc07b86fd002a154c87f40f797f600ce01986fd05f6005c00680f70a190bee01986fd002e2b3c07bc00d0f761f64100842903363ed417c40338dfa03dc12e8033159e15a412ec015039310a43be84b881ef00cc37e81c905f6097439980f704020054236425d802a097482f805520c1097612e80150aa5097685d904b0dee424a0e4c033002a1bf417d81c909321bf401982fb039203de214801505f23dcc07b825c8933154c82f41c9802a163c326940d0e32080424c87bb0dfe066c36181c9221d1c6600a87c50aa61d0c849458f8ad2080400a846d0b1d18268538c9b214915a600a850d8aa6428224ccadb0e3a14ac2858349903a524c2f6425da28a0d240cd905e807700541008a87085200ea019c0150dfa182401980cd0aa64b5438292e5019b005459040658a62) (ReplayFast.packedGroup 6 0xf0614d85ce873f0d8c458857b049903662c085b11496036496e40f78c8603da19fc64302d21fc426842d38e0a4bca09bc0330022159c19f85b11de214ac09b928f033b0d8c021cb37008504de8a687610526067495b82d325962bf4129884d026e4cfc187840d091230ec77b92cf0e02181c96842d3a56e4534330869319364b3461482d30819067602f80270e924b2c8e692d1033a3e5a19fc03307a50b4e44793eb2676238424d8de719e6364c04386cb073e093c537901d06a508a665382d2833b4cbc57e402da57e4fbc9614011805a067400881cd8852001c3e38911111206f62958f110bd9004600a8011067e06740168033037a453433d87bb039a45543988750837b00440ce802d045219ec25081bd0c9a50348a9433f802214f218dcf390dcd06f60de8c9b22a50676008802d033a452c18d8027000e07342a185050a16001c3e38889046e454218dc02d002206748a5800700be08a43e3800707d6454a114c033002245320e8c4a122a50676008819d20b507368ac91512256080c3e1934e833b004400e914a80230054008405b8cf2051201dd3af150d0046008802d0066016c3dd932d0fb21f1c449803b01d3138484f405b8f764cb43e2802d00b6004401981e301d2073410086ff03a2067411480270782066c177824b067e05f48e8934f25cd08a637f817d25c5067610080270aa608a42ab8d87033a0c3c6f742298ab64a4c2a180bd0635074695d817d0e510736019802d0022016c07487c510621eec99681e3039a429c84e90a3040633e4013934d039607a42be906d05de092c189833f215503a63dd932d03c603a411482010dfe074402f802708da11741e0819b05de092c22d833f0942474c9a792ee867f150c3ea93e7067e06341f9824688b7128497541d183a2326c24c422981d2427402f80f989424292074c7c510621ef499d87bb265a427c10092b701d2017c0139375259647341258afd04524d3c94790fd25a219f42a182da80b703e401684e10f764cb402d802d08b6080424f84c31b0e0c3c0988def004e1eec9968557040205f40ced29b269e471a098c19d0261130e3e28831233e04cc972449f8dfe08043e28831234604cc979445b8f764cb402d801103c6428c67c817d0af9073671d90a281f300cc00887c51062427c10081cd23360bdc967405b80b600b427080f88883134c2f8883d0a56227c19ac509031f160452540f980b6004401987c70f76224c3ec932d0076427a074c18f213d016e008802d0066016c07487c5106200b402f8661002200cc19a84411dee116c25080f918ed116e2a1887910de141207cd1bd01f2430a220c64f00be12841f893190dfe430a1f8c5430e9221e4282863309863f8219ac02d0c9e198432084a10e0231da0e8c723257d03e6100813281d300cc01680110882016e07480270c9e017c0e883f1030e1f1c3e08889100603e4282850908b6142c2c088451b2a0cd4210845902b2107c244900500b6388487a40f98a56150c24f80f888b71414284850b0b022ffc22d91ae87e3009c8b6906f07820bdc8ef41d1a39a1eec996934f0402427a074d1ab215e080465b883102664bfa032c65303a22192008c015002200b427083f080230054016803307e2019400887c50b1e166c3308019239a2d1c9668ef7193634ec6d685811b1a0cd41a781591b46058407485eb0a163b8487e4011802a138400840d98aba226a008d19b00221f1441880d92592080c09992ce81b300443e288310f821fec3308019239a2d1c9668ef7259e34ec17b9345176e146c698824b21fa036422c878e80cb005403245b9a5361626380929880cb00b41f88065092604f42c492930b6f124c8164589892604f400c91c708ba2d1c64d929680cb00cc1f880650b0f1f0c2db4065a51e00648e68b47259a3bdc64d806481cb18449f740658f761ef4996933b19562bf418791dd00ca3884072930489c3124c26343f1802a0fc2258c70125810fc600e83f109620074270455ba52647447cb92e68aa73fa467c92e289c30fc439441b983724fba268c43725811106220849989424af2220c7c711ce00cca068c9b0c9a4b0c61d92bf05361b2c3968f3c87e30074019802d07e204d400c84410f7612849da92bd193630ec71a92be88bb128494a43f1803a4ada016c01500590c9e00c909e844f00648e641618f061dec2eb8798805b154c8a78161044e00cc2a992c708061eec64b932d0a560c9c1f8865327ce1f5418781eb051a219436e84e1005a12fc2fe877887e34b6471d92d4864f4b1c64b852b0f764cb419393e70faa0c3c0f5828d10ca19dc05443278cc2060c64b855b0f764ed43e388e71142124c96c829b0d7a292c364808708ba117c2c483f082c3089c0198553258e124c3dd8c97265a04f40b083272522126496a872f0b0d12660be930c864f1f1c64d88a100fa117c96b41618f764cb464b8761064e058414d8e78864f325c0c1855b0f764ed43e388e71142124c98a829b0d7a292c04486cb09a216141934161880617cc0f5874302c104f614993c9093204f41e3455d8536124c99f932d11be24242ae93928aa7154c54a45b7a59236f4947458f95de4b222a9c033044e11ee48f8d22844f11ec113914e88f7089c23d855286370a4c41e88510635154e2a992b9003a15a63e284b92141154e3a6929088f7))) (q (ReplayFast.packedGroup 6 0x422a1f4d2231c2a0e7e2a187490a0a160428593c90f8e1224444863502890e5632287f086ff00a402f8325894249c218dc00f08f105be315816e84bb003c12e4291801e0a420cac65b03290bb61eb832485ab0d1c1f642b5801e3ee2127c3e105d908ae2e985a4842b00245ad420b81a623220cdc64505a9001e0e3800680a7003c029419587ae238a068c00901a1062e383870124b105be0b7862682fb06fc2ce85030bbe1f3a0b9c625108d04c631081730b3a1f3a08ac427117103b644484f707fd03969b78446807748ec003c015000d004600b9046800f0c6c10581310806001c212819b002200cc3b081e302fa00ec1018427042a005c115843b01ca40b424480ed032a122c65b8329106220f4468870d039633e4337824f10c503b610a92d101da0dfc146829503164b32076c0ed022a466a072c4270406427c85586a5032a429c07290a4807714349648201085200ec650819525c64b9c07292e082fb082c09880070336004401983e9056a080c213817d0d4a085494b929b0c2a4fbc22f861125290c6e1058131072a09441cf8c2310260c6a1cfc20b033600cc1fa92c8872b04c40038033072a080c0be8427251e085423086a52536185494b4395841604c40cd8011056b4a4c1ca850c8417109400884b5084a001c0cd92d500664b1c10181310d4a109c96c821504164b72098c0150022008c21b801108ea04c4101842f00ba0002003c19b073e47441018033239a0ff40088405238e005c83680070b7a10ac8ea87bb056a1062202c39f0022005c202431b8406109c18d869087d30fa49474475802e42721fec3fd002110de0cd801100464aea212c015086e109438287bb267e00446638023258110de0cd8ad8880b101483644258022007c56b44198ea24762202c00709790ff6011801f23950e96326862883ab1934335419b83aa066c126824b11620a34021840510ea06721a4c49100c1090e1d281af0a224b6a0cdc0330022066c0ea8ef11f92142c00b83fd004614ac09a841904860d2427987611bca378485480150996429430486430aa61384054863a883313cc3b0928d25823e247c684cb257a05a421b43fd804614ac84f8349256d090e1a4908c8337005420280110066066c20c90a125224b1c121842525ad090e100803b25b2192c28a419b8486066c2148001122213dc9ae85ec83370044261801108ea066c12980232579090e2ab8243211a1f1c38485f907fa42ac85390a50c9a1452121c1d5026a423484e82430ab7143c854455780662a0a121c7611bca378402f90a50d32090a2a9c491052a33c229ec5ab0352054227ecda72521130e011928c891f092c04141d5802a075220cc02325710fa61f4839589720e5444381bc83ab075420c84c3091d13863788429003e41b2261c67b094207342028608891f075420c80330022005c22ec1cd213d0e0e9e58887037a20720eac1d5070610142b4403b892200ec8154425885217d21bfc4290402400c0f382ef0fb620f20eac0330ace0e0c20c92c70ec21f1446d845d25224b5c129890503aa1c540dd41d58f8e22843e288db08be094c48281d51a7a11247ce8f9903760dfc247848b084a16145f1445d8f76190c9488e7d0c9a18a428a92d8883310640118010883310141f9841908ba12f484e445d88ba326c24fc4ad2579117684e928d0cce4afa20cc3832571101600b801087eb1f1c45084611ff63d6c6bf43f38022008c01992b68707004433880330ace0fcc1c18d2287e700440118d96870716341c1861b07ea1a9a1f4c017213d0f0600b9064873f007c00843958d8620721c1c7c7279222b444484fd080a2112199c5eb01620cca03cc36300f222c219fc16b0b623bc41ee890f021623b2021c3630b62010c778411385de044c6d84011802a00420cecacf214103de85593ef214d01e648780791fad03661b188b1121e3f5c2d583b7054101e62d587ac802300cc008856701b203dc8a88079102a450203cc03301b2067407b914d22a64544101807904a645540e58419106220bc1a7889f267608e414683e30ca6242c3c1419d81b200cc008856701ee454454a914f0b623bc40ce8ef10406450419f91570e0245642a193ef0c22452a19fc52b0406455414a83e30a86452c61483e882670bf46c0892a81ef03dc06c80330022159c19f839f02fa0e7c10183c107060a4c1ca8cf9049620f441a8839113e4e2c99d823d069e1e0c2c085b108921c6c96d845902660cc48ce4383a522043c1c143c18b720a4c67c8839267608f41a78e7d0b621e0a1cfd2d51de214ac75d810f192e4aea19fc33f02fa080c2368da6870716dc946433f81b22b6207bc0d900664534964817d0b0d036601980110ace036407b824d06c604de4aa816081ef036409b80330022159c3b080f7067e396c72f914122a618748a78fc90a161a648ab433f867e0e7c58f8382873f124c26392d6867f186469f40f781b204dc01980110ace1d8407b8e5b1cbe452c8a0915322ae1c048ac810f067e453a07bc0d9006600442b380f70e6a0e7c58f929925223bc42a1870125350e7e96b92ed1c563bc207bc0d901ed0e0e9488ef10a56117c5f040f781ee369a19fc50f0d3103de58f8d3e81b300cc0088567026e326c06c816907c50366321833f01ee02a473881e301b20e7c2dc83c125ba3bc4295838309ad) (q (ReplayFast.packedGroup 6 0x163e1b383870bdd16361288100827f04fc34545879eda2cea2c2c427085242c22c1c583190e322c36089c88b070a344e486c70d8a35922bece2508be28d22bdcd390ad3012c91b453f840a11b204dc09b1075131602584c48a2b15d439d44d7a482014469c84310a2a19ec02184430ace12442b481ef2446005c00c913923820a6c20f853f172913162d78dab1aea2b8c262428b9b520a2c12483d906d110e601d9226880f18ac31185b4872f01bc1cb405180a249020a2c893114222242034051a45e051426b84390806014422182c3092234e489c8299238215ec15e867b001e2d14874833f0ace164448e453fa76a0fdc29f414580a205142bdc0511a7215a633d855d8036011a21cc0511a72006421c44d780a234e400b843983de19ea0c5c4290de1051692380592445014691c818b1a7210e4178855d09ae05148e0924700a22cd42e044d78b5e051426b800f069e05545a2816b21d11576004801720f910e669c85690aba15ec21c924700662b6c2958b05003644d22bdc5af2272356458244d789ae14222aec5691a72157417892470873014421c91388ad334e42b482f1248e01447288021244515a600b8d390abb16bc83e85598852155e28485430a0d062e00c818b247115267788fc90a8714ac2f3418b9a72009400f818b0a8641f48f39139244610a42a4873683170bc42d785350315154e2d7816b02a2042c3e84543a48e00cc91144d78a56135a29fc89b1d8914d62a385088a2b137491c45038ca25032280c08301163f5a279d3f7010d13b634186b889c331341ca44dda4861c0c92382f10e0a48ea269cee92475132e24d89bc897b126c6c942c7858e270a086c52b021912a60178500885b10ac21642c7a65211dc440869704e20b1c25444a58302113e28f854e885b170c204442589363dca20dc4252471000e001841a884b488c0198430883f126c7c7441b840a10ac3e38f731eee234c362858286d71b7c7b4425d88c20972120c3570481038e073836b01c5015e02b889f00d110660078bf887e71b841b943f1a5ae1a1c87f43959c8639f2189c45f1e5d012e011804a82eb05d40aa40ef801e03ba062c0c51b0d0ba600783f483e73bc42d88fc911f21e4c3bc40d78a36035a077c46126de3fea02fc245048e0ebc2ac84a28097012c32c854301de017a025ce7f00be012c32085ad15b614d420d844e8097017c02586470e21017e025839500bd06360048ed880bf017c0c6804b03e6017c0c692d10cb2150c28283f10a3e34620f9c31325a1074617f81b4831b017c72c417d806639fa087c0071cfd016e1a88de68097017c0258037229a00a49359239002a195408792d10a86141400e805b0a16427c96485e5046e0a4c44483a9251d043e025803700be48e4014926b000e1c1c969404b821e00a4025924124e605f401391d482fb00540c6817d25e906363e2883d269e080400e90a68097043c025818d22b61c1c0be9158831b043c025818d248e05f40e8418d8052043c025818d03e61c1c37f817d003a42aa0f9c18d0e0e05f493b418da4f21bfc00e90ac82fb19642a180ef8e9203bc28285a308a6107c7f081c0827f2234344410f8096017c72a404b821e16b438e8adb0a7e1de40258535094a113a087c02900be100c93583f3247103c6174807680bf03c409f801d004e043c02f80290e9205f41d084250b020634004906c831b00248539071030e1f9a0bec65900b612f209fc01d027d051600a9138827f017c1fe800903e503c600e805f119e132c2218e7f0cb2009c2a1850500521d24290817d01e210b48bb8645028a189409f87450d0a06340ef80c901c21064039815308f91066154805e82fb39fc02f82a90a86141428f8749004e110c0b585a702fa1064393807309da051220cc5430a0a147c32c833b0831132e02f81ef802a07ba22dc0151b911096004905a87fb002485543a1801242221bfd089000643b20e8c707248901a641e88511db9017e034865900be376c0e8406980d20f8a0e8c1d100d301a42a1865906fe0e84034865900be0c4c6ed845a8627066425e4069862601a401391d880d30ff402f806906fd0c4e18980270e02475a189c37f06260ff479e8e6a87fb017c32a80271bb60ff425091d287fb017c32a8ddb07fa128497743fd803a017c32a8ddb0c820dfc18986450f8a0ff441e87011b0e42a2034c7c711421f1441e842500d20c4c97a881f1e36134a212c4a1084a0c4c977406983d207ac0fd80691fd1130e58d8beb08d90e7e17f945480bf0dfc1cf800722720dfc02f839f000e130c32c8543004e132c8e183a187423cf2265c443021e159c00381870f7a4fac92084971c69130e1bf839f0986001c01391c089870dfc1cf8007248a0dfc1cf805f0626001c79e924080bf0dfc02f839f097a001c31b44bd8a860fb202fc37f073e017c00384b58f8e0fac91f418b8316495c381925a873f39fc1cf84308917476c38191d688f3117c0724473a5e61c0c97b4447a5d21c0c9724437a5321c0c94e44319572490a212cf3d08b5016e32085430e9214142e9805b08621d4c09f441988e610620ddc7870375106623e84e509ba107a202c29913690dfe014837e87fb12849704131826223e21f4d2f10e064bb21bfce1506fe0fa21f6c5bf0a090dfe3e388890cb2376c1bf84a12512150c7888237003a) (ReplayFast.packedGroup 6 0x17602d8693008a003403e8101013210a402e92cf02264fbc69d84f50651044e02e92cf0d264b4420893ff1f9234ec28584cc8203003403e804508060404214805d1876214c2858fc91ca9017602e8dab1106122430b4101801a02661e4909e80fb06741e98045001a044c2c3405b808a003402d849301321ba4852845f00fa22649ae88d50b2e142c7e490ad004a14148548d310376419412b87cb208d0266249843f214a428422f807d11324d742ad859680b70034022810100b60f2496792cb08223e547c881350ec2010c7e4928f0a16073c2f6405b801a02640808587026a01143b089f502724b3c7c88f952596016c0e7928e82730114089cb2d1b66122422c84290f3a120a080d09f0792067204cc00d008a02642c383c91ca9026604c82f10a92427a04cc761026a067404c810102721c149768113253104e697992eb1f5a3ea494b81cf0a1d040696b92d902264a4207dcaab215102661cb83d280c7126c249930680bb16bc6d785ec801b07bc0064039894a0e42006c05d001a41c489780450f8e22244498567241610a42878a8b0aee17b490191732412142c38e8039241e438438386d10a9e4832006c045001a018c8a6905b22ae1f1c444870122b222d45b186ef01a2454c8a8816722a9018e00680450132018a074c493085211e204cc1cd01d1018e00680450f8e224c444819d037a016e967850f258d0036022800d00b6416c17c84590da63ada02dc00d00ba011407d805b08061f1c3e2889311122144031857705e204e432881470c864ca434b84770bfa0624125827f020202642a592f68313190c35c849d0d75051e97592f10bda1b44383850b0a9e4bba09cc893080604e499484890b8104e629d92e080c71f1442888310f8e234c44488930aee051c19a806302024d148d4910b085204e42f64063849609442c5910500c61b3417c41478b221c7209cc50b007103ee022805d001a016c08982530f8e1f147a5888911ba20c4428835105e24bec7dd82f901f617b202dc139214a1f14428805b02020bc4856405b8f8a21441258251208e1a5c23b853b0b5a428c856849d00b6429a09cc2531e960d3c1a890ad0b5a1e0a089c25319e6209c0a3884b006a1232031d105220206dc1f893ef22110036022800d22ae453c45a8188801b0174022800d214217c421492db1f321f1c3e28d3d084a222446e883110a2116496c85ed0cae142c07d92d7007243fc34b86d10a7618e496a81770dda190c04c86b4807300043ef87d7014209446298063022600e207dc253120a2d7c701846503960cb417a871f051e0a5c34e400d8f8e222456780fb05a60034994848919de13da006c1390452326c0064335a20e163497d400d880618340c492e5001a441a169c50f25d908a69798429031103ee56781390f82200c3e288511062094c70181cb051a07ec169865703f2009418780fb15ad051e24d8299086633ca09cc7bb276a1f1c44987c511ca214424d8299084a016c67984bd09963ffc70186cb011208a40a3405d80ba01142b3907115a204e4901405d80ba4504022905b066a453445a8d3d01a2117c230915522a61a1c8674335952a453c1788eb6837b124c543405d80ba01140de928f211a4a64249842903121ba494841bd808a06f43e388a111120cd422e8493028a429c7af84c1214a11843439046866b1f1c4508893160a14ac19a8577213d104638192d287e310ac2db41bd808a1f1c444819d08f64b1c21480d116c610641f892d880bb017484681bd0089096e38e854315b506f694c842903124a443e3842511124a5c2f6850b05f211642298701094e153c94d418998de104202ec05d008a15ec09cc7c7111206f40c4405d808a01742bd84030f8e224c29792db25ae1dfc12d8429164e15dc87f81390e024b5496c81fb25ba194415587890ad514be2bd81890a5e13de0128ad680bb01142bd85f10f8e000444984f725b610a42ef8b270aee43fc38092d525b2133c96e865105561e24095879b00b913de4448045031213dc2f645f198de090c2f645ef9a7e4b5a2bdd0a90e0a244c850414b82961f3431c457789362a1a287c50f0bd9062621482f90a4e06222b5c12b03f1127e004907a8413257c7e982fc808b082402282bfa58a1c0c96042b582a221043e7425d850624642f7423187ce1e2ca00400d801a0ad2104c04b008a2cec3858045009615aa022c0450af5035e0258d38808b00a40228237256e17c495c8503093d01160148045257615dc95b8d97257217d495e8209258208c400d93ff002a452c84e8701258606e4012848911521a8c8e5886501ae0a348cc8993067e47fa118d2b72296097487d4209805201148a5857704664afc61d82c30532006c95d909d08760b841048bbf19060b7415f82308beb094c22f8aa90be9097612e85f48aef00a411bcd9705e24ae20c7c2fd0aee24aa09cc0a102710116014928d1b2e4ae48a592370bea0bc495b8015008a43ec3e388a111120fac95e8503257608dc343850b257e063c2834045802a097495d8503257a0fac3f280448beb006c84e45f18052365a2f3c5b3165a054430287ce856b332415a45df88d635aa2ebc04305e2159a2e7c3510b2517362d785568b871c0497a45c18c1a10222dfc4d72491152621485488b6f082476b41758b42070c0ba45a588be0be22c8c50b0bd9))))) (q (q (q (ReplayFast.packedGroup 6 0xc601882f10062012c02b8c0f007a4adc17490fa807b015c6078031007a39841748554807b015c60780310086012c0f193ef033207d46148075007a0ba488090e1219e109c0a3841f0552006486f40578062012c02b8163096200b20b1c03100ae06340e78e61044e109c1748555045e1c0410e90a9002e0cfc8ab860302c600648eb421d884e087427c872f103908be11382e90aaa109c1178017067e4564301849305262d840c3801923b108be11383fd0201089e113870125e63bdc9724227a5ea3bdc97341cf8062015c0c6804b0e424fbc96681cf220a046c07b801718524554149822125d6054c05481fb25c6079c21393cc8443117c2e28bb901aa4b8a0e7d3ef05d24b320c6d2970b124fbc94d405783c600c402586bf031a4a3496092b7052a1c0496181cf21f6088400b833f18520af4161914b23fe015c09e845908be0fdc95e8c8304fa13b40a942218096078c84e800900d2221c44f8f5f257a09f40a980a916e608bc95d82eb1e2e08520e7c069110e227c0e7418d8062063473081290b71063601881d50252063411090fc831b0a5401881290d7e012c0c6909f002e0cfc614914d240201a41958b95044d0886094800f0442026405492c883ab1afc947849105d243cc206908d002e45047f4844103f6054c94a84770b8a226c0ea9292881b4a3c1f5c0090dd10d7e2858fc923e102be004810080630e94018835f055a3be41ca82e7087202a422a83cd033a01ac10288d1015e17ba1afc35f074b0e549f7806086bf00c41ca84fd05ce153405483cd084e082c193808f00ba003c3be8068864f0c9c96b420b884e0a541054327884e0a5438292ed041717842e5819d002e2a7a047c20b2652023c621403180620b9e1ca854d1c95098696c92eb25c6117c21383f8806300c4607839509fa09841e983cd084e0b5403081e903f6077c0ee815305fe09cc20d836f05710b5603484911a8d09860188c0f09fa0e541e9826108560182130c395074a01a4248884d27964e7c543824b009a0672018c031072e0e541e983cd084e017423084191be6220c030933f265a23143298219085a0672018c397072a13f41e983cd04c201840f481fb03be077417f824b05720c3c644828d10ca019401882e706de1dea130c49100d2013c9e5889f08c2103422584fb21fd013e027806884b30964373421d8012059c6c3415d8a72151c68c414582ba10ca050c00f07861f241f5403d981e166c02180a127de0864154821d220e44248239101085205143ee803c843b11842f48ac921450286971867f220901d660790fd00ea04449644075981e43f40258ef7043a06649668c29229a4b4414d807501420c9c8e642199df2178c22a802f06be20a40b041f58086303c00b82ad03ea086413082d503bd0f6e2869150839f003c23087ab1ff500f61ed82050a1619a401e412980d24f2c44f86ce8223003c0e7405b84d2091433e85eb00b600bc311812902e22ba417f90790ada00ac0ec8c73022111ee0da81c308f3069c7eb4477a282197494a446588be11840db4463801214fa22ec2cd03b90b5616a822e826f08fc09b44559df22f7c2f181b488730d7c0b0410382060ae2105c20b2652310c622869681ff03fc29142b98ca62c320f4c4270ca607a418793e70e7a14ac3a388370dcd07a60f486e3106a14ac461865e82bb21a40b0815d075e05ac0af85d1057110ce03286dd115212fc3008d1880d70024035442b8c8a4fba20dcda3026e0782208c00f1db110163448faf0d190fc617f88fa84431f249de8edc843b3be4110821d050a50740da439f84e60b340e1828783463f5a10cc2ff050e077410c822e850f09841438da2872f06641ca438d81264fea10ec261043a077219ac6d70dba139c25f432d86ba24ac09281b48647194c102842b09562fb217ac02f1032092416fc26105af0d740da42d380260b5a0bac3df02e90a5e0048548844308841cf428f838e003211ec021001908a612a8322817b02f489c41cf9efe02620b9c62102e504d609a844a83970f0c9ec884e837b0a6c2f040ad815a19d20c9c35704d902f60c980bd001a2a8c21c4193817a134a056c4b30dda190c0c9863d0af2137c0568f2908c5028654380a109e506ee2598456817b02f42b441398d361f3a05ec43105e248e409c843109ae18dc9f7800d017a06ec0899223247e160432e8cf7113614ac99693e70faa0c3c33b859503d502f624984d70bae4fbc02581b9017a22a4351852b0a8e2194484828d111e4fac5ca91c0827304e491741bb89ae19249f741898a4e34f20b3d3bd013104e6025813909ae48da09cc04b246e003409c84310e2248e431b813924460a4c91f845f0cba2f8444d852b265a4d549f34139809648dc31b93ef0ca610c405e81b90a5614dc24486a3081a1b5c447828d2676106c67b838d047904d66bd889a808b17fc0d9400d8aba01140069139027248e42498135028e48f428184b4828f109c36a4139801a137209ac00d1a71044e2ee850682031f1c04cc8891126245a03ec18709260a642028b950b024fac284888f0cd901765fd90fe80b70b7c22a845709660b8a006c01b03de011402d905b001a01742a48eb680bb016c8a78a9500b70034022805b00ba124c03e80990dd203ea04cc4031de23f24281852b0a16184c6bb407d808a0174249843f0339) (ReplayFast.packedGroup 6 0x192072ce4b072a17bc1e68035040a07a403040c581f6017c32286470c7e000c467807b086e18341f48e7f088e14cc12a803506f60814235829127aa11cc1468215018a1b7c75b8883061e1b6499f88c50646122425b80e5256d04662858ee080bf046402f818700960b9a01ac2950069061e11b90fb256e000c8cc846105a60ba495c411980be0afc03dc04b0b0d00d612a837b03ca00d403d405f8232411c08c805f0006233c0b8909f08c21af465890a71dee428a0b8c2f101f5046602f8003119e04620b1c4291efe03b4444919b15164b3a09bc42904b503b623087c712222284444852b1ff60fec2c08ef280bf000c02f80ed214243fc17c846107a503b6001805f214204dc29382f880bf1c2420188cf0c82017c823906521563dfc288864d1112428c17083fe80bf10a43e380ed1221016e1f0838916b1000e0de805b0096000c02f86470c8a0fa422382bf1cfe109c2e38533002e3adc2e285cb1caa00e4239413588e2229a02fc1bd00b6012c001805f002e073c00881631d6e395400c82bf013f10dc1498493013e3b2409e81d323b6061c5ca8b61276a0fdc9f4409f8062160409a83bf013e123a0b1c00300b6012c15f805b00be06f400c8003039e00440b880171d9239fc21b8eb727de0a4c239849b00d20cac5ca848a80bf016c0258003057e06f41058003002e078c0b18e7f0a663adc9f7847309360a6c2398e7f055a017c1f48199049611ac305844682c7000c02d820b1df206f400b85e3055a0bd40e283e908e639fc2998eb71caa11ac2e282fb0f020dcc0b18446841706f400b8003086e14cc75b800f0985073e1348ae91df2083c6d241c585ea131201cc6d1007106f602d804b00060afc02d8003023603ea0b8c5af0061058e0fd864d06d5057637c82c309e104de004843e8143028481340e38c4617ec68c40dd84920b7c12240cd90e6038a02dc0030b0d015e1f083df060209e45ac403182d63fc448740118602510a001c01105e20044018863f00ae0e5400185eb04d2091402d801f019a0a1417f817103b22364439405b802200c43228647153e0574018801100ae2a7c0018269048a19f43238395173e191431f81e300b60b041f38b0d01ba0512001c0310022015c322863f026e008c57880171c960f3402e80610006067209bc6450c8e2a7c09b8e4b02bb00dc00e8145879a17bc03081bd033904de54f8395079a17bc02e84270b96003c23580610fde12242644057802200c4322864700ad02867d3940080af13f402b80a11c9600740ce40a180ae0e541e6819d084e005c54f82930bde082c1bd806100ba13541d984890d51015e00480571c96008c54f853f0799015e1ca83cd040a07a4030820b064d004601886450c8e18fc0f1801100ae028402592bb257a4b0495b845f0e024b0c70d909d002e452c1f992bf08660064157813715d20c7415c40a180ae004401886451c960f341e9801d0046067454f8009040a028402e8269048a0a343e18d5c814310bc18d8b070831015e00880310c8a191c02b80a1009618fc0f192bb257a4b0495b845f0e024b0c0578475028a452c1f992be815f012c95e92bb0afa160408940a180ae004401886450c8e019602590fb251a4af496092b701421c04146829525864afc08983ed00ca14dc0e24057802200c432284fd1c960f3400e8023033a118c54f402f9c960f341e9801d08ca386c0ce401180621914323863f03c6004402b8427015e17ac134824d048a0a340798167005e05743018631002e00641f184930b8a058c5b0415d84d2091433e815d039e2ba418e8b0c839f100c852802b08be0ac46f990a6805f191c965909f002e2ba48a6802f0439059e00481671ab903ce1348245051a093402b84270c8e071c1e980f3033a005c00c8a9f092617145b08ca502c7061c8e940f3872a08142b081e9069102be21380af01e611941748d89219e005c17c904681e7044487e40af87a601742328cb080af191432392c915b24b54970804308be481417c82e921460f6c88080190926197413491d1113609140c393b5134900460e7801102c6015c0188647015e046c0798fc91de20cfc00b850b0a56429422f8258815f02bc318801707c6171420a40f382c600c432380570022073c11784270806191431f81c703c6046c1308017028a30a49df840908be223c8a98ca525d64fac99d889d052603cc6f34261884e429422f85c5277e37cc82d8489214e0c54a388a6b09de01943da82b706ca0582117d2950b8a450400b80af2119073e0088057006219140e79205067e0a5c28641cf80621914972870125ce058c949864725c2117c0088057080618fc0f182f921460f6c286849305260514110807d00324742008c16300ae00c40e782e908ca109c6c48555219e37cc88281e9040a00420e7c0310c8a015c0b182e92201058e72c8163039e015c01886450c8e18fc21392d1045e005c08d909e845f4b2c20181e3028a453410ec5cb2599058e0b18030839f3964018805702c6191432381ce83eb044487a41cf884e4b4487e928f25961cac1bd852b052a0fb496641638c8a4b2202bc0310c8e015c1e981cf084e4bb422f8162839f01d4018416387f24b6a03ac6450799015e1ca83d30e0a00c432392d70062191c32283cd084e117c2e28df304c22a7c0f48017040a067201ec4271be5)) (q (ReplayFast.packedGroup 6 0x1914001867d048a0184067805b015e0a3416380f70aca4c242f290bc819f005c1608467019d03de002800b00aa303c322806104d209141468c4103c6016c05792d9033a392c59f92d480b70f7c479805a80c31c1403040af87920bc4251409b988209a4479838b03b201049ed4061800a002c02a8269181e191433e80030e0601842c383951c964b540d782db00260432030c64505e2111c962801302010156002800b03c6015401b80610c8e09ac0118245048e0ebc16082dd03b9018602a804b072e002c02a804b0289015600282ad00c2026c02a876525d9026e88380618e0a015602a8061072e1914002800b000602bc135830b048a091c178828d075e026c1b488f303b607ec0f3883d17ee441a030c005055a018204dc09b098903ce97290a900d60df2030c0552582441c97692e500c22daa02ac005055a015204dc5af083a026c6d5405580aa0e5c057c00b033239fc2d685a880ab015496a800b05e2111a02ac0551c9621244448f7f21fd018628e888880ab001402a851b21f60ab477092bc80ab146c00980050016000c02a842710a612246d5845308ae2ecc2cc82ad0a36121c3fb84e515be14b40ad8b5080bb168c0dd402d9d9a2d3478f400b800a00b4005800300ba161c725801d11990176016800b000a161c0798c0e805b002c1e98003005a002c0e29106805b0a2402e800b80960014030800b256e004c607864502024b22005c00500c2031c02580f7005a00140308269018e000c0e3800b0bd6303c122899b051a02344668013003212840578ca519da474a005c00500c2031c09480130096061c00b800a805b00140258043005a0afa026c01701f500b6009800500c2010c063812904d2012c0168c2907d6051c07d804d088d04a6063826906da091415883e9088e171475b40618096000c0328061220e4b3c96084610d7a32c4979830b25c9018600282ad0252000c03283f500c104a6965813721f9018669b9102805b00140218017030d002e61484c6800b002c002802d05e213f2016c43700170014016808f0252191c005806108220172005c02d0252191c00541bd87923b22094c00505e20014016808f0c8e074c2088532805b0014001802d025106361788b64805b00b432280050006063412183cd037a392c0a2c037003a008c0a28a9e837b004c2138562831b0bc40258013088e1f1c04c82be805b00b40018005025304a48d482f1076904a60018570806b012c1da402d805a004c01a402d800a0bc402582bf000a004c0168ed908e500b69f78e7f00aa06f2005c6bf07490016002928f000a13f400292990006463c28d801300964a3401691410926214c21392930c8a002a016c0052532000c8c7851b0016000c8c78645002e4a4c00f908d15ea471a005c0050b124a6c025928d03aa0632002c00507a6002c002914d0006466c009804b256e1f1c26188931112191448b92c88017005c00283d300960014001909f23364b3c95b8e3f15150016002800b000600b418f815306820c1c1c3839301f31dec2c3402d800a000c2f7824308be0ed40098d7e800b001407c802c820f4b048cc8dd1257903e600b86470096000c07c9199009e4af207cc6450c8e000c0578493098e004c8d085c5233d02be8a991571a6e4482027c013094100b6002800b009e00b2034c04100e1013e18f800302a6087c1838393070e088c3bd804b03a6111c0fa82be805b012c001804f2582466495e87011ba200b44438068809f005c094804f25d64bb49f783ee809f012c02782270b8a0f8a027d3ef22aa30a41498220800b001402786470006233c07c86450c8e02bc322804b0c1a041a027c647030d0016005800303c6001418f815304fa376c23383411bd20c1c33983930d6d00160258003000a46848cc85a520c9001600188cf0096013c00280f7a57a34dc96040059db2001407b81bd8d7e4fbc11340058b7a00149f780f78b4a4baa002cbc5111200140f2404f80964294854909d08be013c38080f6830f012c07d83e90b4a0afa017c04b057d002e00581870c8e00bc94980a90b7100be005802f003a4a34947861f21e5002e0de92cf030e00bc00e92b70006466c87e864700164b240548e608017002c6378848837b06f400e802e837b061c0de8647000601a403287c4837b061c3238003037a46948d1870127de469a0dec18703d200bc0058647037a130c00b9154837b4fbc00584c3037907a687d81e9220206642aa41e98c8e07a488281f5884e0b520f4d3ef0aa9079642492f883a739fc9f78472839f012c01686452575061e0c383d3030e017400181c584860e720c3c003030e43f48cd92cf026e4b2a0c3c2e9030d06f600b83e2830f000c03290d9220e341488140a387d2028c0b1c0171d6d028e24980a281a715c48d4408f81a6023c62181532652008c7ab413788d634c2072c70301c9038e071869a800b00141a540e58e02446a062c22b0a2a14a2032c00f0026436202fc2551e9500d63e28069074900be001805f0c8e1914062802f006a012c0ce4035959e4234823906521524294851909d2142146c12a846b04b231e42958ef120e100be062805f0c8a191c00188cf00ca100c025802f09fa17bc02e8037006a0182032c06521b243ec02e9101178a0262032c06509fa4a3494982f105d207d2032c0e500ca04dc0b1406585e2) (q (ReplayFast.packedGroup 6 0x4261c48dbf06cd036e025802b067e147c290816b028e09c413f80310f2a169c27f833b00e610f406d8109075a1d1473f410984ee09fc1388367036a3f5c090810912560d140a4c7411cfd051e19f808306620e8c237833b07b222042d381a502ad0346006801b028e034413e83d90745051e012801b001a0cfc082851f0a4205ac0b981bf024e09a413c817b07ae0eb4a00890105da07e432d8e7e824f020c2748330820b04140a3811e820b04140b5826927b6031c198876711e1041617e895f068605ac0828083066205b4274815102921412082c16b024e041400f811c820b049c0b58105004a0472082c12712be012c01581050a0906060bc823b087a138c42886db113e04e422541279f920bf41c780310b3a169c125895f009605ac00d8017003200fc0938073037e21dc19d84e702f60f641768283000649ac0bec07308b244f436d8437077649ca0bdc367008905b607e816b0106053c045807727f60f6467a41678e0a1a020b1c1b3002e17da0adc16b00e60b94198415982d6243c7eb85ff0b6a18ac2e985d512be01cc07e803f0bed051e17e895f06860824a058103870e140202bc103006219140a3805682ab1c0c93a414f807e020a0a3c17707be0f54166830100d2076208fc20902d60bf44af83d5070e208408f8044828b05ac1d6831d067a0ce449540e9801203a20a1c5b1022504f6178926a808b0554022814e827304e493d849724fd04e624d8493250101ae035813789ae489209ac6330eb60ef2098cb0f081e06d2068c647280a09ec06881dc82531b7c0cd4117821a2a548b1410d81e63ada081c011006103ce07980f78096452a079c3e301e6003408b80f705e2455400d905b229a183c05740f781e6003443e9151084e0f8c1f6852b0816006c44980470f8d03ce89e80eb8006001c05e40d18c8e0342072c343068e077a06bc657001a21f421982a501ca009406b40e5801a084c08140d790fa065432b80d707be0c5c0b093e70e7a0d941f2856f0f321de42d88d9881af0ae416681d906de368a069c23d06060aac12482810cae30841d340ad842623d4a0281f9061a077a01ac74b006a08940564035855e190c254826f006a091a019c003006502c615d83590161034626c827b1751033e329865724ed02ee0c48f72815f1244132406b80d60084147406b80d6028e93a804b0a4901ae9399269013e49ac03580d1211101ae1d58015013e49ac939926900d6028c0b4926f0dca109c22c8461030643b4209913c814749a404f926b24e2117c00a84c1002e44f204fd2750e0a49b404dc2f10e0649e203dc9c304e2086c43f80830e2d01ae0e38059847a385202aceff08d6095c46d86a080a74ac438192ac809b0134003807b0001013600180d70003000404d8001000648da01bc16b0aa616bc15a400180b2015400a80071cfe161c01b8001007211cc0268eb70936014c7648b05168e14ac28285090a16147c2c085a3079e0b8c0c080fb018204d400c80730496476c0ac80ea80a716bc0b58553027101360038e7f0b0e00e42398295002e17cc07d4001800e161c73f801501a6000475b8293009a3b2458d846d078e080c1908169088d01362d785070a6a04c42844001800e00540008495009900de02a80071cfe016400a853304a201ac01b8eb70dee2fc41e2844710960bbc326805308d650341f44037800e005c01b80fa80d7015400385330b0e01640de85cf25f60b148d44037800e14cc100803702da11ca02cc055002a001c72a8059015e03ec04f8ec900d6058a04fc0070b0e39fc11980a30a6605ac00c801702723adc2c085a70526027c22883d5069e06cc7eb40af800e161c73f8015031610a437483830b4a11cc244883d11a20fa43298c9b06aa111a051c00704a2118428c817b1a5e111c23980fb1936028a035c4930279016602a80071caa161c00a806b1d6e0a4c2498005028e1f242238e0307d2190c02c406b8b0e005c0e680fa80ab000c26b80bd154610c431b923b006648e400b81ef20fa16943748055247d00de100800300661afc625806b08b220c4697841704a600da02dc08b0176050c0a8403780b606dc9f780368137001c15f40598526000c05e80070466078c1848e551cfe074c24993ef00b20af416191a925f60bdc62d4065800e161a030c00302f9016e072851280ab12240dc4037a22a1c0c889403585460f42005c49307d500162498893114215144844003800600140058034800b002c00180372332001402a8269048e078c02d80af0016000c1da405b981e191413482470136016a02ac00b00062b5400280c70016000c8d0800504d2002c02a8645048a0a34001919b233a467c2e281670782448202ac00500063b345a68307070e09b201bc00b0006469438280370016000c0c6919c806f00dc001800b234900de0058003006e466438286450c8e002c001805521b646bc2e391ac80ab002c001919d05d2436201bc00b0006466400580032336002c00190d900ca1184001800b0e02469c9f786bd2345002e002800303c6002c02a82690cfa0914030803700460b04233824e80c3001402a8c0f0c8a0184067801901e64b0497289f923ad03ce02a800504d2033c005809b188202bc03092da819f018402a800b000a303c1348245051a191407992c080c31c14002800b00aa09a46078c4103c6) (ReplayFast.packedGroup 6 0x8c015805b002208f41258045069e0e241b380eb00ae116493580370b021f3c3118621008211f413b85230091015e02080230056004411e816b004e01141c4814500e6056c31c81b5007e257c495808d068a02442914041804600ac008823d02d6009c022838900b60d9c075834f049618b431286330f9e16042d9926b006e116403980c100d100de57b925c804f008c00c80270082208401b40418032004401180bd049600ac0b5804105de015c090895f0a16248c29186330c721164a47405780220c14020c027006f03f44954027804e006402d8011047a008c0af824b02d63f5c0a8834f07120d9c2c085b30b4216ac075926b006e063c0df815724b900de0b581511fae0e2402d83670b4200ac01b8121067203fc4af403780223f5c1c483048047007c0b5802302a2016c00b8fd70b1e16840158037002e18cc034403782d6008c0a8805b002e3f5c2c785a10a7a00ac008823d028a00dc0df804103da0b641a2807a8047005c0b5802300de015a011c1a9005605ac011852302c5008e008823d002e00dc4df838f02d607b402082d9068a08242b9802300af022c0394023802e008c125802b08b21ab421a80570faa0e5202bc0110056392c1e6819d1552135a020c01100b605ac0364037803e005c015816b006e01bc099403782d601cc17e802b031e148c2e9808b02a1004602d802b02d6010400b8011121e05440d381a10b1e00dc13982cd00920bfc0c785230116176c03940378022243c0b5804102a2069c02d80170342163c1ad802b0662350c03781b505fe04ca008c0110b5600da008c02b002216842c3401180220cc40208071017201e402b802b0b6a06fc0c782ff038611e41664011808201c405c807900ae005c01585d51d1e032c2da801116e611ea038c07900ae05ac038807304fa175423e40798082005c015816b0c5a18cc00f806880af01e4020802100b605ac0a88057012e2cb203cc02b0b66161a020c03702d6010404a8072808301e400c816b008218842ea87ce80831164020827304fa01e40b58003003649d489e801d00b600ac09982ff059a070c176890f1fae3f3c2c080ab030a11f493584e708921b6c44d8139276a059c044409580f2006400d814502d600ac01f895f011a148c2ba809183da01ee39f8394808301e400c816b01060cc4093814f15d2010405f895f03ba070c0468fcf1d1d01e60b5807900f618ac319863901221f3c2d9847d04fa054c0788082812305ac03d86330c7218ac09180910ec60e7c0418f5303ba054c74787991a2901ee03c816b00f602441cf8331024e06fc2ed85d512be05b40a8409182420bfc495407b805605ac2fb855f0f9d01e6015816b0c42188c2d58151034a01a629185f680b7016c015816b00d201ec4af803700f222c45fa8363121e3f5c2d080910a4601cc319847c811b18842e987ce80f7016c015807b002e053c09280d90326051c0ac407b80d2016c015816b00f609c4046807902e61f3c2da8407124617da046c07b04c600ac01b83630666243c1a185a1026501ee034805b02d6020c198812700de11f4440808d08dd01be31585db0bed01a6037802500d101be00c805b005605ac4af806f04e2007c49188570a4501be4af801900b6020c19881270bb611f4440801f08dd01a6034805b02d60484037836306ae06d40ad8263099e049c6a1807b08fa175407e815080df03f47eb406986ba0a1a02dc06f006f161c015c16b005616bc01b8151012e115a015c16b020a142c290851f0056008400b801f00b601c4039824b08b201a40d4833b013a243c1a7809500da000c1d08401110a4cec11d925c812b05ac08285210a3e00ac02d807300d206a40df84e7012a025c0258017148a008436d80a5211249cc2c1842924d10296015806902d60414290851f00b601c404e890f00e606a41348363037e139c0258017148a1164125801f0a1610c4a478d95002a0bbc4448887125602941d484b9076210d4851409d82d60414290851f0056016c039806903520cec0d3809500e2008400f80170b6213fc0a68249028a05ac03682cd05fe24ac07283b10c7e0522036c23104b901a60b581050a42147c015805b00e601c400f80171fae0f740a882c9013a08fc1d7858e8057041428f852102d60cfc015806900e6030406d4069820a00ac00c810b0a3e01a419f806d01be034419f80f507123fda07ac16b121e01142d383d507b20cec14140d18056041419f8069021601b406f852101a200640bc827108fa189407a824881bf147c0b58fd702a20e242d381c106760424131832d01be081a0bcc1791fae0e241d7823f06cd05e63d683b70c4a057c138847c82170cfc082851f0a42049c06dc1bf0b4e1a6c73f406980560414290816b01b60cc409380691205036e068800324d600ac00c833f020a147c290816b049609a402b85810b4e06fc06080730156139c06d8fd70f5a05f206dc34f02f210da015c0d1067e041428f8521009605ac01580db02e606fc093824b0216000c935827304d209e489e80570b0205ec0c08fd7069e0d9c1d78156830303f40d181d1125505ee932908701d2497a0abc1812279042e082816b01a2036c0b980db0a3e14840df8127067e012c01581571256502c1a2816b067205ec085873f1cfd05ee1e5815082af048407e8fd7071204240a3c26305ad)))) (q (q (ReplayFast.packedGroup 6 0x769f78391003a0172016c02d00c3002403080071ca9018600480032471016e02592b7001200cc01740438d66002201dc52b112100b6030800880170024019800305160e02004c009001600b412481f70c8100b6005807b011a002400d8043005a0094014803b01220a0411f808b11ea02b432b88b700b5022e004807b0016022a048c00b008601ec22281e0811b008400440898a821d1202dc7c71126016a042c4eb0df5016e61484d10c261022005c0090036011c005802900f6191c021803b0f8e22247308107072a046c318400b8012006c014807b0c8e0084021803b00162a7c72583d3033a124c0748565079d002e03d80090076010c01086470052006c005864508d20214466805a810b002401d807b0042191c014801b0016002400d804300f6233402382e9094206da005c5871caa03ec75b8047001612642c3405ba1fa4b2c96492b7185211ac2f44057a16a42bc82e90b121661614474404380f600248068043003609a4011802100ee05dc02b82ff00b60e0202bc07b04d200240ec867d09b1010e044805700860e5404280090cb601ec014900d1df20a7c09582a7004a0d7411a83b8810b002432d807b010a40340468267025606b406680e6811b01ec00481d904261db2044c009004a002403d8057010a010c04483df280a409c19e81ad07290226004801b00ae010ca0080a107320e2c07c405780f6010c17f800900b6161a021c00900f6403402b83f100f60024012801b00ae0a7c048863f0086022402d83df042606c481381d9067a07e411f877a8113010c03d8009004a006c02b829f012219141568021201a00ec0468088812314846b485d9023902363c482ab2935010e03d800900ae0a7c32282ad00360094010900d0076010c0b780d30113012c21d863f011239fc07181bf0a3e024c29b812f0afd015e03d8009004a006c1ea83d7054e015c045c05b0061015e02b824503ae0282044c481018610ec0ae407b847a002201fc03f0c8a085c328813f1f5e04d475340798c661d6a01fc645007e309c7d783bc80d7005c22d40098756012c9348089001210a40358079227a1abc158803b24d6155c2c080ef0116073403d408b9592122493a8701019e1b72044c079227a020e00b908880f700ec935845f00f64394135831280f709a4138922a80f300ec935849300f201ec17484c7007649ac0098b4121ae461c06385c5231101ee035803b24d63bdc3228b41098d01e601d926b092601ac03d8ef7098e191400a807880f700ec935927509260fac035870324f2131c00a807924de171484492710c8e0862035d275009601ac708803b24d60ba4939807b24e2031c876407b807649ac22f803d033249ba03cc45b002e02f202ec05d05c612ba00ec5990c7e18cc227801c807700ec04f407582aa49e201dc03b047900fe1098651007d01ce0de858680af015c06e4071802a127a037c00324d501b614c8491104e2ee41fb8d9a80d30004003843680b74034058405784ce0902022d1c5009a471a01dc03b05e2011201dc03b00610116270803b8076006c322804505e2016c223804700ad016e02282f1005d011603a803b0036011c0228057884e02ea022c045007600a496040458e0a00ec01492b88077000c04f403785e249e200ec0c50a9d004601b801d002206642818e14806f0044321823d003a02a470a400180060004917401d81d6001c00180110c860134917878509ae1fc491b401180220114003803b1fb6007401b804d247a48e483e922f17ea0cbc874404580220114051403b8022011407580a2806f00440258045000612ec7854011808a00ec178803724d249ac02b922300220ba48764057a4de109c2d880150aad00de01d8043000e00da01dc04500ae49a40018007151a00ea02bc057008a0eaa02bc003000e03ac26b8785006d00ee001803a806f000c01b4045808a507c2708c4d047a015c77880250aa216c40f9940503861e0a02bc275009308440ee40458c8e08f2008cfc91de215b4323801104fa0c7c5b984670a5205d41834041800649d40018524807f309c3444031989a39fa015d3ef1c21009e02692688047016c0118083024e00ac0138031125601140a78fd70b3e032402083d7007d010601880231256053c041816b008a049c02d802b1fae167c064801f0b1d00c6015805b0062008c0938027066217540df85ff1fae00440204027804600443158623031e012402b8fd70f16009c15083a280af00ac0c7801100b60102024c02b0046063c008805b0a02010649088f6806300ac02d890f070e00c2015c049003e0044015823d0046049c19880410baa16ac0df816b03da051402b857500f5015e0088023024e0cc402085d50b5606fc024818f02060822024c02306621164008823d008216cc075926b0b02112444c935d017a047c2858d94808305ac0a88041008b008c093833101060bf4495818f0bb6053c0df81a9034a03241f393fa8083243c1ad801100820824487836106b605ac0a88011060a008c19885db00560f9c1d185230c460a82020c16b02a2008c0458082806f0134917402380b6008c1ea8037121e0d84018403f802e007c9fd403782d600dc315862d0ba617544af8073007e05ac2fb801f0c7100de011802787ae0f54008802b060a04ca011c05b02d6008c013804507120d9c2f3802702d6) (q (ReplayFast.packedGroup 6 0x126c0238429251e264c2e691f0804f002c025804d00d1005601f802709ae00bc0088015006249c402484a124d50126017800b05e2016a018c03f004e135c0058072804f000c017800f007e002c92e8031004e088c84483a103160152013c02f000649d4708800f0c8a00bc01f80030022002c92e803124ea0774125804b0c9a101417985090e0649e42d68027006f01b4086801700c100be01b803f047a003c008802f062e085c322831908ba015c024800b090a092c4138421033604c437a8ea680af00fc00892eb00664412024c03f0022002c94a805f21e500fe00c800f0036015c02592bf047a1214010824b008e366c07b402f847a085c3228651007e01243878339027e00bc03c86fa805f04fc042868c801f003c025806300ce4aec02592bf00224af4370802101ee0a6401782f1256e30a46324067801e0062031c00f00af012c005928c804f49ac03780070b7d003e013800f00164a4a007c027009a003c937403d813649d2007c00f004e00848a892e3004a474401e919f004648142ae88b2807b004c21284290036428a007c00f004e4402018c04d24e5009e21380310016009c01e800324ea008408b878100c6015c9504063884e002c178843708e60a644744057884e1e040318057260d00f626b823d001601c493a4027806200f426b8067047a009c005807080cf109c005845f0f02064437288870652019c039c1e300e3001c02d406780ce005c8534067851e44f201ec11b0079015e14c8114807b00c4033842700ae1e0401e915480af00c403880670022002c025801b00e605c4848905d0532015a039d0b505e21c0c863407180ce000c213913d0f02026c0374067800600849398027007b117c01e403180224b84008800b252a003c0188067084e071c00892eb0042454c41382991922126c44793eb267623840438de7097a02dc168837509b61dc412f92f110ba0bc43fa92cb07d602d2033c00300f900c6008823d00ce49c2007c071006600c4007801125c2481c97580730b5e006c2ac90a480e7003c23f86ab259501c6038803300f901c601980678022002c02692948067017c12a803308d600c4007870300e2078c03984011b4222143f0933b1196373403383c3192a213c16584db070a0e6c1a9886d10d61fd4430868f00fe02cc14e86c5159101fe26d8cf3010217a409d407384aa11ac00787130a2e146c0e5884f11b623743f187c900ce32541bb839b287e0592038c05f00661c0c018804d24f201c42d8805f00661c0c02692790022044a038c04d23dd017e01880710b02017c007800b1c920d7c21b40718232141a02fc00b00be16bc947405f801648042d686b0806700cc0059298806711ac018800f04aa3b8401980670fc6236c42785c910a20f0c64a839b06f208a43c68695121900ce0078033109e1f1446d403380660cdc11689150d1e1f4c23582f9001e108c213805f1e86373202fd3c504aa0f0c16580b30f8a33cc46d8c7f0d3d00ce007876b00bd00c6038807f00e600c40078011047a4bc477f810111b600cc974407f80e201cc0078011047a3bfc08088db00fe21f4970407f801e3b8425080330a161c74964407180fe01cc018804d00e249e203fc073009a01f6008927080e701cc178800f00f70044005929509424a3a039c03100164a72038c46b001e35fc174850b0e3a49aa02ec00b238d00c63b0800b086e0d44026800f002229f42c9810104960954970923f090a49c2008c05d047a191c008803080bb004402cc00b00b5004602e801b00b2000c70a8059000600442d6858100e201746ed865324d649bc93980190922112c44d8017267e3244079401180b201746ed80030022002c93a8073011e005c93580f31c22194c29a925d23de49cc00c807d008901ce02c800300e249bc8768111003101c602c80030a0605a470a405d85e2017402c8ddb000601c432b8e1480e3017402c804b00d6011c2688e6100e218c40c585c280e342a40c592f280d7000c70a405d80b2376c3238003189a194c02e808f24d60186844927300320e840c5405d80060dfc178800324d64224939818b0031016611e804b00b202f402e806b026e48943e38c9b013248a202ec0bd0016012c026923109ae005c64d8071020248ca02cc05d000e016202ec007047a05a400a8019020249ba02dc437009a01d202ad275004f1c0c0134043801610da01bc021021900d600d86d1079200e42a78b5d029500ce12a846b066e1a7c2108128805b00fc2424027806e49aa00ed269211203a493840198016012c013928c8017002400c8007003a002c1f4401d809600b496080090032001c73f801d02d2010c223402d801200640038e7f003a012c38192c500164bc40b4804325d1002e00e84a10015007600a80198012000c05e8017003a0b3c00c800b20fa43a421480ec803b002400180bd002e006426b82b10016220483e81ef10e248fa00cc009000615a2005c0090006016c030800b017a01fc26b400b80c20024019805b00e6002c2398015039203ec00b80191d6e2d1c245400b80c20024019805b002a072407d801900120184019805b005a00540e480fb0086111c01a83e900e61afc1c8858107921f1405d87c1106220f446d8423102e050400e800b0a660dc4556825708d63b8402a8d63051a1a7c38981fd03fe07ac9ef831123ad) (ReplayFast.packedGroup 5 0x3c002928b000e4632002c00d0002000c89e8493000a00440cc811300760fb2007c001017a000c006927500160044025927d2306004c28d81130b023922005c001017a002c006806a80170034001801124e2000c006800524ea000489e804b001e49a401c926b0b8a49bc322802a800f19749af8dd08003005c00a8003001600040038019009648c401990e6800f005400380170085006600a800b0022000c00c804d2469006600a80110016005c0038052802f013400ac00d002249c4000800f801a43b4019801880030034008800b002e0004007801d0006007c037804524e2117c00a401d8002003470a8001021e18da00ac00d003249dc84485311001003e1788e7f00030034007844300aa003c0028039002e0002007c00f001a01bc0018017001a004493883a109410006026800d0016012c00c80012532029c8c7400f802e003400881ef00f60134192926a801b008401381f1003600740078015001a009c40d80231042076200ec01b001e00540028039004a195c006802710361214071831706320074008800b00960e343178763280e13640da816103b20a942dd850701c20cd43c84027801a003c01280150036009c0168217042608440ca81b5071a1d8a016c00f004a001400a8011001a195c00d80270c5e00e40258089001600740fc82b3054a065c32280d70c2616ec28380470355009e0078005001a21f401382130571009e00a800d003a003c002865703f20a940138821060e0d143a083e502fe4fbc0eb8076804f001432b81f9051a003c012812d002a003443e819503b2233c12582cd0f8a0d34428875504721e7c1f2803500f5008e18b881b0ff9007601083c9002a008c008804b003a4af495b804f2331007601383c90022050c1f4801d1ca9009e00d8011028603ea00ec0e91d6d0056010800f0e42001435f80110096003400d8015039e4af487d819f21390056006887d00220054880803325c1005600d82a90201003e02584d11cfe0bc401080f30036398424983eb0c610016013802f000a071c11e813d000a0054013803f0022071c11e927104a600dc9394005801e00fc008800b00a20074016802f006203cc1788004806300fc017802700220bc4010927124e649ac22f80af01050076007803f001606640284005807e002c0288015004e003c008804b24e649ac14c80050f9208e406a801c805f009c017801b00e900be0178015004e003c8539089047a1214010824b008e366c82d402f807e10a402c8473002a00fc007823d090a008412588271d6d00560138015001e00fc008800b252a4a5c92e801b047a4234106828d004200948a0805d01d2))) (q (ReplayFast.packedGroup 2 0x260008d3880070004001800b00ca0022001c00100160024001923b001600240018aa28017000427e400780020eaa002ce4b0003001c000800501d6010a003c04d000b00340089271001a001c93584ad0009001e006803c800b000405e8003001a0154005800d000202f4001913d002249d4381870124f2) (q (ReplayFast.packedGroup 1 0x454f800100360e5432d8ddb0019003e014800a801b003400740118042002a007c0010bdd00360008047033a10a4074844d07a5002e00480010081) (ReplayFast.packedGroup 0 0x402680028003001c11e81c70012002c008800f000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38742 : (runProg 6 (evenMask 217) (s38742,get4 s38742 0) p38742).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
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
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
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
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6281 := (m.poolC false [10, 57] [15] 0 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6523 := (m.poolC false [24, 57] [63] 0 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [15] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h5 h9 h25 h34 h50 h57 h67 h89 h98 h117 h122 h127
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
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
  have good : Claims4 f s38742 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3425,Z6630,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z992,(R Z4936 u127 127),(R (R Z7436 u25 25) u89 89),Z992⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u50 50),(R Z5417 u127 127),(R (R u34 (R Z1737 u33 33) 34) u50 50),(R (R u34 (R Z1737 u33 33) 34) u50 50)⟩,⟨(R u112 Z2432 112),Z6022,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z310,Z3632,Z6799,Z310⟩,⟨Z1142,Z5065,Z7608,Z1142⟩,⟨(R Z1973 u98 98),Z5542,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2672,Z6165,Z2672,Z2672⟩⟩,⟨⟨Z545,Z3861,(R (R Z6986 u25 25) u89 89),Z545⟩,⟨Z1350,Z5199,(R Z7788 u122 122),Z1350⟩,⟨(R (R Z2130 u97 97) u121 121),Z5669,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R u57 (R u49 Z2895 49) 57),Z6348,(R u57 (R u49 Z2895 49) 57),(R u57 (R u49 Z2895 49) 57)⟩⟩,⟨⟨Z721,Z4784,Z7215,Z721⟩,⟨(R u32 Z1533 32),Z5320,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2295,(R Z5816 u127 127),Z2295,Z2295⟩,⟨(R (R Z3156 u117 117) u121 121),Z6486,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3456,Z6674,(R u67 (R u65 Z126 65) 67)⟩,⟨Z1030,Z4960,Z7479,Z1030⟩,⟨Z1818,Z5458,Z1818,Z1818⟩,⟨(R u112 Z2472 112),Z6056,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z354,Z3670,(R (R Z6832 u25 25) u89 89),Z354⟩,⟨Z1177,Z5089,(R Z7664 u122 122),Z1177⟩,⟨Z1999,Z5568,Z1999,Z1999⟩,⟨(R (R Z2759 u50 50) u53 53),Z6212,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z594,Z3883,(R (R Z7042 u25 25) u89 89),Z594⟩,⟨(R Z1409 u89 89),Z5236,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2169,Z5708,Z2169,Z2169⟩,⟨Z2999,Z6381,Z2999,Z2999⟩⟩,⟨⟨Z761,Z4843,(R (R Z7243 u25 25) u89 89),Z761⟩,⟨(R u32 Z1577 32),Z5353,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2331,Z5864,Z2331,Z2331⟩,⟨Z3234,(R (R Z6510 u25 25) u89 89),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z3509,Z6714,(R u67 Z173 67)⟩,⟨(R (R Z1089 u69 69) u81 81),Z4992,(R (R Z7518 u25 25) u89 89),(R (R Z1089 u69 69) u81 81)⟩,⟨(R Z1870 u98 98),Z5484,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),(R Z6092 u122 122),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121)⟩⟩,⟨⟨Z392,Z3759,Z6867,Z392⟩,⟨Z1199,Z5120,(R (R (R Z7702 u25 25) u89 89) u122 122),Z1199⟩,⟨Z2026,Z5598,Z2026,Z2026⟩,⟨Z2795,Z6264,Z2795,Z2795⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4746,(R (R Z7107 u25 25) u89 89),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1450 96),Z5261,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2227,Z5748,Z2227,Z2227⟩,⟨(R Z3049 u121 121),Z6414,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z4882 u127 127),(R (R Z7309 u25 25) u89 89),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1630 32),Z5375,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2350 48),(R Z5943 u122 122),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3323,Z6569,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z267,Z3540,Z6742,Z267⟩,⟨Z1122,Z5023,Z7570,Z1122⟩,⟨(R u34 Z1931 34),Z5516,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨Z2628,(R (R Z6128 u25 25) u89 89),Z2628,Z2628⟩⟩,⟨⟨Z504,Z3821,(R (R Z6935 u25 25) u89 89),Z504⟩,⟨(R u96 Z1236 96),Z5152,(R (R Z7718 u25 25) u89 89),(R u96 Z1236 96)⟩,⟨(R u112 Z2064 112),(R Z5631 u127 127),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2841,Z6300,Z2841,Z2841⟩⟩,⟨⟨Z679,Z4764,Z7153,Z679⟩,⟨Z1508,Z5289,Z1508,Z1508⟩,⟨(R u48 Z2253 48),Z5783,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3105,(R (R Z6449 u25 25) u89 89),Z3105,Z3105⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4918,(R Z7380 u122 122),(R (R Z934 u66 66) u81 81)⟩,⟨(R u96 Z1649 96),Z5394,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2388 112),(R (R Z5985 u25 25) u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3375,Z6600,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3433,Z6640,(R u34 (R u1 Z39 1) 34)⟩,⟨Z1005,Z4941,(R (R Z7440 u25 25) u89 89),Z1005⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5422,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2457 48),Z6030,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3641,(R (R Z6807 u25 25) u89 89),(R (R Z326 u3 3) u5 5)⟩,⟨Z1146,Z5069,Z7618,Z1146⟩,⟨Z1977,Z5548,Z1977,Z1977⟩,⟨Z2676,Z6174,Z2676,Z2676⟩⟩,⟨⟨(R u67 Z555 67),Z3866,(R (R Z6990 u25 25) u89 89),(R u67 Z555 67)⟩,⟨(R (R Z1357 u89 89) u122 122),Z5213,Z7818,(R (R Z1357 u89 89) u122 122)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z5683,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨(R u57 (R u49 Z2907 49) 57),Z6354,(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩⟩,⟨⟨Z736,Z4792,Z7222,Z736⟩,⟨(R u96 Z1547 96),Z5330,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2310,Z5832,Z2310,Z2310⟩,⟨Z3175,(R (R Z6497 u25 25) u89 89),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3465,Z6684,(R u67 (R u65 Z130 65) 67)⟩,⟨Z1037,Z4969,Z7495,Z1037⟩,⟨(R u34 Z1822 34),(R Z5463 u127 127),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u112 Z2476 112),Z6066,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z360,Z3686,(R (R (R Z6836 u25 25) u89 89) u122 122),Z360⟩,⟨Z1186,Z5097,Z7676,Z1186⟩,⟨Z2007,Z5577,Z2007,Z2007⟩,⟨Z2774,Z6228,Z2774,Z2774⟩⟩,⟨⟨Z607,Z4733,(R Z7050 u122 122),Z607⟩,⟨(R u32 Z1419 32),Z5241,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R Z2188 u98 98) u122 122),Z5715,(R (R Z2188 u98 98) u122 122),(R (R Z2188 u98 98) u122 122)⟩,⟨Z3006,Z6388,Z3006,Z3006⟩⟩,⟨⟨Z765,Z4854,(R (R Z7247 u25 25) u89 89),Z765⟩,⟨(R u32 Z1581 32),Z5359,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2335,Z5869,Z2335,Z2335⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z6517 u25 25) u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3515,Z6722,(R u67 Z177 67)⟩,⟨(R (R (R Z1094 u69 69) u81 81) u117 117),Z4996,Z7531,(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z5493 u127 127),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2574 u98 98) u122 122),Z6110,(R (R Z2574 u98 98) u122 122),(R (R Z2574 u98 98) u122 122)⟩⟩,⟨⟨Z404,Z3763,(R Z6881 u122 122),Z404⟩,⟨(R u32 Z1206 32),Z5133,(R (R Z7706 u25 25) u89 89),(R u32 Z1206 32)⟩,⟨(R u48 Z2032 48),Z5604,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2810 u51 51) u53 53),Z6276,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z648,(R Z4750 u127 127),(R Z7115 u122 122),Z648⟩,⟨(R u96 Z1457 96),Z5266,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2235,Z5754,Z2235,Z2235⟩,⟨Z3054,Z6422,Z3054,Z3054⟩⟩,⟨⟨Z894,(R Z4903 u127 127),Z7339,Z894⟩,⟨(R u32 Z1636 32),Z5379,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2360 48),Z5960,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3328,Z6576,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z287,Z3589,Z6760,Z287⟩,⟨Z1127,(R Z5041 u127 127),(R (R Z7579 u25 25) u89 89),Z1127⟩,⟨(R u34 Z1942 34),Z5526,(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨Z2648,Z6138,Z2648,Z2648⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z3826,(R (R Z6948 u25 25) u89 89),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1244 96),Z5167,(R (R Z7722 u25 25) u89 89),(R u96 Z1244 96)⟩,⟨(R u112 Z2071 112),(R Z5646 u127 127),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2865,(R (R Z6308 u25 25) u89 89),Z2865,Z2865⟩⟩,⟨⟨Z697,Z4769,Z7168,Z697⟩,⟨(R Z1515 u89 89),Z5303,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2260 48),(R Z5788 u127 127),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u57 Z3111 57),Z6460,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4922,(R Z7408 u122 122),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1653 96),(R Z5402 u127 127),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2403 48),Z5996,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3385,Z6608,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3439,Z6656,(R u1 Z43 1)⟩,⟨Z1016,Z4946,Z7455,Z1016⟩,⟨Z1797,(R Z5430 u127 127),Z1797,Z1797⟩,⟨(R u48 Z2462 48),Z6040,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z334,Z3649,Z6821,Z334⟩,⟨Z1155,Z5073,(R (R Z7636 u25 25) u89 89),Z1155⟩,⟨Z1989,Z5557,Z1989,Z1989⟩,⟨Z2680,Z6186,Z2680,Z2680⟩⟩,⟨⟨(R Z561 u73 73),Z3875,(R Z7019 u122 122),(R Z561 u73 73)⟩,⟨Z1377,(R Z5221 u127 127),Z7825,Z1377⟩,⟨(R u34 Z2145 34),Z5694,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u57 Z2950 57),(R (R Z6360 u25 25) u89 89),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z740,Z4805,Z7231,Z740⟩,⟨(R u96 Z1557 96),Z5336,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2316,(R Z5837 u127 127),Z2316,Z2316⟩,⟨Z3184,(R (R Z6501 u25 25) u89 89),Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z158,Z3495,Z6696,Z158⟩,⟨Z1041,Z4973,Z7503,Z1041⟩,⟨Z1843,(R Z5472 u127 127),Z1843,Z1843⟩,⟨(R u112 Z2480 112),Z6078,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z377,Z3710,Z6857,Z377⟩,⟨Z1190,Z5104,Z7681,Z1190⟩,⟨Z2016,Z5582,Z2016,Z2016⟩,⟨Z2779,Z6242,Z2779,Z2779⟩⟩,⟨⟨Z616,Z4737,Z7073,Z616⟩,⟨(R u32 Z1426 32),Z5250,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2209,Z5727,Z2209,Z2209⟩,⟨Z3018,Z6394,Z3018,Z3018⟩⟩,⟨⟨Z774,Z4862,Z7270,Z774⟩,⟨(R u96 Z1601 96),Z5367,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2340,Z5875,Z2340,Z2340⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z6522 u25 25) u89 89) u122 122),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z187,Z3524,Z6727,Z187⟩,⟨Z1101,Z5006,Z7541,Z1101⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z5507 u127 127),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2605 113),Z6116,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z472,Z3799,Z6894,Z472⟩,⟨(R u32 Z1215 32),Z5140,(R (R Z7710 u25 25) u89 89),(R u32 Z1215 32)⟩,⟨(R u48 Z2041 48),Z5612,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2823,(R Z6282 u122 122),Z2823,Z2823⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4754,(R (R Z7122 u25 25) u89 89),(R (R Z666 u69 69) u73 73)⟩,⟨Z1486,Z5272,Z1486,Z1486⟩,⟨Z2239,Z5765,Z2239,Z2239⟩,⟨Z3078,Z6434,Z3078,Z3078⟩⟩,⟨⟨Z920,Z4907,(R (R Z7347 u25 25) u89 89),Z920⟩,⟨(R u32 Z1640 32),Z5383,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2364 48),Z5968,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3337,Z6582,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3613,(R (R Z6782 u25 25) u89 89),(R (R Z294 u66 66) u69 69)⟩,⟨Z1131,Z5057,(R (R Z7583 u25 25) u89 89),Z1131⟩,⟨Z1954,Z5533,Z1954,Z1954⟩,⟨(R (R Z2652 u50 50) u51 51),Z6148,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z519,Z3830,Z6966,Z519⟩,⟨Z1322,Z5184,(R (R Z7726 u25 25) u89 89),Z1322⟩,⟨Z2079,(R Z5651 u127 127),Z2079,Z2079⟩,⟨Z2876,Z6322,Z2876,Z2876⟩⟩,⟨⟨Z705,Z4774,(R Z7185 u122 122),Z705⟩,⟨Z1519,Z5308,Z1519,Z1519⟩,⟨(R u112 Z2275 112),Z5794,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u57 Z3118 57),Z6470,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u67 Z970 67),Z4927,(R (R Z7423 u25 25) u89 89),(R u67 Z970 67)⟩,⟨(R u96 Z1657 96),Z5409,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2407 48),Z6006,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3394,Z6616,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3447,Z6668,(R u67 (R u65 Z116 65) 67)⟩,⟨Z1025,Z4956,(R Z7471 u122 122),Z1025⟩,⟨(R u67 Z1801 67),(R Z5453 u127 127),(R u67 Z1801 67),(R u67 Z1801 67)⟩,⟨(R u48 Z2467 48),Z6046,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R u67 Z345 67),Z3661,Z6825,(R u67 Z345 67)⟩,⟨Z1164,Z5079,(R (R (R Z7640 u25 25) u89 89) u122 122),Z1164⟩,⟨Z1995,Z5563,Z1995,Z1995⟩,⟨Z2750,Z6202,Z2750,Z2750⟩⟩,⟨⟨Z588,Z3879,(R Z7035 u122 122),Z588⟩,⟨Z1404,Z5229,Z7844,Z1404⟩,⟨Z2155,Z5702,Z2155,Z2155⟩,⟨Z2958,Z6370,Z2958,Z2958⟩⟩,⟨⟨Z745,Z4818,(R (R Z7239 u25 25) u89 89),Z745⟩,⟨(R u96 Z1561 96),Z5343,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2326,Z5857,Z2326,Z2326⟩,⟨(R Z3210 u122 122),(R (R Z6505 u25 25) u89 89),(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3501,(R Z6705 u122 122),(R Z163 u3 3)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4981,(R (R Z7514 u25 25) u89 89),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R Z1866 u98 98),Z5478,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u112 Z2484 112),Z6086,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z382,Z3739,Z6861,Z382⟩,⟨Z1195,Z5110,(R (R Z7698 u25 25) u89 89),Z1195⟩,⟨Z2020,Z5589,Z2020,Z2020⟩,⟨(R Z2783 u117 117),(R (R Z6250 u25 25) u89 89),(R Z2783 u117 117),(R Z2783 u117 117)⟩⟩,⟨⟨Z622,Z4742,(R (R Z7084 u25 25) u89 89),Z622⟩,⟨(R u96 Z1440 96),(R Z5257 u127 127),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2219,Z5744,Z2219,Z2219⟩,⟨Z3045,Z6404,Z3045,Z3045⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4868,(R Z7280 u122 122),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1624 u127 127),Z5371,(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨Z2344,Z5923,Z2344,Z2344⟩,⟨Z3318,(R (R Z6528 u25 25) u89 89),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z261,Z3530,Z6736,Z261⟩,⟨Z1116,Z5014,(R Z7565 u122 122),Z1116⟩,⟨Z1924,Z5512,Z1924,Z1924⟩,⟨(R u113 Z2615 113),Z6124,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z484 u9 9),Z3813,(R (R Z6906 u25 25) u89 89),(R Z484 u9 9)⟩,⟨(R u32 Z1221 32),Z5145,(R (R Z7714 u25 25) u89 89),(R u32 Z1221 32)⟩,⟨(R u48 Z2048 48),Z5619,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2836 u117 117),Z6290,(R Z2836 u117 117),(R Z2836 u117 117)⟩⟩,⟨⟨Z671,Z4760,(R (R Z7126 u25 25) u89 89),Z671⟩,⟨Z1501,Z5280,Z1501,Z1501⟩,⟨(R u48 Z2243 48),Z5775,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3100 u122 122),Z6442,(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4913,(R (R Z7351 u25 25) u89 89),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1645 96),Z5388,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2378 112),Z5978,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3352,(R Z6590 u122 122),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3617,Z6793,(R Z299 u66 66)⟩,⟨Z1138,Z5061,(R (R Z7587 u25 25) u89 89),Z1138⟩,⟨Z1966,Z5538,Z1966,Z1966⟩,⟨Z2666,Z6156,Z2666,Z2666⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3854,Z6980,(R (R Z534 u3 3) u9 9)⟩,⟨(R Z1328 u25 25),(R Z5191 u127 127),(R (R (R Z7730 u25 25) u89 89) u122 122),(R Z1328 u25 25)⟩,⟨(R u57 Z2089 57),Z5660,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2888,Z6332,Z2888,Z2888⟩⟩,⟨⟨Z715,Z4778,Z7208,Z715⟩,⟨(R u32 Z1523 32),Z5314,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2285 112),Z5811,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R (R (R Z3152 u117 117) u121 121) u127 127),Z6478,(R (R (R Z3152 u117 117) u121 121) u127 127),(R (R (R Z3152 u117 117) u121 121) u127 127)⟩⟩,⟨⟨(R Z984 u81 81),Z4932,Z7430,(R Z984 u81 81)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u50 50),Z5413,(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R u34 (R Z1733 u33 33) 34) u50 50)⟩,⟨(R u48 Z2411 48),Z6014,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3412,Z6622,Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3427,Z6632,(R u1 Z36 1)⟩,⟨Z993,Z4937,(R (R Z7437 u25 25) u89 89),Z993⟩,⟨Z1765,Z5418,Z1765,Z1765⟩,⟨(R u112 Z2434 112),Z6024,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z320,Z3633,Z6800,Z320⟩,⟨Z1143,Z5066,Z7613,Z1143⟩,⟨Z1974,Z5543,Z1974,Z1974⟩,⟨Z2673,Z6166,Z2673,Z2673⟩⟩,⟨⟨(R u67 Z546 67),Z3862,(R (R Z6987 u25 25) u89 89),(R u67 Z546 67)⟩,⟨(R Z1354 u89 89),Z5202,Z7803,(R Z1354 u89 89)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z5671 u127 127),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u57 (R u49 Z2898 49) 57),Z6349,(R u57 (R u49 Z2898 49) 57),(R u57 (R u49 Z2898 49) 57)⟩⟩,⟨⟨Z723,Z4785,Z7218,Z723⟩,⟨(R u32 Z1534 32),Z5321,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2300,Z5824,Z2300,Z2300⟩,⟨(R (R (R Z3157 u117 117) u121 121) u127 127),Z6488,(R (R (R Z3157 u117 117) u121 121) u127 127),(R (R (R Z3157 u117 117) u121 121) u127 127)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3458,Z6676,(R u67 (R u65 Z127 65) 67)⟩,⟨Z1031,Z4961,(R (R Z7490 u25 25) u89 89),Z1031⟩,⟨(R u34 Z1819 34),Z5459,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u112 Z2473 112),(R (R Z6058 u25 25) u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z356,Z3672,(R (R Z6833 u25 25) u89 89),Z356⟩,⟨Z1178,Z5091,(R Z7670 u122 122),Z1178⟩,⟨Z2002,(R Z5571 u127 127),Z2002,Z2002⟩,⟨Z2771,Z6214,Z2771,Z2771⟩⟩,⟨⟨Z595,Z3884,Z7046,Z595⟩,⟨Z1411,Z5238,Z1411,Z1411⟩,⟨(R (R Z2183 u98 98) u122 122),Z5712,(R (R Z2183 u98 98) u122 122),(R (R Z2183 u98 98) u122 122)⟩,⟨(R u57 Z3000 57),Z6384,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z762,Z4846,(R (R Z7244 u25 25) u89 89),Z762⟩,⟨(R u32 Z1578 32),Z5354,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2332,(R Z5865 u127 127),Z2332,Z2332⟩,⟨Z3235,(R (R Z6512 u25 25) u89 89),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3510,Z6717,(R u67 Z174 67)⟩,⟨(R (R Z1090 u81 81) u117 117),Z4993,(R (R (R Z7519 u25 25) u89 89) u122 122),(R (R Z1090 u81 81) u117 117)⟩,⟨Z1871,Z5486,Z1871,Z1871⟩,⟨(R u113 Z2549 113),Z6098,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z400,Z3760,Z6876,Z400⟩,⟨Z1200,Z5127,(R (R Z7703 u25 25) u89 89),Z1200⟩,⟨Z2027,Z5599,Z2027,Z2027⟩,⟨Z2796,Z6270,Z2796,Z2796⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4747,Z7110,(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1451 96),Z5263,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2229,(R Z5749 u127 127),Z2229,Z2229⟩,⟨(R Z3050 u127 127),Z6416,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4891,Z7316,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1632 32),Z5376,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2351 48),Z5954,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3325,Z6570,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3564,(R Z6745 u122 122),(R Z268 u5 5)⟩,⟨Z1124,(R Z5028 u127 127),Z7571,Z1124⟩,⟨Z1934,(R Z5520 u127 127),Z1934,Z1934⟩,⟨Z2645,Z6133,Z2645,Z2645⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z3823,Z6939,(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1238 96),(R Z5156 u127 127),(R (R Z7719 u25 25) u89 89),(R u96 Z1238 96)⟩,⟨(R u112 Z2065 112),Z5632,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2861,Z6302,Z2861,Z2861⟩⟩,⟨⟨Z680,Z4765,(R Z7155 u122 122),Z680⟩,⟨Z1512,(R Z5291 u127 127),Z1512,Z1512⟩,⟨(R u48 Z2254 48),Z5784,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u57 Z3106 57),(R (R Z6450 u25 25) u89 89),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z936,Z4919,Z7381,Z936⟩,⟨(R u96 Z1650 96),(R Z5396 u127 127),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2389 112),(R (R Z5986 u25 25) u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3378,Z6602,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3434,(R Z6641 u122 122),(R u1 Z40 1)⟩,⟨Z1010,Z4942,(R (R (R Z7441 u25 25) u89 89) u122 122),Z1010⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5423,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2458 48),Z6032,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R u67 Z331 67),Z3642,Z6813,(R u67 Z331 67)⟩,⟨Z1147,Z5070,Z7625,Z1147⟩,⟨Z1978,(R Z5550 u127 127),Z1978,Z1978⟩,⟨Z2677,Z6178,Z2677,Z2677⟩⟩,⟨⟨(R u67 Z556 67),Z3868,(R (R Z6991 u25 25) u89 89),(R u67 Z556 67)⟩,⟨(R (R Z1358 u89 89) u122 122),Z5215,Z7819,(R (R Z1358 u89 89) u122 122)⟩,⟨Z2136,Z5684,Z2136,Z2136⟩,⟨(R u57 (R u49 Z2910 49) 57),Z6356,(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨Z737,Z4799,(R Z7224 u122 122),Z737⟩,⟨(R u96 Z1548 96),Z5331,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2312,Z5833,Z2312,Z2312⟩,⟨Z3176,(R (R Z6498 u25 25) u89 89),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z3488,Z6686,(R u67 Z139 67)⟩,⟨Z1038,Z4970,Z7496,Z1038⟩,⟨Z1828,Z5464,Z1828,Z1828⟩,⟨(R u112 Z2477 112),Z6068,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z365,Z3688,(R (R Z6837 u25 25) u89 89),Z365⟩,⟨Z1187,Z5100,Z7678,Z1187⟩,⟨Z2009,Z5579,Z2009,Z2009⟩,⟨Z2775,Z6230,Z2775,Z2775⟩⟩,⟨⟨Z612,Z4734,(R (R Z7057 u25 25) u89 89),Z612⟩,⟨(R u32 Z1420 32),Z5242,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2189,(R Z5716 u127 127),Z2189,Z2189⟩,⟨Z3009,(R Z6389 u122 122),Z3009,Z3009⟩⟩,⟨⟨Z771,Z4859,Z7257,Z771⟩,⟨(R u32 Z1582 32),Z5360,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2337,(R Z5870 u127 127),Z2337,Z2337⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z6518 u25 25) u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z184,Z3517,Z6724,Z184⟩,⟨Z1095,(R Z5001 u127 127),Z7533,Z1095⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5503,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2602 113),Z6112,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z405,Z3764,Z6888,Z405⟩,⟨(R u32 Z1209 32),(R Z5137 u127 127),(R (R Z7707 u25 25) u89 89),(R u32 Z1209 32)⟩,⟨(R u48 Z2035 48),Z5608,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2813 u51 51) u53 53),Z6278,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z654,Z4751,(R (R Z7119 u25 25) u89 89),Z654⟩,⟨(R u96 Z1458 96),(R Z5267 u127 127),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2236,Z5757,Z2236,Z2236⟩,⟨Z3067,Z6424,Z3067,Z3067⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4904,(R (R Z7344 u25 25) u89 89),(R (R Z906 u17 17) u50 50)⟩,⟨(R u32 Z1637 32),Z5380,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2361 48),Z5962,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3331,Z6577,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z288,Z3594,(R Z6761 u122 122),Z288⟩,⟨Z1128,(R Z5053 u127 127),(R (R Z7580 u25 25) u89 89),Z1128⟩,⟨(R u34 Z1943 34),Z5529,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6140,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨(R Z511 u66 66),Z3827,Z6959,(R Z511 u66 66)⟩,⟨(R u96 Z1245 96),Z5173,(R (R Z7723 u25 25) u89 89),(R u96 Z1245 96)⟩,⟨(R u112 Z2073 112),Z5647,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2866,Z6314,Z2866,Z2866⟩⟩,⟨⟨Z702,Z4770,(R Z7170 u122 122),Z702⟩,⟨Z1516,Z5304,Z1516,Z1516⟩,⟨(R u48 Z2261 48),Z5791,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u57 Z3112 57),Z6462,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4923,Z7410,(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1654 96),Z5404,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2404 48),Z5998,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3388,Z6610,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3443,Z6660,(R u34 (R u1 Z44 1) 34)⟩,⟨Z1017,Z4952,Z7456,Z1017⟩,⟨(R u67 Z1798 67),Z5433,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u48 Z2464 48),Z6042,(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨Z336,Z3651,Z6822,Z336⟩,⟨Z1160,Z5074,(R (R Z7637 u25 25) u89 89),Z1160⟩,⟨Z1990,Z5559,Z1990,Z1990⟩,⟨Z2734,Z6188,Z2734,Z2734⟩⟩,⟨⟨Z565,Z3876,(R Z7031 u122 122),Z565⟩,⟨Z1380,Z5224,(R Z7827 u122 122),Z1380⟩,⟨Z2146,Z5695,Z2146,Z2146⟩,⟨(R u57 Z2952 57),Z6365,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z741,(R Z4812 u127 127),Z7232,Z741⟩,⟨(R u96 Z1558 96),Z5337,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2317,Z5848,Z2317,Z2317⟩,⟨Z3192,(R (R Z6502 u25 25) u89 89),Z3192,Z3192⟩⟩⟩,⟨⟨⟨Z159,Z3496,Z6698,Z159⟩,⟨Z1042,Z4974,Z7506,Z1042⟩,⟨Z1852,Z5473,Z1852,Z1852⟩,⟨(R u112 Z2481 112),Z6080,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z378,Z3716,Z6858,Z378⟩,⟨Z1192,Z5106,(R Z7682 u122 122),Z1192⟩,⟨Z2017,(R Z5583 u127 127),Z2017,Z2017⟩,⟨Z2780,Z6244,Z2780,Z2780⟩⟩,⟨⟨Z617,Z4738,Z7075,Z617⟩,⟨(R u32 Z1430 32),Z5252,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2211,Z5728,Z2211,Z2211⟩,⟨Z3033,Z6398,Z3033,Z3033⟩⟩,⟨⟨Z775,Z4863,Z7272,Z775⟩,⟨(R u96 Z1603 96),Z5368,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2341,Z5879,Z2341,Z2341⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z6523 u25 25) u89 89) u122 122),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3525,(R Z6728 u122 122),(R Z193 u66 66)⟩,⟨Z1102,Z5007,(R Z7549 u122 122),Z1102⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R Z5508 u127 127),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u113 Z2612 113),Z6118,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z475,Z3800,(R Z6898 u122 122),Z475⟩,⟨(R u32 Z1216 32),Z5141,(R (R Z7711 u25 25) u89 89),(R u32 Z1216 32)⟩,⟨(R u48 Z2044 48),(R Z5616 u127 127),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2832,(R Z6284 u122 122),Z2832,Z2832⟩⟩,⟨⟨(R Z668 u69 69),Z4755,(R (R Z7123 u25 25) u89 89),(R Z668 u69 69)⟩,⟨(R Z1489 u25 25),Z5274,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2240,Z5766,Z2240,Z2240⟩,⟨Z3086,Z6436,Z3086,Z3086⟩⟩,⟨⟨Z922,Z4908,(R (R Z7348 u25 25) u89 89),Z922⟩,⟨(R u32 Z1642 32),Z5384,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2375 112),Z5970,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3339,Z6584,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3614,Z6784,(R (R Z295 u66 66) u69 69)⟩,⟨Z1133,Z5058,(R (R Z7584 u25 25) u89 89),Z1133⟩,⟨Z1958,Z5534,Z1958,Z1958⟩,⟨Z2661,Z6150,Z2661,Z2661⟩⟩,⟨⟨Z522,Z3831,(R (R Z6971 u25 25) u89 89),Z522⟩,⟨Z1324,Z5185,(R (R (R Z7727 u25 25) u89 89) u122 122),Z1324⟩,⟨Z2083,Z5657,Z2083,Z2083⟩,⟨Z2878,Z6324,Z2878,Z2878⟩⟩,⟨⟨Z706,Z4775,(R (R Z7191 u25 25) u89 89),Z706⟩,⟨(R u32 Z1520 32),(R Z5309 u127 127),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2279 112),Z5797,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3121,Z6472,Z3121,Z3121⟩⟩,⟨⟨(R u67 Z972 67),Z4928,Z7425,(R u67 Z972 67)⟩,⟨(R u96 Z1658 96),Z5410,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2408 48),Z6008,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3395,(R Z6617 u122 122),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3452,Z6670,(R u67 (R u65 Z117 65) 67)⟩,⟨Z1027,Z4957,Z7472,Z1027⟩,⟨Z1808,Z5455,Z1808,Z1808⟩,⟨(R u48 Z2468 48),Z6048,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z346,Z3663,(R Z6826 u122 122),Z346⟩,⟨Z1167,Z5080,(R (R Z7641 u25 25) u89 89),Z1167⟩,⟨Z1996,Z5564,Z1996,Z1996⟩,⟨Z2754,Z6205,Z2754,Z2754⟩⟩,⟨⟨Z590,Z3880,Z7036,Z590⟩,⟨Z1406,Z5230,(R Z7849 u122 122),Z1406⟩,⟨(R u34 Z2156 34),(R Z5704 u127 127),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z2959,Z6372,Z2959,Z2959⟩⟩,⟨⟨Z746,Z4822,(R (R Z7240 u25 25) u89 89),Z746⟩,⟨(R u32 Z1574 32),Z5345,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2327,(R Z5859 u127 127),Z2327,Z2327⟩,⟨Z3222,(R (R Z6506 u25 25) u89 89),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3503,(R Z6708 u122 122),(R Z164 u3 3)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4982,(R (R Z7515 u25 25) u89 89),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R Z1867 u98 98),Z5479,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u112 Z2485 112),Z6088,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z383,Z3741,Z6863,Z383⟩,⟨Z1196,Z5116,(R (R Z7699 u25 25) u89 89),Z1196⟩,⟨Z2022,Z5591,Z2022,Z2022⟩,⟨(R Z2784 u117 117),(R (R Z6252 u25 25) u89 89),(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨Z628,Z4743,Z7088,Z628⟩,⟨(R u96 Z1444 96),Z5258,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2223,Z5745,Z2223,Z2223⟩,⟨(R (R Z3046 u121 121) u127 127),(R (R Z6406 u25 25) u89 89),(R (R Z3046 u121 121) u127 127),(R (R Z3046 u121 121) u127 127)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4878,(R Z7284 u122 122),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1627 32),(R Z5372 u127 127),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2345,Z5930,Z2345,Z2345⟩,⟨Z3319,(R (R Z6529 u25 25) u89 89),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z262,Z3531,(R (R Z6737 u25 25) u89 89),Z262⟩,⟨Z1117,Z5015,Z7566,Z1117⟩,⟨(R u34 Z1925 34),Z5513,(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R u113 Z2616 113),(R (R Z6125 u25 25) u89 89),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z497,Z3816,Z6909,Z497⟩,⟨(R u96 Z1229 96),Z5146,(R (R (R Z7715 u25 25) u89 89) u122 122),(R u96 Z1229 96)⟩,⟨(R u48 Z2050 48),Z5620,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2837 u117 117) u127 127),Z6293,(R (R Z2837 u117 117) u127 127),(R (R Z2837 u117 117) u127 127)⟩⟩,⟨⟨Z676,Z4761,(R (R Z7127 u25 25) u89 89),Z676⟩,⟨Z1502,Z5283,Z1502,Z1502⟩,⟨(R u48 Z2247 48),Z5776,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3101 u122 122),Z6444,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R Z931 u81 81),Z4915,(R (R Z7352 u25 25) u89 89),(R Z931 u81 81)⟩,⟨(R u96 Z1646 96),(R Z5389 u127 127),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2385 112),Z5980,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3357,(R Z6592 u122 122),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z300,Z3618,Z6794,Z300⟩,⟨Z1139,Z5062,Z7597,Z1139⟩,⟨Z1970,Z5539,Z1970,Z1970⟩,⟨Z2668,(R Z6158 u122 122),Z2668,Z2668⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3858,(R (R Z6983 u25 25) u89 89),(R (R Z538 u3 3) u9 9)⟩,⟨(R Z1330 u25 25),Z5196,(R (R (R Z7731 u25 25) u89 89) u122 122),(R Z1330 u25 25)⟩,⟨(R u57 Z2095 57),Z5664,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2890,Z6336,Z2890,Z2890⟩⟩,⟨⟨Z718,Z4779,Z7211,Z718⟩,⟨(R u32 Z1530 32),Z5315,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2286 112),Z5812,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R (R (R Z3153 u117 117) u121 121) u127 127),Z6480,(R (R (R Z3153 u117 117) u121 121) u127 127),(R (R (R Z3153 u117 117) u121 121) u127 127)⟩⟩,⟨⟨Z989,Z4933,(R Z7431 u122 122),Z989⟩,⟨(R u34 (R Z1734 u33 33) 34),(R Z5414 u127 127),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u112 Z2428 112),Z6016,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3417,Z6624,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z3430,Z6636,(R u1 Z37 1)⟩,⟨Z999,Z4938,(R (R Z7438 u25 25) u89 89),Z999⟩,⟨Z1770,Z5420,Z1770,Z1770⟩,⟨(R u112 Z2436 112),Z6026,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3635,Z6804,(R (R Z321 u3 3) u5 5)⟩,⟨Z1144,Z5067,Z7614,Z1144⟩,⟨(R Z1975 u98 98),Z5544,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2674,Z6168,Z2674,Z2674⟩⟩,⟨⟨(R u67 Z547 67),Z3863,(R (R Z6988 u25 25) u89 89),(R u67 Z547 67)⟩,⟨(R (R Z1355 u89 89) u122 122),Z5203,Z7810,(R (R Z1355 u89 89) u122 122)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R Z5679 u127 127),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨(R u57 (R u49 Z2901 49) 57),Z6350,(R u57 (R u49 Z2901 49) 57),(R u57 (R u49 Z2901 49) 57)⟩⟩,⟨⟨Z724,Z4788,Z7220,Z724⟩,⟨(R u32 Z1535 32),(R Z5326 u127 127),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2304,Z5825,Z2304,Z2304⟩,⟨Z3158,Z6490,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3460,(R Z6677 u122 122),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1035,(R Z4965 u127 127),Z7492,Z1035⟩,⟨(R u34 Z1820 34),Z5460,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u112 Z2474 112),(R (R Z6060 u25 25) u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z357,Z3675,(R (R Z6834 u25 25) u89 89),Z357⟩,⟨Z1181,Z5093,Z7671,Z1181⟩,⟨Z2004,Z5574,Z2004,Z2004⟩,⟨Z2772,(R Z6221 u122 122),Z2772,Z2772⟩⟩,⟨⟨Z605,Z3885,Z7047,Z605⟩,⟨(R u32 Z1414 32),Z5239,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2184 u98 98),Z5713,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u57 Z3003 57),Z6385,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z763,(R Z4848 u127 127),(R (R (R Z7245 u25 25) u89 89) u122 122),Z763⟩,⟨(R u32 Z1579 32),Z5356,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2333,Z5866,Z2333,Z2333⟩,⟨Z3236,(R (R Z6514 u25 25) u89 89),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z3512,Z6719,(R u67 Z175 67)⟩,⟨(R (R (R Z1091 u69 69) u81 81) u117 117),Z4994,(R (R Z7520 u25 25) u89 89),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨Z1873,(R Z5487 u127 127),Z1873,Z1873⟩,⟨(R u113 Z2552 113),Z6102,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z401,Z3761,(R Z6878 u122 122),Z401⟩,⟨Z1201,Z5131,(R (R Z7704 u25 25) u89 89),Z1201⟩,⟨Z2028,Z5601,Z2028,Z2028⟩,⟨Z2797,Z6272,Z2797,Z2797⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4748,Z7111,(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1452 96),Z5264,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2230,Z5750,Z2230,Z2230⟩,⟨(R (R Z3051 u121 121) u127 127),Z6418,(R (R Z3051 u121 121) u127 127),(R (R Z3051 u121 121) u127 127)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z4900 u127 127),(R (R Z7321 u25 25) u89 89),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1633 32),Z5377,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2352 48),Z5956,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3326,Z6572,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3566,(R (R Z6753 u25 25) u89 89),(R Z270 u5 5)⟩,⟨Z1125,Z5029,Z7573,Z1125⟩,⟨(R u34 Z1936 34),Z5521,(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨Z2646,Z6134,Z2646,Z2646⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z3824,Z6946,(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1241 96),Z5158,(R (R (R Z7720 u25 25) u89 89) u122 122),(R u96 Z1241 96)⟩,⟨(R u112 Z2067 112),Z5633,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2862,Z6304,Z2862,Z2862⟩⟩,⟨⟨Z694,(R Z4767 u127 127),Z7156,Z694⟩,⟨(R Z1513 u89 89),Z5298,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R u48 Z2255 48),(R Z5785 u127 127),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3108,(R (R Z6452 u25 25) u89 89),Z3108,Z3108⟩⟩,⟨⟨Z941,(R Z4920 u127 127),(R Z7395 u122 122),Z941⟩,⟨(R u96 Z1651 96),Z5397,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2390 112),(R (R Z5987 u25 25) u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3380,Z6604,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3436,(R Z6644 u122 122),(R u1 Z41 1)⟩,⟨Z1014,Z4943,(R (R Z7442 u25 25) u89 89),Z1014⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5424,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2460 48),Z6034,(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨(R u67 Z332 67),Z3644,(R (R Z6818 u25 25) u89 89),(R u67 Z332 67)⟩,⟨Z1148,Z5071,(R (R Z7634 u25 25) u89 89),Z1148⟩,⟨Z1980,Z5551,Z1980,Z1980⟩,⟨Z2678,Z6182,Z2678,Z2678⟩⟩,⟨⟨Z557,Z3873,Z7005,Z557⟩,⟨(R Z1359 u122 122),Z5217,Z7821,(R Z1359 u122 122)⟩,⟨(R u34 Z2141 34),(R Z5686 u127 127),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R u57 (R Z2916 u25 25) 57),(R (R Z6357 u25 25) u89 89),(R u57 (R Z2916 u25 25) 57),(R u57 (R Z2916 u25 25) 57)⟩⟩,⟨⟨Z738,Z4802,Z7225,Z738⟩,⟨(R u96 Z1549 96),Z5332,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2313,(R Z5834 u127 127),Z2313,Z2313⟩,⟨Z3181,(R (R Z6499 u25 25) u89 89),Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z141,Z3489,Z6688,Z141⟩,⟨Z1039,Z4971,(R Z7498 u122 122),Z1039⟩,⟨(R u34 Z1832 34),Z5465,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u112 Z2478 112),Z6074,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z372,Z3706,(R (R Z6838 u25 25) u89 89),Z372⟩,⟨Z1188,(R Z5101 u127 127),(R Z7679 u122 122),Z1188⟩,⟨Z2014,(R Z5580 u127 127),Z2014,Z2014⟩,⟨Z2776,Z6237,Z2776,Z2776⟩⟩,⟨⟨Z613,Z4735,Z7070,Z613⟩,⟨(R u32 Z1424 32),Z5247,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2203,Z5720,Z2203,Z2203⟩,⟨(R u57 Z3012 57),(R Z6390 u122 122),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z772,Z4860,Z7266,Z772⟩,⟨(R u96 Z1599 96),(R Z5362 u127 127),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2338,(R Z5871 u127 127),Z2338,Z2338⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z6519 u25 25) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z185,Z3519,Z6725,Z185⟩,⟨Z1096,Z5002,(R Z7536 u122 122),Z1096⟩,⟨Z1899,Z5504,Z1899,Z1899⟩,⟨(R u113 Z2603 113),Z6113,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z459,Z3793,Z6889,Z459⟩,⟨(R u32 Z1210 32),Z5138,(R (R Z7708 u25 25) u89 89),(R u32 Z1210 32)⟩,⟨(R u48 Z2038 48),Z5609,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2819,Z6280,Z2819,Z2819⟩⟩,⟨⟨Z660,Z4752,(R (R Z7120 u25 25) u89 89),Z660⟩,⟨Z1463,Z5269,Z1463,Z1463⟩,⟨Z2237,(R Z5760 u127 127),Z2237,Z2237⟩,⟨Z3075,Z6428,Z3075,Z3075⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4905,(R (R Z7345 u25 25) u89 89),(R (R Z907 u17 17) u50 50)⟩,⟨(R u32 Z1638 32),(R Z5381 u127 127),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2362 48),Z5964,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3333,Z6578,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z289,Z3595,(R (R Z6768 u25 25) u89 89),Z289⟩,⟨Z1129,(R Z5055 u127 127),(R (R Z7581 u25 25) u89 89),Z1129⟩,⟨Z1948,(R Z5531 u127 127),Z1948,Z1948⟩,⟨(R (R Z2650 u50 50) u51 51),Z6142,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z512,Z3828,(R (R Z6960 u25 25) u89 89),Z512⟩,⟨(R u96 Z1247 96),Z5178,(R (R (R Z7724 u25 25) u89 89) u122 122),(R u96 Z1247 96)⟩,⟨(R u112 Z2074 112),Z5648,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2867,Z6316,Z2867,Z2867⟩⟩,⟨⟨Z703,Z4771,Z7180,Z703⟩,⟨(R Z1517 u89 89),Z5305,(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨(R u112 Z2269 112),Z5792,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3115,Z6464,Z3115,Z3115⟩⟩,⟨⟨Z967,Z4924,Z7411,Z967⟩,⟨(R u96 Z1655 96),Z5405,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2405 48),Z6002,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3392,Z6612,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3445,(R Z6662 u122 122),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1018,Z4953,Z7457,Z1018⟩,⟨Z1799,Z5434,Z1799,Z1799⟩,⟨(R u48 Z2465 48),Z6044,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R u67 Z343 67),Z3658,Z6823,(R u67 Z343 67)⟩,⟨Z1161,Z5077,(R (R Z7638 u25 25) u89 89),Z1161⟩,⟨Z1991,Z5560,Z1991,Z1991⟩,⟨Z2748,(R (R Z6190 u25 25) u89 89),Z2748,Z2748⟩⟩,⟨⟨Z567,Z3877,Z7033,Z567⟩,⟨Z1385,Z5225,Z7828,Z1385⟩,⟨(R u34 Z2150 34),Z5696,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨(R u57 Z2953 57),Z6366,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z742,Z4816,Z7234,Z742⟩,⟨(R u96 Z1559 96),(R Z5339 u127 127),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2318,(R Z5849 u127 127),Z2318,Z2318⟩,⟨(R Z3207 u122 122),(R (R Z6503 u25 25) u89 89),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩⟩,⟨⟨⟨Z160,Z3498,Z6700,Z160⟩,⟨Z1044,Z4979,Z7507,Z1044⟩,⟨Z1854,Z5474,Z1854,Z1854⟩,⟨(R u112 Z2482 112),Z6084,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z379,Z3733,Z6859,Z379⟩,⟨Z1193,Z5107,(R Z7685 u122 122),Z1193⟩,⟨Z2018,(R Z5585 u127 127),Z2018,Z2018⟩,⟨(R Z2781 u117 117),Z6246,(R Z2781 u117 117),(R Z2781 u117 117)⟩⟩,⟨⟨Z618,Z4740,Z7082,Z618⟩,⟨(R u32 Z1431 32),Z5253,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2217,(R Z5731 u127 127),Z2217,Z2217⟩,⟨Z3034,Z6400,Z3034,Z3034⟩⟩,⟨⟨Z777,Z4865,Z7273,Z777⟩,⟨(R u96 Z1604 96),Z5369,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2342,Z5891,Z2342,Z2342⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z6524 u25 25) u89 89) u122 122),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z247,Z3527,Z6729,Z247⟩,⟨Z1105,Z5012,(R Z7561 u122 122),Z1105⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z5509,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u113 Z2613 113),Z6120,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z478,Z3810,Z6901,Z478⟩,⟨(R u32 Z1218 32),Z5143,(R (R Z7712 u25 25) u89 89),(R u32 Z1218 32)⟩,⟨(R u48 Z2045 48),Z5617,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2834 u117 117) u127 127),Z6286,(R (R Z2834 u117 117) u127 127),(R (R Z2834 u117 117) u127 127)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4757,(R (R Z7124 u25 25) u89 89),(R (R Z669 u69 69) u73 73)⟩,⟨Z1490,(R Z5276 u127 127),Z1490,Z1490⟩,⟨Z2241,(R Z5767 u127 127),Z2241,Z2241⟩,⟨Z3088,(R Z6437 u122 122),Z3088,Z3088⟩⟩,⟨⟨Z924,Z4910,(R (R Z7349 u25 25) u89 89),Z924⟩,⟨(R u96 Z1643 96),Z5385,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2376 112),Z5973,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3341,Z6586,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3615,Z6786,(R (R Z296 u66 66) u69 69)⟩,⟨Z1134,Z5059,(R (R (R Z7585 u25 25) u89 89) u122 122),Z1134⟩,⟨Z1959,Z5535,Z1959,Z1959⟩,⟨Z2664,Z6152,Z2664,Z2664⟩⟩,⟨⟨Z531,Z3832,Z6974,Z531⟩,⟨Z1325,(R Z5186 u127 127),(R (R Z7728 u25 25) u89 89),Z1325⟩,⟨Z2084,Z5658,Z2084,Z2084⟩,⟨Z2885,Z6326,Z2885,Z2885⟩⟩,⟨⟨Z707,Z4776,Z7202,Z707⟩,⟨(R u32 Z1521 32),(R Z5311 u127 127),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2280 112),Z5798,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u57 Z3124 57),Z6474,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R u67 Z979 67),Z4929,Z7427,(R u67 Z979 67)⟩,⟨(R u34 Z1723 34),(R Z5411 u127 127),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u48 Z2409 48),Z6010,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3397,(R Z6618 u122 122),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3454,Z6672,(R u67 (R u65 Z118 65) 67)⟩,⟨Z1028,Z4958,Z7474,Z1028⟩,⟨(R u67 Z1809 67),Z5456,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u48 Z2469 48),Z6050,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R Z350 u69 69),Z3665,(R (R Z6830 u25 25) u89 89),(R Z350 u69 69)⟩,⟨Z1173,Z5082,(R (R Z7642 u25 25) u89 89),Z1173⟩,⟨Z1997,(R Z5565 u127 127),Z1997,Z1997⟩,⟨(R (R Z2756 u50 50) u53 53),Z6206,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z591,Z3881,Z7040,Z591⟩,⟨(R Z1407 u89 89),Z5231,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2159,(R Z5706 u127 127),Z2159,Z2159⟩,⟨Z2962,Z6377,Z2962,Z2962⟩⟩,⟨⟨Z748,Z4829,(R (R Z7241 u25 25) u89 89),Z748⟩,⟨(R u32 Z1575 32),(R Z5351 u127 127),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2328,(R Z5861 u127 127),Z2328,Z2328⟩,⟨Z3226,(R (R Z6507 u25 25) u89 89),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3505,Z6712,(R Z165 u3 3)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z4984,(R (R Z7516 u25 25) u89 89),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R Z1868 u98 98),(R Z5480 u127 127),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u112 Z2487 112),(R Z6089 u122 122),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z385,Z3756,Z6864,Z385⟩,⟨Z1197,Z5117,(R (R Z7700 u25 25) u89 89),Z1197⟩,⟨Z2024,Z5592,Z2024,Z2024⟩,⟨(R Z2785 u117 117),Z6260,(R Z2785 u117 117),(R Z2785 u117 117)⟩⟩,⟨⟨Z634,Z4744,(R (R Z7096 u25 25) u89 89),Z634⟩,⟨(R u96 Z1445 96),Z5259,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2225,(R Z5746 u127 127),Z2225,Z2225⟩,⟨(R (R Z3047 u121 121) u127 127),(R (R Z6408 u25 25) u89 89),(R (R Z3047 u121 121) u127 127),(R (R Z3047 u121 121) u127 127)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4879,Z7285,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1628 32),Z5373,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2348,Z5934,Z2348,Z2348⟩,⟨Z3321,(R (R Z6530 u25 25) u89 89),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z263,Z3533,Z6740,Z263⟩,⟨Z1119,(R Z5020 u127 127),(R (R Z7567 u25 25) u89 89),Z1119⟩,⟨(R u34 Z1929 34),Z5514,(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨(R u113 Z2617 113),(R (R Z6126 u25 25) u89 89),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z498,Z3817,Z6913,Z498⟩,⟨(R u96 Z1232 96),(R Z5147 u127 127),(R (R Z7716 u25 25) u89 89),(R u96 Z1232 96)⟩,⟨(R u112 Z2058 112),(R Z5624 u127 127),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2839 u117 117) u127 127),Z6296,(R (R Z2839 u117 117) u127 127),(R (R Z2839 u117 117) u127 127)⟩⟩,⟨⟨Z677,Z4762,(R Z7142 u122 122),Z677⟩,⟨Z1506,Z5287,Z1506,Z1506⟩,⟨(R u48 Z2248 48),Z5781,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3103,Z6446,Z3103,Z3103⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4916,Z7372,(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1647 96),Z5390,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2386 112),Z5982,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3359,Z6596,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z308,Z3619,(R (R Z6795 u25 25) u89 89),Z308⟩,⟨Z1140,Z5063,Z7600,Z1140⟩,⟨(R Z1971 u98 98),Z5540,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2670,(R Z6160 u122 122),Z2670,Z2670⟩⟩,⟨⟨(R u67 Z543 67),Z3859,(R (R Z6984 u25 25) u89 89),(R u67 Z543 67)⟩,⟨Z1333,Z5197,(R (R Z7732 u25 25) u89 89),Z1333⟩,⟨(R (R Z2105 u9 9) u33 33),Z5666,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2891,(R Z6338 u122 122),Z2891,Z2891⟩⟩,⟨⟨Z719,Z4780,(R Z7212 u122 122),Z719⟩,⟨(R u32 Z1531 32),Z5317,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2287 112),Z5814,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R (R Z3154 u121 121) u127 127),(R Z6482 u122 122),(R (R Z3154 u121 121) u127 127),(R (R Z3154 u121 121) u127 127)⟩⟩,⟨⟨Z990,Z4934,Z7433,Z990⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u50 50),Z5415,(R (R u34 (R Z1735 u33 33) 34) u50 50),(R (R u34 (R Z1735 u33 33) 34) u50 50)⟩,⟨(R u112 Z2429 112),(R Z6018 u122 122),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3420,Z6625,Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z3432,Z6638,(R u1 Z38 1)⟩,⟨Z1002,Z4940,(R (R Z7439 u25 25) u89 89),Z1002⟩,⟨(R (R Z1787 u3 3) u33 33),Z5421,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2456 48),Z6029,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3639,Z6806,(R (R Z323 u3 3) u5 5)⟩,⟨Z1145,Z5068,(R Z7615 u122 122),Z1145⟩,⟨(R Z1976 u98 98),Z5547,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2675,Z6170,Z2675,Z2675⟩⟩,⟨⟨Z548,Z3864,(R (R (R Z6989 u25 25) u89 89) u122 122),Z548⟩,⟨(R (R Z1356 u89 89) u122 122),Z5211,(R Z7812 u122 122),(R (R Z1356 u89 89) u122 122)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z5681,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨(R u57 (R u49 Z2904 49) 57),Z6352,(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩⟩,⟨⟨Z735,Z4789,Z7221,Z735⟩,⟨(R u96 Z1546 96),Z5329,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2309,(R Z5827 u127 127),Z2309,Z2309⟩,⟨Z3163,Z6492,Z3163,Z3163⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3462,(R Z6680 u122 122),(R u67 (R u65 Z129 65) 67)⟩,⟨Z1036,Z4966,Z7494,Z1036⟩,⟨(R u34 Z1821 34),Z5462,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u112 Z2475 112),Z6065,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z359,Z3680,(R (R Z6835 u25 25) u89 89),Z359⟩,⟨Z1185,Z5095,(R Z7675 u122 122),Z1185⟩,⟨Z2006,(R Z5576 u127 127),Z2006,Z2006⟩,⟨Z2773,(R Z6224 u122 122),Z2773,Z2773⟩⟩,⟨⟨Z606,Z3886,Z7049,Z606⟩,⟨(R u32 Z1418 32),Z5240,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2185 u122 122),Z5714,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3005,Z6386,Z3005,Z3005⟩⟩,⟨⟨Z764,Z4849,(R (R Z7246 u25 25) u89 89),Z764⟩,⟨(R u32 Z1580 32),Z5357,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2334,(R Z5867 u127 127),Z2334,Z2334⟩,⟨Z3264,(R (R Z6516 u25 25) u89 89),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3514,(R (R Z6720 u25 25) u89 89),(R u67 Z176 67)⟩,⟨(R (R (R Z1093 u69 69) u81 81) u117 117),Z4995,(R (R Z7521 u25 25) u89 89),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5489,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2555 113),Z6108,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z403,Z3762,Z6880,Z403⟩,⟨(R u32 Z1203 32),Z5132,(R (R Z7705 u25 25) u89 89),(R u32 Z1203 32)⟩,⟨Z2029,Z5603,Z2029,Z2029⟩,⟨Z2807,Z6274,Z2807,Z2807⟩⟩,⟨⟨Z647,Z4749,Z7112,Z647⟩,⟨(R u96 Z1456 96),Z5265,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2231,(R Z5751 u127 127),Z2231,Z2231⟩,⟨Z3052,Z6420,Z3052,Z3052⟩⟩,⟨⟨Z883,(R Z4902 u127 127),(R (R Z7332 u25 25) u89 89),Z883⟩,⟨(R u32 Z1634 32),Z5378,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2359 48),Z5958,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3327,Z6574,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3572,Z6757,(R Z272 u5 5)⟩,⟨Z1126,Z5036,(R Z7575 u122 122),Z1126⟩,⟨(R u34 Z1937 34),Z5524,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨Z2647,Z6136,Z2647,Z2647⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z3825,Z6947,(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1242 96),Z5160,(R (R Z7721 u25 25) u89 89),(R u96 Z1242 96)⟩,⟨(R u112 Z2070 112),(R Z5637 u127 127),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2864,(R (R Z6306 u25 25) u89 89),Z2864,Z2864⟩⟩,⟨⟨Z695,Z4768,(R Z7167 u122 122),Z695⟩,⟨(R Z1514 u89 89),Z5300,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u48 Z2259 48),(R Z5787 u127 127),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3109,Z6458,Z3109,Z3109⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4921,(R (R Z7400 u25 25) u89 89),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1652 96),Z5398,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2402 48),Z5994,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3384,Z6606,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3437,Z6652,(R u34 (R u1 Z42 1) 34)⟩,⟨Z1015,Z4945,(R (R Z7443 u25 25) u89 89),Z1015⟩,⟨Z1796,Z5427,Z1796,Z1796⟩,⟨(R u48 Z2461 48),Z6038,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R u67 Z333 67),Z3645,Z6820,(R u67 Z333 67)⟩,⟨Z1151,(R Z5072 u127 127),(R (R Z7635 u25 25) u89 89),Z1151⟩,⟨Z1988,Z5552,Z1988,Z1988⟩,⟨Z2679,Z6184,Z2679,Z2679⟩⟩,⟨⟨(R u67 Z558 67),Z3874,Z7018,(R u67 Z558 67)⟩,⟨Z1360,Z5220,(R Z7824 u122 122),Z1360⟩,⟨(R u34 Z2144 34),(R Z5692 u127 127),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u57 Z2947 57),(R (R Z6358 u25 25) u89 89),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z739,Z4803,(R (R Z7227 u25 25) u89 89),Z739⟩,⟨(R u96 Z1556 96),Z5333,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2315,(R Z5836 u127 127),Z2315,Z2315⟩,⟨Z3182,(R (R Z6500 u25 25) u89 89),Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z152,Z3491,(R Z6692 u122 122),Z152⟩,⟨Z1040,Z4972,(R (R Z7501 u25 25) u89 89),Z1040⟩,⟨(R u34 Z1834 34),Z5466,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u112 Z2479 112),Z6076,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z374,Z3708,Z6848,Z374⟩,⟨Z1189,Z5102,Z7680,Z1189⟩,⟨Z2015,Z5581,Z2015,Z2015⟩,⟨Z2778,Z6238,Z2778,Z2778⟩⟩,⟨⟨Z614,Z4736,(R (R Z7071 u25 25) u89 89),Z614⟩,⟨(R u32 Z1425 32),Z5248,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2204,Z5721,Z2204,Z2204⟩,⟨(R u57 Z3015 57),(R Z6392 u122 122),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z773,Z4861,Z7267,Z773⟩,⟨(R u96 Z1600 96),Z5363,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2339,(R Z5872 u127 127),Z2339,Z2339⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z6520 u25 25) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z186,Z3521,Z6726,Z186⟩,⟨Z1100,Z5004,Z7540,Z1100⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z5505 u127 127),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u113 Z2604 113),Z6114,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z471,Z3794,(R (R Z6890 u25 25) u89 89),Z471⟩,⟨(R u32 Z1212 32),Z5139,(R (R (R Z7709 u25 25) u89 89) u122 122),(R u32 Z1212 32)⟩,⟨(R u48 Z2039 48),Z5610,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2820,(R Z6281 u122 122),Z2820,Z2820⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4753,(R (R Z7121 u25 25) u89 89),(R (R Z665 u69 69) u73 73)⟩,⟨Z1466,Z5271,Z1466,Z1466⟩,⟨Z2238,Z5764,Z2238,Z2238⟩,⟨Z3077,Z6432,Z3077,Z3077⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4906,(R (R Z7346 u25 25) u89 89),(R (R Z908 u17 17) u50 50)⟩,⟨(R u32 Z1639 32),Z5382,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2363 48),Z5966,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3335,Z6580,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z293,Z3596,Z6771,Z293⟩,⟨Z1130,(R Z5056 u127 127),(R (R Z7582 u25 25) u89 89),Z1130⟩,⟨Z1953,Z5532,Z1953,Z1953⟩,⟨(R (R Z2651 u50 50) u51 51),Z6146,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z518,Z3829,Z6963,Z518⟩,⟨Z1307,Z5183,(R (R Z7725 u25 25) u89 89),Z1307⟩,⟨(R u112 Z2076 112),(R Z5649 u127 127),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2869,Z6318,Z2869,Z2869⟩⟩,⟨⟨Z704,Z4773,Z7181,Z704⟩,⟨(R Z1518 u89 89),(R Z5306 u127 127),(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨(R u112 Z2274 112),Z5793,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u57 Z3117 57),Z6466,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u67 Z968 67),Z4926,(R (R Z7412 u25 25) u89 89),(R u67 Z968 67)⟩,⟨(R u96 Z1656 96),Z5408,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2406 48),Z6004,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3393,Z6614,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3446,(R Z6664 u122 122),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1019,Z4954,Z7469,Z1019⟩,⟨(R u67 Z1800 67),Z5436,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u48 Z2466 48),Z6045,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨(R u67 Z344 67),Z3660,Z6824,(R u67 Z344 67)⟩,⟨Z1162,Z5078,(R (R Z7639 u25 25) u89 89),Z1162⟩,⟨Z1993,Z5562,Z1993,Z1993⟩,⟨Z2749,Z6198,Z2749,Z2749⟩⟩,⟨⟨Z586,Z3878,(R Z7034 u122 122),Z586⟩,⟨Z1395,Z5227,(R Z7837 u122 122),Z1395⟩,⟨(R u34 Z2153 34),(R Z5697 u127 127),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R u57 Z2956 57),Z6368,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z743,Z4817,(R Z7235 u122 122),Z743⟩,⟨(R u96 Z1560 96),Z5342,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2319,(R Z5852 u127 127),Z2319,Z2319⟩,⟨Z3208,(R (R Z6504 u25 25) u89 89),Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z161,Z3500,(R Z6704 u122 122),Z161⟩,⟨(R (R Z1064 u17 17) u53 53),Z4980,(R (R Z7513 u25 25) u89 89),(R (R Z1064 u17 17) u53 53)⟩,⟨(R Z1865 u98 98),Z5476,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u112 Z2483 112),Z6085,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z380,Z3735,(R Z6860 u122 122),Z380⟩,⟨Z1194,Z5108,(R (R Z7697 u25 25) u89 89),Z1194⟩,⟨Z2019,(R Z5586 u127 127),Z2019,Z2019⟩,⟨(R Z2782 u117 117),Z6248,(R Z2782 u117 117),(R Z2782 u117 117)⟩⟩,⟨⟨Z621,Z4741,Z7083,Z621⟩,⟨(R u32 Z1432 32),Z5255,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2218,Z5743,Z2218,Z2218⟩,⟨Z3035,Z6402,Z3035,Z3035⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z4867 u127 127),Z7279,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1606 96),Z5370,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2343,Z5903,Z2343,Z2343⟩,⟨Z3317,(R (R Z6526 u25 25) u89 89),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z258,Z3528,Z6733,Z258⟩,⟨Z1114,Z5013,(R Z7564 u122 122),Z1114⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z5511,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R u113 Z2614 113),Z6122,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z483 u9 9),Z3811,Z6904,(R Z483 u9 9)⟩,⟨(R u32 Z1219 32),Z5144,(R (R Z7713 u25 25) u89 89),(R u32 Z1219 32)⟩,⟨(R u48 Z2047 48),Z5618,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2835 u117 117) u127 127),Z6288,(R (R Z2835 u117 117) u127 127),(R (R Z2835 u117 117) u127 127)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4758,(R (R (R Z7125 u25 25) u89 89) u122 122),(R (R Z670 u69 69) u73 73)⟩,⟨Z1500,Z5277,Z1500,Z1500⟩,⟨Z2242,(R Z5773 u127 127),Z2242,Z2242⟩,⟨(R Z3099 u122 122),(R Z6440 u122 122),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨Z927,Z4911,(R (R (R Z7350 u25 25) u89 89) u122 122),Z927⟩,⟨(R u96 Z1644 96),Z5386,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2377 112),Z5974,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3351,Z6588,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3616,Z6789,(R (R Z298 u66 66) u69 69)⟩,⟨Z1137,Z5060,(R (R Z7586 u25 25) u89 89),Z1137⟩,⟨Z1960,Z5537,Z1960,Z1960⟩,⟨Z2665,Z6154,Z2665,Z2665⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3839,(R Z6979 u122 122),(R (R Z533 u3 3) u9 9)⟩,⟨Z1327,(R Z5189 u127 127),(R (R Z7729 u25 25) u89 89),Z1327⟩,⟨(R u57 Z2086 57),Z5659,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2887,Z6328,Z2887,Z2887⟩⟩,⟨⟨Z714,Z4777,(R (R Z7204 u25 25) u89 89),Z714⟩,⟨(R u32 Z1522 32),(R Z5312 u127 127),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2281 112),Z5805,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3141,Z6476,Z3141,Z3141⟩⟩,⟨⟨(R u67 Z981 67),Z4930,Z7428,(R u67 Z981 67)⟩,⟨(R u34 Z1725 34),Z5412,(R u34 Z1725 34),(R u34 Z1725 34)⟩,⟨(R u48 Z2410 48),Z6012,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3399,(R Z6620 u122 122),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3455,Z6673,(R u67 (R u65 Z125 65) 67)⟩,⟨Z1029,Z4959,Z7475,Z1029⟩,⟨(R Z1812 u97 97),Z5457,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u48 Z2471 48),Z6054,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z353,Z3668,(R (R Z6831 u25 25) u89 89),Z353⟩,⟨Z1175,Z5083,(R Z7657 u122 122),Z1175⟩,⟨Z1998,Z5567,Z1998,Z1998⟩,⟨(R (R Z2757 u50 50) u53 53),Z6210,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z593,Z3882,Z7041,Z593⟩,⟨(R Z1408 u89 89),Z5235,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2166,(R Z5707 u127 127),Z2166,Z2166⟩,⟨Z2965,Z6380,Z2965,Z2965⟩⟩,⟨⟨Z749,Z4839,(R (R Z7242 u25 25) u89 89),Z749⟩,⟨(R u32 Z1576 32),Z5352,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2329,(R Z5862 u127 127),Z2329,Z2329⟩,⟨Z3232,(R (R Z6508 u25 25) u89 89),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z3506,Z6713,(R u67 Z172 67)⟩,⟨Z1070,Z4985,(R (R Z7517 u25 25) u89 89),Z1070⟩,⟨Z1869,Z5481,Z1869,Z1869⟩,⟨(R u113 Z2506 113),(R Z6090 u122 122),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z391,Z3758,(R Z6866 u122 122),Z391⟩,⟨Z1198,Z5118,(R (R Z7701 u25 25) u89 89),Z1198⟩,⟨Z2025,(R Z5597 u127 127),Z2025,Z2025⟩,⟨Z2787,Z6262,Z2787,Z2787⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4745,Z7100,(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1446 96),Z5260,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2226,Z5747,Z2226,Z2226⟩,⟨(R (R Z3048 u121 121) u127 127),Z6413,(R (R Z3048 u121 121) u127 127),(R (R Z3048 u121 121) u127 127)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4880,(R (R Z7296 u25 25) u89 89),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1629 32),Z5374,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2349 48),(R Z5942 u122 122),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3322,(R (R Z6532 u25 25) u89 89),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z265,Z3536,Z6741,Z265⟩,⟨Z1121,Z5021,Z7569,Z1121⟩,⟨(R u34 Z1930 34),Z5515,(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨Z2626,(R (R Z6127 u25 25) u89 89),Z2626,Z2626⟩⟩,⟨⟨Z501,Z3820,(R (R Z6921 u25 25) u89 89),Z501⟩,⟨(R u96 Z1235 96),Z5150,(R (R Z7717 u25 25) u89 89),(R u96 Z1235 96)⟩,⟨(R u112 Z2061 112),Z5625,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2840,Z6298,Z2840,Z2840⟩⟩,⟨⟨Z678,Z4763,Z7152,Z678⟩,⟨Z1507,Z5288,Z1507,Z1507⟩,⟨(R u48 Z2249 48),(R Z5782 u127 127),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3104 u122 122),Z6448,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4917,(R Z7374 u122 122),(R (R Z933 u66 66) u81 81)⟩,⟨(R u96 Z1648 96),Z5393,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2387 112),Z5984,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3372,Z6597,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z309,Z3620,Z6797,Z309⟩,⟨Z1141,Z5064,Z7601,Z1141⟩,⟨(R Z1972 u98 98),(R Z5541 u127 127),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2671,Z6164,Z2671,Z2671⟩⟩,⟨⟨Z544,Z3860,(R (R Z6985 u25 25) u89 89),Z544⟩,⟨Z1347,Z5198,(R Z7773 u122 122),Z1347⟩,⟨Z2110,Z5668,Z2110,Z2110⟩,⟨Z2892,(R Z6340 u122 122),Z2892,Z2892⟩⟩,⟨⟨Z720,Z4782,Z7213,Z720⟩,⟨(R u32 Z1532 32),Z5318,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2292,(R Z5815 u127 127),Z2292,Z2292⟩,⟨(R (R Z3155 u117 117) u127 127),(R Z6484 u122 122),(R (R Z3155 u117 117) u127 127),(R (R Z3155 u117 117) u127 127)⟩⟩,⟨⟨Z991,Z4935,(R (R Z7435 u25 25) u89 89),Z991⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u50 50),(R Z5416 u127 127),(R (R u34 (R Z1736 u33 33) 34) u50 50),(R (R u34 (R Z1736 u33 33) 34) u50 50)⟩,⟨(R u112 Z2431 112),(R Z6020 u122 122),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3424,Z6628,Z3424,Z3424⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38742 ok38742)
