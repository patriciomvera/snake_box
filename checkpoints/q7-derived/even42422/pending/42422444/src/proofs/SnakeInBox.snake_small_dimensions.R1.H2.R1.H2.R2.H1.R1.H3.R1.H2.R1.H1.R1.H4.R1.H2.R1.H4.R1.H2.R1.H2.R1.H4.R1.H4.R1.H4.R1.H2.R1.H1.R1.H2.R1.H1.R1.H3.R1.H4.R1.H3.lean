import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s12144 : Store4 := (node (node (node (node (node (lf 1204363) (lf 17114325175) (lf 3482023) (lf 891820489499525158)) (node (lf 118209782161559) (lf 8043744303020015894674) (lf 981886984287633466) (lf 118209782161559)) (node (lf 103915460059301) (lf 15369543845) (lf 115459727917138) (lf 103915460059301)) (node (lf 65425170161703) (lf 68727731871803) (lf 9002812833374113513498) (lf 65425170161703))) (node (node (lf 13624254603) (lf 1728707) (lf 3506557) (lf 891806192090267690)) (node (lf 1302559) (lf 135804116066455) (lf 6862972508620426952734) (lf 1302559)) (node (lf 1433647) (lf 15906726059) (lf 1062964970176479314) (lf 1433647)) (node (lf 8120639513) (lf 2089087) (lf 891803996690890790) (lf 8120639513))) (node (node (lf 113810124972175) (lf 181425459003467) (lf 927831143905607708) (lf 1126015368717877330)) (node (lf 99517413531813) (lf 120410684874907) (lf 13154680968) (lf 99517413531813)) (node (lf 11879702673) (lf 16443662547) (lf 693636813369327638) (lf 11879702673)) (node (lf 103916399648923) (lf 3277083) (lf 97867541626930) (lf 103916399648923))) (node (node (lf 12013756563) (lf 15906480325) (lf 1080958479508570156) (lf 12013756563)) (node (lf 11879653543) (lf 1925349) (lf 135253084668022) (lf 11879653543)) (node (lf 7852171315) (lf 2023543) (lf 891802896508174362) (lf 7852171315)) (node (lf 8389107757) (lf 3522881) (lf 1126008769500627014) (lf 8389107757)))) (node (node (node (lf 1597587) (lf 9371806279240076607646) (lf 3408249) (lf 891803993067012134)) (node (lf 963870386419851410) (lf 1744981) (lf 1117004868713644108) (lf 963870386419851410)) (node (lf 130303739125901) (lf 974919) (lf 91268861247526) (lf 130303739125901)) (node (lf 105015642841239) (lf 9372081034555501134042) (lf 107762475188250) (lf 105015642841239))) (node (node (lf 11476885643) (lf 1026937276964839618) (lf 810737553325326360) (lf 9003074050948594499626)) (node (lf 855771350710796430) (lf 8120901657) (lf 9396355182) (lf 855771350710796430)) (node (lf 61026049777679) (lf 1941613) (lf 107763146539022) (lf 61026049777679)) (node (lf 16711622839) (lf 17114808510) (lf 1098969579550310438) (lf 16711622839))) (node (node (lf 783713206245908618) (lf 8043708269824413548682) (lf 1134996726765027356) (lf 137452107808878)) (node (lf 1026919682362613922) (lf 1794205) (lf 11006967918) (lf 1026919682362613922)) (node (lf 16174686381) (lf 16577880243) (lf 909817294749253654) (lf 16174686381)) (node (lf 138001528610995) (lf 3473693) (lf 108864805830726) (lf 138001528610995))) (node (node (lf 237593) (lf 61028197556239) (lf 918833290969448500) (lf 237593)) (node (lf 11879653541) (lf 1925315) (lf 108860778856518) (lf 11879653541)) (node (lf 134702591025317) (lf 1144050661371822294) (lf 1098968479367594010) (lf 134702591025317)) (node (lf 12685058221) (lf 3293515) (lf 1126010968523882570) (lf 12685058221)))) (node (node (node (lf 92369178460297) (lf 1564849) (lf 3244411) (lf 882803394908405802)) (node (lf 32437673631771) (lf 134704470319301) (lf 1135023665269669972) (lf 32437673631771)) (node (lf 130304812884133) (lf 16711753897) (lf 1062947377990434866) (lf 130304812884133)) (node (lf 135801968418967) (lf 14020102025499227619436) (lf 7748524308352129875994) (lf 135801968418967))) (node (node (lf 112709673787531) (lf 117661570228418) (lf 981874339165716504) (lf 1107993272419008562)) (node (lf 104464276177038) (lf 50033349713947) (lf 78074453278734) (lf 104464276177038)) (node (lf 105015105872015) (lf 9298240007368016167116) (lf 1107975677817045006) (lf 105015105872015)) (node (lf 12416524441) (lf 3285391) (lf 909820594223661098) (lf 12416524441))) (node (node (lf 97316510998665) (lf 1679437) (lf 981874339568369694) (lf 9224281872839343685702)) (node (lf 95668787273890) (lf 2072781) (lf 891803994811842598) (lf 95668787273890)) (node (lf 1466419) (lf 2007157) (lf 882798995519651862) (lf 1466419)) (node (lf 9224227824150620029098) (lf 3244331) (lf 134153573269620) (lf 9224227824150620029098))) (node (node (lf 5704687645) (lf 13893157006) (lf 1116991674574110772) (lf 5704687645)) (node (lf 163831125213227) (lf 1941733) (lf 137448081277038) (lf 163831125213227)) (node (lf 1098979476296319140) (lf 113643749955258445950812216) (lf 747682207921127450) (lf 1098979476296319140)) (node (lf 1564735) (lf 3277139) (lf 135250937036910) (lf 1564735)))) (node (node (node (lf 900812294652559497) (lf 104466222612656) (lf 3375485) (lf 107763548930090)) (node (lf 1270064576834289691) (lf 103366625961301253300994070) (lf 1144034163059310682) (lf 1270064576834289691)) (node (lf 8707655931444491223180) (lf 136354744303784) (lf 1062958373106712646) (lf 8707655931444491223180)) (node (lf 9076653869361651925142) (lf 16980599029) (lf 9224317877447106904090) (lf 9076653869361651925142))) (node (node (lf 918828892453707914) (lf 13490495625) (lf 810737553593761820) (lf 945866985576218698)) (node (lf 1351843) (lf 14698569931) (lf 891797397742075930) (lf 1351843)) (node (lf 855780147877691534) (lf 69826438094895) (lf 882798994982780942) (lf 855780147877691534)) (node (lf 67623924949035) (lf 3211535) (lf 1125993376337838122) (lf 67623924949035))) (node (node (lf 96766755176584) (lf 112713566560397) (lf 837764099630121004) (lf 1098987168515080262)) (node (lf 101716168335525) (lf 6376087639) (lf 891806193835098154) (lf 101716168335525)) (node (lf 8929043885775664726162) (lf 9298276040563618513108) (lf 747687708432056346) (lf 8929043885775664726162)) (node (lf 1548349) (lf 3162419) (lf 945864784405479494) (lf 1548349))) (node (node (lf 100615582834835) (lf 185823237144659) (lf 1135007172595253302) (lf 100615582834835)) (node (lf 8633859947400709554314) (lf 15906676933) (lf 1125984578634203162) (lf 8633859947400709554314)) (node (lf 65425170161715) (lf 136905708437688) (lf 9002776804577094483994) (lf 65425170161715)) (node (lf 12819325087) (lf 3359067) (lf 765703203500408870) (lf 12819325087))))) (node (node (node (node (lf 1335435) (lf 12819226783) (lf 3178869) (lf 107763280494630)) (node (lf 963857191877664914) (lf 8929188018558074372242) (lf 1135009371618508858) (lf 963857191877664914)) (node (lf 95119232770189) (lf 974959) (lf 129753379078252) (lf 95119232770189)) (node (lf 65424633159703) (lf 69827243499579) (lf 9224173762259030786074) (lf 65424633159703))) (node (node (lf 10403045515) (lf 954875284611965122) (lf 3539325) (lf 9002920928561263624234)) (node (lf 17044242358287) (lf 135254360342678) (lf 11007000712) (lf 17044242358287)) (node (lf 25841409253391) (lf 16846250187) (lf 135249326424174) (lf 25841409253391)) (node (lf 12416639157) (lf 69827243729007) (lf 909818395200405542) (lf 12416639157))) (node (node (lf 113811198713999) (lf 181425459019851) (lf 954852741669879836) (lf 129755526316140)) (node (lf 810742502202319010) (lf 1794261) (lf 108862658117702) (lf 810742502202319010)) (node (lf 16174686383) (lf 16443662515) (lf 9076491721079005593622) (lf 16174686383)) (node (lf 138001394393267) (lf 3293467) (lf 1098976176620077106) (lf 138001394393267))) (node (node (lf 14161240211) (lf 13758931085) (lf 1135001675037114412) (lf 14161240211)) (node (lf 12416524455) (lf 1990885) (lf 137452107923578) (lf 12416524455)) (node (lf 101716973740197) (lf 140204444672215) (lf 909817295017689114) (lf 101716973740197)) (node (lf 8389107741) (lf 3547567) (lf 945866983428735050) (lf 8389107741)))) (node (node (node (lf 106663500726410) (lf 96718788214909369626001440) (lf 3424633) (lf 909818391576526886)) (node (lf 12349284502) (lf 7852433491) (lf 1135019267223158860) (lf 12349284502)) (node (lf 97318390243469) (lf 974887) (lf 1107976777194455078) (lf 97318390243469)) (node (lf 135802505322675) (lf 9298289549712696230074) (lf 1107993270808395802) (lf 135802505322675))) (node (node (lf 13624369291) (lf 118211393167559) (lf 837759151089598488) (lf 1107978974741250090)) (node (lf 87421510402190) (lf 1794139) (lf 90169484050446) (lf 87421510402190)) (node (lf 97318524477583) (lf 68727060930637) (lf 891802895702867982) (lf 97318524477583)) (node (lf 12416622761) (lf 17114775742) (lf 801734203166572586) (lf 12416622761))) (node (node (lf 927837191354310794) (lf 8634004080183119200394) (lf 810737553727979550) (lf 1126035159927177334)) (node (lf 1026919682631049378) (lf 1745101) (lf 135250937184374) (lf 1026919682631049378)) (node (lf 11879653521) (lf 16846315731) (lf 1107975678353915926) (lf 11879653521)) (node (lf 138001260109995) (lf 3490077) (lf 111063829086282) (lf 138001260109995))) (node (node (lf 5704491033) (lf 113813078204559) (lf 954862087988478004) (lf 5704491033)) (node (lf 101716168319113) (lf 1925283) (lf 1098987169857306694) (lf 101716168319113)) (node (lf 134702859460773) (lf 1144050661371822262) (lf 1107975678622351386) (lf 134702859460773)) (node (lf 12685058205) (lf 3342667) (lf 1108000968060878930) (lf 12685058205)))) (node (node (node (lf 109961364504713) (lf 1548473) (lf 3277179) (lf 9002812842170206535722)) (node (lf 50029859676187) (lf 16443416773) (lf 981902377450422358) (lf 50029859676187)) (node (lf 130303739076749) (lf 136355549839560) (lf 1125997772773736498) (lf 130303739076749)) (node (lf 135802505322663) (lf 14020102025499227619388) (lf 891797395997245466) (lf 135802505322663))) (node (node (lf 774704907479523466) (lf 13490512069) (lf 1134996726496591896) (lf 1126007670928523314)) (node (lf 270367) (lf 67626072694811) (lf 107762206965782) (lf 270367)) (node (lf 792729753094504590) (lf 9298240007368015970476) (lf 1125990076326559758) (lf 792729753094504590)) (node (lf 16711622825) (lf 3318163) (lf 945849391242690602) (lf 16711622825))) (node (node (lf 79724123619464) (lf 1495254455284244554) (lf 1134996726899245086) (lf 945864780781600838)) (node (lf 100066833784994) (lf 1679517) (lf 91268592812070) (lf 100066833784994)) (node (lf 168229171789875) (lf 68727597867093) (lf 882803393566228502) (lf 168229171789875)) (node (lf 9224227824150620029082) (lf 3260715) (lf 135253084897398) (lf 9224227824150620029082))) (node (node (lf 1237015) (lf 5436465229) (lf 1135006073083625524) (lf 1237015)) (node (lf 163831125229611) (lf 2007269) (lf 90170289389594) (lf 163831125229611)) (node (lf 1098981675319574692) (lf 13872528070710125068344) (lf 9076545766473557393434) (lf 1098981675319574692)) (node (lf 4228341791) (lf 3293523) (lf 1126034058268065908) (lf 4228341791)))) (node (node (node (lf 9597722763) (lf 1614019) (lf 3391869) (lf 1098986072627380266)) (node (lf 8043492070650799079562) (lf 103367511432038939215151126) (lf 1135043456478969976) (lf 8043492070650799079562)) (node (lf 8707709976289488486540) (lf 136355549610152) (lf 108861047291974) (lf 8707709976289488486540)) (node (lf 9076626847213796245654) (lf 16980599021) (lf 1107970178648227866) (lf 9076626847213796245654))) (node (node (lf 1216014783430770703) (lf 1663051) (lf 819744752848519196) (lf 111063828643914)) (node (lf 1368227) (lf 16846119123) (lf 91270472073254) (lf 1368227)) (node (lf 3288703017) (lf 16175169712) (lf 107761669881870) (lf 3288703017)) (node (lf 67623924949019) (lf 3293455) (lf 107764086243378) (lf 67623924949019))) (node (node (lf 10403111059) (lf 15906480331) (lf 918828892922937388) (lf 1107994367904038982)) (node (lf 92919941079177) (lf 6376087631) (lf 93467616067626) (lf 92919941079177)) (node (lf 8929061900174174208146) (lf 9298276040563618513076) (lf 765702106941571098) (lf 8929061900174174208146)) (node (lf 4094074909) (lf 3277107) (lf 108862657904710) (lf 4094074909))) (node (node (lf 118207768879251) (lf 185823505580115) (lf 918836589504331834) (lf 118207768879251)) (node (lf 8633913990596238000266) (lf 15906676901) (lf 97867541872690) (lf 8633913990596238000266)) (node (lf 30239992635415) (lf 2056315) (lf 9224137733462011756570) (lf 30239992635415)) (node (lf 17114325179) (lf 3318163) (lf 9076563787469136674854) (lf 17114325179))))) (node (node (node (node (lf 1597579) (lf 17114325167) (lf 3309941) (lf 1107993271613702182)) (node (lf 963870386017198226) (lf 8929206032956583854226) (lf 1144016570873266234) (lf 963870386017198226)) (node (lf 130303739125925) (lf 909383) (lf 134151425589364) (lf 130303739125925)) (node (lf 101717107957927) (lf 1702428837122097210) (lf 909834887203733530) (lf 101717107957927))) (node (node (lf 11476787339) (lf 1026932878649893058) (lf 3383707) (lf 8707809052178392956970)) (node (lf 86441664369572614550798358) (lf 5973401685) (lf 13154484360) (lf 86441664369572614550798358)) (node (lf 61026049810471) (lf 16846250155) (lf 738672811790483470) (lf 61026049810471)) (node (lf 12416639145) (lf 140204578889919) (lf 945847192219435046) (lf 12416639145))) (node (node (lf 113810124955787) (lf 129207314800843) (lf 981874339434151964) (lf 134153572876398)) (node (lf 8412526040113757855906) (lf 1794253) (lf 111061681373258) (lf 8412526040113757855906)) (node (lf 11879686313) (lf 16846348531) (lf 107763146604566) (lf 11879686313)) (node (lf 105015911276715) (lf 3375389) (lf 1107983375874834482) (lf 105015911276715))) (node (node (lf 14161436819) (lf 130305886822541) (lf 819754099167117364) (lf 14161436819)) (node (lf 11342766217) (lf 1876131) (lf 909835985507401798) (lf 11342766217)) (node (lf 103915996995749) (lf 140204444672183) (lf 945846092036718618) (lf 103915996995749)) (node (lf 12685107381) (lf 3244363) (lf 1098989370759610442) (lf 12685107381)))) (node (node (node (lf 110512261177481) (lf 1564861) (lf 3187075) (lf 9076707902657212792870)) (node (lf 12349284488) (lf 14295916741) (lf 1135020366734786638) (lf 12349284488)) (node (lf 130304007577765) (lf 581671) (lf 1062942979943923754) (lf 130304007577765)) (node (lf 100617327796375) (lf 2072701) (lf 1126007669317910554) (lf 100617327796375))) (node (node (lf 13624500363) (lf 113263121064130) (lf 878304192119652376) (lf 9224471008630530801706)) (node (lf 104464276209814) (lf 67626341195859) (lf 747675612596191246) (lf 104464276209814)) (node (lf 96218744414351) (lf 68726792233005) (lf 909817294212382734) (lf 96218744414351)) (node (lf 12416622745) (lf 1056893) (lf 107763549372458) (lf 12416622745))) (node (node (lf 79724190736521) (lf 8634058123378647646346) (lf 837759151492251678) (lf 7748542346939895201862)) (node (lf 1368103) (lf 2072789) (lf 137449960439930) (lf 1368103)) (node (lf 16174686377) (lf 16846315699) (lf 1125990076863430678) (lf 16174686377)) (node (lf 138001260109979) (lf 3359007) (lf 115461875597394) (lf 138001260109979))) (node (node (lf 434205) (lf 13893189830) (lf 963869287243235380) (lf 434205)) (node (lf 12416524453) (lf 1990819) (lf 1107994369112064070) (lf 12416524453)) (node (lf 846777897163571364) (lf 1117028513516011702) (lf 1125990077131866138) (lf 846777897163571364)) (node (lf 16980091061) (lf 3457357) (lf 1126015366570393682) (lf 16980091061)))) (node (node (node (lf 109962438246537) (lf 1548465) (lf 3309947) (lf 945863685296504874)) (node (lf 50031738724379) (lf 1761367) (lf 1135024764781297750) (lf 50031738724379)) (node (lf 6936768500368374268044) (lf 136355549839528) (lf 108864805634118) (lf 6936768500368374268044)) (node (lf 135801968320663) (lf 14020102025499227553852) (lf 9224263834251578359834) (lf 135801968320663))) (node (node (lf 918820095555379338) (lf 110514274869385) (lf 756694358065217564) (lf 891810590136778802)) (node (lf 270365) (lf 67626072629275) (lf 90170289356826) (lf 270365)) (node (lf 855780697969082510) (lf 9298226494919463764140) (lf 882796795959492622) (lf 855780697969082510)) (node (lf 16711622809) (lf 3350935) (lf 1098971778573565994) (lf 16711622809))) (node (node (lf 96766755192972) (lf 13758980293) (lf 1134999476013858856) (lf 9224317901636362715206)) (node (lf 100067236438178) (lf 2072733) (lf 1125991175435534374) (lf 100067236438178)) (node (lf 168229171806259) (lf 1675407238955171892) (lf 107762206752790) (lf 168229171806259)) (node (lf 9224218816401005428890) (lf 3309867) (lf 137452108152954) (lf 9224218816401005428890))) (node (node (lf 47832447049751) (lf 1728595) (lf 837769597188259894) (lf 47832447049751)) (node (lf 6862972516324592599178) (lf 1876165) (lf 801725405462937626) (lf 6862972516324592599178)) (node (lf 1098981675520925860) (lf 16712130805) (lf 882798995788087322) (lf 1098981675520925860)) (node (lf 12819325111) (lf 3342675) (lf 1126035157779693686) (lf 12819325111)))) (node (node (node (lf 10403029131) (lf 1630403) (lf 3416479) (lf 1107993271882137642)) (node (lf 8043618171440365453450) (lf 135804116164807) (lf 1144052854756982908) (lf 8043618171440365453450)) (node (lf 8707709974640019669132) (lf 16846266603) (lf 1098987170125742150) (lf 8707709974640019669132)) (node (lf 9076653868811560468630) (lf 16980549869) (lf 9224470999834437779482) (lf 9076653868811560468630))) (node (node (lf 96216999387275) (lf 50033081294923) (lf 837759151358033948) (lf 1126010970671366218)) (node (lf 1400995) (lf 14698569883) (lf 93469495328810) (lf 1400995)) (node (lf 11879702701) (lf 16577896691) (lf 1107993270003089422) (lf 11879702701)) (node (lf 67623924883483) (lf 3211543) (lf 891810593760657458) (lf 67623924883483))) (node (node (lf 12013723795) (lf 13758980237) (lf 954857689941966892) (lf 1126008766681956422)) (node (lf 11342766245) (lf 6376087583) (lf 107764086014002) (lf 11342766245)) (node (lf 8929061901273685835922) (lf 9150688575524852891828) (lf 801730903960600602) (lf 8929061901273685835922)) (node (lf 8389107765) (lf 3309875) (lf 1098987171736354886) (lf 8389107765))) (node (node (lf 100615985504407) (lf 185823505596499) (lf 954865386523361338) (lf 100615985504407)) (node (lf 8633913991695749628042) (lf 16443547845) (lf 13154680972) (lf 8633913991695749628042)) (node (lf 65424633258023) (lf 69827377979483) (lf 882803393834663962) (lf 65424633258023)) (node (lf 12819292335) (lf 3514795) (lf 882803394639970342) (lf 12819292335))))) (node (node (node (node (lf 1335443) (lf 17114325151) (lf 3252619) (lf 7453376409769309945894)) (node (lf 963870386419859607) (lf 8929206034056095482002) (lf 981896879892283468) (lf 963870386419859607)) (node (lf 103915460059277) (lf 909351) (lf 1062940780920668198) (lf 103915460059277)) (node (lf 105015642841255) (lf 1702429936633724986) (lf 945863684222763034) (lf 105015642841255))) (node (node (lf 13624270987) (lf 1026937276696404162) (lf 734172511369134104) (lf 9002956957358282653738)) (node (lf 105014032031887) (lf 8120901717) (lf 108861047504966) (lf 105014032031887)) (node (lf 61026049810447) (lf 15772246187) (lf 882790198889627662) (lf 61026049810447)) (node (lf 12416639129) (lf 140204511772862) (lf 91270471860262) (lf 12416639129))) (node (node (lf 113811198828687) (lf 8634058124478226456770) (lf 1116982328255512604) (lf 135253084520558)) (node (lf 1026915284316102818) (lf 2072795) (lf 115459727884370) (lf 1026915284316102818)) (node (lf 11879686289) (lf 16577880275) (lf 891802896239738902) (lf 11879686289)) (node (lf 105015911276699) (lf 3440925) (lf 1125997774384349234) (lf 105015911276699))) (node (node (lf 945853788618670227) (lf 1695823) (lf 837768497676632116) (lf 945853788618670227)) (node (lf 97318121808009) (lf 1990891) (lf 1062958372838277190) (lf 97318121808009)) (node (lf 134702322573477) (lf 136905775308983) (lf 90170289143834) (lf 134702322573477)) (node (lf 12685107373) (lf 3260747) (lf 1107996570014367818) (lf 12685107373)))) (node (node (node (lf 110512261243017) (lf 1564857) (lf 3219847) (lf 9224317884044176670758)) (node (lf 1269787) (lf 16443416787) (lf 981901277938794580) (lf 1269787)) (node (lf 103915460010125) (lf 16174882985) (lf 1125993374727225386) (lf 103915460010125)) (node (lf 135801968418983) (lf 68727732084845) (lf 7453376403172240179226) (lf 135801968418983))) (node (node (lf 95117487743115) (lf 117661167575234) (lf 918823944382414872) (lf 107764085801010)) (node (lf 104464276209806) (lf 67626072694859) (lf 107761670094862) (lf 104464276209806)) (node (lf 105015105904783) (lf 132507057873069) (lf 90169483837454) (lf 105015105904783)) (node (lf 16711622837) (lf 1056889) (lf 891806195714146346) (lf 16711622837))) (node (node (lf 97316511015053) (lf 8634058124478159274122) (lf 878304192522305566) (lf 909835983762571334)) (node (lf 3691323431) (lf 1745053) (lf 107763280707622) (lf 3691323431)) (node (lf 16174686353) (lf 16309182643) (lf 882796796496363542) (lf 16174686353)) (node (lf 7010609527555859234970) (lf 3195179) (lf 13154680942) (lf 7010609527555859234970))) (node (node (lf 696349) (lf 13893189774) (lf 981883685752750132) (lf 696349)) (node (lf 11342749833) (lf 1089999767986520226) (lf 1126008767621578822) (lf 11342749833)) (node (lf 1098981675520925874) (lf 1144050111280234678) (lf 882796796764799002) (lf 1098981675520925874)) (node (lf 16980091053) (lf 3227987) (lf 1099008062457282668) (lf 16980091053)))) (node (node (node (lf 109962438312073) (lf 1515697) (lf 3342715) (lf 1062957275608350762)) (node (lf 1270064576834273307) (lf 65426781003799) (lf 1135026963804553306) (lf 1270064576834273307)) (node (lf 8707709976289488486564) (lf 131956697792680) (lf 129755526561900) (lf 8707709976289488486564)) (node (lf 7010591510958326464662) (lf 14020102025498824900668) (lf 909811794506760218) (lf 7010591510958326464662))) (node (node (lf 918828891648401546) (lf 13490512009) (lf 774708756574732316) (lf 108864805388358)) (node (lf 270361) (lf 12765696389844702937114) (lf 107762475401242) (lf 270361)) (node (lf 855780697969049742) (lf 9298240007367613317292) (lf 9076545759876487626766) (lf 855780697969049742)) (node (lf 32439015923739) (lf 3449251) (lf 1107978977828323370) (lf 32439015923739))) (node (node (lf 96766755192968) (lf 130305886871749) (lf 810742501865848876) (lf 1062958371093446726)) (node (lf 97318121824421) (lf 1135026967093543068) (lf 107763549143082) (lf 97318121824421)) (node (lf 6863008549520194945170) (lf 136905641074869) (lf 1107993270539960342) (lf 6863008549520194945170)) (node (lf 9224227823600260169882) (lf 3326251) (lf 909835987386449990) (lf 9224227823600260169882))) (node (node (lf 1252047979033116695) (lf 50033618231379) (lf 981884785264377910) (lf 1252047979033116695)) (node (lf 8633913991695816810658) (lf 1876133) (lf 1062934183850901530) (lf 8633913991695816810658)) (node (lf 1499191) (lf 16712130745) (lf 7748398207562563272730) (lf 1499191)) (node (lf 12819325103) (lf 3359063) (lf 882798996593393702) (lf 12819325103)))) (node (node (node (lf 11476770955) (lf 1663171) (lf 3441021) (lf 1126007670391652394)) (node (lf 1279055281669775386) (lf 118211661586583) (lf 6715398556030482104350) (lf 1279055281669775386)) (node (lf 8707709976289488437388) (lf 15906726091) (lf 1062960572129968202) (lf 8707709976289488437388)) (node (lf 1515577) (lf 16980549821) (lf 107763280936998) (lf 1515577))) (node (node (lf 113809185431691) (lf 181424653697099) (lf 918823944650850332) (lf 115461875155026)) (node (lf 1466531) (lf 14698504347) (lf 97867541839922) (lf 1466531)) (node (lf 11879702697) (lf 16846332147) (lf 6125012669280108625942) (lf 11879702697)) (node (lf 103916399648939) (lf 3195163) (lf 909824992270172210) (lf 103916399648939))) (node (node (lf 14161207443) (lf 130305886871693) (lf 981879287706239020) (lf 1107996566927294538)) (node (lf 97318121824393) (lf 6376054815) (lf 13154451566) (lf 97318121824393)) (node (lf 1482805) (lf 9298262528114529304756) (lf 107763146637338) (lf 1482805)) (node (lf 4094009373) (lf 3350935) (lf 1107994370991112262) (lf 4094009373))) (node (node (lf 118208171548823) (lf 8929206034056162730178) (lf 963872585778118714) (lf 118208171548823)) (node (lf 1417261) (lf 16443547813) (lf 108862658150470) (lf 1417261)) (node (lf 65424633258007) (lf 69827377979451) (lf 7748434236359582302234) (lf 65424633258007)) (node (lf 12819292319) (lf 3285391) (lf 8707664934791293583398) (lf 12819292319))))))
set_option maxRecDepth 524288 in
private def p12144 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1bc4383870b01951b1e15786c68e1b03ec07c80c701961c240f2870c8e170794385470d83ee1c2e09f82188e13032c0d580c681d703ac064470782061bc40d580ca8e0b036c381c0c703d20322380c2fb0642040410a820d01ee03ec01280c701ba04da37ac02d04951016080840503d6032a13ec2af04f9105637a841481fb03f40f380f887cb0394068427d84860f9413e46f3805a0c9c37986f581a203e40fa8145834a0512367c0fd028a03e21fec3270de905160a281e704310d9e1b386ce877b027c1fe839480fb01f4045432f865e0cea1dcc2a10461075e00f80f903ee03ea0eac2c505960a1203bc039006a051c02b403b87720ef401d86a100ed05ce0ea820d03ad05c60b9821302e11bfe12c83368d0b02f43424345868a19da009c04d00251bf61c984210796027a37dc1bd01e51be614f828687bf0e8c1ef46f780560b0412643bb877600ea37ac02d01f51bce01680fc8de3040c0634677817a19da377c0db018d0f5e1eb80f28ddb066406941098642042400f80f88dd70194143468b80c21a2a373c0db01a1014e02a80530296005a360c133026a04fc0694609840602ba007c00f0362023220dc1b70d810c2606e80d2847f037436c80d3044f04840bb813884431aac11f83090616182411082f70c06037420d4221844208cc1468226830b0bdc17740d981b20614069468f84ce1a3a34cc2210d311a36110868c847f08fc37346e983d204f410c46e786121b9632986b70c7d08fe18586ab047e1b9406e86028dcb08fc17b841b818e03240f486030db2034c09e841a847f08fc184860985ee1824371c0dd0db2031c06486e181a604f40f4841b8346106a0e1c34d02ca070a36fc149067509e61db80b4847f087435e823f04660a541f38279044d1b760b3815882d303b40b4869a8db70bdc0778237062d1b6606e80d08daf01940ae46d5836e04e2369c31702860cea364c29f05761b22368c1fd02691b3e0d48378847f0bd4119823f04591b3611a822e8d970d2c003819d84520b14142419b833a083c0cd423f84ce08fc11246c986960a1a071c0e301a11aae18185cf06061aaa363c2430d8b0f9413d46ab8d561ade11986b68d570c242ed433f867e1aaa340c2b10d010eee1dd83d487c708e41f146c3846a102a1f8c233045909e614483f104f11b060be81388d7f0d340ae46b1817e0d3435846bd846608ba35bc2f50d670f8c16582248d63086c17a82ee883707f410c41c38386056a204c30101950f66204841b0725035e06b80d0816702cc1ec46af84c608a2350c2950d27099c1184689856208b41178267052a1a0612183e507f5109619f8399071510360c686868807087405c868888030d3402e815c87f70ac413e43af875a1a821b9c3ad0d6d02d61d78372813f02d404f4371875e0dc21c9c3ad07250e5e1d6839687230eb41c84395875a0e521e1c3fb07850fb620083ec87f310941fc40b3881a100a052c0b3014919ee10f86b08ce7086c35943e384361a02112c21b0449092e10f824a81ef02f407b40f5817a03d2111c21b044508a610d822885070884141428184420a0213fc22104fd08be10e822e845b0874116428584420a12143c221050d091e10f8246849f087c12740d181760342124c21f0491093610f824c82bb02fc0ae40d38176034a063c0b9018d0ba602f82e8819302e406440c38172030a062c0b90189032e05c80ca82b302fc0ac4157817e055a0adc0bf02b503ee05e80fa81fb02f407e40f9817a03e21f0c01f0d250cde10d833687b700b4339420b84160f8c1f0413982aa03cc33d83da826704cc1088138882b02f401286ae87d30e1c20a83e88d2702f4190810901f5035605e812d01a9104e01480bd0d250eee1fd83ba87ff0ffc2094417856a090a1efc387082209f21ebc3d7070e0f7c20b46bb828e015235cc14702351ade0f18394866f0bd419b408181021ad60d3808a8d670be411446b180420922357c12d01f91ab612c802100691a6600e86988d570bcc17746a9843a08d411243fd88420f2e1fe83ca8d4f087417746a5846a0052078c1bd01e11a8e11a80128d43078c1c9841d06e11a7e016800a844f0c04113468980b61a2234ec02700150f3621283cc8d3702e417f80c8866f08e41124333866e0b84199469980c6002a017c02f00151a5e010800a8d2b00ac005441d8812106e20e841a8d27018400541cd817e0d340e6806102b91a461e883ee8d1f0a7c118468d80c61a2e011800a8d130074005440f84360b0c16282288817086c11343b7876e102a1dec40f07791a1e05d80d48bdb17b415885e88d0b007c005468383761842340c2f5044d19fe1a282ee8cfb0c7417882ee87830f0433dc3ff07a508fe128823e8cf30d3417743e587ca0fba20ac3fb082919de19282ee8ceb0c9c1774673843e0c9c1274671817e0c940e580fc876302641e083b107ce090a208c3ef080f101c2084405803e040c01943f786920bba1f9c42507ed08c610e8230876709ec1f98355076610121dac3b507ad1986121866101e50efe051809900760efc1dcc40f077119be14f808887cb101c1f2466d843e0964114466582a6199413d466b87f60fca1f8c3ff07e119a611983128ccf09f40aa866587e60fec1ee466387fe0f6a330c3d507f60fa200dc01b00150f4620383d085d30ba4173829f050d) (ReplayFast.packedGroup 6 0x52c02c45c1837a06e42ae459585ee1cb20bac1fd03ee083c106817502da0d0c0ae408583fe021405545918562163c2e0864c85630ac432a82b50b210ac615882af0b2910b610f8694885710ac216800a889f0c04063441d889a113c00540b5883a02d22f6c14101f1178e00f810301e9039e07380c683d707ac0b643418686059c1a0459b85ee1c9a197c28f065d035e09580d68363068c0d886e90ce1161e145859a8acb15942c382b1056618f22c3c641056a18e22b2c58d0b0e0abc2c245638bc615b42b282af0ac5178e2f682b50566178a3abc34f00ca0a123aac02d064e03e20c8c349054206441b747498202059407d82e1019502b605680488d370d3c3a4414f829e01521a0c69b02b50cbe1a08284818b037417b80c5065e1b623a8c17303a207e404d474f83ca05b22fbc0b9017e05c2094c619025217da1fac0bb00150afe1a583f4803b007415f425b8056096a32dc01f0cb51cce10f87328cff087c33f46ef843e1bba327c30d0c9d0e36179838c8c170bec3054355868e0d520d8c32503610a4617e8290857f0afc3b6401b843a006a39dc12302711a7e10f869e882b009420a4319846e0c62371c2f70dc50cfe10f80bb067d1b5609081770da90cfe191833e83af007c0eb469f817a1a7a397c1230da91c9e07780c88d3b009407d424b843e1a72013c0270495097e000825e8cb70c940eb434580120d120c9c19302621a1a1c6c33d06ea0d621c2c33d0cc60ffc0a9838d07090f1e0bf83c68c9f0c1c185865a8c0f193c18386068b830acc328431f8606170212fc72f04be044c3a8425b863e096a315c33d0c551c361d183d68757081c1d546c5860617d232fc1270df504f60518129093d00ee051803a80f704f43a280ef00f61d5a04cc0a30131182e190860a870f0ac4362874e84b7096c15f824c86730ce41c3462b86ea021a305c001020a1c322fdc3b507d517e615f873a8b3705843934571828e1d52100c201060e0c2c32f42018402182a2a1c543060e0c2c31545438bf20c0c2fd436d86da15c42cd453f8a8614fa3bac26b04611cae1ba872b029b0c640a6833a8ee70c0c29845b7860616da1b5c31106d501de16780768e730c0c2f3413d81de08dc09e875686bb0dd41adc35d059a0d6a2f5c3030bd5169618385a48e0b041c07a46ef864619e2373c34d0ced04f639f831881b71c1437380db0dde034c064813d03fa1c4e38982188a870c2c2a14571861615c2306c0c90e0605ba304c26b023915ce183853e86db0c1c181857284030c0c306408786da08041b44047810e1ce4023860887731d1c13f438d871a0ee239ac1b7037616e2399c3230e650ee60af835e832b0c1c32940478772021c0238738810f0654150873501a6003c043477183ca05ba376c22f06220db21fdc0a3036e0eea1fac2bb051e09fa1eec12701e505561ee815487d70ac41fa83eb07f60a5437641438e8a0bcc0a1476f82861d123b6c25d04991dae13583da8ec30c0c2ef4567860e159a127c3030ad5080610083a88497092c135824e87f3173402f8544872b0bdc3b042b7872a10641fc82b687bb02641e183dc8ed306bc0b745a7861a169a319c61f0b1a06dc3194033809a00ca113c0e501a6089c0684415825a105406a4767861a0c1430145db8bb6168618385a08027013400941b1839603ea009c013036200523b2c08b00211d8e0c780d48ec30bd43afc3050b9d00de01982d3006d050e08e80e501a2034c1b381428ebb1b14120475b853e08ba3acc05700651d5e11b80168eab07a408b4753855e0eca0e6c19103991ba60fe86e88ea30b2401c46ed8d26090a070c211042e03843764205840a0daa3a6c0e501a50c6e0fa81f70d0d0a1e14182c3050d050e115814304560cec18d414382860c6a1aac0650e9902ce05983548ccb0ac40db86648e9f0ac4120474d831e05623a5c0e5002d1d2603281588a6f0c0c29b474785860b2c1264745846e08ba3a1c155070e05dc1d0836e8e4f06ec1598664849f0b14127470b80421c9a34dc2ff0d350dc60fb870a834b06941b846f38de61a1a365c2e50d9519d605e867481ef0c8407b4257863e095a375c34f0dd5068615481a08df3017c37c471980421c6203ec1a700f90cbe09e832e8e770c9c39d471185f61c423a0c207074d1cfe0da808a8daf0d3c36b473d8602089233ac21f0ce906c60d8808a8e7700b412642918522102a39cc1950d0d1cde0d6816e8e6b0a84117473386960bba07bc10501ed1cc61a3829d050d1cbe18f802104be0932396c0ef018d1cae179837506251ca6179837506290f661ec80b48e4f0964207824c8e4b04f408f4723858a1092390c28b0ba1070603081c102b51c7e0d6808c8e3b04b4068425784ae093238dc1e902d90eee1dd80f28e330964124469b83ea032c0a2869a8e2f0a74118441184f610441c2431784660bd418b4715852e0f7a333c1670d350f1e14b866687670e3c1d94279813e09e41e3439383c60e4a389c1ab0346034a388c1130195047611b822c8233046410a811c86e3085c10981a30192030c17d811a834306841b84111856609ea086c111021a0862085c10b021e0862125c02704d6092a33fc3230cfd1b8606d82f70db2032437086ee8e1f081c05741d78206075a37ac2f70689075e07c80fb03ae1c2a1edc3270dea0b141ed470b8206)) (q (ReplayFast.packedGroup 6 0xe042c14147856a051a08bc003017202f416a8039006a07bc08b414988ba01c421b4147837a120209dc035022f051c08b411580660bb417286ee816f00cc08a82ed05ca02f409d80b706be0e7416882290c2d04ee019811505da001c17280bf017a04ec142819d05760af40b98467017e02f4308861f037615d209dc033022a11ac05e813b00ea0a2c312413b8516185208ac03305ca000c17580bd05960b3416782c30872033c034833500721432067c46f087211cc176800700060bac05e84670716027404a83810af502de1768007017a18a405b862703aa045414282cf019d045605f80bd0c2600cc15d82bd02e618b42bc81bb08cd033e019843905da001c172800305d60b34161833508de01a4233838b013a045205bc0bd0c5200cc17682e500060bac05b874705960b3416782c30c460cd421c846f055e01a41c5862c816f02f403a861a812f0f541e1809680d30bb417580bf017a079c048838903f601a2052c06b085101a60e7808f00d102460038003017e02f43a8407585ca09841144069806611cc0f1837b077900ce0b880070006060416280bd05d617dc0198723017e079406782ed071207ec0e7809b00d20e341d540338006001c0b88181058a074404e81d905da0754067806905ca17dc1ac803308921244241849703be025404f814900ea0f14156827707060f3424a849d06c60a8c1d3874100e607c40528452806705c40c082c503a201a4048803308fa123c04a838100e90246001800702e2060416281d1013a0bb40ea80b9087a11141c0809104ba158a048c0bf017a068203ac003000e05c40c082c503a2027409d403383b207840c082c505da033c03482e50bee0d640d780bf017200cc05b816d041a07ac1c0837f08a212640f98091074e027c1b18365078a124c23b83cd05be01d405241eb817e02e417680cf00d20b942fb8359035e00cc05b816d041a07640f0817103020b140e88481089a0df416e8093090a027c1d383c506c20d8c1b283f308fe11d413b8075054a0a6a05bc03303020b140f5838106fe02dc24c41eb82e2060416281d109020df424280b7840e0ea2019c1d903c2000c003817103020b140e8809d05da0754067806905ca17dc1ac81af06a202dc05f80b9017a0e4c20c842107e60f2c04f806b02da08340f58481086202440468451015e00cc0d0c1a10a1d00ce001803283d7001c05d8003012a024c215841d0e7e01fc039847f05b209dc1528299061a183a0ecc181058a05c42fb8351019e02dc231843708be078c0ec81d108b202541c086fc83a3001c00180bf017a07420ecc0cf03020bb403482e50bee0d640d782eb017e02e43a7872283a307943a841a18342144c0db84f8834306f40dc84f483030b9405b800302e200e4034822902f302e427e417185da033c03482e50bee0d640d780bf017207aa0a4c0bf017a15fc2bb413b817215b208ac0bf017a02542ce857903721602067c0bf017205c416382d100d20b540f680bf01720e640b6800305d609341768007050a02fc05e820f035a074404e80cf0862123c0358444819f02e42b140b7817202f42fb80b705a20b541ce813a816f07a403482ed05ca02fc05c8359035e05b205ac2e505d602e405e81190662052408a4069816e0b0c16782cd05960bac17280bf0172033c2fb833506a20d5c38d81e9041e067c0d68069088a1124213844702f20aa405a839080d30d440348007000602fc05e84310866078c1cb84210796027c0478095039e10aa05bc2cf059602e405e8329016e04ee09d8118808301041374179817e02f41bd838103a210f2067c2cf0596033c09dc003017202f401a85710071033e28b80bf01720a4c0b840b7816e0b3423182cb08b60bac172833506561184290833a816f02fc05c817105d60b9416682cb066a000c167803905861d1c144815f000e0d441478279016e07640f28425013a033c1ec84970906025427b40cf8006001c04e80b90ac6111205bc27906ae0d4417582e5059a0b2c19a82cf017602fc05c816d033e06ac0d681a3019e11242238435084e10ec1d681e1072e04ec05b841f0846082c1db81a1030205e42ff40cf817e02e40b681a3035609e4147835105d60b9416682cb066a000c16780390e8e0a240af81df019e0f661cb842107961442067c0bb08aa11e4067850684f30d5c37c8351059a0b2c16780bf017202f428f81df07b2126c21781e502da083c0cf81ad039e10cc04782a904f110be16182cd092e0a3c16782eb00061d1c0038425013a15921ecc2cb059a0b3c28f81df051e0d5c1a882eb00060b0c3a3800701720cb4243848907b20794212809d0ac50f6605f80b9017a05b4107819f035a10bc15483d906f60e040e8847a8a4302fc05c8215042e05b228fc449065a10fa288c0bf017a147c29085110a1a199404f46f985da0b94149822905a20d620d3c215042e05ba044c083034e02221ebc1bd07ad1bbe1ce835e805f087405c859505ee03bc03d802f0b3308dc00a458b8ade0c2c2c5457f8b3206e42bf46bb85c60a0e37c829f05860a0a03cc74d0e9601e435a45ed80aa1aec2f641a7834e0232374c2350eb51b761a5827e8d2b0a7435e4693817e1bba345c0bf0d1519c61a681cb02b9195614e869287ef02fc1fb464d86920562320c3430db918f6069813f0d0d18e60d6869a80b3) (q (ReplayFast.packedGroup 6 0x6e409241db861615ba04fc09f043105ae0b5821883b30c8420a417d82fa0c2c183852282fb142c1818508820f05f439740bd817a0562034c107003e01a20eac21103a901de13481270cc100ee09383dd00760f3a035c19f00020964336806b0cf61aa4135807680d7067c385824500d5067e17a819e83ab052c05641d3855e0a2c1d941d1824e0fea0e7c2690d0106d6137822c836717ec37d414385e2050a0d7c3070c7d06b6183855483430c1c2cf417b860618720a2c17b0289067e17b84c105e60bdc1ca85c905e21dbc0c2c59f03030c1c2e7417984a20e1a094c3030ba5046609481190a6904a60948123024e180a07dc2170426047c04880fa817b02f40ae40b383720e3c059403d82b600f4326404180be010207ac06301e905c602f82828173087c05c416d837e1d2203dc2f700f5053602f86c88293017c35d411384ca044c22786730e7a0b341878332828f086408580e9089d05160bf860482830c142cb40f3829a0c4a04bc1b7012e03ca09dc4b1060e12b208cc1190a7504960bd873a8233049429c40b38166054a05fc355031e02fa08bc02d064e0d1c14e82b90771045607881bd012d022e0d6808a8173008405c825f0015042617d83e106e2042207ac2c100561bdc1738285059e01d203ec06100f9033e34d80bf8dae02f60f2831b0c7a1c4a05dc2a3045d02de05c8184816b034c36a80d08163019403e40a5843e1a5a04fc0e9018d00560728014813b0d1c04dc29d050d025619d831480f30bd41f182cb0d5101561ba82f3067a021c115872a807b07d4065814501910056068821b04720cdc03c801507ea00f401880548127022c35a863880eb026c03a809c80ab050402a409183a605cc0fb80f8811f0a34114828d011e088c11582e105c60a14000824d04d9023e13f82e30451021612382e1045101fe17a8669062e06cc1bc407d8682190203ac1f9016101b617c840f04ad01ae33682c30e3101a610a820d026e03d2020c29f0e8e0a02019c2af03721b1c13d83ef07a2101c19c80f2800f0214057400380660b2c003804100060b3c01c80b909fa000c01982cb059e001c020803901720a4c04a400780660b3416182ed05d602fc05c80bd071601ac0368069000e051c15a85ab0e6a1202003c00700660b0c19782eb00061d1c03f4069800e00cc161806b065e0bb417582cd071601a405f80b90b8e05842f9406d800e00cc161806b065e000c167809d00d202fc05c855d02c215a2020c2eb000600cc3a382cf059a0b2c161806905da001c05f80bd0276079c0488329016a0dec1c4803503f6073c047809b00da010403a8441089210fc11e82db03ba0ada03ac06d00660b34165806903b6027c1e483cb07da10841b9848b091a08f4139825280db00cc16782cd058601a424b844503ba0ef2035c2eb000600cc3a382cf059a0b0c1768007017e02e405e809d071605c424080b7030216ac0dd855a80670bb400382e500060bac05c80bd00660b4416382d504520934142806b0342123c036845d03de01d41cd8117023101d60038003017201f2036c03305a202e416a806b000603fc01c809480d700cc16882e50452045408b8178806701a401982ed05ca02e405e835f014a01b4049814900d606843578075023101ae0348007014a0bb4036807100d602fc05e8285057a0aec0b980b70879024e03680930066001c17682e506be0bac05c80ff017617bc19a807503aa068205dc069017200cc00380a505da0b941af809300da01c428f850503aa1abc0d0406d80d20294036409385ca024c357806902c202fc05c85ba80db01b422140b7817e02e40d740a585da00cc172835f00d202fc05c82d3045216ec0b085d0812b1414049c069017e02e40b084fa80ff01a405f80b90b7e05842f2406b85da00cc172835f00d202fc05c80bd0b5605842da406985ca02e405e807f00d601a416982cf045216b2034c07f00d602dc019847305da0b9405c80bd00d20d7c23585b5071e0a2c2dc85b30d9616b2034c07f00d600cc1618069019d01fe01982ed000e0b9400182eb01720b4416382cd05aa08a4126846f050a11ac0d08399073e01f62b18091013901ae01982ed000e0b9405c816d06be11ac03582d3059208a414281a080d700cc0b6846b05da0b941af80b9012a0294035840f05760682035c16d012a02941bd8033000e10e423582ed05ca0d7c2398003017211bc14282d70342098c035842900fa026c225809309e501f601980bb017e02e403e807f08ca067c0da847106a60a9c1d785a902fa170a03fc0330172022c03f846d04ee1402052c033000e11ac17682e506be02fc05c80bd02e6074414280910342084c019843908d602941f1808c83a30b9405c840f057a068204ac03302da11ac17682e506be02fc05c8467012a103c0d082bb057a06be2e0818083431c842e64181817e02e405e85c70e6a15b204ac03308ce10e423982ed000e000c17580b908de02741c58095070215b20b6c03305da001c00182eb01720b0c167806908ce05b404e838b036e06e42b6406980660b3c21c82cb058611cc17282eb03020ca40348334830300cc16782cb08d2000c05c813b08ae00e419685028277000c05c80bd0232079c09d417185da001c00182eb017202741c5856282db119c21c847305da001c00182eb017e11bc04e838b012a) (ReplayFast.packedGroup 6 0x5ec181863101ba02d2007c0430031001e003807b00c600ac1b68007008200ac0078031010a137c017803a805700c405e8040801f01ec02980410062019434f803b0186010403d8031010a00bc25980a3001e150c09381bd01320eec15584a504ce1d5c01082cb0491003e18384d4800f00c4015814900be0a7c01d802f0eb6001c38f800f01910106020807b007600bc09d40418062023c0188041022e01ca03ac02d064e1d541fe81f703da0242039c07b00e609b4301407380f60c0c1838604808301cc03d807500820d1c0b880630ae61502020c07500f601cc018804100560db2020c0630a7d00ae160802b05d2010203ac07b00e601d41a38171035a153a03ac0750502150c04980a10c09024e08382a080eb153c2a88557020e154a039c0c300e6018c03d80750ade15d40f0858c80eb01cc0318075053a0d1c04980c300f6028c09981730232077425040938e1e02a40ff836e80f71b8c01d4075818601ec03a861d0c0a18c4092864a80eb01cc03d809300c700c4015806301ea0b041698074812701cc0cd80ab012501ee039807b0075030e1158030812704cc08c8361027a030c0ed4031806200ec37182a50401021604282b90dd500ee01d808f051e00ea047c255011d00ee049803b00ca029605284fc817b019415c8730807700ec0c24053860e14da01dc5bb0076014c297852500be02f2029c5cf007609d41fc803b0126014c04e869f048a1b1412781bb0b6e049c09c81770d0e1b0410181e9053500ee01d8528817b02743b9403b8126014c2e7803b033e018c2af83030ba60d1c38b867504ce07442d6403b813a1a7c12285d303ba16b401d855e812700c42e54053806208ac2e5403b82fe00ea018c0e10061014618384a8806300c4028802f0949014627e803181c2014c0f58051006206a4267405180621b8c260403180a6019402886e9033e024c018405180a607d4017805300ca02742e9812300a601941a780bd0d6a0144029834f00ca02f40c3821d0d0a04d41f241238616167a029c23b054a014a04dc30709bd014e35b805281130c1c25d405380a6022401785ba80a70224029802f09f9014e029808903061b8404d8207028a05340918556828b01cc370819b02660464055814503bd060e0c2808900a60d2c0a68291043a067c33b413d8c6215f431785fd030604f20efc53d0a4e14e408c841b0a690516061858a82470c2c2a740c3828a028c24f408980a6130425284af09ba02242598207096e026c26b84e1036e05fc01d82208137067c32d408980be100c044405380a60a743a280530d2a0d1c14e84e309ba026c25b86550185028609181b7027205dc0f480a10d1e0eea0aac29f0e89014e11d8053053e068a029c6b702aa00bc0aa80530dc6077c256415582aa085c11a823b0369085e029852882ab12ac029c053005e05540d4c0e1061613820aac6b700a600bc02986e3099d014e02986b70a89014e14c805304760a3a029c5d509fa081c12680a303760ad402983b102fe09a42f84053814606ec15a81548063087411a86a90d46002c0188052834709bc11840e1842e1af2061c2b5082e06ec1f3866307fe1d0a03dc30901ba03440fe82f701c206640d181a9018602540828134805f01ec10e802f0015047e180811e81e70cf40794217810a0a3a0eac13f03a900f61a4803c83e70c840f940f385ee0d7203fc07f01e60cec10b837881370d1c031809a854b09bc38b42a18606180a14dc3030a950a6618f85c4852303843a686d107c90a3e13783f0850f16ec02e854485030a0431742858dbe1ca2141c0cd061a181a140c3030c6102be183830d0c6d016e10d805a811b067c1a24089853e001c04480af011909fe183864682f30cdc0bc83e284f309bc08e42778d521b0c0bcc28902f1082e10e820a832b0c340ca422b833e08aa10fc02b00c2087a02dc05b0015087e10f800a841f0604183830b05ea084c2f840af841e02ba139c30704db0c2c3234265860e18da131c19f0d25097e19286b0849b157c12680150969097607283e50ede08dc17986d284170d34105425781ca0c62121c3e90485094e14e862a849b159c2ac424b84721aca035c375067a0a840434003800601aa123c0030d4d0916001842c8037000c00d423d8006092a115c0030e65084e001867e8417000c33e420780061a620fdc0030d1906c600182ee82b70c341838592800b19c400280090dcd00161a6815b000a1b9a0adc1cb0362056a0fcc003033e19e20a7c19f07ed00fe1a4818f017900be077811d005e1b6c2cc803f029d05061f182cb066d037e06f81410b1d07d6032834f050507ae14e81ea81bf1adc2c240a580060292028c05101be0042041c30509a5001e003808283e7041434e41f18d7a0fc414a826704f907be14f805f011107b610a813682a706ec0a940f580560b0437b824905d203d20f5c34f00ca0a1a0f4c05f0cdd079e059865c811f07a40f382b9011d07a6170828d0451069e15d86dc8237069c0f4811a823f1024384877081f31b3c07c80fd0422047a042c08504aa08ac1468222810b095414682b90109079e15c82468017000c005406b80d6029207ac26b01e9079617a828d0d5d03ce11982f501e5078e1198290813306f437d83c101310786092857c83bf0c2c29e41dd8c6607740de81b90af907763418574824b)))) (q (q (ReplayFast.packedGroup 6 0x13b4145838f004a10440de84b8807708cc3594035861a00a418386b70ca500960308301069200f401a8163004a051a01ac165038100b61868514804b062c012402b8432042c073402985ee009c1a78065051a0672013c001015d00960e3815c802303bc2cd808b018e1c0c35c80108047042c063401d821a027a00ac3010495004e11d800e800f004c00385ce80271adc00a400d82221a44078400b809a1d92003c305001600042ed83050016000400380bf0ec1002e00585a50016001c00c8013001a0074263802b0b99007600580070032004c19380250bd500363b185ea80170c1c00c801d0016004c006825f000d00760038263001b003401380190052007411d824d0a5209a434082950345004e183801900460074005c0130016167a015c2350369008e00c80230646001c10e81f88053008c00c8007003a172c1938129004b08740a7400d860e009c003801900461dac126801d005200ac2cf8025025a012438e80d50d12038c0c38219015a06fc006870500b100ae031859e8053168c3b18738804f008c00c8007043a104a011c0230b9a008c00c8079098d008e01181a100460c1c00c80790975008e00c80270476008c016824d0ac600a40cf85ad04ee12f2014c24d000e00a401586b7031e1a1c09085d5013214a2015c24d07d60ed401580450be900ae0158297039e14ca016c00700c200fc18185310bea09a413e82950ba61b342654023804e0064011802d0476158c1268019000e00a401a803b0d6e063c2ea8687024206ca01dc6b70ba500d601585d500f21332015c1bd0e2900a6126800702a200a435b82868053001c01f80290a9a152c0de80408053001c01f83eb076a103409086fb0d89008e00380230031009e00c8007004e01c4014852d0bd216c41268563024e06f41eb80990e1a0e842a481910bcd00a603880270032001c014802b005b1adc2d6402b82a21adc14385290baa157c09382b3013100a60038019004e00a401f804f014a00ac0394029831a1034360831b02ea055a013c019000e008c014807b00ba1dd4151826b045a009c173818f0326034c1d4836a805300fc11e85e90b62179c1268563037a0e8c1eb8715024210342a44023843a1a2a00ac04f0b92005403b40078032004c0078007041e00742cf800f00761d1419f83670e99007600980790033013c2e4804f006a004e26086b700ed001e02780070002004c2d08001009e00542e44013809e001c00084c2800f001c00c801d00f216ea003c019003a003c00980290046016c0238007005a017c03a80530341001e03c80070b99011e014805b0046006400e800f002601b437983db0242099c03c85cd03760acc1818529077e174c023854480db0064014805b0376008c00e8079000e089c2d940078a52001c2d6405b8032007403c85d480470064011801c8053006400e80130051014e007832700da000c07d87250bda03e4352402980f2157a011c609001d007600c86b709810066009804f0b7a178400c8076800f0acc32f812707aa0f4c04b866b0cc6001c13d40198b9215842ec85870bba00640bc85d680330bf402984fe802700640118013001e01e4193801d09f9004e0118019009e17842ec84ff0b9201fc2eb80130a5609a4363828907c5004e014805b0472004a03fc2590bf100d600a85da8047008c03b8035099a07c42604077809e130a019c2fd0d5d008e027807300fd00660278081003212fc26084cd0946130c01a84bd00660a240cf86ae803308ec00785bd0bc217642d782af037200cc03b8289051614ac2e485dd0046016c17e82290a8e09441e382410032177a040c04f00fe01c4044808100f20682038c04f00fe01cc038808189fe1bfc2e4407f8bae01ee00784c480e713042518003098501c612d825c80c7063406a405f864e00b41068215026e03f2027c75f060a013c00a84c880a70a4c336404f860a169a022c56b0cbe14c2020c2af07460f7c3508242806b08ec0078001098d00ae11a80010175003e03c800f005e060200cc38507cd003e005802f0b3d002e13c8745046e0474007874c800f01c40a940018032000402f821d0016000414f8007046201140f7401982aa000600c829d068e02740cf822f00ca013c00c8347043a001c0cf81b1013a0194000829d011a0c7415f802b0dc6069c02082cf059600d2027c08704a60ddc188860d005500d606480350236031a01ac0c9006a00e4027810f0ed20252020c22f0dda03b41888197074a0da2015c019053a1d1434a84c0803300ac00c84e1003200bc2e940198616001c00c8041069e0bdc0178247099e0bdc06c80dd0db2035c0588379062a04c410c81650189010602084c0809304ac0ea80d0808300640328007003605f411b811d0e8a001c067800f81ca0f94040800e803301cc0318073000e0064024804100a501ce185800700320124020802b054101260158019000e167c0ec825d0981010620a82e1004a04b438e80d501b6038c0cc831b03fe178c02c80488033010400c802b04fd018e35b827e80830c2c00cc01900821814015c1e30055014e35b860480830064020402b84660a34015822280831adc3558031805e133a00cc6b7003218bc003801903f600c201dc14304ad00c62c48619036e08fc2e7402b84c201fa00cc01903f6001a00cc0190dc6093200cc6b70252) (ReplayFast.packedGroup 5 0x3c0668005060e0c3400980150022042414582f70016196c3218161003d004600881030212086c1808409023e19dc383815f0bc605bc202806900860fc432b865903a6197200ac3070c7e0c3418383010076194a007c307001e191435b830d0a39003e0068015061a00140078105002d00560068015003a00b410e86f504e5007635b8028802b002c00a801d0a2e05841458307003f1d4c324401d8d6e0c3428c816105160c3418387530cb9005e2278409023e06ac380816e802b004c012400f894a003c28a4013802607940134013804e0c34000800d000a129c2ca80ef0b3608e40808737002d004617382e303ad003600683070c320054006c0090022003405c801280230c341838009001a02e428d400d85ee0024008800d00160c1c00e800304e618fc322864304260a2c0b080b30c9100760088013860e00bc2544011801a0c3400583070012193c32b86530cb2084c145816103cd0036000830d060e0024047863680170bdc1868307000a18bc01d863480130c1c004863b001202bc009809a80130c0412586b7061a0c1c2744005819a003400282fb0012072c082860b03e603dc35f80c703fa04fc09b4009800a002c388816302ca003418e82fb04160074327834d016e002401c400b800a0034105864f063a0bec1a680b70012002c0e180390039002e0b181a502b10016006800b05ee0d3433b80090009002e01e802f0c9e003401e81410b36059417b8035005e002c00f802b0059002e00680110282166c0b282f7006a03bc066803f001600ac09980ab0392062c1d28208807f00bc01640118b36059417b803500c2073401c802b002100f618382f709be0c3418386b3046613a201cc1c903161afa00fc1c903121002006c01f001a00e40818594807300fc00fc00d003e014201bc2830d6e18ea012c30d060e1b9200fc19f003e05b408187070de200dc0a58219038a178c0978056801b0034012800d060e136a012c307061a00bc3104015861a0c1c01e8620801b005401c8025008a00340204039808a005401280af001b000c0108259060219b4167803901fe103c38c86ad051209c4026821f001a0c1c278400d801a056a022c051007f00bc014c307061a146a012c025005200f40d74015807e0054020c307005e137a01fc015015d00d60b180ea804b00a40ca4015807a0094186801509b100961868029006a009403e8167081203fc01f86b701be19442c8800d00de045201fc6b702ce199c03e834300520ac4180835b0622102c112828904a21d72012c0150d6e009418684e4804b005401a830d0d6e0094253403d860200ea012c30b022613bc15784eb09ce)) (q (ReplayFast.packedGroup 2 0xdd4008801304260154079806b018200043ac82d5059e0e32000c0010036012c0538066802707f4102401185fe0a14063400f82d20bfc0858023019603a40b5400d861a0994014800b052600ca005c04500160034193819f03ad002e0058307006d002e18683070026003400280cd001e00540088645001a) (q (ReplayFast.packedGroup 1 0xc018859e800b1b8c00340038ece1802000c00300020c1c35b85ce80070064000c00b001201140068003000a09cc017800f0422008405c82ff067a) (ReplayFast.packedGroup 0 0x480030d6e0004002800680130504001400781061342001c0050002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12144 : (runProg 5 (evenMask 217) (s12144,get4 s12144 0) p12144).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  intro h2 h9 h10 h50 h51 h57 h67 h74 h110 h116 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u10 (R u2 (R u1 Z37 1) 2) 10)
  have u6 := (R u10 (R u2 (R u1 Z40 1) 2) 10)
  have u18 := (R u10 (R u2 (R u1 Z43 1) 2) 10)
  have u34 := (R u10 (R u2 (R u1 Z44 1) 2) 10)
  have u32 := Z1625
  have u96 := Z1626
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u110 Z2472 110) 112)
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s12144 := ⟨⟨⟨⟨⟨(R u65 Z28 65),(R u96 Z1605 96),Z3830,(R Z7588 u34 34)⟩,⟨Z548,Z2131,Z4534,Z548⟩,⟨Z1126,(R u113 Z2558 113),(R (R Z6952 u6 6) u18 18),Z1126⟩,⟨Z1378,Z3115,Z7441,Z1378⟩⟩,⟨⟨(R u65 Z227 65),(R u113 (R u65 Z1705 65) 113),Z3878,(R Z7656 u119 119)⟩,⟨Z724,Z2235,Z5224,Z724⟩,⟨Z1148,(R u113 Z2714 113),(R Z7017 u6 6),Z1148⟩,⟨(R u32 Z1432 32),Z3211,(R Z7492 u18 18),(R u32 Z1432 32)⟩⟩,⟨⟨Z335,(R (R (R Z1896 u5 5) u33 33) u53 53),Z4158,(R Z7753 u34 34)⟩,⟨Z920,Z2339,(R (R (R Z6796 u4 4) u18 18) u34 34),Z920⟩,⟨(R u96 Z1235 96),(R u113 Z2927 113),(R Z7303 u119 119),(R u96 Z1235 96)⟩,⟨Z1498,Z3446,(R (R Z7518 u18 18) u119 119),Z1498⟩⟩,⟨⟨(R u65 Z449 65),(R u110 Z1967 110),Z4354,(R u65 Z449 65)⟩,⟨(R u116 Z1022 116),(R u113 Z2507 113),(R (R Z6846 u4 4) u34 34),(R u116 Z1022 116)⟩,⟨(R u10 Z1317 10),Z2999,(R Z7402 u18 18),(R u10 Z1317 10)⟩,⟨(R u32 Z1534 32),Z3619,(R Z7538 u18 18),(R u32 Z1534 32)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1624,Z3859,(R Z7601 u119 119)⟩,⟨(R Z564 u67 67),Z2136,Z4610,(R Z564 u67 67)⟩,⟨Z1131,(R u51 (R u49 Z2589 49) 51),(R (R Z6967 u6 6) u119 119),Z1131⟩,⟨Z1398,Z3152,(R (R Z7449 u34 34) u119 119),Z1398⟩⟩,⟨⟨(R u65 Z237 65),(R Z1763 u66 66),Z4070,Z7679⟩,⟨(R Z771 u80 80),(R u48 Z2261 48),(R (R (R Z6727 u4 4) u6 6) u119 119),(R Z771 u80 80)⟩,⟨Z1167,Z2734,(R (R Z7085 u18 18) u34 34),Z1167⟩,⟨(R u96 Z1446 96),(R (R (R Z3261 u111 111) u119 119) u128 128),(R Z7498 u18 18),(R u96 Z1446 96)⟩⟩,⟨⟨(R Z347 u67 67),Z1919,Z4182,(R (R Z7765 u34 34) u119 119)⟩,⟨(R Z933 u66 66),(R u112 (R u110 Z2378 110) 112),(R (R (R Z6802 u4 4) u18 18) u119 119),(R Z933 u66 66)⟩,⟨(R u96 Z1242 96),(R u113 Z2934 113),(R Z7312 u18 18),(R u96 Z1242 96)⟩,⟨Z1505,Z3455,(R (R Z7522 u18 18) u34 34),Z1505⟩⟩,⟨⟨(R u10 (R u2 Z470 2) 10),Z1993,Z4434,(R u10 (R u2 Z470 2) 10)⟩,⟨(R u116 Z1028 116),(R u113 Z2516 113),(R (R Z6852 u4 4) u119 119),(R u116 Z1028 116)⟩,⟨Z1348,(R Z3046 u115 115),(R Z7408 u18 18),Z1348⟩,⟨(R u96 Z1556 96),Z3668,(R Z7545 u18 18),(R u96 Z1556 96)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R u96 Z1645 96),Z3869,(R Z7633 u34 34)⟩,⟨Z621,Z2170,Z4666,Z621⟩,⟨Z1139,(R u116 Z2674 116),(R Z6987 u6 6),Z1139⟩,⟨Z1402,(R Z3179 u46 46),Z7454,Z1402⟩⟩,⟨⟨Z277,(R (R Z1817 u67 67) u115 115),Z4102,(R Z7695 u34 34)⟩,⟨(R (R Z775 u80 80) u111 111),Z2313,(R (R Z6744 u4 4) u119 119),(R (R Z775 u80 80) u111 111)⟩,⟨Z1191,Z2781,(R Z7093 u18 18),Z1191⟩,⟨(R u96 Z1456 96),Z3324,(R Z7504 u18 18),(R u96 Z1456 96)⟩⟩,⟨⟨Z391,Z1924,Z4234,Z7775⟩,⟨(R (R Z985 u67 67) u115 115),(R u112 (R u110 Z2388 110) 112),(R Z6809 u4 4),(R (R Z985 u67 67) u115 115)⟩,⟨Z1254,Z2946,(R Z7333 u34 34),Z1254⟩,⟨Z1514,Z3521,(R (R Z7528 u18 18) u34 34),Z1514⟩⟩,⟨⟨(R u10 Z478 10),(R (R (R Z2028 u104 104) u111 111) u119 119),Z4458,(R u10 Z478 10)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R u116 (R u113 Z2549 113) 116),(R (R Z6880 u4 4) u119 119),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R Z1357 u74 74),Z3075,(R Z7419 u119 119),(R Z1357 u74 74)⟩,⟨Z1572,Z3703,(R (R Z7562 u18 18) u119 119),Z1572⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3873,(R (R Z7648 u34 34) u119 119)⟩,⟨(R (R Z644 u5 5) u9 9),Z2211,Z4706,(R (R Z644 u5 5) u9 9)⟩,⟨Z1144,(R u116 (R Z2678 u115 115) 116),(R Z7004 u6 6),Z1144⟩,⟨Z1409,(R u110 Z3190 110),Z7473,Z1409⟩⟩,⟨⟨(R Z298 u66 66),(R u116 Z1860 116),Z4138,(R Z7741 u34 34)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u110 Z2326 110),(R Z6784 u4 4),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1200 u119 119),Z2807,(R Z7108 u34 34),(R Z1200 u119 119)⟩,⟨Z1484,Z3384,(R Z7511 u18 18),Z1484⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z1957,Z4326,(R Z7791 u119 119)⟩,⟨Z1017,(R u48 Z2402 48),(R Z6820 u4 4),Z1017⟩,⟨Z1304,Z2993,(R Z7398 u18 18),Z1304⟩,⟨Z1519,Z3553,(R Z7532 u18 18),Z1519⟩⟩,⟨⟨Z541,(R (R (R Z2107 u9 9) u33 33) u57 57),Z4506,Z541⟩,⟨Z1091,(R u113 Z2554 113),(R Z6945 u6 6),Z1091⟩,⟨Z1373,(R (R Z3101 u108 108) u128 128),Z7431,Z1373⟩,⟨(R u96 Z1601 96),Z3733,(R Z7574 u119 119),(R u96 Z1601 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u96 Z1606 96),Z3842,(R (R Z7593 u34 34) u119 119)⟩,⟨(R Z560 u67 67),Z2133,Z4546,(R Z560 u67 67)⟩,⟨Z1127,(R u51 (R u49 Z2586 49) 51),(R (R Z6954 u6 6) u18 18),Z1127⟩,⟨Z1380,Z3121,Z7443,Z1380⟩⟩,⟨⟨(R u65 Z231 65),(R Z1760 u66 66),Z3879,Z7664⟩,⟨Z735,(R (R Z2238 u108 108) u111 111),(R (R (R Z6717 u4 4) u6 6) u18 18),Z735⟩,⟨Z1160,(R u113 Z2724 113),(R (R Z7032 u6 6) u119 119),Z1160⟩,⟨(R u96 Z1440 96),Z3222,(R Z7493 u18 18),(R u96 Z1440 96)⟩⟩,⟨⟨Z336,(R (R (R Z1897 u5 5) u33 33) u53 53),Z4162,(R (R Z7759 u34 34) u119 119)⟩,⟨(R Z930 u66 66),(R u112 (R u110 Z2375 110) 112),(R (R Z6797 u4 4) u18 18),(R Z930 u66 66)⟩,⟨(R u96 Z1236 96),(R u113 Z2928 113),Z7305,(R u96 Z1236 96)⟩,⟨Z1499,Z3447,(R Z7519 u18 18),Z1499⟩⟩,⟨⟨(R u65 Z450 65),(R u110 Z1968 110),Z4362,(R u65 Z450 65)⟩,⟨(R u116 Z1024 116),(R u113 Z2508 113),(R (R Z6847 u4 4) u34 34),(R u116 Z1024 116)⟩,⟨Z1335,Z3031,(R Z7403 u18 18),Z1335⟩,⟨(R u32 Z1535 32),Z3620,(R Z7539 u18 18),(R u32 Z1535 32)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R u32 Z1642 32),Z3860,(R Z7608 u119 119)⟩,⟨(R (R (R Z614 u74 74) u80 80) u108 108),(R u10 Z2146 10),Z4614,(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨Z1133,(R u51 (R u49 Z2590 49) 51),(R Z6969 u6 6),Z1133⟩,⟨Z1399,Z3156,(R Z7451 u34 34),Z1399⟩⟩,⟨⟨(R u65 Z238 65),Z1796,Z4078,(R Z7683 u119 119)⟩,⟨(R (R Z772 u80 80) u111 111),Z2295,(R (R Z6734 u4 4) u18 18),(R (R Z772 u80 80) u111 111)⟩,⟨Z1180,Z2748,(R Z7086 u18 18),Z1180⟩,⟨(R u96 Z1450 96),(R (R (R Z3262 u111 111) u119 119) u128 128),(R Z7501 u18 18),(R u96 Z1450 96)⟩⟩,⟨⟨(R Z352 u67 67),Z1920,Z4202,(R Z7768 u34 34)⟩,⟨(R Z934 u66 66),(R u112 (R u110 Z2385 110) 112),(R (R Z6804 u4 4) u18 18),(R Z934 u66 66)⟩,⟨(R u96 Z1244 96),(R u113 Z2936 113),(R Z7318 u18 18),(R u96 Z1244 96)⟩,⟨Z1510,Z3456,(R (R Z7523 u18 18) u34 34),Z1510⟩⟩,⟨⟨(R u10 Z472 10),Z2016,Z4442,(R u10 Z472 10)⟩,⟨Z1029,(R u113 Z2517 113),(R Z6853 u4 4),Z1029⟩,⟨Z1351,(R Z3047 u115 115),(R Z7409 u18 18),Z1351⟩,⟨(R u96 Z1557 96),Z3670,(R Z7550 u18 18),(R u96 Z1557 96)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R u96 Z1648 96),Z3870,Z7640⟩,⟨Z622,(R u110 Z2179 110),Z4674,Z622⟩,⟨Z1140,(R u116 (R Z2675 u115 115) 116),(R Z6991 u6 6),Z1140⟩,⟨Z1404,(R Z3181 u46 46),(R Z7457 u119 119),Z1404⟩⟩,⟨⟨(R Z294 u66 66),(R u116 Z1847 116),Z4114,(R Z7696 u34 34)⟩,⟨(R u48 (R u32 Z787 32) 48),Z2314,(R (R Z6769 u4 4) u34 34),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1197 u119 119),Z2784,(R Z7094 u18 18),(R Z1197 u119 119)⟩,⟨(R u96 Z1457 96),Z3326,(R Z7505 u18 18),(R u96 Z1457 96)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z1948 u6 6) u46 46),Z4246,(R Z7778 u119 119)⟩,⟨(R (R Z986 u67 67) u115 115),(R u112 (R u110 Z2389 110) 112),(R (R Z6814 u4 4) u119 119),(R (R Z986 u67 67) u115 115)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z2958,(R Z7343 u34 34),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z1515,Z3522,(R (R Z7529 u18 18) u34 34),Z1515⟩⟩,⟨⟨Z512,(R u48 Z2032 48),Z4462,Z512⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R u116 (R u113 Z2550 113) 116),(R (R Z6932 u6 6) u18 18),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R Z1358 u74 74),(R Z3078 u52 52),Z7421,(R Z1358 u74 74)⟩,⟨(R u32 Z1575 32),Z3704,(R Z7565 u18 18),(R u32 Z1575 32)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R u113 (R u65 Z1695 65) 113),Z3874,(R Z7649 u34 34)⟩,⟨Z666,Z2212,Z4722,Z666⟩,⟨Z1145,(R u116 (R Z2679 u115 115) 116),(R (R Z7005 u6 6) u119 119),Z1145⟩,⟨Z1410,(R u110 Z3192 110),(R Z7484 u119 119),Z1410⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z1871,Z4142,(R (R Z7744 u34 34) u119 119)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u110 Z2327 110),(R (R Z6793 u4 4) u18 18),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u32 Z1212 32),(R (R (R Z2890 u104 104) u119 119) u128 128),(R (R Z7133 u34 34) u119 119),(R u32 Z1212 32)⟩,⟨Z1485,Z3388,(R (R Z7512 u18 18) u34 34),Z1485⟩⟩,⟨⟨(R u65 Z443 65),(R u110 Z1958 110),Z4334,(R Z7792 u119 119)⟩,⟨Z1018,(R u48 Z2403 48),(R (R Z6825 u4 4) u119 119),Z1018⟩,⟨Z1305,Z2994,(R Z7399 u18 18),Z1305⟩,⟨(R u32 Z1531 32),Z3559,(R (R Z7535 u18 18) u119 119),(R u32 Z1531 32)⟩⟩,⟨⟨Z542,(R (R (R Z2108 u9 9) u33 33) u57 57),Z4518,Z542⟩,⟨Z1093,(R u113 Z2555 113),(R (R Z6948 u6 6) u18 18),Z1093⟩,⟨Z1374,Z3105,Z7433,Z1374⟩,⟨(R u96 Z1602 96),Z3756,Z7576,(R u96 Z1602 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u96 Z1607 96),Z3848,(R Z7595 u34 34)⟩,⟨(R Z562 u67 67),Z2134,Z4550,(R Z562 u67 67)⟩,⟨Z1128,(R u51 (R u49 Z2587 49) 51),(R (R Z6956 u6 6) u18 18),Z1128⟩,⟨Z1388,(R (R Z3130 u53 53) u57 57),(R Z7445 u34 34),Z1388⟩⟩,⟨⟨(R u65 Z232 65),(R Z1761 u66 66),Z3881,Z7668⟩,⟨Z747,(R u48 Z2243 48),(R (R (R Z6721 u4 4) u6 6) u34 34),Z747⟩,⟨Z1161,(R u113 Z2725 113),(R Z7054 u18 18),Z1161⟩,⟨(R u96 Z1444 96),Z3250,(R Z7494 u18 18),(R u96 Z1444 96)⟩⟩,⟨⟨Z341,Z1911,Z4170,(R (R Z7763 u34 34) u119 119)⟩,⟨Z931,(R u112 (R u110 Z2376 110) 112),(R (R Z6798 u4 4) u18 18),Z931⟩,⟨(R u96 Z1238 96),(R u113 Z2930 113),(R (R Z7310 u18 18) u34 34),(R u96 Z1238 96)⟩,⟨Z1503,Z3451,(R Z7520 u18 18),Z1503⟩⟩,⟨⟨(R u65 Z452 65),Z1969,Z4422,(R u65 Z452 65)⟩,⟨(R u116 Z1025 116),(R u113 Z2510 113),(R Z6848 u4 4),(R u116 Z1025 116)⟩,⟨Z1338,Z3032,(R Z7404 u18 18),Z1338⟩,⟨(R u96 Z1546 96),Z3665,(R Z7543 u18 18),(R u96 Z1546 96)⟩⟩⟩,⟨⟨⟨Z186,(R u96 Z1643 96),Z3866,Z7610⟩,⟨(R (R (R Z617 u74 74) u80 80) u108 108),(R u110 Z2167 110),Z4642,(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨Z1134,(R u51 (R u49 Z2591 49) 51),(R Z6977 u6 6),Z1134⟩,⟨Z1400,Z3158,(R Z7452 u34 34),Z1400⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1814 u67 67) u115 115),Z4080,Z7686⟩,⟨(R (R Z773 u80 80) u111 111),Z2307,(R Z6735 u4 4),(R (R Z773 u80 80) u111 111)⟩,⟨Z1186,Z2754,(R Z7087 u18 18),Z1186⟩,⟨(R u96 Z1451 96),(R u48 (R u32 Z3280 32) 48),(R (R Z7502 u18 18) u34 34),(R u96 Z1451 96)⟩⟩,⟨⟨Z380,Z1922,Z4210,Z7769⟩,⟨Z936,(R u112 (R u110 Z2386 110) 112),(R (R Z6805 u4 4) u18 18),Z936⟩,⟨(R u96 Z1245 96),(R u113 Z2937 113),(R Z7319 u18 18),(R u96 Z1245 96)⟩,⟨Z1511,Z3460,(R (R Z7524 u18 18) u34 34),Z1511⟩⟩,⟨⟨(R u10 (R u2 Z476 2) 10),(R (R (R Z2024 u104 104) u111 111) u119 119),Z4446,(R u10 (R u2 Z476 2) 10)⟩,⟨(R u116 Z1030 116),(R u113 Z2519 113),(R Z6854 u4 4),(R u116 Z1030 116)⟩,⟨(R Z1354 u74 74),(R Z3049 u115 115),(R Z7410 u18 18),(R Z1354 u74 74)⟩,⟨(R u96 Z1558 96),Z3675,(R Z7551 u18 18),(R u96 Z1558 96)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u96 Z1649 96),Z3871,(R Z7645 u34 34)⟩,⟨Z628,Z2189,Z4686,Z628⟩,⟨Z1142,(R u116 (R Z2676 u115 115) 116),(R (R Z6992 u6 6) u34 34),Z1142⟩,⟨Z1406,(R Z3182 u46 46),Z7460,Z1406⟩⟩,⟨⟨(R Z295 u66 66),Z1848,Z4126,(R Z7701 u119 119)⟩,⟨(R u48 (R u32 Z793 32) 48),Z2315,(R (R Z6779 u4 4) u18 18),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1198 u119 119),Z2785,(R Z7097 u34 34),(R Z1198 u119 119)⟩,⟨(R u96 Z1458 96),Z3328,(R Z7509 u18 18),(R u96 Z1458 96)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R u110 Z1955 110),Z4306,Z7781⟩,⟨(R (R Z988 u67 67) u115 115),(R u112 (R u110 Z2390 110) 112),(R Z6817 u4 4),(R (R Z988 u67 67) u115 115)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z2971 u50 50) u57 57),(R (R Z7358 u34 34) u119 119),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z1517,Z3524,(R (R Z7530 u18 18) u34 34),Z1517⟩⟩,⟨⟨Z531,Z2083,Z4470,Z531⟩,⟨Z1089,(R u116 (R u113 Z2551 113) 116),(R Z6935 u6 6),Z1089⟩,⟨(R Z1359 u74 74),(R u116 Z3080 116),(R Z7424 u34 34),(R Z1359 u74 74)⟩,⟨(R u96 Z1599 96),Z3706,(R Z7566 u18 18),(R u96 Z1599 96)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R u113 (R u65 Z1701 65) 113),Z3875,(R Z7650 u34 34)⟩,⟨Z669,Z2229,Z4730,Z669⟩,⟨Z1146,(R u113 Z2712 113),(R Z7006 u6 6),Z1146⟩,⟨Z1412,(R u110 Z3201 110),Z7487,Z1412⟩⟩,⟨⟨Z329,Z1873,Z4146,(R Z7747 u34 34)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u110 Z2328 110),(R (R Z6794 u4 4) u18 18),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u96 Z1229 96),(R u113 Z2921 113),(R Z7135 u34 34),(R u96 Z1229 96)⟩,⟨Z1486,Z3424,(R Z7513 u18 18),Z1486⟩⟩,⟨⟨(R u65 Z446 65),(R u110 Z1959 110),Z4342,(R Z7793 u119 119)⟩,⟨(R u116 Z1019 116),(R u48 Z2405 48),(R (R Z6829 u4 4) u34 34),(R u116 Z1019 116)⟩,⟨Z1306,Z2996,(R Z7400 u18 18),Z1306⟩,⟨(R u32 Z1532 32),Z3560,(R Z7536 u18 18),(R u32 Z1532 32)⟩⟩,⟨⟨Z544,(R (R (R Z2109 u9 9) u33 33) u57 57),Z4526,Z544⟩,⟨Z1094,(R u113 Z2556 113),(R (R (R Z6949 u6 6) u18 18) u34 34),Z1094⟩,⟨Z1375,Z3108,(R Z7434 u34 34),Z1375⟩,⟨(R u96 Z1603 96),Z3763,(R Z7578 u34 34),(R u96 Z1603 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u96 Z1608 96),Z3854,Z7597⟩,⟨(R Z563 u67 67),Z2135,Z4602,(R Z563 u67 67)⟩,⟨Z1129,(R u51 (R u49 Z2588 49) 51),(R Z6966 u6 6),Z1129⟩,⟨Z1397,(R (R Z3131 u53 53) u57 57),(R Z7446 u34 34),Z1397⟩⟩,⟨⟨(R u65 Z233 65),(R Z1762 u66 66),Z4050,Z7670⟩,⟨Z764,(R u48 Z2254 48),(R (R Z6722 u4 4) u6 6),Z764⟩,⟨Z1164,(R u113 Z2726 113),(R Z7072 u34 34),Z1164⟩,⟨(R u96 Z1445 96),(R (R Z3260 u111 111) u128 128),(R (R Z7497 u18 18) u119 119),(R u96 Z1445 96)⟩⟩,⟨⟨Z346,Z1918,Z4178,(R (R Z7764 u34 34) u119 119)⟩,⟨(R Z932 u66 66),(R u112 (R u110 Z2377 110) 112),(R (R Z6799 u4 4) u18 18),(R Z932 u66 66)⟩,⟨(R u96 Z1241 96),(R u113 Z2933 113),(R Z7311 u18 18),(R u96 Z1241 96)⟩,⟨Z1504,Z3454,(R Z7521 u18 18),Z1504⟩⟩,⟨⟨(R Z455 u74 74),Z1977,Z4426,(R Z455 u74 74)⟩,⟨Z1027,(R u113 Z2515 113),(R Z6851 u4 4),Z1027⟩,⟨Z1342,Z3035,(R (R Z7407 u18 18) u119 119),Z1342⟩,⟨(R u96 Z1547 96),Z3666,(R Z7544 u18 18),(R u96 Z1547 96)⟩⟩⟩,⟨⟨⟨Z187,(R u96 Z1644 96),Z3868,Z7617⟩,⟨Z618,(R u110 Z2168 110),Z4654,Z618⟩,⟨Z1138,(R u116 Z2673 116),(R Z6981 u6 6),Z1138⟩,⟨Z1401,Z3163,Z7453,Z1401⟩⟩,⟨⟨Z276,(R (R Z1815 u67 67) u115 115),Z4086,(R (R Z7693 u34 34) u119 119)⟩,⟨(R (R Z774 u80 80) u111 111),Z2312,(R (R Z6738 u4 4) u34 34),(R (R Z774 u80 80) u111 111)⟩,⟨Z1188,Z2764,(R (R Z7091 u18 18) u119 119),Z1188⟩,⟨(R u96 Z1452 96),(R u48 (R u32 Z3283 32) 48),(R Z7503 u18 18),(R u96 Z1452 96)⟩⟩,⟨⟨Z382,Z1923,Z4212,(R Z7772 u119 119)⟩,⟨(R u51 Z945 51),(R u112 (R u110 Z2387 110) 112),(R (R Z6808 u4 4) u34 34),(R u51 Z945 51)⟩,⟨(R u96 Z1247 96),(R u113 Z2939 113),(R Z7322 u34 34),(R u96 Z1247 96)⟩,⟨Z1513,Z3519,(R (R (R Z7527 u18 18) u34 34) u119 119),Z1513⟩⟩,⟨⟨(R u10 (R u2 Z477 2) 10),(R (R (R Z2027 u104 104) u111 111) u119 119),Z4450,(R u10 (R u2 Z477 2) 10)⟩,⟨(R u116 Z1031 116),(R (R u113 Z2521 113) u115 115),(R Z6855 u4 4),(R u116 Z1031 116)⟩,⟨(R Z1356 u74 74),(R Z3051 u115 115),(R Z7413 u34 34),(R Z1356 u74 74)⟩,⟨(R u96 Z1560 96),Z3701,(R Z7558 u18 18),(R u96 Z1560 96)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u96 Z1652 96),Z3872,(R Z7647 u34 34)⟩,⟨(R (R Z643 u5 5) u9 9),Z2205,Z4702,(R (R Z643 u5 5) u9 9)⟩,⟨Z1143,(R u116 (R Z2677 u115 115) 116),(R (R Z6996 u6 6) u34 34),Z1143⟩,⟨Z1407,(R Z3184 u46 46),(R Z7464 u119 119),Z1407⟩⟩,⟨⟨(R Z296 u66 66),(R u116 Z1854 116),Z4130,(R (R Z7737 u34 34) u119 119)⟩,⟨(R u48 (R u32 Z796 32) 48),(R Z2319 u46 46),(R (R Z6783 u4 4) u34 34),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1199 u119 119),Z2786,Z7105,(R Z1199 u119 119)⟩,⟨Z1483,Z3333,(R Z7510 u18 18),Z1483⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z1956,Z4318,(R Z7787 u119 119)⟩,⟨Z1016,(R u110 Z2399 110),(R (R Z6819 u4 4) u34 34),Z1016⟩,⟨Z1301,Z2988,(R Z7360 u34 34),Z1301⟩,⟨Z1518,Z3525,(R Z7531 u18 18),Z1518⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z2084,Z4494,(R (R Z538 u3 3) u9 9)⟩,⟨Z1090,(R u116 (R u113 Z2552 113) 116),(R Z6941 u6 6),Z1090⟩,⟨Z1360,(R u116 Z3087 116),Z7427,Z1360⟩,⟨(R u96 Z1600 96),Z3716,(R Z7568 u34 34),(R u96 Z1600 96)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R u113 (R u65 Z1704 65) 113),Z3876,(R Z7651 u34 34)⟩,⟨(R (R Z695 u6 6) u46 46),Z2230,Z5223,(R (R Z695 u6 6) u46 46)⟩,⟨Z1147,(R u113 Z2713 113),(R Z7011 u6 6),Z1147⟩,⟨Z1413,(R u110 Z3203 110),(R (R Z7491 u18 18) u34 34),Z1413⟩⟩,⟨⟨Z330,(R (R (R Z1894 u5 5) u33 33) u53 53),Z4154,(R (R Z7750 u34 34) u119 119)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u110 Z2330 110),(R (R Z6795 u4 4) u18 18),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u96 Z1232 96),(R u113 Z2924 113),Z7294,(R u96 Z1232 96)⟩,⟨Z1497,Z3443,(R Z7514 u18 18),Z1497⟩⟩,⟨⟨(R u65 Z447 65),Z1960,Z4350,(R Z7813 u119 119)⟩,⟨Z1021,(R u48 Z2408 48),(R (R (R Z6844 u4 4) u34 34) u119 119),Z1021⟩,⟨Z1307,Z2997,(R (R Z7401 u18 18) u34 34),Z1307⟩,⟨(R u32 Z1533 32),Z3613,(R Z7537 u18 18),(R u32 Z1533 32)⟩⟩,⟨⟨Z545,Z2130,Z4530,Z545⟩,⟨Z1095,(R u113 Z2557 113),(R (R Z6950 u6 6) u18 18),Z1095⟩,⟨Z1376,Z3109,Z7437,Z1376⟩,⟨(R u96 Z1604 96),Z3823,Z7583,(R u96 Z1604 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12144 ok12144)
