import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s21393 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7527109337371195686940) (lf 57349) (lf 57349)) (node (lf 11879702673) (lf 891789696731480076) (lf 11879702673) (lf 11879702673)) (lf 9076798002144061571270) (lf 2105473)) (node (node (lf 112711552966797) (lf 7896017203845363302440) (lf 112711552966797) (lf 112711552966797)) (node (lf 16778772667) (lf 8781388851895389683734) (lf 16778772667) (lf 16778772667)) (lf 16980353181) (lf 3309867)) (node (node (lf 47830836371463) (lf 88520216051726) (lf 47830836371463) (lf 47830836371463)) (node (lf 42336097181701) (lf 1098968476816916516) (lf 42336097181701) (lf 42336097181701)) (lf 68727060930637) (lf 3506545)) (node (node (lf 1351717) (lf 6051207670890045292552) (lf 1351717) (lf 1351717)) (node (lf 122609439662223) (lf 1126034055449444402) (lf 122609439662223) (lf 122609439662223)) (lf 140204310192311) (lf 7895918115857467949080))) (node (node (node (lf 4630814725) (lf 6346436652957855711262) (lf 4630814725) (lf 4630814725)) (node (lf 11363464596172608782372) (lf 9002956940865608237068) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14564384969) (lf 3318163)) (node (node (lf 927828394321764490) (lf 9150512894450206359592) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12685058205) (lf 1098960780235669526) (lf 12685058205) (lf 12685058205)) (lf 17114587351) (lf 3375425)) (node (node (lf 10330573028833030774806) (lf 115459526115354) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 117661570228418) (lf 9076689887159191650340) (lf 117661570228418) (lf 117661570228418)) (lf 140203907735727) (lf 3277179)) (node (node (lf 12416524453) (lf 909801896486141960) (lf 12416524453) (lf 12416524453)) (node (lf 16174948553) (lf 1108000964973576260) (lf 16174948553) (lf 16174948553)) (lf 69827377979483) (lf 8855193843688383250456))) (node (node (node (lf 79791760605869319544422404) (lf 6862999530218191224862) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12819292311) (lf 738668411462385678) (lf 12819292311) (lf 12819292311)) (lf 67626072629275) (lf 3293455)) (node (node (lf 97316510998665) (lf 8043735281518988918842) (lf 97316510998665) (lf 97316510998665)) (node (lf 12819325087) (lf 909817289648668698) (lf 12819325087) (lf 12819325087)) (lf 1810649) (lf 3342667)) (node (node (lf 51129237069837) (lf 134151224066098) (lf 51129237069837) (lf 51129237069837)) (node (lf 8634058124478226456770) (lf 1125990074984267812) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 16577880275) (lf 878294296514854936)) (node (node (lf 1417261) (lf 1098953083654602760) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 1098987168515063878) (lf 1744981) (lf 1744981)) (lf 9372081034554964132026) (lf 9371873814539030609944))) (node (node (node (lf 614411) (lf 7822320294045380313118) (lf 614411) (lf 614411)) (node (lf 12416622761) (lf 1107963581578444814) (lf 12416622761) (lf 12416622761)) (lf 6241869909) (lf 3293467)) (node (node (lf 14295441555) (lf 1125988426656464904) (lf 14295441555) (lf 14295441555)) (node (lf 1564857) (lf 137447141310490) (lf 1564857) (lf 1564857)) (lf 565285) (lf 3375457)) (node (node (lf 86441664369572614550798358) (lf 134151224066156) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 990906280989769868) (lf 108858899480626) (lf 990906280989769868) (lf 990906280989769868)) (lf 1135043461982863572) (lf 9371783738148436525072)) (node (node (lf 7449600047) (lf 1125976880844062732) (lf 7449600047) (lf 7449600047)) (node (lf 65426781003847) (lf 9076897093423981297774) (lf 65426781003847) (lf 65426781003847)) (lf 2089087) (lf 9150296715071022415900)))) (node (node (node (node (lf 155655) (lf 8043618171436002656284) (lf 155655) (lf 155655)) (node (lf 11879653521) (lf 1071933684510654476) (lf 11879653521) (lf 11879653521)) (lf 9076798002144061472918) (lf 1056881)) (node (node (lf 918828892453732493) (lf 8043600163634562908200) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8389107771) (lf 82467935895574) (lf 8389107771) (lf 8389107771)) (lf 8523604059) (lf 3457325)) (node (node (lf 84023517546404981246148614) (lf 1098966829294845966) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 5167947781) (lf 909817289648930852) (lf 5167947781) (lf 5167947781)) (lf 68726792233005) (lf 3277175)) (node (node (lf 99517413531813) (lf 738665109035188232) (lf 99517413531813) (lf 99517413531813)) (node (lf 8781650092566125297806) (lf 108858899480644) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1144050661371592886) (lf 9297870665461944008728))) (node (node (node (lf 1543626759) (lf 7379454321087469649950) (lf 1543626759) (lf 1543626759)) (node (lf 12685058213) (lf 6051207674188580175886) (lf 12685058213) (lf 12685058213)) (lf 14564368537) (lf 3449251)) (node (node (lf 1187857) (lf 7527109346167288709164) (lf 1187857) (lf 1187857)) (node (lf 1564735) (lf 9076689879462610255894) (lf 1564735) (lf 1564735)) (lf 17114587295) (lf 3506497)) (node (node (lf 7969822190145161576584) (lf 137449758998554) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 114912455614601) (lf 8781559996377811468324) (lf 114912455614601) (lf 114912455614601)) (lf 1144046262788374702) (lf 3416479)) (node (node (lf 1450153) (lf 1098953083654275080) (lf 1450153) (lf 1450153)) (node (lf 50033618231379) (lf 135247849947204) (lf 50033618231379) (lf 50033618231379)) (lf 1702429936701104186) (lf 6715398552731947221016))) (node (node (node (lf 109962438312073) (lf 7379517371482252951582) (lf 109962438312073) (lf 109962438312073)) (node (lf 1515577) (lf 9224110705267177717774) (lf 1515577) (lf 1515577)) (lf 138003542139083) (lf 3490065)) (node (node (lf 7674638256168252833928) (lf 9298140900131284402234) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 17114325175) (lf 1098968476816801818) (lf 17114325175) (lf 17114325175)) (lf 2105561) (lf 3195219)) (node (node (lf 12684861581) (lf 10805411908) (lf 12684861581) (lf 12684861581)) (node (lf 8634058124478159274122) (lf 9076897052742051069988) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 8389599349) (lf 878304192522305566)) (node (node (lf 7315234853) (lf 6051171644292049518604) (lf 7315234853) (lf 7315234853)) (node (lf 12544308438262711230532) (lf 9224317903835385970762) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 68727732084845) (lf 6346391615862070296604))) (node (node (node (lf 1155085) (lf 9298059819944828796958) (lf 1155085) (lf 1155085)) (node (lf 16711622825) (lf 82466727739414) (lf 16711622825) (lf 16711622825)) (lf 6241820749) (lf 3473693)) (node (node (lf 14295474329) (lf 738678858970333196) (lf 14295474329) (lf 14295474329)) (node (lf 1548473) (lf 1126010965704917018) (lf 1548473) (lf 1548473)) (lf 16711753897) (lf 3490145)) (node (node (lf 999903581619609750) (lf 5239505895649074839560) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 43435743043599) (lf 1126008766681628722) (lf 43435743043599) (lf 43435743043599)) (lf 2023543) (lf 7379400274593406222360)) (node (node (lf 16040468655) (lf 7453223273088327909388) (lf 16040468655) (lf 16040468655)) (lf 65426780905495) (lf 115457138711704186634616894) (lf 7379454319987958022172)))) (node (node (node (node (lf 1597579) (lf 9371783744745506291740) (lf 1597579) (lf 1597579)) (node (lf 11289668611578937106450) (lf 7453376395475658784780) (lf 11289668611578937106450) (lf 11289668611578937106450)) (lf 8120901719) (lf 2105585)) (node (node (lf 43433863553039) (lf 8043618178033072422952) (lf 43433863553039) (lf 43433863553039)) (node (lf 4094009373) (lf 1071939182068645910) (lf 4094009373) (lf 4094009373)) (lf 8523604047) (lf 3227955)) (node (node (lf 118209782145171) (lf 891795198249058326) (lf 118209782145171) (lf 118209782145171)) (node (lf 12027664488512367419398) (lf 1098968476817063972) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 62129856700463) (lf 3424633)) (node (node (lf 12081004709) (lf 7748371176069194350600) (lf 12081004709) (lf 12081004709)) (node (lf 5436465169) (lf 111057922768964) (lf 5436465169) (lf 5436465169)) (lf 66528440393785) (lf 6715371531134182948888))) (node (node (node (lf 1122313) (lf 9150341752166807830558) (lf 1122313) (lf 1122313)) (node (lf 1499191) (lf 78069889187854) (lf 1499191) (lf 1499191)) (lf 1794139) (lf 3383707)) (node (node (lf 26939175837705) (lf 8043618181331607306286) (lf 26939175837705) (lf 26939175837705)) (node (lf 8523341883) (lf 945838392368316438) (lf 8523341883) (lf 8523341883)) (lf 1056861) (lf 3227975)) (node (node (lf 32437673615379) (lf 891802896977936420) (lf 32437673615379) (lf 32437673615379)) (node (lf 972891882211819656) (lf 945846088949710884) (lf 972891882211819656) (lf 972891882211819656)) (lf 13577380161132323012656) (lf 3539325)) (node (node (lf 11879653541) (lf 9224263824355973709832) (lf 11879653541) (lf 11879653541)) (node (lf 120410953392339) (lf 1126030756914511940) (lf 120410953392339) (lf 120410953392339)) (lf 140204713140459) (lf 9371729699350954491928))) (node (node (node (lf 1812045835) (lf 7600896314765679738910) (lf 1812045835) (lf 1812045835)) (node (lf 8120639541) (lf 909805195021025294) (lf 8120639541) (lf 8120639541)) (lf 138003407855819) (lf 3408153)) (node (node (lf 5570224147) (lf 88520216551438) (lf 5570224147) (lf 5570224147)) (node (lf 9371806279240076607646) (lf 7248166938) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 1990891) (lf 3342675)) (node (node (lf 1302559) (lf 134151224066116) (lf 1302559) (lf 1302559)) (node (lf 42336231399437) (lf 111055641018418) (lf 42336231399437) (lf 42336231399437)) (lf 68727329169461) (lf 6862891436130552741904)) (node (node (lf 103915460010125) (lf 675616913275142156) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832804051) (lf 9224444004624952574026) (lf 14832804051) (lf 14832804051)) (lf 114852675792889672658288700) (lf 6862900449926877265948))) (node (node (node (lf 24740957888517) (lf 8855419026968287068190) (lf 24740957888517) (lf 24740957888517)) (node (lf 8254873651) (lf 1098960780235325462) (lf 8254873651) (lf 8254873651)) (lf 14832853205) (lf 3440927)) (node (node (lf 116558702772370) (lf 891789700690919436) (lf 116558702772370) (lf 116558702772370)) (node (lf 1515681) (lf 1108016358136594458) (lf 1515681) (lf 1515681)) (lf 16644636840) (lf 3244399)) (node (node (lf 270367) (lf 6051171642093026263048) (lf 270367) (lf 270367)) (node (lf 131405666967751) (lf 1126010965704917042) (lf 131405666967751) (lf 131405666967751)) (lf 69826975031351) (lf 6420178589958019465240)) (node (node (lf 1071961176731410574) (lf 9076536751577721241612) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 119311441649815) (lf 140204578889951) (lf 8043555121041219354652)))) (node (node (node (node (lf 2483101701) (lf 8855419025868775440412) (lf 2483101701) (lf 2483101701)) (node (lf 1482805) (lf 9076707888363561631756) (lf 1482805) (lf 1482805)) (lf 8120901705) (lf 3227907)) (node (node (lf 81605370723245044522893318) (lf 7896107275837910876200) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12685107373) (lf 909809593067536406) (lf 12685107373) (lf 12685107373)) (lf 14967070927) (lf 3391797)) (node (node (lf 963870386017198226) (lf 10804936730) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 118211393167559) (lf 7748524313849688014884) (lf 118211393167559) (lf 118211393167559)) (lf 1648386740299874350) (lf 3539321)) (node (node (lf 1491118) (lf 9076536749378697986056) (lf 1491118) (lf 1491118)) (node (lf 14027448521) (lf 1126010965704917060) (lf 14027448521) (lf 14027448521)) (lf 16712130805) (lf 7600815246673852039192))) (node (node (node (lf 40133852209157) (lf 8043555122140730982430) (lf 40133852209157) (lf 40133852209157)) (node (lf 65425170161687) (lf 738668408778031118) (lf 65425170161687) (lf 65425170161687)) (lf 67626341195803) (lf 3244301)) (node (node (lf 82209907429036952849072136) (lf 8043618185729653817398) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8523341871) (lf 9224470997635414523926) (lf 8523341871) (lf 8523341871)) (lf 1827037) (lf 3195211)) (node (node (lf 85232590957988797898440714) (lf 10805084210) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1486237360290619402) (lf 9224317882944665042980) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 16577896691) (lf 3473791)) (node (node (lf 163831125229612) (lf 9224281838754483224584) (lf 163831125229612) (lf 163831125229612)) (node (lf 8043744303020015894674) (lf 909835983628353606) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 140204578791643) (lf 8043618169236979400728))) (node (node (node (lf 122891) (lf 9150422816960100646942) (lf 122891) (lf 122891)) (node (lf 12416639157) (lf 1125977980356034574) (lf 12416639157) (lf 12416639157)) (lf 1126021967399051466) (lf 3522841)) (node (node (lf 1237139) (lf 88519813398536) (lf 1237139) (lf 1237139)) (node (lf 1056829) (lf 7248314394) (lf 1056829) (lf 1056829)) (lf 892997) (lf 3424599)) (node (node (lf 34636696870927) (lf 1098987171535028294) (lf 34636696870927) (lf 34636696870927)) (node (lf 114912724082829) (lf 134148203774002) (lf 114912724082829) (lf 114912724082829)) (lf 139104933028053) (lf 7526983229984559317008)) (node (node (lf 846773498580074636) (lf 76970377560076) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 65426915254355) (lf 1099009158747635820) (lf 65426915254355) (lf 65426915254355)) (lf 139105067245757) (lf 7822131141761518780444))) (node (node (node (lf 95117487743115) (lf 7379481348182792060968) (lf 95117487743115) (lf 95117487743115)) (node (lf 137451705696443) (lf 7305649325995941199894) (lf 137451705696443) (lf 137451705696443)) (lf 16980353237) (lf 3457321)) (node (node (lf 1237015) (lf 1125988426924900364) (lf 1237015) (lf 1237015)) (node (lf 1630403) (lf 909817289648783396) (lf 1630403) (lf 1630403)) (lf 137454927306954) (lf 3342703)) (node (node (lf 1319071) (lf 9002650693891923230728) (lf 1319071) (lf 1319071)) (node (lf 113813078204559) (lf 130849266565170) (lf 113813078204559) (lf 113813078204559)) (lf 140204444672215) (lf 7379409281792660979736)) (node (node (lf 3288670225) (lf 945832893065084940) (lf 3288670225) (lf 3288670225)) (lf 118211661586583) (lf 9445881521099734106302) (lf 8043591149838238384156))))) (node (node (node (node (node (lf 90117) (lf 7600896313666168111132) (lf 90117) (lf 90117)) (node (lf 16174686383) (lf 909804095509397516) (lf 16174686383) (lf 16174686383)) (lf 8191327264458147414166) (lf 1056895)) (node (node (lf 774704907479523466) (lf 7379517376979811090472) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 4094124085) (lf 9002749780780306956310) (lf 4094124085) (lf 4094124085)) (lf 1826911) (lf 3326251)) (node (node (lf 47832447049751) (lf 891801246435426318) (lf 47832447049751) (lf 47832447049751)) (node (lf 5704851525) (lf 1107975676205875236) (lf 5704851525) (lf 5704851525)) (lf 68727060930605) (lf 3539313)) (node (node (lf 3557138469) (lf 675614714251886600) (lf 3557138469) (lf 3557138469)) (node (lf 131405532684431) (lf 1126035154961088562) (lf 131405532684431) (lf 131405532684431)) (lf 1144050661371822294) (lf 8043492068447412797464))) (node (node (node (lf 1006706695) (lf 6641584558137745408030) (lf 1006706695) (lf 1006706695)) (node (lf 11363716799950966136868) (lf 9224317869750525509644) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 16711885015) (lf 3326211)) (node (node (lf 927837190414786698) (lf 7896161319033439420456) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 16980091061) (lf 1107967979624628246) (lf 16980091061) (lf 16980091061)) (lf 14967038111) (lf 3408193)) (node (node (lf 84628054252200188107210760) (lf 141301337702426) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1646665) (lf 9224263839749136498724) (lf 1646665) (lf 1646665)) (lf 132507191861423) (lf 3309947)) (node (node (lf 11342749833) (lf 945830694041976840) (lf 11342749833) (lf 11342749833)) (node (lf 14027399313) (lf 1126015363751493700) (lf 14027399313) (lf 14027399313)) (lf 69827377979451) (lf 9150341748868272947224))) (node (node (node (lf 92369178460297) (lf 7379508364282998194206) (lf 92369178460297) (lf 92369178460297)) (node (lf 16577454263) (lf 8781388847497343172622) (lf 16577454263) (lf 16577454263)) (lf 104576584825608357357961242) (lf 3408145)) (node (node (lf 7674566190327676371080) (lf 8043744288718243676218) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 17114325179) (lf 945846087204503578) (lf 17114325179) (lf 17114325179)) (lf 1810641) (lf 3391821)) (node (node (lf 10478020867438799962124) (lf 108862456250436) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8043708269824413548682) (lf 9003083054849314373668) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16846315731) (lf 878288799225069596)) (node (node (lf 3288703013) (lf 1125974681821478920) (lf 3288703013) (lf 3288703013)) (node (lf 64327135158341) (lf 1126008766681940038) (lf 64327135158341) (lf 64327135158341)) (lf 9298289549712696230074) (lf 8043744270026546003992))) (node (node (node (lf 9597722763) (lf 7896107270340352737310) (lf 9597722763) (lf 9597722763)) (node (lf 12416622745) (lf 9224470993237368012814) (lf 12416622745) (lf 12416622745)) (lf 6241869901) (lf 3326235)) (node (node (lf 12147990675) (lf 725157614727577612) (lf 12147990675) (lf 12147990675)) (node (lf 1564849) (lf 108858899480602) (lf 1564849) (lf 1564849)) (lf 16712081609) (lf 3408225)) (node (node (lf 86441664369572614550765582) (lf 137449758998636) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 120960239378572) (lf 1071965570347876402) (lf 120960239378572) (lf 120960239378572)) (lf 1135043461982863540) (lf 5829873772398985314328)) (node (node (lf 7449468943) (lf 738667308058443788) (lf 7449468943) (lf 7449468943)) (node (lf 47834326425623) (lf 9224480053213180903534) (lf 47834326425623) (lf 47834326425623)) (lf 69827243729007) (lf 9297870667660967264284)))) (node (node (node (node (lf 155659) (lf 8855274910680699322396) (lf 155659) (lf 155659)) (node (lf 16174686377) (lf 1098955282677530636) (lf 16174686377) (lf 16174686377)) (lf 9076798001593970114710) (lf 2105599)) (node (node (lf 1171471) (lf 9150404808059149271080) (lf 1171471) (lf 1171471)) (node (lf 4094074925) (lf 891795194289471510) (lf 4094074925) (lf 4094074925)) (lf 6376087583) (lf 3506477)) (node (node (lf 84023517546408279781031942) (lf 1107974028549603342) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 5704818693) (lf 945846087204765732) (lf 5704818693) (lf 5704818693)) (lf 1957999) (lf 3309943)) (node (node (lf 98967590600869) (lf 738665110243147784) (lf 98967590600869) (lf 98967590600869)) (node (lf 8781650092566125265038) (lf 1107994367903711300) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1144050111280234678) (lf 9371657641756916432920))) (node (node (node (lf 4764852231) (lf 7527028273677414498334) (lf 4764852231) (lf 4764852231)) (node (lf 16443220149) (lf 675618012786769934) (lf 16443220149) (lf 16443220149)) (lf 16711885001) (lf 3482023)) (node (node (lf 9346855575561) (lf 8043618180232095678508) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228341815) (lf 909809595349286934) (lf 4228341815) (lf 4228341815)) (lf 778329) (lf 3522881)) (node (node (lf 32437673631771) (lf 90170758414372) (lf 32437673631771) (lf 32437673631771)) (node (lf 14564270279) (lf 9002920925262728740900) (lf 14564270279) (lf 14564270279)) (lf 1080995317913600174) (lf 3441021)) (node (node (lf 12416524425) (lf 1107960283043233800) (lf 12416524425) (lf 12416524425)) (node (lf 1522263958689046546) (lf 137447141638212) (lf 1522263958689046546) (lf 1522263958689046546)) (lf 13946306041455445753914) (lf 6862972505321892069400))) (node (node (node (lf 900812294652559497) (lf 8043600158137004769310) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 3825655861) (lf 78069889384462) (lf 3825655861) (lf 3825655861)) (lf 122610245066955) (lf 3522833)) (node (node (lf 1204243) (lf 9371927876426256826426) (lf 1204243) (lf 1204243)) (node (lf 12819226783) (lf 1107975676205760538) (lf 12819226783) (lf 12819226783)) (lf 1777825) (lf 3227987)) (node (node (lf 14832345229) (lf 17247862852) (lf 14832345229) (lf 14832345229)) (node (lf 1679437) (lf 9224471005331995918372) (lf 1679437) (lf 1679437)) (lf 68727597867093) (lf 981891931754414110)) (node (node (lf 7315234829) (lf 639588117464072204) (lf 7315234829) (lf 7315234829)) (node (lf 134704738771155) (lf 1098989367538319434) (lf 134704738771155) (lf 134704738771155)) (lf 68727732019261) (lf 6420178592157042720796))) (node (node (node (lf 24740957921293) (lf 8043708244528061857822) (lf 24740957921293) (lf 24740957921293)) (node (lf 16711622809) (lf 82467935698966) (lf 16711622809) (lf 16711622809)) (lf 8389369941) (lf 3490077)) (node (node (lf 14295670937) (lf 88520081686540) (lf 14295670937) (lf 14295670937)) (node (lf 1548465) (lf 115455969345562) (lf 1548465) (lf 1548465)) (lf 16644964552) (lf 3514795)) (node (node (lf 999903581619609742) (lf 630578716367486984) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 61028197556239) (lf 945866977925742642) (lf 61028197556239) (lf 61028197556239)) (lf 69827109511255) (lf 8043483061248158040088)) (node (node (lf 12819226767) (lf 7748371178268217606156) (lf 12819226767) (lf 12819226767)) (lf 103367511432038939215151126) (lf 115457138711704186097745982) (lf 8043537106642709839900)))) (node (node (node (node (lf 1597587) (lf 8043681221830785957916) (lf 1597587) (lf 1597587)) (node (lf 1378131176279400466) (lf 8781541968785162420236) (lf 1378131176279400466) (lf 1378131176279400466)) (lf 5973401625) (lf 3162371)) (node (node (lf 43432789794823) (lf 7527172394363048755240) (lf 43432789794823) (lf 43432789794823)) (node (lf 8389107757) (lf 1107967979624480790) (lf 8389107757) (lf 8389107757)) (lf 6375989279) (lf 3277107)) (node (node (lf 118209782210711) (lf 88520753250326) (lf 118209782210711) (lf 118209782210711)) (node (lf 1468216364308684806) (lf 1107975676206022692) (lf 1468216364308684806) (lf 1468216364308684806)) (lf 69826438094895) (lf 3449251)) (node (node (lf 12282355881) (lf 738665112927502344) (lf 12282355881) (lf 12282355881)) (node (lf 5436416017) (lf 1071967769371164740) (lf 5436416017) (lf 5436416017)) (lf 113643749955258445950812216) (lf 6862945483724127797272))) (node (node (node (lf 13745036271621) (lf 6862963501421172195358) (lf 13745036271621) (lf 13745036271621)) (node (lf 31339772796951) (lf 909805195020681230) (lf 31339772796951) (lf 31339772796951)) (lf 67626206978075) (lf 3424519)) (node (node (lf 44531361882121) (lf 9297996778346138517550) (lf 44531361882121) (lf 44531361882121)) (node (lf 4228309023) (lf 1098960780235997206) (lf 4228309023) (lf 4228309023)) (lf 1056857) (lf 3260743)) (node (node (lf 50031738740763) (lf 945846092506480676) (lf 50031738740763) (lf 50031738740763)) (node (lf 1663051) (lf 8781596025174830497828) (lf 1663051) (lf 1663051)) (lf 13577380161132188794928) (lf 3359103)) (node (node (lf 12416524453) (lf 7748542312855034740744) (lf 12416524453) (lf 12416524453)) (node (lf 133605092925651) (lf 1108019656671526980) (lf 133605092925651) (lf 133605092925651)) (lf 139105067163867) (lf 7379508360984463310872))) (node (node (node (lf 106507) (lf 7896044219945569435678) (lf 106507) (lf 106507)) (node (lf 3825541145) (lf 945833992576860174) (lf 3825541145) (lf 3825541145)) (lf 9224371956933029675210) (lf 3424537)) (node (node (lf 3422773267) (lf 137449759055994) (lf 3422773267) (lf 3422773267)) (node (lf 516157) (lf 130849266090010) (lf 516157) (lf 516157)) (lf 1990851) (lf 3391829)) (node (node (lf 17044242358287) (lf 137449758998596) (lf 17044242358287) (lf 17044242358287)) (node (lf 59928551710733) (lf 115454224400434) (lf 59928551710733) (lf 59928551710733)) (lf 139104664576213) (lf 8043483056850111528976)) (node (node (lf 846773498580074636) (lf 7453160222693544607756) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16443416787) (lf 1071972167417954386) (lf 16443416787) (lf 16443416787)) (lf 114852675792889672121417788) (lf 7379409283991684235292))) (node (node (node (lf 42334217805837) (lf 9150566932148176764958) (lf 42334217805837) (lf 42334217805837)) (node (lf 67623924949019) (lf 1125982378402201622) (lf 67623924949019) (lf 67623924949019)) (lf 14832853197) (lf 3490079)) (node (node (lf 116560313385106) (lf 945844441829752844) (lf 116560313385106) (lf 116560313385106)) (node (lf 2105529) (lf 1126030756914511898) (lf 2105529) (lf 2105529)) (lf 16846282987) (lf 3260783)) (node (node (lf 270365) (lf 639585917232857096) (lf 270365) (lf 270365)) (node (lf 114912858267791) (lf 115455969345586) (lf 114912858267791) (lf 114912858267791)) (lf 1684412239320891446) (lf 6641539518842936737816)) (node (node (lf 3288719405) (lf 9224110704167666089996) (lf 3288719405) (lf 3288719405)) (lf 122609976631495) (lf 140204578824415) (lf 6862972507520915324956)))) (node (node (node (node (lf 4630585349) (lf 9150566931048665137180) (lf 4630585349) (lf 4630585349)) (node (lf 31339638579237) (lf 9224281840953506480140) (lf 31339638579237) (lf 31339638579237)) (lf 5973286937) (lf 3260675)) (node (node (lf 113809185431691) (lf 8043681228427855724584) (lf 113809185431691) (lf 113809185431691)) (node (lf 12685107357) (lf 945838390623371286) (lf 12685107357) (lf 12685107357)) (lf 17114587355) (lf 3424565)) (node (node (lf 963870386419859607) (lf 10805084186) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 963883583378350274) (lf 891802893421166628) (lf 963883583378350274) (lf 963883583378350274)) (lf 140203907735787) (lf 3187075)) (node (node (lf 1384489) (lf 9224110701968642834440) (lf 1384489) (lf 1384489)) (node (lf 16174948559) (lf 115455969345604) (lf 16174948559) (lf 16174948559)) (lf 16712114361) (lf 7822176175558769311768))) (node (node (node (lf 22541666230281) (lf 6862972508620426952734) (lf 22541666230281) (lf 22541666230281)) (node (lf 93696104730989123407855638) (lf 7305649321597894688782) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 67626072694859) (lf 3293453)) (node (node (lf 82209907429036952849055752) (lf 8043681238323460374586) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8523341855) (lf 90163309215770) (lf 8523341855) (lf 8523341855)) (lf 1827033) (lf 3244363)) (node (node (lf 85232590957989897410068490) (lf 108862456250418) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 120410416455883) (lf 1071946878650515492) (lf 120410416455883) (lf 120410416455883)) (lf 16846332147) (lf 3506559)) (node (node (lf 163830319906826) (lf 945830695786921992) (lf 163830319906826) (lf 163830319906826)) (node (lf 8929188018558074372242) (lf 9002920943954426413126) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 9372081034555501134042) (lf 7600959361861928157208))) (node (node (node (lf 5033287691) (lf 9297996769550045495326) (lf 5033287691) (lf 5033287691)) (node (lf 12416639145) (lf 9076689875064563744782) (lf 12416639145) (lf 12416639145)) (lf 1126020867820241098) (lf 3195163)) (node (node (lf 1728659) (lf 891801246032773128) (lf 1728659) (lf 1728659)) (node (lf 466993) (lf 130849266237466) (lf 466993) (lf 466993)) (lf 892965) (lf 3539287)) (node (node (lf 52231030431771) (lf 945866983227408458) (lf 52231030431771) (lf 52231030431771)) (node (lf 121509793849485) (lf 135247849619506) (lf 121509793849485) (lf 121509793849485)) (lf 139104933028021) (lf 8043492064049366286352)) (node (node (lf 1433647) (lf 909804095509053452) (lf 1433647) (lf 1433647)) (node (lf 48934106587159) (lf 1108016358136594540) (lf 48934106587159) (lf 48934106587159)) (lf 139104664395965) (lf 7895918118056491204636))) (node (node (node (lf 95118293049483) (lf 6715425583125804515368) (lf 95118293049483) (lf 95118293049483)) (node (lf 137451705696443) (lf 7453223278585886048278) (lf 137451705696443) (lf 137451705696443)) (lf 14832803997) (lf 3195179)) (node (node (lf 30238650343447) (lf 88520215707662) (lf 30238650343447) (lf 30238650343447)) (node (lf 1663171) (lf 945846087204618276) (lf 1663171) (lf 1663171)) (lf 8389533805) (lf 3408241)) (node (node (lf 1319069) (lf 9076437670186895654920) (lf 1319069) (lf 1319069)) (node (lf 122609439694991) (lf 135247849947186) (lf 122609439694991) (lf 122609439694991)) (lf 140204444672183) (lf 7526983234382605828120)) (node (node (lf 7583703057) (lf 1071933684510507020) (lf 7583703057) (lf 7583703057)) (lf 135804116164759) (lf 9445881521099733975230) (lf 6863008536317934354460))))) (node (node (node (node (node (lf 155653) (lf 7822257242551085383708) (lf 155653) (lf 155653)) (node (lf 11879686313) (lf 945832893065232396) (lf 11879686313) (lf 11879686313)) (lf 9076798002144061571222) (lf 1056893)) (node (node (lf 918820095555379338) (lf 7600878305864728363048) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 4094124077) (lf 9076536757075279380502) (lf 4094124077) (lf 4094124077)) (lf 6376087639) (lf 3391789)) (node (node (lf 84022336846697872777953286) (lf 945844441963970574) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4899512325) (lf 1125990074983792676) (lf 4899512325) (lf 4899512325)) (lf 62129722466349) (lf 3211639)) (node (node (lf 3020201989) (lf 675614715459846152) (lf 3020201989) (lf 3020201989)) (node (lf 8781650092566125297862) (lf 909835981346619460) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1144050661371822262) (lf 8855148807692109463576))) (node (node (node (lf 1543577607) (lf 6715371534432717832222) (lf 1543577607) (lf 1543577607)) (node (lf 12416622757) (lf 1125976880844734476) (lf 12416622757) (lf 12416622757)) (lf 14564384921) (lf 3350935)) (node (node (lf 927837191354318991) (lf 8043744278822639026216) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12684992669) (lf 1125982378402545686) (lf 12684992669) (lf 12684992669)) (lf 17114587343) (lf 3440961)) (node (node (lf 10330573028833030774792) (lf 10805411866) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 40136939708425) (lf 7748542328248197529636) (lf 40136939708425) (lf 40136939708425)) (lf 140203773255855) (lf 3342715)) (node (node (lf 1384613) (lf 74774039003144) (lf 1384613) (lf 1384613)) (node (lf 16174948497) (lf 130849266565188) (lf 16174948497) (lf 16174948497)) (lf 68727731871803) (lf 9297915701458217795608))) (node (node (node (lf 109961364504713) (lf 8043591150937750011934) (lf 109961364504713) (lf 109961364504713)) (node (lf 16577388695) (lf 9002749776382260445198) (lf 16577388695) (lf 16577388695)) (lf 121510733439179) (lf 3440913)) (node (node (lf 7674638256168252850316) (lf 8855419042361449857082) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12819292335) (lf 90167201529882) (lf 12819292335) (lf 12819292335)) (lf 1810593) (lf 3457357)) (node (node (lf 10478164982626875817996) (lf 108860308766788) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 8634004080183119200394) (lf 9076870031144286797860) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1126035163149394130) (lf 878304192388087836)) (node (node (lf 4094009381) (lf 9076870015751124008968) (lf 4094009381) (lf 4094009381)) (node (lf 12544200349672429731908) (lf 9224471024023693590598) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 9372076526007534436538) (lf 9150548914451132366872))) (node (node (node (lf 13624254603) (lf 8043681222930297585694) (lf 13624254603) (lf 13624254603)) (node (lf 16711622837) (lf 9224480000436622770190) (lf 16711622837) (lf 16711622837)) (lf 8389369947) (lf 3391773)) (node (node (lf 14295474323) (lf 725162012774154252) (lf 14295474323) (lf 14295474323)) (node (lf 1564833) (lf 945866977925742618) (lf 1564833) (lf 1564833)) (lf 16712081577) (lf 3440993)) (node (node (lf 855771900802154638) (lf 1126030759531855982) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1695823) (lf 1098987168514752562) (lf 1695823) (lf 1695823)) (lf 1117027414004367540) (lf 6198808653873847435288)) (node (node (lf 11142328850567662002190) (lf 738667309266403340) (lf 11142328850567662002190) (lf 11142328850567662002190)) (lf 65426781003799) (lf 69826975227999) (lf 9371657643955939688476)))) (node (node (node (node (lf 1161938600137375748) (lf 9150422815860589019164) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 16174686353) (lf 1107962482066489356) (lf 16174686353) (lf 16174686353)) (lf 1777753) (lf 2105597)) (node (node (lf 25840603766799) (lf 7379535391378320605224) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094074909) (lf 909809593067388950) (lf 4094074909) (lf 4094074909)) (lf 8523604055) (lf 3457327)) (node (node (lf 118209782161559) (lf 1125988427059118094) (lf 118209782161559) (lf 118209782161559)) (node (lf 1630279) (lf 90167201792036) (lf 1630279) (lf 1630279)) (lf 69826572574799) (lf 3375481)) (node (node (lf 11544101029) (lf 7305649318299359805448) (lf 11544101029) (lf 11544101029)) (node (lf 8781650092016033906830) (lf 1126008766681628740) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2039929) (lf 6420223625954293252120))) (node (node (node (lf 4764917767) (lf 7822176178857304195102) (lf 4764917767) (lf 4764917767)) (node (lf 16443154597) (lf 675618013994729486) (lf 16443154597) (lf 16443154597)) (lf 14564270233) (lf 3514795)) (node (node (lf 26939175854089) (lf 9371783753541599313964) (lf 26939175854089) (lf 26939175854089)) (node (lf 4228341807) (lf 8781559988681230073878) (lf 4228341807) (lf 4228341807)) (lf 778321) (lf 3547567)) (node (node (lf 50029859676187) (lf 90170758561828) (lf 50029859676187) (lf 50029859676187)) (node (lf 13490512009) (lf 9076707901557701165092) (lf 13490512009) (lf 13490512009)) (lf 1144046262788145326) (lf 3473789)) (node (node (lf 1515689) (lf 1125974681821151240) (lf 1515689) (lf 1515689)) (node (lf 1522266157712302098) (lf 1099009158747635780) (lf 1522266157712302098) (lf 1522266157712302098)) (lf 1702428837122097210) (lf 7379481339386699038744))) (node (node (node (lf 1138699) (lf 7379535385880762466334) (lf 1138699) (lf 1138699)) (node (lf 3825655833) (lf 78072573739022) (lf 3825655833) (lf 3825655833)) (lf 138003676356819) (lf 3211543)) (node (node (lf 1812127763) (lf 9372026955618059157562) (lf 1812127763) (lf 1812127763)) (node (lf 17114325167) (lf 1125990074983677978) (lf 17114325167) (lf 17114325167)) (lf 1712289) (lf 3277139)) (node (node (lf 14832607389) (lf 130852689133636) (lf 14832607389) (lf 14832607389)) (node (lf 44535388921925) (lf 9224480012531250675748) (lf 44535388921925) (lf 44535388921925)) (lf 68727597867061) (lf 981891933633462330)) (node (node (lf 90673421238059478307602444) (lf 639588120148426764) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14564368595) (lf 1107996566927278154) (lf 14564368595) (lf 14564368595)) (lf 68727329366109) (lf 6641539521041959993372))) (node (node (node (lf 42333143965709) (lf 8043735266125826129950) (lf 42333143965709) (lf 42333143965709)) (node (lf 1531963) (lf 82470620053526) (lf 1531963) (lf 1531963)) (lf 6241820701) (lf 3359007)) (node (node (lf 14295670941) (lf 88520081833996) (lf 14295670941) (lf 14295670941)) (node (lf 1548449) (lf 134148204101658) (lf 1548449) (lf 1548449)) (lf 16644964520) (lf 3539297)) (node (node (lf 8191210140627843072142) (lf 6051162634893771505672) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 61028197523471) (lf 1071967769371164722) (lf 61028197523471) (lf 61028197523471)) (lf 69827109511223) (lf 6198817661073102192664)) (node (node (lf 16040583343) (lf 8781388846397831544844) (lf 16040583343) (lf 16040583343)) (lf 119311441748167) (lf 115457138711701987074490430) (lf 6862963500321660567580)))) (node (node (node (node (lf 13020315786) (lf 8043708243428550230044) (lf 13020315786) (lf 13020315786)) (node (lf 1378133375302656018) (lf 9224263826554996965388) (lf 1378133375302656018) (lf 1378133375302656018)) (lf 8120901717) (lf 3195139)) (node (node (lf 81604190059559036492267526) (lf 7600959370658021179432) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8389107741) (lf 1125982378402398230) (lf 8389107741) (lf 8389107741)) (lf 8523603999) (lf 3309875)) (node (node (lf 819742003801809042) (lf 1098966829831716886) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1468220762355195910) (lf 1125990074983940132) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 1648386740367253550) (lf 3473785)) (node (node (lf 1425576) (lf 8781388844198808289288) (lf 1425576) (lf 1425576)) (node (lf 7583965201) (lf 1098989367538040900) (lf 7583965201) (lf 7583965201)) (lf 13872528070710259286072) (lf 7379454317788934766616))) (node (node (node (lf 22541129293829) (lf 7379472335485979164702) (lf 22541129293829) (lf 22541129293829)) (node (lf 34638307680279) (lf 1098956382188814350) (lf 34638307680279) (lf 34638307680279)) (lf 52232909905947) (lf 3178761)) (node (node (lf 44533509398537) (lf 9371783754641110941742) (lf 44533509398537) (lf 44533509398537)) (node (lf 8523341879) (lf 1107967979624955926) (lf 8523341879) (lf 8523341879)) (lf 729121) (lf 3293511)) (node (node (lf 85231410240267290920763402) (lf 90170758889508) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1486230763086635018) (lf 9002956954059747770404) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 16175194289) (lf 3383707)) (node (node (lf 11342749833) (lf 909801898767892488) (lf 11342749833) (lf 11342749833)) (node (lf 118211795902611) (lf 1126034055449444420) (lf 118211795902611) (lf 118211795902611)) (lf 139105067032763) (lf 7600878297068635340824))) (node (node (node (lf 5033271307) (lf 8043618172535514284062) (lf 5033271307) (lf 5033271307)) (node (lf 8120639529) (lf 78072573886478) (lf 8120639529) (lf 8120639529)) (lf 999920078253867210) (lf 3473689)) (node (node (lf 5570256915) (lf 725156514947497992) (lf 5570256915) (lf 5570256915)) (node (lf 516153) (lf 111055641018394) (lf 516153) (lf 516153)) (lf 16242262210) (lf 3424597)) (node (node (lf 34636696870935) (lf 945864784204152902) (lf 34636696870935) (lf 34636696870935)) (node (lf 100344237589254090412032012) (lf 7248314418) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 139104664576181) (lf 6346391609265000529936)) (node (node (lf 103365905588388) (lf 738667307118837772) (lf 103365905588388) (lf 103365905588388)) (node (lf 1098999269854716114) (lf 1108000964973789266) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 114852675792886373586534460) (lf 7526983236581629083676))) (node (node (node (lf 80999653353768227677749252) (lf 9298140884738121613342) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8254873627) (lf 738672805616582678) (lf 8254873627) (lf 8254873627)) (lf 14832853149) (lf 3522847)) (node (node (lf 116560313417874) (lf 1157540562351046668) (lf 116560313417874) (lf 116560313417874)) (node (lf 1450145) (lf 90164517290020) (lf 1450145) (lf 1450145)) (lf 16040943819) (lf 3285391)) (node (node (lf 270361) (lf 639585918440816648) (lf 270361) (lf 270361)) (node (lf 122609439695047) (lf 1071972167417741362) (lf 122609439695047) (lf 122609439695047)) (lf 1684415537855774774) (lf 6715326495137909162008)) (node (node (lf 3288719377) (lf 76970377756684) (lf 3288719377) (lf 3288719377)) (lf 122609976631447) (lf 140204578824383) (lf 8043564128240474112028)))) (node (node (node (node (lf 2483134469) (lf 9298140883638609985564) (lf 2483134469) (lf 2483134469)) (node (lf 33538661834789) (lf 945832894810177548) (lf 33538661834789) (lf 33538661834789)) (lf 8120901657) (lf 3285391)) (node (node (lf 113811198697611) (lf 9150485872852442087464) (lf 113811198697611) (lf 113811198697611)) (node (lf 16980091067) (lf 82470620397590) (lf 16980091067) (lf 16980091067)) (lf 14967070879) (lf 3359031)) (node (node (lf 963870386419851410) (lf 17247535130) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 113263121064130) (lf 8781541981979301953572) (lf 113263121064130) (lf 113263121064130)) (lf 132507192090799) (lf 3219847)) (node (node (lf 1333096279248805896) (lf 74771354501128) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 14027448465) (lf 1071972167417741380) (lf 14027448465) (lf 14027448465)) (lf 9445854497302812229816) (lf 7895963151853741735960))) (node (node (node (lf 40133852274697) (lf 7379481342685233922078) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416639127) (lf 7453223274187839537166) (lf 12416639127) (lf 12416639127)) (lf 50033349713947) (lf 3211535)) (node (node (lf 79724190736521) (lf 9371864826031473524794) (lf 79724190736521) (lf 79724190736521)) (node (lf 12819325111) (lf 90164517175322) (lf 12819325111) (lf 12819325111)) (lf 1827025) (lf 3260747)) (node (node (lf 1286173) (lf 115459526115378) (lf 1286173) (lf 1286173)) (node (lf 129206509478091) (lf 1098968476817391652) (lf 129206509478091) (lf 129206509478091)) (lf 16443662547) (lf 3539327)) (node (node (lf 163831125213194) (lf 8781596009781667708936) (lf 163831125213194) (lf 163831125213194)) (node (lf 8929206032956583854226) (lf 9224281872839343685702) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 9372081034555501134010) (lf 9150485864056349065240))) (node (node (node (lf 221195) (lf 9371783745845017919518) (lf 221195) (lf 221195)) (node (lf 12416639129) (lf 9224263827654508593166) (lf 12416639129) (lf 12416639129)) (lf 1126021967331868874) (lf 3244315)) (node (node (lf 14161207443) (lf 945844441561317384) (lf 14161207443) (lf 14161207443)) (node (lf 96718788214909369626001440) (lf 134148203773978) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 958533) (lf 3539291)) (node (node (lf 34636696838159) (lf 115459526328402) (lf 34636696838159) (lf 34636696838159)) (node (lf 120960239378634) (lf 137447141310514) (lf 120960239378634) (lf 120960239378634)) (lf 136905641074869) (lf 6862963493724590800912)) (node (node (lf 3288719375) (lf 945832893064888332) (lf 3288719375) (lf 3288719375)) (node (lf 65427317907539) (lf 1108019656671527020) (lf 65427317907539) (lf 65427317907539)) (lf 1153060609606779068) (lf 8043492070646436053020))) (node (node (node (lf 112710479093899) (lf 7379508369780556333096) (lf 112710479093899) (lf 112710479093899)) (node (lf 137451705696443) (lf 7748371183765775745046) (lf 137451705696443) (lf 137451705696443)) (lf 16980353229) (lf 3244331)) (node (node (lf 47832447000599) (lf 738668412871671822) (lf 47832447000599) (lf 47832447000599)) (node (lf 1728707) (lf 90167201644580) (lf 1728707) (lf 1728707)) (lf 7584194637) (lf 3457393)) (node (node (lf 1319065) (lf 9224011622776840503304) (lf 1319065) (lf 1319065)) (node (lf 131405532717199) (lf 137447141638194) (lf 131405532717199) (lf 131405532717199)) (lf 136905775308983) (lf 7600770210677578252312)) (node (node (lf 11879702701) (lf 1107962482066341900) (lf 11879702701) (lf 11879702701)) (lf 122609976533143) (lf 9445881521099197104318) (lf 8043600157037493141532))))) (node (node (node (node (node (lf 90119) (lf 7896044218846057807900) (lf 90119) (lf 90119)) (node (lf 16174686381) (lf 76973062258700) (lf 16174686381) (lf 16174686381)) (lf 9076770979996205891734) (lf 1056889)) (node (node (lf 918828891648401546) (lf 7822239234749645635624) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 4094124061) (lf 9224110709665224228886) (lf 4094124061) (lf 4094124061)) (lf 6376087631) (lf 3440941)) (node (node (lf 84023517438318590189256710) (lf 88520216379406) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 5704884293) (lf 891802890871013412) (lf 5704884293) (lf 5704884293)) (lf 7315497005) (lf 3252619)) (node (node (lf 3557072901) (lf 738665108095582216) (lf 3557072901) (lf 3557072901)) (node (lf 8781587041621250719886) (lf 945864778902454340) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 1117028513516011702) (lf 9150296712871999160344))) (node (node (node (lf 4764803079) (lf 6862945487022662680606) (lf 4764803079) (lf 4764803079)) (node (lf 134702591025317) (lf 9224443970540092112908) (lf 134702591025317) (lf 134702591025317)) (lf 14564368585) (lf 3416479)) (node (node (lf 927837191354310794) (lf 9150548923247225389096) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 16980091037) (lf 891795196839772182) (lf 16980091037) (lf 16980091037)) (lf 14966972575) (lf 3473729)) (node (node (lf 10268893321) (lf 134151224066074) (lf 10268893321) (lf 10268893321)) (node (lf 14027399367) (lf 909817291930681380) (lf 14027399367) (lf 14027399367)) (lf 1144046262788374734) (lf 3391869)) (node (node (lf 11879653513) (lf 1071931485487398920) (lf 11879653513) (lf 11879653513)) (node (lf 1728595) (lf 134148204101700) (lf 1728595) (lf 1728595)) (lf 69827243499579) (lf 9371702677753190219800))) (node (node (node (lf 109962438246537) (lf 6863008537417445982238) (lf 109962438246537) (lf 109962438246537)) (node (lf 1107989974287310998) (lf 9076536752677232869390) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 138003542139091) (lf 3457297)) (node (node (lf 7674638256168252850312) (lf 9150566947541339553850) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12819292319) (lf 1071946878649925658) (lf 12819292319) (lf 12819292319)) (lf 1777873) (lf 3490125)) (node (node (lf 10478164998020239958028) (lf 115459526115396) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 8634058123378647646346) (lf 9224443983734231646244) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 2007157) (lf 981891931620196380)) (node (node (lf 3020201997) (lf 9224470989938833129480) (lf 3020201997) (lf 3020201997)) (node (lf 12544308438262509879364) (lf 9224480031222948347974) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 2072701) (lf 6198817663272125448220))) (node (node (node (lf 13624270987) (lf 9150485867354883948574) (lf 13624270987) (lf 13624270987)) (node (lf 12416524441) (lf 738672804676976662) (lf 12416524441) (lf 12416524441)) (lf 6241869853) (lf 3440925)) (node (node (lf 12147990681) (lf 88520081489932) (lf 12147990681) (lf 12147990681)) (node (lf 2105535) (lf 111057922768922) (lf 2105535) (lf 2105535)) (lf 16174882985) (lf 3473761)) (node (node (lf 999887088878010510) (lf 1126035157578367094) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 61028197556295) (lf 1107994367903711282) (lf 61028197556295) (lf 61028197556295)) (lf 1135043461982617780) (lf 6862891440528599253016)) (node (node (lf 11879702671) (lf 7305649320498383061004) (lf 11879702671) (lf 11879702671)) (lf 65427317907479) (lf 115457138711704186634747966) (lf 6862945485923151052828)))) (node (node (node (node (lf 1204363) (lf 9297996768450533867548) (lf 1204363) (lf 1204363)) (node (lf 32439284441139) (lf 1125976880844406796) (lf 32439284441139) (lf 32439284441139)) (lf 5973401685) (lf 2105593)) (node (node (lf 43432789811215) (lf 7600896320263237877800) (lf 43432789811215) (lf 43432789811215)) (node (lf 8389107765) (lf 82470620250134) (lf 8389107765) (lf 8389107765)) (lf 6376054815) (lf 3195187)) (node (node (lf 100615985488019) (lf 88520752922646) (lf 100615985488019) (lf 100615985488019)) (node (lf 47834057990151) (lf 1071946878650187812) (lf 47834057990151) (lf 47834057990151)) (lf 69826572574767) (lf 3408249)) (node (node (lf 12080971941) (lf 7453223270889304653832) (lf 12080971941) (lf 12080971941)) (node (lf 5436465229) (lf 945866977925742660) (lf 5436465229) (lf 5436465229)) (lf 66528440393817) (lf 6641584554839210524696))) (node (node (node (lf 9666409158693288476679) (lf 8043537107742221467678) (lf 9666409158693288476679) (lf 9666409158693288476679)) (node (lf 1098981675520925860) (lf 738668406630465550) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 16711884953) (lf 3547567)) (node (node (lf 44531361898505) (lf 9298140892434703007788) (lf 44531361898505) (lf 44531361898505)) (node (lf 4228341791) (lf 9076707893861119770646) (lf 4228341791) (lf 4228341791)) (lf 761945) (lf 3211591)) (node (node (lf 50031738724379) (lf 141298250580004) (lf 50031738724379) (lf 50031738724379)) (node (lf 14027399305) (lf 9224281854147646013476) (lf 14027399305) (lf 14027399305)) (lf 1144045712696787118) (lf 3506557)) (node (node (lf 1384585) (lf 891787500258377736) (lf 1384585) (lf 1384585)) (node (lf 1522266157846519826) (lf 1108016358136594500) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 1702429936633724986) (lf 8043564126041450856472))) (node (node (node (lf 1006739467) (lf 7527109338470707314718) (lf 1006739467) (lf 1006739467)) (node (lf 3825639449) (lf 1125977980355887118) (lf 3825639449) (lf 3825639449)) (lf 138003676356811) (lf 3277079)) (node (node (lf 3422740499) (lf 9372026973210245202010) (lf 3422740499) (lf 3422740499)) (node (lf 17114325151) (lf 4563812378) (lf 17114325151) (lf 17114325151)) (lf 9445732885817342951584) (lf 3293523)) (node (node (lf 990895282853224588) (lf 141303216980036) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 59928551710789) (lf 108856349327410) (lf 59928551710789) (lf 59928551710789)) (lf 66528305913909) (lf 5829873768000938803216)) (node (node (lf 97318390243469) (lf 6051207673089068548108) (lf 97318390243469) (lf 97318390243469)) (node (lf 134705007206611) (lf 9076870052035007725642) (lf 134705007206611) (lf 134705007206611)) (lf 68727329366077) (lf 6715326497336932417564))) (node (node (node (lf 42334217707533) (lf 8043744273325080887326) (lf 42334217707533) (lf 42334217707533)) (node (lf 3959840795) (lf 1071939182068449302) (lf 3959840795) (lf 3959840795)) (lf 8389369885) (lf 3408159)) (node (node (lf 98966516727954) (lf 891801246301208588) (lf 98966516727954) (lf 98966516727954)) (node (lf 1515697) (lf 137447141638170) (lf 1515697) (lf 1515697)) (lf 16107765928) (lf 3211631)) (node (node (lf 1318945) (lf 630578719186059272) (lf 1318945) (lf 1318945)) (node (lf 114912858300615) (lf 1107996566926999602) (lf 114912858300615) (lf 114912858300615)) (lf 66528440148023) (lf 6346391613663047041048)) (node (node (lf 16040452239) (lf 9002749775282748817420) (lf 16040452239) (lf 16040452239)) (lf 119311441748119) (lf 140204578889967) (lf 7527046286976412385308)))) (node (node (node (node (lf 872488965) (lf 8043735265026314502172) (lf 872488965) (lf 872488965)) (node (lf 1378133375436873746) (lf 7748542315054057996300) (lf 1378133375436873746) (lf 1378133375436873746)) (lf 5973385241) (lf 3219847)) (node (node (lf 81605370723237347941498886) (lf 7822320299542938452008) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12685107381) (lf 891795194289618966) (lf 12685107381) (lf 12685107381)) (lf 14967070935) (lf 3326259)) (node (node (lf 963857191877664914) (lf 1125988427595989014) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1468220762757849094) (lf 7453376408669798318116) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 1648379043718479918) (lf 3506553)) (node (node (lf 1491112) (lf 9002749773083725561864) (lf 1491112) (lf 1491112)) (node (lf 14027448525) (lf 1107996566926999620) (lf 14027448525) (lf 14027448525)) (lf 13872528070710125068344) (lf 7527028270378879615000))) (node (node (node (lf 40133315338245) (lf 7527046288075924013086) (lf 40133315338245) (lf 40133315338245)) (node (lf 65424633258007) (lf 738668407570071566) (lf 65424633258007) (lf 65424633258007)) (lf 52232909840411) (lf 3211529)) (node (node (lf 82209907429036952849072140) (lf 8043618184630142189620) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4228243487) (lf 1125982378402873366) (lf 4228243487) (lf 4228243487)) (lf 106390194915959185433296928) (lf 3342663)) (node (node (lf 85232590831888008332066826) (lf 141298250907684) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1486237360156401674) (lf 9076743930354720194596) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 1153054011731607728) (lf 3441023)) (node (node (lf 3959808045) (lf 8781559980984648679432) (lf 3959808045) (lf 3959808045)) (node (lf 8929206034056162730178) (lf 1126035154961088580) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 140204578857179) (lf 7600896311467144855576))) (node (node (node (lf 1812062219) (lf 8855274911780210950174) (lf 1812062219) (lf 1812062219)) (node (lf 8120639513) (lf 1098956382189158414) (lf 8120639513) (lf 8120639513)) (lf 1126021967399051474) (lf 3490073)) (node (node (lf 5570453523) (lf 88519813251080) (lf 5570453523) (lf 5570453523)) (node (lf 516145) (lf 115454224400410) (lf 516145) (lf 516145)) (lf 958573) (lf 3359063)) (node (node (lf 52228882915351) (lf 108860309078086) (lf 52228882915351) (lf 52228882915351)) (node (lf 100344827939109294114897932) (lf 130849266237490) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 134706483601589) (lf 6862900443329807499280)) (node (node (lf 103365905588364) (lf 76969169600524) (lf 103365905588364) (lf 103365905588364)) (node (lf 1761367) (lf 9224444009022999085138) (lf 1761367) (lf 1761367)) (lf 139105067245789) (lf 7600770212876601507868))) (node (node (node (lf 81000834017446539126980612) (lf 9371927861033094037534) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12752224443) (lf 738672806824542230) (lf 12752224443) (lf 12752224443)) (lf 14832804045) (lf 3424553)) (node (node (lf 116560313417880) (lf 1098966829160628236) (lf 116560313417880) (lf 116560313417880)) (node (lf 9445588753034933305504) (lf 891802890870865956) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 16846250187) (lf 3309935)) (node (node (lf 270353) (lf 639585921125171208) (lf 270353) (lf 270353)) (node (lf 131405532717255) (lf 1126015363751493682) (lf 131405532717255) (lf 131405532717255)) (lf 136905775538391) (lf 6862900447727854010392)) (node (node (lf 3288702993) (lf 891789696731332620) (lf 3288702993) (lf 3288702993)) (lf 135804116164807) (lf 9445881521099734106334) (lf 6862999529118679597084)))) (node (node (node (node (lf 4630618117) (lf 9371927859933582409756) (lf 4630618117) (lf 4630618117)) (node (lf 64324987412517) (lf 8781596011980690964492) (lf 64324987412517) (lf 64324987412517)) (lf 14564384981) (lf 3293443)) (node (node (lf 783713206245908618) (lf 9298059825442386935848) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12685058221) (lf 1071939182068793366) (lf 12685058221) (lf 12685058221)) (lf 14967038159) (lf 3350935)) (node (node (lf 1253401) (lf 108862456250394) (lf 1253401) (lf 1253401)) (node (lf 117661167575234) (lf 9002902910864219226148) (lf 117661167575234) (lf 117661167575234)) (lf 140203907735759) (lf 3244411)) (node (node (lf 10920724719606218129416) (lf 891787497708077064) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 14027432137) (lf 1098993765584617540) (lf 14027432137) (lf 14027432137)) (lf 2056315) (lf 8043537104443686584344))) (node (node (node (lf 79791760605864921497911300) (lf 8043564129339985739806) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16577405111) (lf 7748371179367729233934) (lf 16577405111) (lf 16577405111)) (lf 67626072694811) (lf 3244303)) (node (node (lf 114908697059465) (lf 8043708259921224646714) (lf 114908697059465) (lf 114908697059465)) (node (lf 12819325103) (lf 891802890870751258) (lf 12819325103) (lf 12819325103)) (lf 1826977) (lf 3293515)) (node (node (lf 33537051025421) (lf 10805411890) (lf 33537051025421) (lf 33537051025421)) (node (lf 120410416439435) (lf 1107975676206350372) (lf 120410416439435) (lf 120410416439435)) (lf 16846348531) (lf 878288798956634136)) (node (node (lf 163831125229578) (lf 1071931485487726600) (lf 163831125229578) (lf 163831125229578)) (node (lf 8929206034056095482002) (lf 9224317901636362715206) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 9372081034555501002938) (lf 8043708241229526974488))) (node (node (node (lf 5033385995) (lf 7527172388865490616350) (lf 5033385995) (lf 5033385995)) (node (lf 16711622839) (lf 1098956382189486094) (lf 16711622839) (lf 16711622839)) (lf 1810525) (lf 3277083)) (node (node (lf 12147957907) (lf 1107974028146950152) (lf 12147957907) (lf 12147957907)) (node (lf 1564861) (lf 135247849619482) (lf 1564861) (lf 1564861)) (lf 958501) (lf 3318163)) (node (node (lf 52228882882575) (lf 1098993768604794962) (lf 52228882882575) (lf 52228882882575)) (node (lf 990906280989769868) (lf 909835981346619442) (lf 990906280989769868) (lf 990906280989769868)) (lf 139104664330421) (lf 8043618164838932889616)) (node (node (lf 4228243471) (lf 76973061914636) (lf 4228243471) (lf 4228243471)) (node (lf 52232641470487) (lf 1126034055449444460) (lf 52232641470487) (lf 52232641470487)) (lf 1153060609204125884) (lf 8855148809891132719132))) (node (node (node (lf 112711552835723) (lf 7600869298665473605672) (lf 112711552835723) (lf 112711552835723)) (node (lf 16778756283) (lf 738672809508896790) (lf 16778756283) (lf 16778756283)) (lf 14832738461) (lf 3260715)) (node (node (lf 30238650327047) (lf 88520215904270) (lf 30238650327047) (lf 30238650327047)) (node (lf 5167980613) (lf 1071946878650040356) (lf 5167980613) (lf 5167980613)) (lf 7584194605) (lf 3482023)) (node (node (lf 1319057) (lf 675614712641273864) (lf 1319057) (lf 1319057)) (node (lf 131406606491847) (lf 1126030756914511922) (lf 131406606491847) (lf 131406606491847)) (lf 140204310421719) (lf 7822131139562495524888)) (node (node (lf 11879702697) (lf 1125976880844259340) (lf 11879702697) (lf 11879702697)) (lf 135804116066455) (lf 9445881518900173848766) (lf 7379535384781250838556))))))
set_option maxRecDepth 524288 in
private def p21393 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa6609d86cb045f1c1c32e4225806200cc07c82c102a600dc00c8017003605dc05780350342038411782df0b3e09fc112422f806200cc160813d053208bc14b8224845f167c11743db925e24b417b4299806600d43b680a9003600641ed80ef001e020c102892f125a2bd417b827305321dda1edc59f03220744117c27d044b09d43bb40e181f2311c070842d07b60b7c2cf827f04ea21320d0c15301f200cc01a808b0036005c00c8225045e0b8462c87bf0eda06844f247bf84ce199e12e8196845f08940a980f9006e00cc01a81770036005c00c8031058208bc07086668f6f135429d83d48f5f139c3c2422f8062006400b801b02ee02bc01a8033006e089407c82c102a608bc333c56f0ed908be09e80f9188e1034214842d085e109407a882910c62184433846d0c0e199c41a8291045d199e0c489e48adf06944f243db827a03e46238849081a10a4216842f084a20d4431886110ce0a442368607045f051c33286670c4e18a437186d507b60f12112c15301f200dc0198035015a05dc045801b002e00640188225045e15ba258c28d096115be054813d001e0214041817701160b042b780e10eda1de417382e305be004c09e80db0f5e1a6c09e80f708ee1eda3d7c69b073e03dc213847707aa13a42b184d50bba13dc1ae40e1988e038406f842d051a210a2b7c13d107a0a1c09780e10eda1de43c1820508e6036c2b787b70f5e03da3dbc42707aa06943df456f81b60814009856f0f5f0a7c34dc18903a915be23980f7084e0f5427481a50ac613542d98b1481c3311c06f80e1085a10bc421886110ce0944236854f028e088c33387130d35155e29f84d48583022c0bc82c102c908960a980f9006600d405681770116005c00c8225045f092417082e918b209dc63182870f561db4130825b0ee612c43ba4225844a04f40a980f9006e00cc01a80a90116006c00c80310ade0b7c17287b705821db407880ef0aae069411742c1858204bc3d747b7827a311c25d84c1098e10a4216816701ea20a43db8189188a1efe29d8b148adf04f407c8c590f7e1db43bc80f101de155c2138c45011211dc1ea85410a860ecc2748247176e1e043c3856f0ee931160c4829f045d1efe09e8c471092130426387b78112020c032835c844b04f40a980f9006600d405681770116005c00c822505c20ba462c827718c61eac3b6826101dd1eae143824904c6099c12e8823104a12c610782ab09620882112c225027a054c07c8037006600d4054808b003600640188c450112020c00880650f560b7c3db80f101de08bc1e98af516122c2c137843d05821ddc30e82bf01221dc23dbc2e505be04f407c8c47097610a40b380f50f7e04bc3db47ab827a31643d58c59027a311c214842d01ea1efc0978c5f052e2132622c08b188a0b7c17181d4988b316442480ef0eda0a7c10281d4909305f462384c9085210b407a8829053e081417b483d98b2317c14c8c64844b04f401b8033006a00c46228225027a02a40418065002204f40a980f9011620f462a812f10921ebc3df81a50ed91efe0758c47084a0eec25d84c1085a115443247af85ca022c0b382cb097612742538c470f5e02443df4849909231660bc816498ab03e441e822902a6022c62f82c11093069462c47b785c603e40758c47084a0eec25d84c1085a1154431884d10c2219413f82bd075231544248b53046e2e823d5c0f10ef211dc1cf835c85830b94045816705820b2c25d84a7188e1edc04887aa98bf09dc62f816518cb1ddc094884c98c7209c133877698c319ac16e862d0d51317e0bc817d0eed089611280ef04ce063a62ec47d0bbd316e3d28129113d314e09d8c5103793116629801b0062022c01a8033006e03e40a9813d03a2311441e822d04de2d5426b8b5898ab162c0cc82cd0bde07c2622cc4518aa0b84178822502ca03bc1338826988b09dc62282e1107a062462cc82902521db262bc2bd04ed315641e81890f2604a44464c53844a312e0d0818e907b03bc62580f48ee320f4094877098a3197c627c6f50cfd313626b8b26989710a46234c01866a30040de4c4989e61352094c17d085a04a2623c17d025131160bc82c102c9310e35d86ca98831b7c3914c3f813230f61ef86b098730a5461c43df8e0e18fa1edc3df07b612da61dc6af0c2e1ae419a431b85f20c6a2f6c6030bd930e6302846f05ba051c3518c378e52199261ac6090a6230ce16e86fd0dfe1a9a30ec005000604ec32f861d0d7a0ce2618c6cb0e3f1c1c38f46d78e6a1b5a617cc01180930b6116819089631a6434d86270c521a8c33382dd0962051a327c6f50c9d1ad636f86b498570ce4614cc01037d309e603865c8c4b189434146218d02187e00686210c3d309619c8c0117dd308e06681530276026432d863d8e3a18f2610c3f90239307e1d78c1d862e306e357871d0d911aee38386ba9833085460883ac8d9f1b7c3674c178dea1b3260ac0d90029304e1d7821718231b3c36f8694981f087c10a4c0d8dea1a4a605c3371813003435d8c078e0e1862602c061066d300e5ff833898031a045ffc6df0d7d2ff61a7833697f7017c19c4bf986ce2fde19c831717d61ae25fac26f042d2fce03180bd01452fc6031801497df01740df4bed8d0206fa5f5c71d0d5d19f6383867c97d30fe41df4be786ce0c5a5f2c0d5075d) (ReplayFast.packedGroup 6 0x13a4160858915bd059e0bc80f90116059a168c4a702cd0a4e0bc8166851f0be400a424b81f2022c62c423984e2085a107c62f0dd9052e07c808b0062052c1708c58840b16540d0c6290e2105160a28165896e199439486e2829705e407c8c470976059a03ec46100f9050e630814281c31ca4342407d890a0f1203dc177015e02b401a803302a6038403e808b01f20b8462c81650eda09a43c38001000a000c00c82610ee6096c3ba860701ca04d432d86170c9a041c208876305e60ba4124807b0296151c2a7854d0efe1e2423d85de81cb0aac107407b82ee02bc05680350066054c070807d011603e41708c5902ca1db4134878704c21dcc3b182f105d2092400d800500060004145828f05061dbc3c4813505a2120432d877b029e185c03d864d020e1044072877f0a9e11a411240e58e7e039400a416585d2092400d8019000a000c000826304ce097413587c7104a208c41880e9105a153c20a814b05160a0c410813505a2196c415861708d2193411281068297181c11186990c4e1a8c38782dd0472164a03ec24b040a0b7c0a980330062006400b801b02ee02bc0568035006e03840d081650ec605ec3bc876d01da1dfc173876f00fa1dec16c829302961e24240814e85b30d5c3d7414b815201f40188019002e006c019803702ee02bc056803502a603840d081650ec61db4102824b05ce021c032814b01da1dfc3bd84690ede03e4002800300020b6414282930eee04d43c482c3057e196c3c587710c2e0244326877d020e12341e28783093216d422c407d82a600cc0188019003605dc05780ad006a00dc07081a102ca1d8c10282df0496038c0bd873f00f90b9e07181530e7e062434389e485a305ec23f8081029d092e0188019002e006c0bb80af015a00d4019803702a603840d081650ef203e410287730baa1dc4048877d05ce0b7c3b1817b0eda02a4125876f0516139c3c284830f62053c23d847f0efe0d5c3bd424b840a0b7c0a980330062006400b801b02ee02bc0568035006e03840d081650ec605ec345877f05a2053c22f847508fe12043c1877b0f1215c43028551049616942e8872b0e5a18a431586d50d8a0f1c21e835485a3054c01981650062006400d8177015e02b401a803701c20684345877f0ef203e410285d50ee202443be839905ce1d8c0bd8005000600040a580810ef611a42b8824b04da18c43c582d10c0608c4082864d0c2e196c09b8489078a1e04210849f099d0f1620783a9096e0f14363c6e30d871ca4369463187320b9c15482c9094a1dd4267820f0856181c3c3424b8552001400180010eee04d415e82c30cb61dd43c586170496180c32682dd020e1aa4207848d0c5b18b437484b68bab0afc2ea87768ae311a410282a902ca00c400c8017003605dc05780ad006a00cc01b815301c2068407c80050006000416c82830eee04d415e82c3057e196c3ba878b0ee2185c048864d020e103c2468571096e1b8437186310c4e1ccc36185e906aa110430e468b840a0b7c0a980330062006400d8177015e02b401a803701c206840b2876302f61cfc23d80e5029e1a1e03d80148bab0aa416282cd0eea1e2c301820e87b72c841f18b36840b054c01980310032005c00d8177015e02b401a803701c206840b287630baa0a840bd876d0e7e022c07180ed0efe08143b783db05ee082c3c2868706ae1dec03ec47f00fa053a1abc4690a0a0d5a03ec07d00291a1e0188033006e03e401a876d0ec60a8400c801b040a1dbc1428c5e87b7183430786110f121e1c3c2846b0526152c20a85030792073436a87130d0d0816150820503120f6a2eac153006600c400c8017003605dc05780ad006a00dc07081a102ca1d8c2ea82a5029206444f24357839a0d5c34586eb0d8d17560bb80ad0066054c07080310032005c00d80af006a00dc0d081650ee61eb43b1817b0ef21db407c80a905ee081410581ff0ede1e143b8828b0c1202443be84830f62053c22f847b08fe12043bf877b0f12154428481cd0baa1a2437f872c8f6305ec0a587b08907182414580050006000424184a5093e1e2c3c082b90a1e17b4082864d0c2e196c0db81348bdb092c2b882dd0bda1eee35087b58e6a1cca3d8c3990ee6133c20684210856109c3c0878701e61dfc128800f01b6153c112808708c21e0c19d84548f5b0064002800300021804305860d0c1e1e2c3c48787051e153412882230d32189c35182dd05620ad409a81050cb61eae38e864c87cf0a3c128854d07cd059607c808b02f2059416382cb033115b63d680910f750b062b685710f89088659c843d165d083e141824b041e0b7416082208f531ca434c456f8f6202443e044b18f5202443da41a181f2022c0be8c47081a12ec26084c9085210b4217842502ce20a4431886110ce1f4c30380e71086153c12881a1044a11a4235885f10d20a9c17b814f0552020441a828b07cf088c16e82c18d321ca435142258c0e0f2436986270dc61c3c25b83e70b25068610281ff106a1dc414582230d32189c35181df05b903860a980f9006600d405681770116005c00c81a10b3e038412482e105d23164112876d04c2096c3b98775096209f4631422585d20b8413387ab04fa209a070c1a102a603e401b8033006a02bc0bb801b002e006401882c101c21db4112801b002e00642b7465d875a)) (q (ReplayFast.packedGroup 6 0x310c1d7400b87c210ec1c6800b183d0e361f0843b17ed0e1e1c684bd070d18fe02b863e8e3714f426a471181ae0eaa384c54309a91c160158bf68d7f16bc62086be8c37186c00646fd97d61a3a37bc43f07591bc621f83ae8c831b7c32046ef87d20c5a374c43f17c9186630c800c8dbb1bd438446d58dea1c82369c3170d9b2fac33d469d8d3a1ac2363c7070de11b1660483388d5f178c2d746a580be1a8e22083388d3b1c1c37885188d33071c0de468b80c23092343c3e30d0b00b433646838b5e30c41d746798d0616bc34f87248ceb037400a466d862e19ae00686af0e3a18521abc71d06ad199e2f185188ccb1c74377465b80c2300232cc7ed00da1d7232bc35303961932329c8ab0b4622ba326cc2f0379192e0478091107d18fe0668153005202640068c070c7d19260b982530249154e2a984d48c8f145c19a8bff0ded18d624d85fe8c630e7c23984ce8a63182429842658c1a09942ad859c88870a542e943c7896e0f1c0b1432182c2110c1908674826b003461381348c5f14f417e80db07a60ef21afc257083a12dc1af812084ab09540cf462b80ca0212314c6eb0c91189e0fd8395016d185e375866a8c2714e426a45d58baa207c40881330fc917562ea885d025a232a300c2f901ba14f45f44533986614ca2eac12f025621da2dac275037915c614a856f88de051e0b98146881b05d4237840c8adb1bfc33c4551822200d22a7c7130ca5132635282dc80f701ec16e44b182ea049405d84838ca61c4c322447b8e6a1a72235c06906c511a637586568853019c00a4411821a311a206c295028d0f9e06d83ba878f0bcc370435f8ca61c4c372433f8c56191a190c62f0db90bce39a866c85c315d434782d98e3a1c12152c3ab1822084a147c12701b20462134c1b5031d01e603c8014849710ec0734249896e165c0d086e48367062c0d98936844b18bc32541b389c2252a0c5c60f0c22069427641658c561bf20afc065002905760fd83950a65052e3948726828b18bc32c4143831213b2076c05b0669039e13880e581ae304a071c3af015f003436686f50c35021e00680410c261c6c31a408187f200d203ec475029d01ee0d086a4806b0be4190403382ca051a018c037006600d405680af02ee006c00c803100f6052c0a1808704920bcc07181b30eda1e540ae815f011e1e64214839901ca1e6c241840d09821084215879d0f46040c03e87910f3e09643c7854f044a11a43cb833b06be02040c540e587320bcc0bd847b084e133c14784a5093e1e7c3d3879d02061e4412f82590f461e3c2b5824b0f260ba462b40e382ee098c133825d04d6038c0af808f01ce21f4441889d0c0e0394170888c81cf09ac12e826704c60bcc124842d01d2039c1cc828f01da09a444088a71146229430384150a9e11841aa40ed8206222443d88871116118420a854f0449039e450887f110a181c07282e1111d038e135825d04ce098c41188251062181c07282e118c5021e0a1814b00f603e401b8033006a02b405781770152022c00d801900620b64073876d0f2a02340ae815f011e1e343cc82a5010e1804306860f18b61e8c07683c70f35021e150874102f610a4076879b090612ec26084210f3a040c03e87910f3e0b1407182f703fa05ec0a2814f067e0cec04342a581f21e3c15286010c1a183c62d83e70f450a963c78795073205ec21482a50f36120c20684bb084210ac3ce87a3020601f4128854f0f221e7c11282c508d611a43d284110f2d120e3cd8399051e09a43cf807d0f390a963ca84270f2a0e640bd847b099e127c3ce81030f220b1415282f703fa062a152c2a50317062c55e40e782f603e40bb808b188e04a407380e9081a12ec26384c9085e1094414887d112e227444c808d011e153c3038251020601f443c8895044a220c44d846b08d20b1444f889308230a9c19d82f703d20e221e3c415078d081625b82050dc90f1e2a5846b06ab12dc36383c885a312dc2f487b50dc10a3e0bd828e85830bf4201428f88ea0d52125c2510c0e0a0c2d3824a84d30e641684145858211520a1c14b00f600dc0198035015a05dc00b81450492050c134879510521fa4131826b02ba21f41e3889c84d30924130826704d21ecc3bc876908221ef20a1c1450492052c03d8033006a02b40bb8017051e199c3b6876502ba10a40a1828d0f1e120612c81968853181c30487a309c61e82170c2e905c209da208c15d078f0a343038142851f051403d801b003206ce0d98abc828b052c03d80f9006e00cc01a80af02ee005c01882d9051e1e5441487e9188e057c2068429085e225c44e846d0c0e0512147c2d9029601ec07c8033006a02a400d8017003200c4094876d011a023c3c6828f0f310f1629d84d4851f03e4094876d051e2762198c1fd03ad0a3e07c8129051e0e64162879102061e7421082d186320cc2147c28f001e0b44041428f81f204a41cc80f1051e0194168808908ee0d72147c42707320a3c19842d183fa0b421abc6af06290d5624c84ce85cf1a8c16e42d1923a2af44ec891b05a10b6603d801b0032069455e42d183a20bda160c3b90776150c22c424b8bd2059e3dd82dc8297052c0bc80f9006600d4045824b0596059c3c6809105a21e620b3c17901f2022c168824b059e0b2c163814b00f600dc019801b096215b42b781670946) (q (ReplayFast.packedGroup 6 0x209628581a50316141c0cb818d031e076c0fe8259058a0a7c27e81f105ee075c1b2817902fe018c0504823834a141c0cb818f04b20b14123479d894a0e1237cc5d102960b9a35dc2310f390ed636386bb0cfa01841b581e3076a06ea113c1b70df21fa41134821846e033c10b481f82d2029a3f6c22d031d1f1614f81fd05ed1df647a88f305ed1dc6491892105ed089e11381b70df313640d2894f031e063414f894d0a0e065c0fe82590ee1089e27981b7066615a437c81e9034a062c0f681970efa062c0d283c50022063c0c68227053e0cc417b87bf898a13340bd817f06ba02123d0c401022d1df60c7818d04b20a7c12382f701b205f4262817b09960f540784775840e14da37cc507036d1b9e21284008baf173c232820e8b67076c283458d87360c72283c1a50329059e0b385ea80ef072c03b4353836a0cb427742d981a61b9a0dbc77501b6136c26c81b7160e1fb41b384fd03b606540d7819904621dd417e877d09ae2c440308353066a1ae45f582d907a6141a1a9c4d906ce13f40f18a3905fa0d4c5f889e48a2f066411882168a0f150c1de83bb0b660f5c5f38573004e16342b089968a0b009c4c543b5866a141428b41b78eea136c3f68061036e136426b84fd125a24bc588836501020c7453b87a301962af457a826f046e002a0dbc7750a86136c3f681db03c606540cc823109b2135c496892f14722c4428381b7063a00d421087a3064e13a41f983b50bad06de030836507020dcc19a86f90d7a032c3d08c0d036e2bd2283c4d905fa01841a9850713ca018c00a87a181962af43758af48df324bc49687bf0f8a107c3d045d7899e175c2b044ff84de002a27ec06109fe13f428385170376189437c47ed89b61fb42e0481187f2020418f83990f891fb63ba87e98a860bf462447e58036009430c479b804e1e6a3e2c31f0f260cac22647c1981a186a3dfc92d125e1ef62a183bd07760fb422647bb819a00323d9c2c503e10a762e285bb053a177a3d8c25f0b390dc61b887af864e0c723d6c1bd0f4f002410a47a581a61baa3bac4d909b61dd23d1c543064e0cac2268793077a0fcc3d0c3cf099d0c8624583208eeb1dd458543d181b60f441de479f88620f5c3c9444d888e113426747998b86177c16f85fe8f27150c1df477589b21dd43c9871d0f2f136c55e479389b60d3c3ba8abd0dea2bd23bac4db07ae0f843cc87970eea018417c8035063e0d941cc833509b21af4496892f181a135c3be879309fe2c4419584d11472076c1c081950332133c27482310bae2bd42b180d70f3b0864109479787c2136c3cb87748f37008c51d479789b60be426c87968f330f841eb84db00c20d3c583803506ca2af421e83390d82189428381bd04de2bd23cbcb0f09e61df23cac36718762f9a3c9c36b03c613fa3c8c0d715751e3e1cd85368f1b310c1d6478b89ae29123c4c027062907a60f48787835206523c2c02314591c9e21e87268c8319043404647815e0eaa27fc06109fd170626c8b0e89ff0cd432386c109fe18940dd45bf8b8213442df478183c606ea3bfc0190e251df626c84d709aa14ec58841b7836e085a339c67305b91dee26c8af48ef30d940a880a68eeb1364583477389b228e23b8c2c505ed1dbe011861e8edb187c34a8212844f089c6254769815601da3b2c02d06291d064c0801b14ed1cfe1f083e514f11cd606b8af48e6708c40cc472b86721ca61eb836500691c9e19c8c430d591c7621e86ad18863012389c0250c3d1c1e31d86808dff07bc0ca46f580c210f4356826f0d96039433e86ef846206fc376c1db033118e601180ab002e186431c80768dbf035c03086de8dd709bc35546e784de08540de821903820642372c4f30dc70be41e246e18c5a1cea1abc3570c2117b601585ec8dbf10f413783390db3085c34b86c08d5b10f45f245ed86d20c5a1afc47308ad0ad615a85ec864305c4190403382e600ca0bac17506bd1aa601686ee8d3f05cc61c4649882e1922221c6050885165e30385968b2b181c2ca45e98c0617a22f5c6030bd5179e30185e68b27181c2c940bb82ee02ea05bc177016d04960ba8124824305d4090412382ea048a2e8c6050ba1174e30285d28ce71bac339400d8d3e003234bc69f0d2d198e34f86628cc31b7c330463b8dbe18ea346c6ff0d191a2637f8688805f1c4c01746a78e261b6232fc6f50cbd18e638386388c6f1c7431b44b78dda12da31ac6e7096d18ce37284b68c4f1b8c25b46238dc212da16ec6a905b9185635382dc805f18cc017400d8c460032308c615001905860b88160817305dc05c416382e2058a305c60b0c69183e0bb862682bb18240ae43e785fa0f9a03ec17b00f918363068c5c819305fc06440c382fe030a063c17f018d03160bf80c4829f05ec0a7434585f60d120b6c17902d905a60bc81688a6f184429b43bb85fa0eea1dcc2fd07710ede17e83b6863f0be418f431d85f20c721dec2fd07790efe17e83be86830bec1a0434985f60d221a1c2fb06850d1e17d83468bbf18342ef45ff8c1617fa2cec60f0b3905ae0bc816a8bfb182c2fe45fb8c1617ea2fcc60b0bf117de30585f68bbb18342ee46778e2619da355c217001206f2107c2dd096e083c35546a18d420b72349c2dd0d5a1aaa005c217037e00266278692800f0f8421d800b000e0024390c339071b) (ReplayFast.packedGroup 6 0xfaa05ac60502f205f408d817f02de05ec3e887510ff6201c07d824d0566104c1f589130db61b5c2e581450d42188c05a81228b4b05e40bd85a485b7023c26282ed0b3e17740bc817b05b6169c2d2c133025e16943f145a78b3e12fc17285fb0ad217f40bf817b0e06169c329812d0ea20e541c8880b0a3e200a2d3c5a70c291c560bf81790eae07ec42b470382f205ec42c812d101919ce0bc817b11e9194e0bf81790eae0e541c888570a3e214230ac17902f605f43b3812d0eed169e21c84330b4705bc10242db8b3e12fc172808f0bf615a42fe84c505da177413a82da8b4304ac23788748a9305e40bd817d0f0604ac3b542058c0e095c20e820485b7142c0bf817902de05ec0be88550ebe232440487b9118e18142378257083a165438a871702ca3114462851f117e124c1c8862c811f1314176859f0bba05fc0bc817b099a05f42ea86030b46168442a875f119220243dc849508de169c2a481f703f607e40fa8653118a2244459877509ca139c29188c7117622fc20e803d0726023c16d454982f6202426282ed0b3e1774464846f052a05e442a8495057605f43dc817f0ebe180c0b786150d261c6433988c50a92231c27188bb0726106c1074549898a0bb42cf85dd119205f43dc841d0a92165a339c16f0d261c0c0bf8c450ebd18560bc8855092a05f43dc817f0ebe180c0b7825304ae224446384e5118a0e54274853111761c0420d862c8b4f1314176859f0bba05e40bd85d50b46168440488c9052a215424a82bb02fe1d7c30184cd05ea142c29b88c50a1e07ec1ca88b302fa1ee40bf875f02f221540b782f505ca07c404585a71172064c448803b04a602e605c833f0c29169e07d824d0ce6058a2d1c17902f6169c2d1891c8b4305e40bd85a111eb23d442d46a380be09cc22086a30bc61afa03ac17302ee014c03a4c89819a041a643c5fb0df217fa642c05701a60032641c0d701c5320602e800c98ff0914619472780be1c9a44ac31f073200d2378c895037d0a66378843f053131f61a383970691195e029865698f71a443658215075a08641e080f4895312a42fd4c7989ee0a72601c3970a8611cc2a1879318060ef263bc4f5069131d60d2819698e70f9444c4c7182fe05ec0424c6f8bde149a449c17f02f60bb417a889298db243c26c891298d70f940724c6985da0b9413c496189ba13644b04c6792a2135c4a449419282137449c4c6582fe05e4050495f92be13744a34c6382fe05e41bc80a0926b138426c893498c324b426d894898b305fc0bc817b18b2021262fc05d18bb246c62dc4d91249316619d80a098ab16642b1495d89b22572499c4e11265313e2a784c898970a542e844818f82085a130c26109013126196831c988b07ec1ca85308907134c2b0856505460984140440b84ae107409184830171101e20584bb080d1bde06a86f69887109c20f831e83a3116c22c849907e600d20e7c1cf03a20a02620c06706f20d12296c0350a5614b42798580875709040cc425987c60eaa01fc19b007d068e0d18507031e221c0c5c197058a09640c545c58b7e171429d85de9877129416485fa82db0c7401a849702d9128e251883c90d321a42e84c398cc61b02619c1ef03310a7e0c6829f031d30c621d83ae985f12942fe426784ce0452615c43b0e4130a61f08726899f11443c94387835e06520b6c421099d044e16384a7070e0e240b6839902260c7a613c4a7095214ba612c4410b5d308e0d284f0983305fc0be81a30085304e36883aa98230164006492b89c224aa603c4a30525300e20f849f05ed3006228834697ef0d3c19a4bf380ce13dc1a34be98afa1ec237cc4f3078912d625784b3096a168c15886f893b303741fd85410775253e128854d0b25160625082c90b0217ea28ec51d0a6d253629b894b8bba13cc383c3c50bbd01de0e580770e0e21822aac5550546135427985dc88e711cc23b83bc902300a431e87ab01321ca408547c5835a08fc0cb418b83161f123d1c18b0f451ef60c588108c63062c3de444d83161132267c18b0c610bde0c584ce8503062c17b427f84fe0b7c14049378d9a0c4a497c02b0625248e218836506912476451887491eb04b440748f389ea135245ac2fb085122ce45988b50b4222c20a1c14303a91ce639c85309153072c43042d1892a0aec16847ef91521fbc095883690731f2441c812f106522be06d8014914f076c28b41b383b6002a0c5c18b0366229c26d892e914f13640d945098e3e19f40de85090b59229613a81be91472324095881c91430fe41df489f888209d4345489d80b2025a44dcbeb062522662f18682912f015c0148c22912b190404c40fd90a6211c07e877691270754041488f8b9e083a446c06303ad222e29f8404911301846148334910f068c0c6488580c230aa441c0d7183122060e081b890ff054c04c46798cf206fa43ec6d50cfd21ee123819690f31a5410b410f821e05a243bc36517e521a60a5862690cf300c340433580c20cd23b4c04f0ed1218e06b8639809e18e239cc1650e71218602981ba90bf014c13886aa85b705dc31a8633067e153c05c82db02490a860a782a101e5212623884588407080c29b484383e207fc0cb483d859605aa41ac427083e0c6a418c66b062520961138825036d20b610080c89057076c399482986ce0cd227ec36709f9)))) (q (q (ReplayFast.packedGroup 6 0x18540bc82d7057605640aa82b7056617543f987fb087213ec4058703072a102c01d81930fcd02d60bc817b016a215409088c501720aec15b85d5087222c205cc17b016a20240bc88550e9a133417a8121118a14dc09f88a3052a11bc285817d0f7202e4463841d04ae050c0bf875f011e05bc0a085d5092a17ac39d873d0c5a1a4c1c881f5117e148c4584141899a0bd429b817f0ebe05e442a816f0872147c45888bf03ea124c1c8820e827f0bb4262894a824305f405a87b90172231c20e8257028605ec404817f0ebe05e442a816f05da131417a81fb072a056c45185dd0bbe0504090828d052204fc45b88ab096200ec34d889082831d340bc885502f60aec0fb85d48243055c1ca81fb041e0b740a0862908d2183c0a9812082af07ec0ab415b83f6107412b829502ea055e0ad815705ba11a40904175852a11bc1ca81fb083a095c107815502e902e60a180b50e9a05f43dc817b101205fc3af817910aa023c26582f102de0bb426282650172094c126824f112222e445b84e509f623142ea8395092a06042ef859d09d2228c2b488bb08de106c168418182fa1ee40bd880902f221540b785470aba156c46088a308da105c4344143816a1d340bc8855011e05ec17684c50c06181446985d5114616c438340b9816a0a1c13280b902fa1ee40bd880902fe1d7c0bc8855011e05bc17684c505ea0b7417384c90c5211a40fc814b0cee22ec12a88910076192446081430bbe228c271846f0886067c4628181072a140c05d88ab00d2076212ac0b5050e099405c8254850f1d340bc885502f60aec15985d509f622e2132c17b016a20240bc885505da13141468295116e0994451425582fa1ee40bf875f02de0b740fc84e9117507e6234841b05b5050e2a38559114611bc2e840b982fe1d7c0fc81fb1122139446240b5811e05fc0bc816f02f6152405a812b050e1d2c3ad80b9095612cc25784170826106c20e886d10de219443981430476175412a82d50d2607e40fd882f09ce21c216ac17904a613a4417425589960bc40bc873d0e6217a42b4859d0a8e1564219423b899612fc17882e50af20596643859c828705e43a5817b05560ac442584fb0ba902e60bc80b5025605fc3ad874b050e15240b7817b028620bc01d81f904a605942ea80b910e218241ca823b0556212c27d88730962094c0fc803b02f205ec17682f500d201ac41c812503b219540c0856d04a908ee129823a817305fc0bc875b02de133417a85370a3e10e443580a5107e0e4432582ad11a202e20b2c54904a605fc0bc812b0eb60a1c0b78603056208ea0a1c179016a04ac0bf875b0e961524047816f02f60bb4262814307d60b541268257049e212c439884509ca21c41ca84fb0baa05942b4857d10de12342f4873b0c5a1684132c55b0bbd05960bc817b02561d2c27d85d502fe1d6c1ca8287099605bc13287b10b4221d42df854712ce1744396872f02ca18b42f28c4489f7132c25f82e50af6321c3d843eb816a04ac0bc83eb055a0aac41f81931095124627d896288f707dc2ef4439899a0bd4290853687d702d4095814302fe05e43ad808f02de05ec17684cd098a0bd41f581f503f620fc438851d0a6e139c28585230a42219443585d50b8a0e4c24885dd0bd6168437043eb816a04ac0a1817f02f21d6c143854902de13242a782db10ca0fac27488728867174443a43eb816a04ac0bc854902fe1d6c0b78143050e13242a782db10ca139c43886930e621c6417684c507d6177c2a3859687d702d4143812b011e05e40bd82ed05ea168443a84430ba2153428188450d3620e216dc03d0249050e0bc86090c0e21c42728872816b05ec17684c502fa02d440e85df028603de2ad855901ed08ee01d81f9189e04920a1c17b016a20742a4881b04ae10740bd881b0c0e131417685dd0bbe151c0bc87dd055e05fc3a9874702de133417a86f90b2e14dc38c881903f61a4c14282830fe2050c3fc41f7897e0b942d88613190d02d60bc817b0fba0abc0bf87530a9213342e38289016a206c12b841d047616fc16d81f703ea07ec3f887f5103214843ba42db8b8e16fc20e82570c0a05ec26584bf02de131417286930e3216542cb85690a8e152c2ff881709e6170c2a183d4847705ec0bc808f097e0b944b1823b0bf617540bc817b0fba1254302817f0ea605bc16d881903f60e54349820f0e3217342cb42db82f205ec3ee84950c0a05fc3a9816f099a0bd429b850b0bd61cdc39d873d03421a4c2cb81f50b9a1fd431685230722205211dc60502f605fc3a9808f02f205bc26685690b2a1c3438c87b50d2607dc0fa81fb0fe21fd440c87750a42142c2f385d4816b171c2a480b50b7e023c0bd817f0ea6048c470803d0076204c27487ea824705fc0be812309d2010a091c17f02fa011207ec04b0076238205ac5c7099612fc17882e5016a17fc2fd859d09e614ec2e140b5851218140bc817b0fba0abc0bf87530a92023c0b784cd05ea05f42b4857b0af21ff408d80fb049a245c2f78537103207ec13786a108f608ea047c4bf05ca167c04785fb05b615ec2bc80b504ea05e40be811b098a0bb42cf85dd10aa232446188b90206244c2e48599122902d62cf84bf05ca17ec2b485fd098a0bb42ee817902de05f4219843f0872169430a86730c0a02d4096865301fa214c20986330d4e) (ReplayFast.packedGroup 6 0xf43ef839503f618243a1817d0ec6023c0b78547016e1f8c23282890ba21cbc3168417082610743ec87db0fc2157411d87cd0baa093c25a40b78a8e02940bd80b5011a04cc0bf8179025e1d3c01e87df072a18240be876302de02dc2ad855f0fc21f6412b841d08c2092205bc4c505da1774052817b016a0234099817f02f204bc3a7803d0fbe07ec304817d0ec6023c0b784cd05ea0b943e68283049e02dc2ea85c5056213dc16e86930c521cf42f5850f0f9607c4045860f00d20d840eb87d500de20e205bc17b02f2131417685dd0a761d0c2d884d4814b02d4046813302f605e40978743097e0b942428489086e10d424387db0baa1f5c090817b016a0234097813302f21d0c17684c5014a0a2414187e30f9a15542ef40a5811a02d4099812f02f205ec24485d5090e1f5c29287cb055a142c0be87630e8612143ed823b0fc2095c0bf874f007a1f7c1ca81fb02de30d201ec0b5011a04bc099817902f6133417a8537007a122424385d50a3e1f5a01ec0b5011a04cc09780b7014a05e40bd8743099a0bd429b813f0fc60a24232860502fe1d3c0be8763011e132c178816f0c5a12dc39781450ba2151c05c87d3007a03dc3f084e50b3a012c47085ef0b7d03de0bc817d02f61d8c12b8124817302dc0bc817b02fe1d3c0be876309c6139c3f087c704ae00ec09240b782f205f40bd8763083610743e984e30fc102960468179016a04cc097817b0e86133417a8537027e1f8c14486050a1605fc3a7817d0ec6023c0b784ad07220e4c3eb87d301ee148c27185d50f961f8415881f504ae059a046c0b5011e05fc0bc816f02f60bb426684c505ea185404687490fa21d5c09180a50e06095c05b84ad072a0e4442b88510a6e03dc291894d0a16175441d8673057207d414a8166816f02d430a80a50e06107412b812302f205ec04687d108ce05fc3ab816f016e175424484b7028a02e416d8143109a00ec2738826817302d430a80a50e0610740b7817902f602343e88467024602dc2ea84890c5a1c0438b825702fe1d5c42b859709ae057205bc0b50c2a0294381817902f602343e88467097e05bc17280b9016e17fc2b48204816f048c05a8615014a1c0c20e817902f602343e8846702de02e425b822502fe1d5c0ab885102aa10e441d81f50122046c05b415582f202342858123016a18540528703083a05ec3e8846702de02e4316870102a9055e2858123016a18540528703083a05e40bd808d0fa2119c0b780b90c5a1c0407b815590ae1c542984143828a04920a0c57f09a904862ff85fd0afe048427b84d4824312fc266838507ee256a05cc08d02f202d4243885101ee12144298615014a1c0c20e825702fe1d5c3a484bf05da133426282e5017217fc2fe85690afe165438b81f9109a0c643ce84f70c26177c2e140b9811a05e442b80b502f61f44233817f0eae1d24047850b027e311433987010df6185c0a584430a0202e442740f7899a0bd428f8536814b048c0bc808d0e9202d40bd80f702420294242848910a608ec2ea412382f202343a4808f02f60bb426286030c0a234c2ea847b10b504860bc808d016a185420d884d0236138c38a817901ee05fc3ab84e9104e00ec12980bb0c8a19dc0ce411b82f205fc3ab817b0fa21334262806900da0d8c42740f782f205fc3ab83950726215c271884c814b02d40bc817b011a1f44233817f0eae18540b7862d0c4e12dc3978c37028a029442b84e509c6209c426825305b5029605a817902f602343e884670c2a023c17684cd098a02942a385df0ce6110c280884f08d6103205cc17902f61f4414a80b900d215ba05cc4cd098a0d8a052c17902f61f4417684c502fa312c42d80f70bbd023605a817b05da13140be80b90bbe023407b8702811b05ec05a812d014a122c0bc808d0baa180c26282ed0172177c2a385dd0b8a13dc30a8257083a05fc0bd875110160e540b784cd098a165c38b862d08c60d7440040b982fe05ec05a812d0ea20294405839503f605e404685d50c0602e42458615011e05bc33985bf08ca258c08d870304ae1074107862d0b9e1c5c2cb411b82fe05ec3a8812311c200f401d87ff09d21f9a07ec7390bd502960bc817b011a175430180b902fe02d409687510e8a122c30a808f099a0bd40be85370a1604fc2f586730b7e1cdc39d873d08ca258c0d080a50e06139427180fd0fcd02960bf817b0ea205bc12b841d0b2e18b42e783910d26200c0fa85230fe5023605c817f02f602d409687510e8a122c04784cb05e205e40b784cd05ea046c40585370872147c28d813f0fe6200c05281410ce607d40468391120e243430285ef0df2242c2ce89090e06163c2c8888e823705ec05a812d0e8a185404784cb097e0bc40bc82e502fa050c090870309f608ec3fd811b01f6245c2f781648243142c0bf817b025a1d441ca81fb0c12122c30a816f083a04840bd874508ca04fc4074143816a04b40bd80b9097e0b942ff85fd0ad2050c381815508ca203c2d8814082ab02d430a817f02f604b43a883950916168a0a1c4bf05ca17fc0bf817b025a1d441ca81fb0c121d14245861502f205bc17684c502fa13ec11d87fb0236201c07d824d1226104c2cc85df122a175c339414182f61d1417684c508ca118440788050aa6177a090c62d0e0214c205cc17f02f602d409687510e8a)) (q (ReplayFast.packedGroup 6 0x23e2cc808f09e2082c3c744ed840613b222dc01f08b51696327810a8b47006c19bc02501960cda2a8c013001e062c28381a505ca0bd40aa819703e20ddc2a8857e83431a040d045a181b225fa2cac5390b1d0f2601483c88b2313dc2ab458f8b3215922bfc37709ea0a3401a84d505ba12fc265888a8aef16642c1433780ba15da0d0c6950341037e2208336809306d40c780df0091044608881968af706bc4c84579914e06fa0c5c507034a063c0c5818c839f06940e7451f8b0e160c28f80348aef1f9430d867d181a0682296c2c30bfd0b160c881db110107f61c181ef0a5a30ca0e7c18f031a0a7c0cb819504c207f40eb82c50f7e073a16dc4f705b515d60118c84851b13d4146456f89ee1c222b6c67d0fc90e061b583808a4b0b342928c2e847b09bc21e86f507ae00d41b286df10561a2a0d5c23d0355159e00f89ea8ab301842ac455f82a609bc0ce455d80c22b9a1c0c1e30c7d0dce1c0837305ed156e11585668ab3301461c813a887310e410b4555887a1b4436086ad07ae00d41b28bfa8aa7014c4ed454f804a25c2173c00f0a1d0b6e16d844f08920b9a2a6c68d0cd1152e09d8103042d152632f813a85b70d2416d83468a67054c32e450f98820de40aa850e87df032c1f7453180523042290c5870a3f0b24617451d867605b205bc237016d143e0b683488a1b03645444169984e05a2281c05f087a2ff214ac05f0529140654480dd16a513ee1b487048993036406d8a9a896f036454c44b583b61de2259c365014d12c61f186ac895f072400444ad8bbe16f2004c26f0816002460744ab84e206fa205c05d081512a6081813a8927036c5724491861e1ab2245c0db01b229f2244c0db01b22ac2243c0db1661121606c8a7e88f7036c575446f805a19ac17744698042007c4f44467839606f2232c4a702d11186028800c88bb0bbc60d825888b7014430f444381b62d4a21cc13b0cc21a5221bc02b187e0c4a21ac1db032e08c40054433805a0db40f181530339107634081bc81330f7c04c441b83b6049220bc02b00ae187a206cae104de2d721e4c1530791102e13781bc87df065c0ca81b3846206ca1f5c0d914cd0f26065863d0f560f22132c6b70da209921e4c0991056042a1e1c0d914d90e4e06c8a8e87230f8c073438d87c20c521b0c0d915010d7e013832506250b8611b82e086b71a5c392433d805a0cf20d1c43d00be068a1acc60d0b850cfe1f1802d062d0cf61f18c1d04b10c6e165816885df0f8c3b242e780ca083c17b836f06890b761a48345092e0d7a16dc375041d0126196804885b3098c2128c46810705ec0bf808285af04f409c42d587c600b460f40a5805a0292168c5c90b5906a617182ef035221ea15ec2cd0b09083e1ac820e85730c943c4412f857a0ae207bc2d101ee1f34097884481ef04cc07b42d18fee22dc0968840859f09dc62b82b9857e0662133c23d04ce065a0d5c1ab032d0ad60be817b01dd0ab61f6832b063d0aae16685fc853317842c24295887a0cda12cc0d104b10a361bb8289869205b41a24287948a0f0c51f426597ca248c18b425780be1eea020c11f008109561f783ba84a70c5c49183ae849f11440ab8c0306910936196831e849310f402f8c0a8477017413787c1181d0896139843f01c9083e1ad82f6840b115c01d41f984e610fc4414129988e04a40fbc425063507d61bb8c4883b3034401683e31902304a0d1c0af0759068602e82d8833f035c63d41778c060ad2090c4170241046e0bb811a833b0164378407780a601da0c0c05f185105d606a829882df003c62c416780c219320b2c0170ed10576279855682b713cc637415981ba22820abc4f7180105560338c6282970b3c25441459832068a0a1c42317d104fe17c84d48257117425c845a824b09140cc4123893617f2090c12507921b0c328411b83f60e5429940fd80be10f464140f782561fe205cc3e30e4d02de2f18574816b133426282fb06b90296067861e807700ec62e408f8b3213aa046c59909d900f61c68336807705fc0bc817b011e02d40468133025e1d3c01e87df03f60e54052803b0a1602dc2ea82b101f902de01d850b014a05ec05a808d026605fc0bc812f0e9e00f43ef83950c121d0c0b782ed098a03dc62287010c5a119423087e30fb217742ef85b10aa500ee052817b016a0234099817f02f204bc3a7803d0fbe0e540fd86090e8605f43b1808f09960bc417684cd098a02dc2ef87e308ca0a2401d85d50b7e0ac44b189650a0214343ea87d70172104c20e87db0fc216742bb835d067a135205cc17902fa05ec3b184cb02de188c10787b5049a095c2f487cf0fc215a43d8403b82f602d4046813302f204bc05c87cd098a0bb42ef87e305121194052817f0e9e00f43ef839503f618240be8763011e12fc0b784cd05ea0b942ff85fd01ee14fc2e186270c6a13dc0a5833f0ba6140428187d510720d840ea8069031202ec01d87c6817302340bc80b5026604bc0bd84c505da177c3f1828908ca02940bf874f007a1f7c1ca81fb0c121d0c0be8763097e05bc172824f017217fc2b480f70c66083c0d082ab129e1f3c27d87e081ef05ec0bc874302fa1d8c209841d0fb608ec3f040b9816a0234099817902f604bc26282ed0bbe1f8c01e87df011e16fc24840b7814a05ec05a808d026605fc0bc812f0e9e) (q (ReplayFast.packedGroup 6 0x127c27884230809106606b8a650bba25ea20ac0d70a910d6e17d84f707890b160d781968267009402e813281fb166402f80d7004a0cdc07e81a30d2a0f5c1e085870d76163a0a2cb1b028a26ba155c05f09fd0a6658d82ab135d088e0fc83c104e6088a046c5990a0e0694611808d064e080a141c507034a10d2047cc49065a023a11ac02100362cbc15589b883f3166429c8273087e035c37b81f90d961b4410c871f0d2e08d410b85c704620a642d5426980ce143a12cc273087e035c02b8532844714e42c786730432171c10a835b0b5907ce1bc80348323138454040a5814a064427b85cb03e506460f982230ad20642128c367030107ce0f9860c844707cc052801309b2155c2f341f383e60b1431341f3819607cc1f184dd04d20b1407c84e104b214dc34a870b046e20842b9821304a20a0c11187a90e1e165c20c841508b909a606581f3058a029426c839304d213dc2ae41f383e60b1606581d905890f0e0d784f0858b029416284f70b9a138426c85cb16350b1606581d905890e4e230802d07c60e4c32340af805a02ba162c0a50b9a004c27084dd078a19da134c0130aad039e0128132814b029407384d915dd0296052801b0042039c13483eb0b4213742d382ab836a1fb2134c0a501ce173426c830b060a117457141b9848607ac0cc40a581ce136405283c28323036441140a589b2039c568826904b21a5434080f909ba138407380cb04e2208410b82150462086429b82c5014a066415581db037207040c8859915910b16009861303320b14564456d8c0618142d440a584e209a407384f50ada029403085cb158115b606586810d2a085c11881991866076c0df805900c228ca155c4d1033216142c384a10555152e21d836705a914de4118aca84b31ad436782ef06060962258c4f1041614da134c0e703e7173426c8ae281cf136413480e703e512161f08b4c84d309a406581d983b21186185830508b9076602e81d907270c0c237426981ce17345b484e109ba2c8c5e285a3045a09a44d841f381b22ada057c05f015e12c2073c54b01ce07cc1c9429189ea184a0f9c27500ba10fc06583e3005a1ba436586d1045e19f438f8c8108c204e45f785b50b5a00840f982910ae219a434481cd89b20732073c4e101ce09cc26c805d07de0694242454d87c22262073c0e70a9508d629c8c5481cf0174139843f01960f8c0168be501ce320c3658233046a007c117867d0e3e04e45f785b50b5a07cc34f4461803e11820a3c54d028d152e2e680cb0a96036402e8a8b09c22bdc26e8b65185a08b40e082690b6a15b44cf454b89c203642e68275087e032c26e868b00ba19e42e8801b0a951a2e2e686768ba3063c2e8898c8cf329e40c7c22d031d19de58f8959031519ce29c85990ac11956554852114b5194e11b8c6a8ca308dc1f285a48b6b01742da464d887e10f45de45cd874e1732325c4dd159119262708af88c8b13742708b008c6b01740308ae88c6710f45fd45cd8202138426c85cc84130824063462d894217da314c5390b32147a313c4d915a1188e2f186788bcb076c2de439389b20e4a2e6c93f03162bf22bdc35b0b5d040627086230202032c2e68ac300ba09bc2f283ef066e15ea2e6c5cd0c47040426c84888c1f136459f455180362662099c3e5046e186c641864f181a042c09988208793136424242e780261be2080c4e102010a1e0f185bc8203188c307855102021364065823d00ba09bc59f823707ca208411280e50d1e1a5421886cf066e1c4459382870ba2266a143c013001e13dc26a82e7069214ec14383650791188e2a8861789c2185626c8ac48c1f1544306c4d909c212122e6c10101f2208a2a8c5510b9917f60a988108bcf036455a45cf8d461ca444c45cd8316115626282ed097e1154167c2cf007515fe26c857e8b271374595448789ba2d2a0c7c1a5031d0cde00d87128633054c09d41018632006c010810109b2121c02489ba86330c6408084d90b260cdc2bfc4e116610cde19b814513750c6608084d908f50406080801b0b9a003c009859301f215fc2c884e10b9e0c642f345cf89b215444c945cd8b9a040400d85ce8bd310f43c682948b9f13842e745e789ba138426c860c8b9f13642f485fc8203137427085930b9a004c2f384d50a7e14e42e782e70201173e2e785928bcf136400985cf0b2213d42f383190c1b012459e45cf89b217a42e785fd847a26d22f5c6cf0ded0406065805d0bca017433086cf0c3e04040148a628bd313640a2823d164d179e065805d0bca1984367861f004a04044e145e58d2a1a042bcc0cb04de15e22eec273087e01742a5c0250fca186c641822f181a152a2ebc21701fe04ea2e7c4d900ba00942e785a3164d173e21e85ce8bab135429c84d909ba2bb22e9c1e3037d173e065800d0b9d17460d783ee8b9f320c360872a82cf0d440e381668b9b138426c85cd1589120603082710901173626c89250315172e00781ce8b2713842c945c589ba297a2e1c061067109ee3128554840b0b9426282ed04f608122c9c4d901b229fc489818a80f701ec2c9431980260c6462445bd80ba229218cc3190c25040602e843f04ea1ba4080813a8b4b015c01481530b4a186a2d8c1c900ba1baa2d3c0d914e1152621f82730a43015c01481530a92186a18cc4d1011e166418c85210b05) (ReplayFast.packedGroup 6 0x23dc47c88e704e2114c067803b0a462fbc0ed85730d2a303c0d088e880e3114c2d385a305da168417282790076317c21885a912a2246c4a9845500e20b444a44009838e00222d4c27d08a60bb41728279007610c400f84dd124e09bc29088b51211169e2d089408b47036c04e45a18b4202720c4c189127116860bd817d01b60f4c078441d8efe10722c7c62b11d915ce218845302fe05e4330831911c6019c04f452388a600ec21886810cc20c6421488e280ff019403f4071819e1c8c39286610c4a1a5c09c81bd0bae01c430f44ad84de10ca22ac26f04e224a2229c08518d91006015861e876714fc2c34385810a246c4808521121d0ad606880cd12410626052893c816b071c32d4085859e02d40c48455056a019449c807f82fe05ec041807f01090ad605a8919031224f406a8c5f02f205f44758939014a007c1c2893b056a235c013832506ae0f5c08b42b5816a0ad21c2c0b511d624e400f8189127a029448c80d508aa317c218817902fa055408b88ff07ae0ebc368800d0046235c15acc19125508160328c7083ab0bb417284510add02d616780b5031303740bc817b02fa163a044c011011103f660780190f8102d605a80fd013902d605a830d01b206220e7c1cf014a09bc48d41cf84de248207ec0fd08a9062626584bf02f205f43d040b5816a05ec0be80d901e20ad41e0821901ae05e40be8115022e08c41eb82a4816b25544a3810112be15cc499409d897e0812008c09d016a07541d98011039d027617a82e5097e133404e8385080207c40c4440182fe05e417682f5111a028204ec2ed05ca09dc04e80b507660bb4262827d09e61b942f784ac813b02d422a83f7006a075425f84cd0712141c04e85a08767150429f8452816b02d417682f5111a0eca05ac0b507670ecc200867508a90ece0ea82f105ca091c63a41898a0e075205ac1d50a0e0bd417281f1001e0754178817902fa062412383b3022d004600880b487670044007817b02fa03c422a83b3016906260c48196816b135425f82ed098a0bd427981d70a4602d222cc431059d09f625f82ed098a0b9413e4453897e0bb426282e504f2114c01d427d84fa116401d45a185da0bd43df81d68b2f219c0dd458f822e0ec40784401899612fc0bc817d05f2004c17e8115022e09142004521819a14821aec4cd098a0d721c9c0d10725163647588e511ce09bc2904573845a0ad20c4c189056902d6634803a80ff01fc0ea80b5115e15cc1eac4cb02f613140be82b501e208b41ea4573814a25720eac2ed05ea0752167c2ed059d15be13b803a8abb1b3c5ff80cb0e560eba2a4c4310c5d14de03380a683ff065c0ff81988a6709d41388aba88f3107c23c82f68a47019422c43a5858e04641494201840207c2062c3a5018910460328c14879f0f3c216425d84ba104228fc26f0f4e102a287c0d50c3d13ee13786810d2a102c0c1821488cb199c2f1846483db07b41d54425848a065a208c425082113c6238849b05ed0c6602b80cd0631123624684af895e10f421f8b98895f2e8c2208b8e891b2b8456b843b15a908861108acd158610ec56042218442110421f8b248227044c253883d03310f6e5a38ac708822ca21cdc3db1509080e1cd8523040511962d786d50de511863328666880f101c20284210639083604f84650145031610680c4885b14f41de441988e2107c24b82f6882b0c9c2c684ea872710fc290430b83ea25aa183c06513a90aae068839284a71adc36882528533035432e423b81a608ea0bbc48d02ed096606982aa849f034c2d8424980b613ea004c0d30011048623681208237182408d423585f615ba111c0d3095d07e627b824e83ef10b40fb41d98212143c10941a385f22fc20b4c0650519051626c89928267136458d40fd85f61642073c06703de0df40b480a6811f0ddc01a408d81ae076409984dd09b2138407c80d7074e023c00d830b061217a4073808d086a26d2046c4e109b21374099808f0036035c18583090bd22f2c07382f901fa1be40468b2681fb088c11a40e785322eea047c13309b203e41d3808f01fa10d402e823d01ae2f3407389b481fb04cc26c84e11772068c0128144811f07e407e82f904921be4046808f04b10926111813309c2035c11e8b2f00ba147a07ec1f90a7204cc26c84e1177203f40a241a381ae068c183824887cb0cb4278422381ae088a12cc53902661364270899301fa2c9a0fcc13309ba13640fc823d179507e626e84d9178104ce06b81d905f6138405285370266007c00d801500ca1182099c53703f2138406b80a502660d6c12c88b507ca106402b8415169a147e137828284b304cc1ad81f901ae029445a8259178e194452e425981f2035c21f82730ca61952099c53703f2137427080f91046035c5a48133132d07e606b81d905f6164426e84d9014a14dc28f801b061622d412c81f9138509664bc8259138d147e29b82fb0b22136427085490a72166430984f50aba023428f899316820f5c02e80250a65157626c84e101ae05142ee8bc28a9314dc17d859109ba136406b8bdf0bba2702111c43f044514de06b805d09ff06bc0ca82c503b608c427f4533887e320a287c219023e03ca230c96d11aa062a22ec99911be062a1f2c3a701f210d41f28237044a035c2d280a506b622d4099897c886b3124126832d035e))))) (q (q (q (ReplayFast.packedGroup 6 0x15be069826f04f1159624f84a10a4d058e24a81628ab310841d180848aa701842cb454b9686137458745478b822cea296c1c913d514962708b868a3f2dcc26d8afa8a3b136c54744f188622fe2266c4e11741132e250852c8487034c28f41658396059211fc243047e020a263c57b1041131627b8451068112fe4e481cb1481127602b85fc8933019c07d44618756078c230867a890715041df420d804e0c941b38830817b018c05e820c88f30be4080801488d7009c00b861e86370c6c06980cf14dd0c6e54880cd15a5011609380448143028418d80a288b30f8460f445580321dba229c457068111362708a9e880712f42638402885f0d040bf8034852f03442a54261852e04bc0ff826081cf13d4073426184c2020a088c111063d108e23b808487ff0ffc047426b832e065411881db04b1051600d80210289063e010818f003605120c7c4dd031e006c26c89c0845b08b41e9853d0aca09ac07941b18362063220cc06100ba154a208c49d10790f9e0a883d702390f561fb83cd877e0ef61dd8035112a12642388c43010905b6032816c876f17dc24d84a107710ece215859c83b3033c3278c0d03b10ebe0328168875701642e943a586d224ba1ccc2fb08210e5635486fd104109561e6825482eb015c0a983e302e90e2e3c0836d070b1b344974077815601da1bfc47f01e10dce27b86e286bb0eac12082cb02290d1e29582f50a4d0a8615080f0867711441de405181aa014400b861a816f1aa41f486b30dba02da12dc0d10d0d082e105825b01050cd62f784f30a510bae2638423063e0e2a0f8c2df05d607c217bc49907110bd616685fa85e30cd40308c0885db14f41e983e685cb09c45c6420f841e27540e58ac484d709ac2178c4685c311dc16dc39f01090b561bf803485a3006c00f896c859f0b84410427d84fa2c0215ac103152d0a9658184db16f50a6621e826f0ab10a3654284e115450a260e3801d0c422182140c3a502d509f626e8af484db13845aa421581ae0852134c26916fa09d4568426984e209bc5774233846627fc13789e0846709d413889d6841f071c0e489de840b13845c841fb848a0ffc01a831f0332065c27483b30a4a16220fcc0d9024e045a0eac4e1039f136c56c407985f2221c0da804900f2070619680468377136459840ef81ae03bc078821907820a920d0c4f704d1062e06b805b06d230aa0adc3990742056a008c01108f1062600884f082ff004420c417d8022062a0bdc0110a3905e6008828882df00441b9416d80220b6a0b4c01103f10556008820e824300440b440fb80220a32076c01102d903960088482817700443d1409f80221ef204ec0110c610226008844c810b004417b408380220a0201ec43b007901fe015866b125d01ce30f80718d2a2082037c36901d901b62a183b680d30d9c352403b87ee00d2008c069002200ec26684c500fe0d8a01dc4590076251c0be817b01b603c41e98c6680771314266801108d600ec034c35d002100ee476806f11b201b44808069007609b4229817f02f205ec17684c502fa011402184e700e21e0c3ad87dd10e20e540fd80bb0c8630dc2b8891b10ea015c2ef85471272034421c829904660482038c06d1202114c0a9891a80df01b40348901007609b4229817f02f2246c1c2815300621d6a036c069007609b41d38453010a132c25f817902fa05544a1840307c61f0c43780fb01ca24e2034c2fb00d201b4480816f17e101b6032845302fe05e417682e51126306446c8031123624e413b815304de1d5a034c0110676317c032845301a2318404181c100d22404014861f0d0216cc0dd406980ca3192008c17f02f601a4008858f05da0b9403684310add01b6034893900da007400b892d18322362036c06900da246c137838480db01a4008827d00e2114c033815508aa2fcc0ab894306ca10c416a894680230044034806d11da24e40bf817902f60bb4172806f123609dc13786590fdd01be03482d080d701cc09c406980d2008400f801b00d601b447488d50022221a036c17f02f60222035c07103aa01a400f8021040a23a4034801f05e20bb417a82e5040a02741ea406988a60bb417a82e50b4201b4034806f009e00a462d80cd02a61864035822f03a6027c13b803b08620c641ea81cf0311027e0ea807080df01b403885a108a60bc417682f505ca01bc47d806702aa11540298157123e0d9415a86870ee101be03885a108a601bc03381d5120a023447f406f80da014422980cd00e2168427b817f02fa055c1a2836500de24140aa8955005a003435b831306460c9446e81af009501be2d08453011a01bc0aa88fe80df114c046806f07c624ea037c5a100e213dc1a38431068a0d94036805108a603340bf81790d0a240c1d780e30d96009433e809f11b630640ed8931038e2182036c0710b4201b447381a108a60bc417682f505ca017403788e300ce055422a815711de0d94343877c80df068404282cf08621632036c07f0b4101ae036817f02f205ec03787d500d61d62037c17f02f205ec039806f0e9d16860088961185a24d22b9c4410a41148e1f180e288ab019c632406d82fe05e40bd88370f9201b43aa42d18396252213ec453019a246a13cc61f17d906861028453019a239a04ec0a50ef901c62d385a3013a0bf42d082ed05ca09e413e8071040a) (ReplayFast.packedGroup 6 0x12e40ad418d86ee13d407d808f07ae04b407d83a700ee0ddc27a82fb031a0d0418e808f073e13741b184b9080e184c0dec4d917bd063607d83a700ee063422b8497011d063607d83a700ee0ddc27a82fb0972023c20384dd0c262ae40468b8082831384543412d81aa09d437486830d96178433e85e50a5d03ee09680fb06ee0c7403284f50282139c0c6829f03ad0506047837709ea0bec293814102f505960108566825b04b40b2857e82f701dc1bb84f50a56149c10382f482cb05941bb8035063a0fb40de820e82cb05340fa842d09c2137426c817d167904b60bd816503ea0ddc096831d037b12f403b837709ea0e842958527006a0fdc17a412d837a04b4195820e825b0ddc04084f514d601dc552814d09320ee41a0842d07e60fb4603827f03ee2a840428a9d0b9211fc23e885b101e04b4464420f88960b1a0dec377063905961bb84f502ca0d0403b8345011e125c229847108ea01940a68b9b140a2b5c0e580f50432090c5a94165869601dc1bb849901f604840268b9b14a62e8c5028ad7039609d40de86810c76059462489a283eb0ddc27a831d011e0fcc1d882e1068105ee0bd807706ee13d40fa8345068201942258445063a023c21083f702b60e841a341f5811e0ddc18e83f307da05541bb814d073e0b841b1847f03e907de206827504e22b3a0fac0f901e203d4624807c82f701dc0a6837709322e6c0fa817b18ee0134032831d011e0e7c1eb8ad714a62e8c1b18a0502a600a413a847f08ee072c0de867b0f56322408f80f082f705ec0facb9b00ee0ddc27a8499068a0d04026806508622b5c5298ba3140a03340a982750396314a03bc14d00ed06c626c84d709b62c420adc08506c6125c1a0414f89c2282a0a6c00f01f501de1bb84f505f601dc1a0844f08920c740478421010a0e842d18526827f04fc00e8017131504fe4f2801912dd01de2cb80768253016402e8a3081e7016402e8a2e81db008400d899080fb098c094407780ee07d403e8377011e053c16c837f054101de0fa834b00fa0ddc27a849905f603ec01a83f102b60484076804d029e11fc23e80f1078a043403b82610b7d01de0788263063a00d4086811f064602042fa80770452075c0d8808280ef086403b822315ea262c58689e5157a28e4069842f0c7101de03b84e101e61bb40a6813f0336065a0a6c20f13aa2aec4318986827f0b4406a813f0d02021c4c988a912d9021e0118086827f13742878023132d03ce25f8a37048628ba03bc2d10dda01da03ec37700fa0ba426280f301ea07dc14d82a7029a04fc18e80ed073e16fc2f9808482b70c7401a83fd05b504fe1bb81f709ea0d04227831d011e02141d0832902b614ac2938c4704ba16dc09f819680fb01f4262c377106a05b427a82fb029e13141a084710f6d10be0e581c913c9053e18e839f029d10461bb84f506e210bc0a7c47706c501f61bb84f501e603d40fb816d029e01f423f83408447136c4d28ba714aa2b6428d8b5480ef01dc5108a1d13d627e411189dc80ef13845988a3f00ee2642198c32b0109081e27a8565011d075e19881d7040e14aa1d9c14304be0ecc18f413f859a182c0f785b9093603640c984d5027e0bf420881150dce04722d1c5b709a9158e29d85d90ac5146e00c8023047513ae57c8ac1164a023453d43cb87ae133a1ddc05b0c3d0626137850f10f1048e2a083bb077e0bf43098317024616641e5851b03120cbc27545818b0230ec01a45a180560db436983aa857f0da4003425381ae0f84129413782e205cc09b4277857e07c413b42c185f20b022cbc2fb02bd16561b581e31109127606681e30756127433d458f814a2bea2c6c4d914fd162626e8b348b0f06ec585457b8c1e2c4a2bcc27508c115de06c8a768abb0184065843b0aba15c63408695080620ac11c45618c8222722afc057005221fa149cc070526129c01a44b389662ddc2208b6a896710f421f8b708957078c25544b1805228d2255c0290abd11be00c8984887300744e5427b84f616d2215c7330471109e33e83aa8807018425542c9896213aa163c4450109048e2cc83170b0e0b24091410f858e043a1d1c24502390a26029828885d710ac175429981ae0a621c5c0d118e50e0e06685a486770344237417f81a605fa06fc05f01bd0aee02c838a85230bec14841638576058a18bc5390aed0c562a1833a84ab036c12a42d180420b4204fc0dd013d0c461c1831c85c3109c17042ef81a610e2151c5990a721584151859484230184362417f84de084201cc0a50072073c2bd403980721b4401380cb19010426201817e820f0e8c06140a789b6295204ac00f03de029a01cc039003202942bd40398d921eac065802707c62fac04a857105de00e40838151062e0db41b2801900060294084831102fa28e2188c00f014e076c365867d04de06fa084c019014a05f457a4095862a00643648beb004e0f8c3d5863d0196003c0be8579012a06641188109021600e40a88153062212cc51b40958032000c0ed81ef012a28da2bcc31500061b4434b86cb0cfa15e204ac1530062025218ac6c907c6006400186d10d2e1b2c33e8013019605f455d83151596057456682710dde08e22bdc17d157915c600c8570862b1eac5f58027062a08dc01c81088ae302940be8b0e897f12fc0e381c91399128624f84a10a5d)) (q (ReplayFast.packedGroup 6 0x1c6a084c3b1021105c60b883c683d3034c27d41df80ba15ba0c9c01b041905ee1e683ed02f503a610f80e8822f1b6435240f789be2ed2075c4db175503a634a821280f70184199825700f60fe401a836501e209fc135817f020a03741fc83cd09a20a9c18f84e701d207b416a816b0bf630840c9852881d30fe413780d301ba225401a811305ee308408b829b046203ac07486ab030603da0bfc0d302e71a9444f86bd026b076c606842a820b2c5426c8b40818f1dcc5204091961e1184589407b84ae03c414980d304fe01ec0488a8714520bd41358023035e2602048c0d30122292417a826b004a06bc4b8409184de034c0308333005214c42b985210702054c2b786c107b6080c0f48371018e1d5c0488b4117ee2c5203dc29300f60b5c06982f504d606bc23f407b84fe01ec13084b080f709bc069806100520eec0a986110ade1a5409a87ab03b6077c0ee882102e606540cc8231070605fc08283d70826086c18f807b09d22162130c4a505d209ac0d78260897300a42a744b58b3a1ec40d681968963138452c447f89c21e144c242d789c22a92109c0cf0426137c27082371765095e12b83f908fe0b5c13e447f84ae0fe416b829084af095c51b8a75160a129455d425781e2095c101847e84af12c40308a2b149e11dc12b844104ea186436080df0a122932258c51d0446129613a857288ff11fc4b98029130511fe0118025145506a60d482c50f660e1a1a5c8a914fd0d1e02f80d508fd096621e805f04de096436f84b505dd02be06880ae851f17c418b425589c20d1a0bdc3f3051d02fe270834a808b090c2a1825502f602fc19780448423018c60a416f8c3e13ea05dc211017605ba251c18701e1126e26d84e11749081626d8204893313845ab429189be0a4224bc4db09be2f62240c3670c6511fe00686c10c6511f61b382e088ef034c0668a2a88eb13845ca447196ae13645bc42dd89be2a82121c54305b9061e0c281870485115e2af8c3d067d114e0db8b60833f19f40cf43e784620f9a227c4e1014d112610c80f4888f13845c2444589be2e9a221c4df172910be183801f157910b606b80d114e9108e26e8b428843138452541a7834e31e2107c059041d10462c68a76881b019c60a440782662c1a202cb07011a29e21ffc78b14810ff651c801f13910fc6589801f13e10f9651d807714850f564f3807713d90f3e00b89f0878b0f5c0a881f8877b136452043b989ae2c6a1d4c4e10743136c5cd439f89c2136c54e439789c2136c5aa40f581aa0f041d480f484cb3204132437f89c214021b1c4e106c50dde270835886c7137c5cf435989b62ea21a9c4db13990d2e26d89a4868f137c4d4434589c2137c52b434389be136c5e0434189c20b7e26d8b888587008422141a78bfe0b7c161835880db069c204806c86632ffc2e1417b81ba05ea191c62f05da0f5c27842e9819e09c400c82e88623009407141e783ce1e1a101c1af070e0cb4624820309dd07f618881fd09ce1bfa185c72918610ba601282e885eb09c4174c061090220ac13c42e3831e06ce16281b3070d0b86336879f0d890b661fd82d885bb111c1e842db835e0f9215ec3370d290ae635f85c2851f0214193816e847f00b429140bd83b602f2003c367000d01be1a7806e83830fe416b416f82de0c7a078c61701e105661eb828e82330fe40ac80dd0779045608a84a30231010608c819b008106d611f8083057a066204dc3e1057101e60da8c4900f20d4c0e0809b01890b662a082fd01ba276412284830b16126c42485b909a9048e17e81230c2616e418b42c7858e2b5216bc53d01ba0ef4300416f82de0c72163c4d915cd0a9e2a083d485432f9c1b3869c853f0f5c314429d848a0b12108c447079d038e108872901c5069e1cb8422818303040d3804285370fe406e83b8852313845ac426794fe138454e4263956a1364551426189c225d20b7c3ed02dd09760e3885e849312942fb407b8c0e087c10e807a845309c4579422389b62df2107c1e304f1081e06e8c2080db022403641cb84620b120aac155143a071c5984155839614b2064c067041e0d0c0aa80c88143019c0508559063907d614e84cb0f3103d616b80f481930284064882d05c6207a0ebc2750b7a314418c41bd96ba178c5ab418d83b60e1a0bdc543010a02241fa83be829b09d406a81bc8243035c39040fb912a0cc418f407d87c6092203bc4f506ee01f4090831d07fe05ec03b803507fa0e8417d8499029a03ec1f88085082214d427184d503da00d41fe83a702d6099c04185450bb6156a096c4d915f903c63cb8ad880fb048403e408f81aa017413c407d81f613d41bb8077031a01f404783d701e203441a0831d073e0d2c1d3849906c612e4203829103ae04b456e84d715b1075e5078a591756072c31c8c49135906f621f868281e32a940968a6a80fb0ddc624807701f60e9c047849708ae11c423a814d06ee03d403e80f0831b06f403b84f506ee03ec1d3808f05ba01340c683d709320bec10384dd03ea038c0eb8341092e101c30984b114e1081e1bb84f50862075c1a041f581ae034453441d7831a0ddc27a80fb074e023c18e839f05f60d8c25c85d5080d06f60c6801f00360c2a096c43f0259063607d8077031a10fc26e81bd06ee13d407d83a7011e0c742188341073e108417d8613080a) (q (ReplayFast.packedGroup 6 0x33c26e84e11656265c11f8b4a80f701ec41180f080f70284044827f00f601740638a8d15262a2454a844104ea188c27081db0a0e29d2063c05d01a609bc141828d00ba034c13782830192031c1938a7a818f031c13540c982822a92063c26f00ba142c2f1817f08820d943118035063a144431684e711990226050807b1046022413181b704cd0286008837903e60fb41f980a109863124064407b82fa036c03d409f83b6227a03dc09300f60a94066809f018e063c2708b4d133208fc59640c789c20bac596409f976e2c4c5cb82e904d606bc4d5407b812601ec13f850b0022068c04f832903da138429e862f07a62c144f181d1076e09d42f1835108e622f204fc1f715ea2d745a881bd13ea11040e385af10fa16d203dc093019a09bc11b82170d2a2ffc02e800b03b600440d1809f09c20cdc1c3898f133601ec4b6409f819a09bc11b82170d2a017400581db0d560e1c09f861f004a262c0e3896e8127150c00880db048605ea048c5e3059d00460be8010810b2c5400f89f280770dbc3d74011802201dc01d402989c203aa010c0d3013d004601d80110042087c24c808508420e9c1bf83a70586032c01484e10705021615385970842021411184e1151207dc0d48b5a810b03e401481e309c227d41478288804300840428093012228a2049c085004213845168091838206c2042c021010a02445878a810382108a048c08500420e9c2458085004200ec00882f9054e165c00a827f009a031c048809314ce09dc565409381a609cc0f183ab00161a04118819910860b2c1668207139e2a1422d85e301261182048ca7703ee02041b28090818f2a1c58a81c1090d0216010803b010a031c06e844c818f165c2708a9f15b628240e0800917590216010803b0022021427083a70991021617c82a70b2e0054026808509c2031a049c09310b9031e0fb80c715462b7c50681c100122eca063c0c714d606a61168080818f034c23081e906ca115404081a9130902162708aa515c2283c0e080091769008601080c709c2029c010c03b002200841b88085161e036c18682a70b2e2d141ea801f073902161c480db0052033c17c82a70b2e0054042830704e2007c10740858052033c1398145010a0fc21c4c0db054e2c4c0fb808515790dc6008803b06e213841c4439d819e09c402c80728713036c06782f9054e165c00a8baf03ee28240268237038e1aaa1b8c4e1002200ec06d8370870707dc10743718052033c17c82a70b2e00540fb804d041e033c00e81e3001608dc506402181b6008204fc26f041d008617c82a7002a01340108b47169a027c5664021819e0dc45d88be315e60084137807286e313845db81f7010a2b82194c64916a100ee01d811900760812039c02900e50c9e27082d7953207042214277810209c4116c36508c10516138820e82332c2408bc4d9164d02762348a03003a2c22008c0db0021022654c84d9155501261378af88023012411a803b0022113c51e401181e2150c1e683f307da0f5c08c803b013a0e0c044823106ca0664421831d04ee0b341938010813b2a642708a7a81130e0c415863e8023027404480110b7d0126153854300920fe41e64049807608d402480f10352063c116810b17262e5c04fc26f010b08dc24e404994a2008451e404795460084542403b8226036c01d80490486150c1e683ed07e60214194831d073a06bc023403b82fa012401d835901e2042c0a2809f01b609bc2a183cd07da090c1f980850fd2045a116c46f0e81045e20a8327096a0c743178365086218742ca8153153d0126024811381b60a9a024c17d022601241fc824c8217042c010801b1311044e199803b009203c41fc8005031e07dc0858035022607041b2820701ee08c408b410b95ea00644ce404986e201241b8810b01b608b416b437184060dc21c0c3fd004210e21b8c10b00760d661ac8971004225d21acc019003628e21a2c345003200744b4434592e2005c4e4410b82fa00ec085834514ea0084544434589461d0417bc0f105d706bc13542dd8aa22c4a149c27305b9042e01d810b05262bd400c820313390a4e010801b04062622085c03b05d6042c149823706b22c4a149c00301e207dc0a9854905dd042e01d800502162c4c5db8bb304e2303c34a866101e2110418c410b846e00ec002800101e209fc14981f702a62084423868f0b020ecc3d5885d10b215ac08542eb8076080c0c742dd88820bba16bc2d714aa135c52b42d789b2171216ac3770af50b4627c84d480ab01544e4429b889e031a13ec27d09c20b7213eca8309ba29da0f6c29104f906c61a283fe82d706c40b58445161905ae26e84e11679044e08984a703da05aa147ca89019a2b3a130cbaf09b22f6a11fc02505e903de07b8b14807705f401d407986ca1a92024c04900f101ee1a880de80f30be403c8014807701ec11f803b01fa032c153825789b206dc5ad423f807603f404f8a8f019a03c207ec0d301e100ee01d80fd043f1dec57e40fd89b609b401dc09f0076104401d809f073d00ee1018061007612e430d8c0d01e209bc45381de8077018419982f909b603c4137803b00520e04270823b174a1be45d3403b840625dc3bf802501fa1a5452f88210fd229841fb803b112a0a3c1c441238246120a068c0d1047d084e25d82ea827f0b4409f420d85fa) (ReplayFast.packedGroup 6 0x291c0158144815b09c409640ab8062025e17e840c80ff03e407481cb131e009c1928211147a0db402c81e300fe0aec21b835f0d620f7c33e86c7012e06fc28c80ab015a04c414282af092a058433780e1039908460e5803105fa2be4108898f004e27a402980f104de034c0ef861f04ed072e07481cb006107d617e8428839722d415e88b50b2e0a0c17e801503ea072c299824305d2262451b832506da24dc1d542e981a60702121c283060e261c51780ab06da078c2b083aa83eb13dc2a18451099e090c31783f507f607d2146c36d08c1070614181c08493187c13041cb93362c140138325159a034c1ab83d705da121a074c031161203a453b82fd15ea22bc0338abd095a28e20dec5a1033a040c00540e9837a165c4f2805315ea072c45a8a39157a078c137800b01d2168211ac3d70b4106f60de81d98b2e04fa0dec03115ea06f402e8abc837b06f40e5c0d3157906f64c580270c3e1a041248235162900c62a380310b0d00fe35c8828806300fc01881bd0396018426c82ab14fd072e1b38a7715ea00b41f1833f067a1acc1e081cb03b106f6018803f05d206f42758597045a0c0c09641bd961229dc55e828d03790c4e162825f078500fe01f8586860b2ce4100c271036506061f3813a807f00fc14e8030807f00fc030836700620cdc078818109fe2c0a021c127058a06bc1c382410402010a114c05900a62722054c02b06da19b201fc337007e028457c80f104de06cc018403f806202a40968031053a00c419b80a9007e00ac45a8a4707c21374114835b14890c0e0d984dd04de14cc564835b159900fe2cb822d007e007c45a89d5139209bc1b683ab0cf60c1444d403f853a00fa116c05d045902a619b8af5157a09bc0548001116a28e4111c36d03c606741e285a08153165c4f280a9005606f645a8a38815309bc02e86190cfa08ec586403f89ba0c4c00686b707c20e3418186468063151c018803f01520184076c2e90326264415589808153081c0308b0b14ee0f8c5fc843d157900fe018803f01e2063c0308367015226444c4843d030209bc4cc841b110902a61b3802703260d1c0698afa81470d9c020c06110620bfc178403f806201841b38b0b1316009c078843d068e2fe401f815115ea09bc30e403f87ae0e8c1564031808200c401f8b25131e028453d801b064d00fe1038223132203b453e8ac3064a017406681bd1062184451f83650c6e019c57d81df03b6028c0ca80a9007d088e45a822300361d041ac828d130d088e079835d01aa088c19d828d06e30c944b8435d930e299c193c325067500c65848b0b116a00c2020c32716122c944c780f10142009c00d832501aa0d5c30883d707c218dc0208b2c864f22d414180f306360c9c4c88a3f01da2b0c192836d03c624bc21b81bd0d6204c4213432786360a0c19b8327131225c44c3826f06da00841d5830507090cde06a8790864f0c9400d80f30c2220c41ab863706da0f5c1f08041148d0c6e141898b14722af457a803783c60db4010826f075619ec5f5863d006d0106122804108490c4e30c867d169209241ad8b4c84471d044c08a29064a088a018c98b147229dc1b6805900610ba62168afb019e29f216bc67d04910b1e138809085871cd458542bd80b20ef215cc99b12e205144c441c1838226244f18a37064a014c1b68830838307041b68059028a20c4192899a838329240e089c90d02014c12442ad96160f8458942a789ba262a03ec43d00f90a961fd8482852709d415c428f879e2662018c03104b50a361b681e308ad00c6013836d03c600c419f8c3d012d00de189803711390a26015802d14510a0e015802712e109de0ed86950a2d09ae02989e884cf09bc21e888484c709bc07842618d0209261388135037d08fe4f9896d13aa009c069805d03be04d609a861a8477014c23341c1939207044b8422d80a62752114ca2f149206a40a6422386da016403f4207804e00b44c041d186da15e20e0c05308d506f61b68057106106a652485e3148d06960e387ac8323035c13985ce81c7016c01180e282ff03040bdc23d01e105660f18023051105065ff81e8822710ec07140f7849a0b142be82da81d308c40ac40c180220304008857e81830e84585408182e204ea038c35d0182020a008c07107f200440f9817d01d2020407b84dd09c22caa07bc08100e203e416b8b088127017c1494081810201c40e0817d0c8a05f403883f9006a03c41b281c101261374270817f169502060be808081d30704038408180e207040f68071010203c41b281c1012605fc07b4071822601c2064c4dd09c227ba063c27104de29ca05dc62d049200d2050c06100ba0b1a03dc5e3184901c600881fd00f611c403d8071153e02845568061063629bc1378283032101c603d80bb055a12d416d80cf014203240c78071179e2bc45f089c500c209bc012828304762d12038c2ad096a0b6c05080c7019e0b1c4db826f00ba0cdc03840c7855a12d416d80cf00c205044118227137e2f6459d833701d102ee050807b002203240638261019e08dc05d8141058e2f444db805d057a08e20a0c18f019e05042708b47047e26520a0c061034a0a0c1358228818f0b6c1c382c50b36031a05dc01101b602ea064c0cf17262ebc56d806104de09ac1418821035e2c3c34a877f134d031e0f582468113)))) (q (q (ReplayFast.packedGroup 6 0x9c411c86950d222ffc6028509163504860a08068822f017c5ff86cf0a1e1244352409f813e0492076c9e301da273a07cc0af019e29d2079cb05165e2a1c076c3e30de903a60f48bff0d9e18cc3568187061e143a070c02702dd034657c8b2f165a0f8411240cf887608e417a824b0d2a0c3c19840cd96fe2a541b3825a818f2bbc5be8a251386017406340c980a61a62042c02d010a126a063c46b03d1021627084db072e0ddc54e8085175502f616281af070e0c4c12f832f09d902e6030826a816f142436540ad88760c42055cb21036e2c6a054c2db049a0d6c0a182c4814700ec04ec16d04260cac1644099939e07ec4f8408f9472291c04681fb1451021e4cc81fb1301016e340828680ab029457a40498876038a022cb1715f228f45978203028a008c4c7404380b6015201fc325010d00c606b80308073005c4f44031887e09cc2a6402d8002036c016400b846e0fa4005402d800200e4000802d0b1e2bd2016c0010062004c065803f014a010c1e480f9005a1644592836700c203b4561826f086628fc0dc8b31069e0bc444480bd02c9010e05280cb166e0f2411b83e915860174022403f800200c40098b0b007e164458483670aee02e455e403f807e000c00080cb055a2c4c0218237157a0116137800b859e0e54289800a808715dc000403f961600040188013007e010c2ab84f716120d9c030825a8087004c53b8557024a2c3427b81db09fa2c2201fc2ad16162af402e803f16120d9c21e8120807f0ab400080cb157a01741378b0b006213dc01f80270366262a01fc0cb001e0992018c00101b600040188039961e02945994031800200c405281ba80632c2c58a800101962bd401880030402262c06c8a77157a0f8c01c86e88063000458a8af504e22c2c0188abd00ba10fc0688a77048a04940ed808f058a1412018c031014a2ce459b8afb04e2122c01bc3e9012100c65858b15055a2c4c2f1814d157900062a38031006e010c02280010132012405181e300c20d9c04e80f102a6157c21b863d060200fa051ca75019203c204ec28900c20d9c17080b7051202aa024caf500921e4c1eb85ed0d620ed45864099851201845148a37019e11f40668358808b00040218289006e00c4022809900c202a204cc36700c202640f1809d04e2100c44482ff0cf62fac1d2409d813a2a1a04cc1e314ee2bd458a80c704e206f2022c28900c228e45148a49146e033c13882e30145010e0188037000203e4022809900c20ef4015804301590326024826f046a1e4a056c18f015902662cf806106ce0e9c57a8a390056078c024879307ae16845fc879517ce0a84158826f08c61ac41908098809310c41318594808b00c401b800100860a0c1b383330636063c078812d05b201fc0984001806e00c4022804901920bf45f8806101c203a4000806108fa00b44e7835110521b04312838703b60d2a074c0e100c22bd4066c4ff01e1032617e8bf100c20d9c06680e101d20006000801f06460322074c061008200b453a8201150d038607880b701a629d2066c06115ea2c5406382008093081c03082fd008e02b402440c794ee033c57a4049840e018417e80470646081c0248333011309f404481ec809329dc57a8b15019e0bd2023cbf1027d01160188047008a00c40238037066603c41b382d905d62c1403f8b02808f011c01b8049006102b60788367015a034c170404981e2018402480ad9312009c054c32303d9012603080d309b2064c4c94047806e00c402482fd002a018c09f8045008d01fe2f184410525012601b806100622bd402480f101a613fa024caf500c20d9c4c58027008e03f4170404795ea0d9c1998b1501e20b643518b12806f03a408b804901d200c401b88b5003e011c1d78169085e0e044f184ad139d011e45a81d9000a000c00082fd00fe0db40f18047013a14cc2d0819d0866040c0058aba813b2b342568b04808f2a1c53a8a67018e07442d0827d008e0f5c091407f82be0e0201bc0490062027401b828901e601fc09684cf07ae02ac05b80a9146e28bc0c681de815729d45338021145101fe079853300fe02dc0c6827880ff29d45338a2901a6051201bc049013a0a24074803101e601fc01b80b7015601940e084cf07ae02a41b88356815700dc05b828902d202ac21880ac816f03340678aba815b04b429980f30572187c30c820f064a1a541178a37145e0d5c2548238815705a409685330512120c1eb85a10c2a11dc05640378512260453a8a67006e28a203fc09d006203a40248289061a04c403f8065015604b427b854308a20c54267841f07a2102425e849f02b501fe0b4812d0a660a3403f8a36815b0ae419282bd06ad02ae05580ad01c2033c58140ad815a0fa41638a3681572a140568a28813b07d4018408587d20b1a03fc2070bc60274218807f09a214f40428348813b131c2d78a670e4a034c640408586ca02dc13e407f877e0f5c048858c809303a401882fd00fe000400d8085131e02745f880f1147a0124111408580620bf4214801f031e165c1c089e313aa058413789f1051a16841e5808480ff02ac021807e815702ac57c80ab00620bf403f8bf113d203c4069826f00a606ca055c07f0156010a0b0c12707f60a940fc844b050104c65818acb0042291a096cb05159a29240158020815b02b414640e19606) (ReplayFast.packedGroup 6 0x3c40508188802b07bc1c38c330462035c023815d002a025402680270c3603c46068bf4812b263c22e8825132501e61ad836280130d6c0b54007800e002403c83a901272bec0808b0a80f300241d48007012601fc03c80f08127002405c40798012001c0658b39015a2bec5928c33046208e4049869502a22ffc03c809480130024003809f014a123406580d9015e080c07880a1016a2a245a8810b0622267205ac1e9047a26843bf8a98815f02945848af50aba2c5204fc007001207cc1eb80a5006202d41cb812d039d00c605280e6801300c400380a50196003c04580b700122e344a28b4f05ca2e1421d806101e207a412c80c90cc22ffc367813b027230142e186ad0113123c159846d071e0222004c007014a03c4257812b04fe07dc04f850b03de30cc458823100122d445ae813d13ea14341f180af0e4e21dc085400980ba03a40048b98813f02940668b5116ae2d740a98367013e0532066c05d014a07a407486cf17ca0f8c25b40b78062001c052800f16122bd45838b15005a30cc118825904960f8c1f540898206103c0b840318112001c05b8397014a0b7c03f80a509b62b645d2803101922ea41e084df02862e9a064c5eb03d102de0448007016b02940754089800e018c03fc1ef18660df427a8537184e043a031c0a5019d001e00380c1000e22d4078806300fe0224619823100ba02d411880b713f2093c50e40b78462136c5b980d304b902d65118b77038e1e9203fc07f0113138407a407f89c201fc02e8b870112285c4fc8121143d022613a80c90d022ffc05a80d308d606cc04440b596ea01a45b54089936601a44de407f977e288c5eb8bc916ee0d9c13780b506a22e8a031c007116a03c409580ad164a08846198231167209d402f8afb04fe034c3a686ab17e2055201ec05d01a618842054007800e138403181fd116a068c00380f100ba0884095820304fe04fc07c807f03f600f4044407f81e214cc03f4063800e138445a80cd01e2035461982310442018c5918123162d018e45a8221019a30cc11880f104fe04ac00380f3016e31fc299806301d902de07880d1016e1a545ff81170612037a05bc05f01aa14cc11c80b7160503ce5828b2f01e61bd463f8484819b001c270802d0265018e031874d0029024613880c880f70324340867f08d61b544d386af1355001e0488007116a01ec0788203034603345a889f5038e09ea066c0f100ba09cc21f80d5034604b411e81e907ae198409d81511406052c098407b81d60242003c0cd012222d409580f5000e22d4078805d087e30cc11881ef0a1609fc13a88b100122d445a7813d13e9002613a843f01aa022c0f482ef0d56097433086cf056e07140e181390dee07942368146800f024445a80f5019a03c4004800716a22d3c09e89fb06ce0a5c44f841b13a1001e13a843f01aa04740038b6716c627dc03d887d0191001e09e89fb000e27f209ec275003a032408b8680823b2d7c5b7854d16d9002613a843f01aa10640f4866117fe1b3c09d8139026e1ba437b815108da0f5c08e83a3027a03a435280df071e0024500413d81aa10fc13a813b027a0f8c081825d142104f606a89d30892050208ec1e90d9e1ba437b840f01aa09d421f8661027211b409e813b091e054409b8bff0116056c07486a501be0e3c0048b8b11e2284c019838b05a605c2004c40f07ae123c0a8825d001208c40818355023a24420adc15b1422067c064415b87ae0f8c1f08aaf1432052e08e823104b9033604888b501ea18d40668c3301e208c45ae80d504de085c348867d04de032450d80e9142903d613f812b00c600540fb848d0e9903360788635029603d42598b6916e227fc5bf801d038e0d9c066841b0aa503d606a863504de07a45ff815b028208640d980f4829703c40a58b6916e22e0c1288b7e829703c406a863504de07a45ff815b0282086407a863501e2035427f40f58d9e198406a814b17ca03d41d6415b944e286c2408a148297035421e864d143611ac4dc405380a6188406440918122068c45a812b044209fc0fe80f1040608b407c853300fe07ec584823d13c6262400b808880ff03e405d88cb029608f4581807f15fd052e59685e3165103e6582823d165d039e57a8abd025a2c52048c27f0122018c55e81f7116a0054257812b0e9902460ad80910372033c6198c7f01ce08c411080ed81e20cdc299822d02be048c07c80ed002e195c0a583e314ea06cc4c0415f962e2be41c88a7a819f00b4583409184fe056c19b8533045a22d40958221012230cc078823101a2048c05b8b030dea0bbc06783d702a20a3c0fc839a816f0f84356871d016e052a091c12315ed052e37a8afc81a3034458b4091805a2bdc58e8b210bc6226404888cb07ae052c2fc82410239056e5828b23159a00b461988b5165e1bd407983e1048a2d3205cc3a9015b00b458c4089885a29d44c48af9017202b201ec0d70172056c17a803d12da00944e7403d86a2022414f803c82b729ec4c787e5004a0b5a098ca99140604c44d0415396ba2a2414b8b50829b2d745ad800716a10246285802d16462c8453c873f012104260a18109062d050e0dc81e70f8a0a8c041407f888209d42f1807f0c460d9428881db063a233c27381948283014c0d2413180a6071c20e412d8dd2089436582310cfa17940cc412380c2)) (q (ReplayFast.packedGroup 6 0x2ce406b80170046187c34081e311522d02012c43b17fe1b3c1858338803303e4078400786820e5c0608019000e13840bf8a50800f035c00c8029003a001c1ac84e1025200744ba8025073228b2012c0250efe0982003c01d007601dc06b834501860d4c13881c704ba0244003814104621a0433f821b043a06640ff88430c761b540f881d3055204bc16682cb00ea15b441988ad0eba03fc0b1867105e600bc05886a08053006400784b080330304007802900b2035c01980190046115413040338066080c270817b134100ce007803309c201dc00880470072035c5ce403984e2007403b8059007208c40cc81db037e1a0422a89a6808f01dc5d8403984e2016410b86ab0d2a072422a89be806713840198011075100ce0148271075619fc606867b0cca1a0400e803b03c601dc02c80d7042a085c22a8c0f043608741188199032e07fc42181f1035a0824154812f059a00cc4d485990a7206d2019c9ab0bc6136c28a811b0ec1008606b8273087e1ba40c08216803b004407b824d035e0b1419684350222043402584ef0b2e0312009c1010b2d003e007821f072e003e00784070682003e010800f002600cc0604013801e030426d8012801f0dcc0d8801109ee003c0bc836500ee040400e8027961e036453b84ab1579007627b800f02f20dbc03b809d00220dcc08080cb004e02a400e402780ee137c0138bac8043008414d4037897228a2010c0c1006e00840bd8118804300dc101802100720be437c849a8073137c270817f1729008605f8019004600840784037806e00e40088b0b06e6162201cc037002201e201bc037015201dc1ad854b0b2e04fc01c804709ba2af2023c02100460a9a01cc9970046008456440378152035c03b84f7003a137c01b8065014605e201bc35b00ee125c013c159029d00761ad8254802b00e44c7400b824e06ac0384007803a014a000c001000e05ac1e981428003001c06d800b000e0044000802716ce114c00a40278016000400a8257000e000400a826d00c500060058015000200dc00380110155000600380150fd2002c17b800b01e2017c00080d3017e00640704015804e00541cb4027843e005600380db004e005401bc00700220d02013c00b00c200dc619823103de00541c380f101a609bc12786ab09c2060c0c2876d004e269201bc00700160ccc27c820d002a00441a1800b0666001c078805f01a609bc0d9801503d22ffc27c82fd17e20bf426d84d5018e14f40348496802b001c06d816b00160ccc00380f104de0bf429e84d509f230cc118800701e2034c10b869500be07bc1c380110d5600545918441024500565ff8661000e03c4069805f05fa2fc43178047020a10c411f806b01bd002e005801509be313200ac015000e004426f802d0771002e005803708ea2caa01bc0070022019c00a88b501ba00dc2a184f708a2055c1a48c7d06f601b426081a6806f001c45a80dd0022005403d82910022136c5ef8bd917822f741348037156501ee0168b1e801701ec005835b040901ee005835b000e004458b80638fd200b2005c00b00c6005410240638016046400ac07f1169002e00584e100160054003853d05fa0b4200ac007002a0e1c16280bd03d6025c1234015800e004400a80dd010a0d0200ac00705fa2fc4008862f086207dc26d8341072e07540758a0701a6017403d400b800e00440168406800f002c00380c080270294031400780261384005800703420054031cb9102f62d5200ac4db0027002c00381a1002600545934033814a00cc584401389b2004c005803382f62bd2009c00b000e06840098b090106164a009c0130752161c009c00b002600cc0bf83968067004c003800b03420812009c0070016068408c8013002b05ec57e4013800e002c0d08119036e0b52005c0330a3e0054019800b0026001c17383628027001c009815d00fe02dc592400b806600540568525016a018c04484db04de01740658bd517a6002c2444089800e133424981b708f5018e1b1835b000d00ce00a8033000e0b9c0b540338066005405280cb001e022c0318095013e25145c2806101e209bc21e825903d219845ff86cf027204ec14a86330d5a02241d6409f812a005403180f109b6017413781e901420fbc04f81af136902560048006802b025400a83a8812b02540038015116a02e4057816a81732c9400380b7966e209459840b586c6020c00340958172005600a88b5000e025419481ed015e0e5c57e8825160502be29d84f30dfe30cc0f781b918fe0cd42f7820b021217642dd4095802a00ce1cb802d15ed005600a88b5000e03c401980af012a017c21e80d704de07a437a866117fe0f5c09d8151074602d45c4808d154d02d612785030569025658d86f507ae101458383a3069e054414c4033815e02ac02f843d01ae022c13781e9016a059c3308bff0d9e023409c813b052a140c35683ad08da123c1a68957081e05c41698032810706e40f387c50b32025404140b5971206dc5c540af888e2c5a050c05f01d1027e00c80270a1d02561158562802b22d400a80f1014203a41024015805a07bc00384f30dfe22d40f3801509a602540dc8c7f066a17bc272858309420b0420f80e502d5025600388b5005a07bc1c3850b012a063c16e8b09044e2c3204ac007116a00b40f78387012a009c619823101ae) (q (ReplayFast.packedGroup 5 0x44004802900062c5413881b3027e0e6453b8175157900a6015802780262c52004c007002200b43f480110012009c5858b2500520bdc0c74029804e001c0088009164a2c2c01580f1190a1b040378b30804f002401380290017063c00f82c50462001c00880f100160a7401784ea8017002c017c3690dbd002e05284eb165a27a4093800b07c20524077402981e2009c06b800700220024015802d011a321436880290a7e17bc0178599062e16141eb82450d5a29ea017c0250b2500a606b84170d2a00a4162823117e900a60158c850d6e035c0128b2d0136263a013c0070022002458480f106d2035c015843d08b22c4c133807d03b6049453b402586d200ac020402386d205cc078401d80262cba00bc26f007a085410b828b002e27cc11d8b4080230e5c25180108037001400181b28033036c2cb401189c2029c0088396802f015c21f85bd0dd204dc2d781dd02ed0046003801101e1005617d88f28023034c20b81e8801f0da43524007802a001c0088af7001e2c8c51d8abf01a609cc02b81b2802b001c0088af7157e034c0078b23131a1e6c51d801300362c1a009c27100b200ca008c013000e004457d800f160a005457c843b146e080c4c483370216038a00ac01d000e004c0078b05146e262400a89e3002e008c03b8aff00222bec55d80570a1e016a00ac01115f601542cb40138406001c00a80c101e2004c11e8a3c8027001c00a80f100ba004c06080d7047a263c5848023031e092200ac015000e003c00c8065002211e451c40198022019403b859708f2024c01387290061004e00a8011000e003c59c80190022004c58a40158406001c014802f00ee030406b8039006e00d40018025002900d601180d7009200d44f4402f805e035c0604037806e28f201cc98f006f010c012c0250ae100d60278248806704d413c402f8052001c007802f00662ca400a80448067003c0038029045200cc13f8011006e23f451f83e5139228bc138812d087e0f5c01a831f06ea041c51c808f011a15a42f186230d5e0f641ee80bb0ec2078439180fb0166198422f8080806f001c0148229006600440118037166627b4563801700a209bc1c9865f181a305c5408361004100de0038029045200cc011813f028900ce008899112e226544c3826f087e078c31181d7010d00be0608043004a1c8c34a843b01e209cc2aa85af042e08c40cc81db005e00cc52183450352044c0fd80368067198c0788273018210ec2ba8319002e02640c889ec805f25c44ca836b002226444b88995130e10fc139889708ca021a014c011000e003c5248b3913e6266c0148b4700ee0062014c04f0022) (ReplayFast.packedGroup 4 0x17d0002004410f801100060ef40088a390007002c00380110012000c00280f104de006c0c74005800a2c540118b08801700440048003000e03c401580d3190a0074360836900820032001c0110016003c0018abd003e00644ea400384de001400181b3003204fa007c007002200b4005800f0a820052007c007002200b40158009001e13d4005820d0c960044004800b000e00ac0698057082e09bc34a8217046206640cb82c50336005c06e8115023e00fc009899a802f09bc02b80d300262a1c0398b4c801f2af40698026801b2c540078b08801700240088029001a000c002818f060a005c014800b0019005e014800d031e0014001801100120c14014800d031e007c0028003001202942cb82330365003601480110012001c00680fd0056009400e400d8052004400680d703750036003801100520024015800d00262ce2006c02d09ea0bec015800d0c2613740098b4a801b00bc052802b005a142c010804d00ca1004006861b0d021a5439186d10cbe004c00b8acc804300b427a802b00b23044200861b0da2094c34a865f150a2d340108aca805f01641554029802200240038b1505862c2c0148003005e2c241b4818b057e10ec1f18b13067229dc09286c103b61894201402f800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21393 : (runProg 6 (evenMask 217) (s21393,get4 s21393 0) p21393).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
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
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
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
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 53] [63] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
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
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h21 h50 h66 h67 h74 h77 h83 h85 h89 h98 h116 h118
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u19 := (R u83 Z936 83)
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
  have u115 := (R u116 (R u113 (R u83 Z2605 83) 113) 116)
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s21393 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5139,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u96 Z1235 96),(R Z6992 u98 98),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2236,Z3264⟩,⟨⟨Z293,Z5346,Z293,Z293⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z7316,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,(R u112 Z2390 112),Z3524⟩,⟨⟨Z530,(R Z6130 u98 98),Z530,Z530⟩,⟨Z1725,(R Z7519 u89 89),Z1725,Z1725⟩,Z2748,Z3831⟩,⟨⟨Z883,Z6765,Z883,Z883⟩,⟨Z2021,(R Z7731 u89 89),Z2021,Z2021⟩,Z3044,Z4931⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5193,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1328 u10 10),Z7019,(R Z1328 u10 10),(R Z1328 u10 10)⟩,(R u112 Z2273 112),Z3326⟩,⟨⟨(R Z348 u67 67),Z5394,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1557 96),(R Z7359 u98 98),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2433 112),Z3614⟩,⟨⟨(R Z588 u10 10),(R Z6322 u77 77),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R (R Z1817 u67 67) u115 115),Z7537,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,Z2822,Z3870⟩,⟨⟨(R u83 Z1017 83),(R Z6840 u98 98),(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨(R u112 Z2073 112),(R Z7752 u98 98),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3108,Z4948⟩⟩,⟨⟨⟨Z165,Z5236,Z165,Z165⟩,⟨(R u83 Z1403 83),(R Z7090 u118 118),(R u83 Z1403 83),(R u83 Z1403 83)⟩,Z2315,Z3388⟩,⟨⟨Z391,Z5733,Z391,Z391⟩,⟨(R u96 Z1601 96),(R Z7403 u77 77),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2477 112),Z3670⟩,⟨⟨Z680,(R Z6522 u89 89),Z680,Z680⟩,⟨Z1918,(R Z7560 u118 118),Z1918,Z1918⟩,(R u113 Z2933 113),Z4060⟩,⟨⟨Z1095,(R Z6875 u118 118),Z1095,Z1095⟩,⟨Z2136,(R Z7788 u118 118),Z2136,Z2136⟩,Z3155,Z5035⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z5270,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u96 Z1450 96),(R Z7165 u118 118),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2349 48),Z3447⟩,⟨⟨(R u74 Z489 74),Z6026,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u96 Z1644 96),(R (R Z7452 u77 77) u98 98),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u50 (R u49 Z2532 49) 50),Z3758⟩,⟨⟨Z747,(R Z6678 u118 118),Z747,Z747⟩,⟨(R Z1974 u118 118),(R (R Z7700 u89 89) u118 118),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R Z2993 u114 114),Z4858⟩,⟨⟨(R u21 Z1163 21),(R Z6945 u77 77),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2203,Z7849,Z2203,Z2203⟩,Z3211,Z5070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5143,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u96 Z1244 96),(R Z6997 u98 98),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2240,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R Z299 u66 66),Z5358,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1523 32),(R (R Z7343 u89 89) u98 98),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u48 Z2404 48),Z3531⟩,⟨⟨Z536,Z6158,Z536,Z536⟩,⟨(R u50 Z1731 50),(R Z7523 u98 98),(R u50 Z1731 50),(R u50 Z1731 50)⟩,Z2754,Z3855⟩,⟨⟨Z920,(R Z6795 u89 89),Z920,Z920⟩,⟨Z2027,(R (R Z7736 u98 98) u118 118),Z2027,Z2027⟩,(R Z3050 u115 115),Z4935⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5198,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u74 Z1350 74),Z7054,(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u112 Z2281 112),Z3333⟩,⟨⟨Z353,Z5455,Z353,Z353⟩,⟨Z1572,Z7368,Z1572,Z1572⟩,(R u112 Z2437 112),Z3618⟩,⟨⟨Z616,(R Z6346 u77 77),Z616,Z616⟩,⟨Z1851,Z7542,Z1851,Z1851⟩,(R Z2835 u115 115),Z3875⟩,⟨⟨(R u116 (R u83 Z1022 83) 116),(R Z6845 u98 98),(R u116 (R u83 Z1022 83) 116),(R u116 (R u83 Z1022 83) 116)⟩,⟨Z2084,(R (R Z7761 u98 98) u118 118),Z2084,Z2084⟩,(R (R Z3127 u53 53) u57 57),Z4967⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5248,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1413,Z7094,Z1413,Z1413⟩,Z2329,Z3397⟩,⟨⟨Z405,Z5745,Z405,Z405⟩,⟨(R u96 Z1605 96),(R Z7408 u77 77),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2482 112),Z3699⟩,⟨⟨(R u74 Z714 74),(R (R Z6550 u98 98) u118 118),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1923,Z7564,Z1923,Z1923⟩,(R u50 Z2957 50),Z4212⟩,⟨⟨(R u21 Z1102 21),Z6887,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R Z2162 u10 10),Z7802,(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3163,Z5058⟩⟩,⟨⟨⟨Z247,Z5275,Z247,Z247⟩,⟨(R u96 Z1457 96),(R (R Z7296 u77 77) u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2359 48),Z3455⟩,⟨⟨(R u74 Z498 74),Z6046,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1648 96),(R Z7467 u77 77),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u116 Z2674 116),Z3762⟩,⟨⟨(R Z773 u77 77),Z6713,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1990,(R Z7704 u89 89),Z1990,Z1990⟩,Z2999,Z4911⟩,⟨⟨(R u83 Z1181 83),Z6951,(R u83 Z1181 83),(R u83 Z1181 83)⟩,Z2209,Z3234,Z5078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5147,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1275 u17 17),Z7001,(R Z1275 u17 17),(R Z1275 u17 17)⟩,(R u48 Z2248 48),(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z310,Z5368,Z310,Z310⟩,⟨(R u32 Z1533 32),(R Z7349 u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u48 Z2409 48),Z3557⟩,⟨⟨Z554,Z6259,Z554,Z554⟩,⟨(R Z1787 u33 33),(R Z7528 u98 98),(R Z1787 u33 33),(R Z1787 u33 33)⟩,Z2797,Z3860⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z6799,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u48 Z2039 48),(R (R Z7743 u98 98) u118 118),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3056,Z4940⟩⟩,⟨⟨⟨Z141,Z5205,Z141,Z141⟩,⟨Z1360,(R (R Z7072 u77 77) u98 98),Z1360,Z1360⟩,Z2295,Z3341⟩,⟨⟨Z365,Z5537,Z365,Z365⟩,⟨(R u32 Z1576 32),(R Z7378 u118 118),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u48 Z2463 48),Z3645⟩,⟨⟨Z630,Z6366,Z630,Z630⟩,⟨(R Z1866 u98 98),(R Z7547 u118 118),(R Z1866 u98 98),(R Z1866 u98 98)⟩,(R Z2865 u52 52),Z3879⟩,⟨⟨(R u116 Z1028 116),Z6855,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z2110,(R Z7765 u98 98),Z2110,Z2110⟩,Z3133,Z4978⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5260,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1426 32),(R Z7129 u98 98),(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2338,Z3433⟩,⟨⟨(R u1 Z421 1),Z5883,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1624,(R (R (R Z7439 u77 77) u89 89) u118 118),Z1624,Z1624⟩,(R u113 Z2515 113),Z3706⟩,⟨⟨Z724,(R Z6558 u98 98),Z724,Z724⟩,⟨Z1931,(R (R Z7689 u89 89) u98 98),Z1931,Z1931⟩,Z2965,Z4757⟩,⟨⟨Z1138,(R Z6921 u89 89),Z1138,Z1138⟩,⟨(R u74 Z2169 74),Z7814,(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3181,Z5062⟩⟩,⟨⟨⟨Z264,Z5303,Z264,Z264⟩,⟨(R u21 Z1484 21),(R Z7304 u77 77),(R u21 Z1484 21),(R u21 Z1484 21)⟩,(R u112 Z2375 112),Z3463⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z6067,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u96 Z1653 96),(R Z7484 u77 77),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u116 (R (R Z2678 u114 114) u115 115) 116),Z3821⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6734,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z2009,(R Z7711 u89 89),Z2009,Z2009⟩,Z3018,Z4923⟩,⟨⟨(R Z1198 u85 85),Z6957,(R Z1198 u85 85),(R Z1198 u85 85)⟩,Z2224,Z3249,Z5097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5183,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1307,Z7014,Z1307,Z1307⟩,(R u48 Z2259 48),Z3321⟩,⟨⟨Z326,Z5376,Z326,Z326⟩,⟨(R u96 Z1547 96),(R Z7354 u98 98),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2429 112),Z3564⟩,⟨⟨(R Z562 u67 67),(R (R Z6306 u77 77) u89 89),(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1796,Z7532,Z1796,Z1796⟩,(R (R Z2813 u51 51) u53 53),Z3864⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z6804,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨(R u112 Z2061 112),(R Z7747 u98 98),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u116 Z3080 116),Z4944⟩⟩,⟨⟨⟨Z156,Z5217,Z156,Z156⟩,⟨Z1379,(R Z7085 u98 98),Z1379,Z1379⟩,Z2311,Z3375⟩,⟨⟨Z378,Z5658,Z378,Z378⟩,⟨(R u32 Z1581 32),Z7396,(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u112 Z2472 112),Z3663⟩,⟨⟨Z643,(R (R Z6494 u89 89) u98 98),Z643,Z643⟩,⟨(R (R Z1897 u33 33) u53 53),Z7551,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,(R u113 Z2921 113),Z3884⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z6862,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z2131,(R Z7771 u118 118),Z2131,Z2131⟩,Z3145,Z5007⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z5265,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u96 Z1440 96),(R Z7136 u98 98),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R Z2345 u77 77),Z3439⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z5990 u98 98),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u32 Z1635 32),(R (R (R Z7448 u77 77) u98 98) u118 118),(R u32 Z1635 32),(R u32 Z1635 32)⟩,(R u50 (R u49 Z2528 49) 50),Z3719⟩,⟨⟨Z738,Z6590,Z738,Z738⟩,⟨Z1954,(R (R Z7694 u89 89) u98 98),Z1954,Z1954⟩,Z2984,Z4775⟩,⟨⟨(R Z1147 u118 118),(R (R Z6936 u77 77) u98 98),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2192,(R Z7843 u118 118),Z2192,Z2192⟩,Z3191,Z5066⟩⟩,⟨⟨⟨Z276,Z5330,Z276,Z276⟩,⟨(R (R Z1514 u85 85) u89 89),Z7311,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R u112 Z2386 112),Z3512⟩,⟨⟨Z512,Z6098,Z512,Z512⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7514 u89 89),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R Z2731 u85 85) u118 118),Z3825⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6745,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z2016,(R (R Z7723 u89 89) u118 118),Z2016,Z2016⟩,Z3031,Z4927⟩,⟨⟨(R u32 Z1218 32),(R Z6985 u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2230,Z3259,Z5122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5140,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 Z1236 96),(R Z6993 u98 98),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2237,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R Z294 u66 66),Z5353,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1520 32),Z7317,(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z2401,Z3525⟩,⟨⟨Z531,Z6134,Z531,Z531⟩,⟨(R u50 Z1726 50),(R Z7520 u89 89),(R u50 Z1726 50),(R u50 Z1726 50)⟩,Z2749,Z3832⟩,⟨⟨(R u50 Z901 50),(R Z6768 u89 89),(R u50 Z901 50),(R u50 Z901 50)⟩,⟨Z2022,(R Z7732 u89 89),Z2022,Z2022⟩,(R Z3046 u115 115),Z4932⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5195,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1333 u10 10),Z7021,(R Z1333 u10 10),(R Z1333 u10 10)⟩,(R u112 Z2274 112),Z3327⟩,⟨⟨(R Z349 u67 67),Z5397,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1558 96),(R Z7360 u98 98),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2434 112),Z3615⟩,⟨⟨Z590,(R Z6324 u77 77),Z590,Z590⟩,⟨Z1818,Z7538,Z1818,Z1818⟩,Z2823,Z3871⟩,⟨⟨(R u83 Z1018 83),(R Z6841 u98 98),(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨(R u112 Z2074 112),(R Z7753 u98 98),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3109,Z4949⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5237,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u83 Z1404 83),Z7091,(R u83 Z1404 83),(R u83 Z1404 83)⟩,Z2318,Z3393⟩,⟨⟨Z401,Z5738,Z401,Z401⟩,⟨(R u96 Z1602 96),(R Z7404 u77 77),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u112 Z2478 112),Z3672⟩,⟨⟨(R Z692 u10 10),(R Z6534 u98 98),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1919,Z7561,Z1919,Z1919⟩,(R u113 Z2936 113),Z4124⟩,⟨⟨(R u21 Z1096 21),(R Z6877 u118 118),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z2144,(R Z7790 u118 118),Z2144,Z2144⟩,Z3156,Z5042⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5271,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1451 96),Z7171,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2350 48),Z3449⟩,⟨⟨(R u74 Z491 74),Z6030,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u96 Z1645 96),(R (R Z7456 u77 77) u118 118),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u116 Z2671 116),Z3759⟩,⟨⟨Z749,(R Z6686 u118 118),Z749,Z749⟩,⟨(R (R Z1976 u98 98) u118 118),(R Z7701 u89 89),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,(R Z2994 u114 114),Z4904⟩,⟨⟨(R u21 Z1164 21),(R Z6948 u89 89),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2204,Z7851,Z2204,Z2204⟩,Z3222,Z5071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5144,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u96 Z1245 96),(R Z6998 u98 98),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2241,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z300,Z5360,Z300,Z300⟩,⟨(R u32 Z1530 32),(R Z7344 u89 89),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u48 Z2405 48),Z3533⟩,⟨⟨Z538,Z6162,Z538,Z538⟩,⟨(R u50 Z1732 50),(R Z7524 u98 98),(R u50 Z1732 50),(R u50 Z1732 50)⟩,Z2787,Z3856⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R Z6796 u98 98),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z2028,(R Z7739 u98 98),Z2028,Z2028⟩,(R Z3051 u115 115),Z4936⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5199,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u74 Z1352 74),(R Z7057 u89 89),(R u74 Z1352 74),(R u74 Z1352 74)⟩,(R u112 Z2285 112),Z3335⟩,⟨⟨Z354,Z5459,Z354,Z354⟩,⟨(R u32 Z1573 32),(R Z7372 u118 118),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u48 Z2457 48),Z3619⟩,⟨⟨Z621,(R Z6358 u89 89),Z621,Z621⟩,⟨(R u116 Z1852 116),Z7543,(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R Z2836 u115 115),Z3876⟩,⟨⟨(R u83 Z1023 83),(R Z6846 u98 98),(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨(R (R Z2107 u33 33) u57 57),(R (R Z7762 u98 98) u118 118),(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,(R Z3128 u57 57),Z4968⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5253,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u32 Z1414 32),(R (R Z7118 u89 89) u98 98),(R u32 Z1414 32),(R u32 Z1414 32)⟩,Z2332,Z3399⟩,⟨⟨Z406,Z5746,Z406,Z406⟩,⟨(R u96 Z1606 96),(R Z7409 u77 77),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2483 112),Z3701⟩,⟨⟨(R u74 Z715 74),(R (R Z6552 u98 98) u118 118),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1924,Z7565,Z1924,Z1924⟩,Z2958,Z4236⟩,⟨⟨(R u21 Z1105 21),(R Z6891 u98 98),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2165,(R Z7809 u118 118),Z2165,Z2165⟩,Z3167,Z5059⟩⟩,⟨⟨⟨Z261,Z5287,Z261,Z261⟩,⟨(R u96 Z1458 96),(R (R Z7297 u77 77) u98 98),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2360 48),Z3456⟩,⟨⟨(R u74 Z501 74),(R Z6058 u89 89),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1649 96),(R (R Z7469 u77 77) u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u116 (R (R Z2675 u114 114) u115 115) 116),Z3763⟩,⟨⟨(R Z774 u77 77),(R Z6716 u77 77),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1993,(R Z7705 u89 89),Z1993,Z1993⟩,Z3005,Z4916⟩,⟨⟨(R u83 Z1191 83),Z6952,(R u83 Z1191 83),(R u83 Z1191 83)⟩,Z2212,Z3235,Z5083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5152,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1278 u17 17) u57 57),Z7005,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,(R u48 Z2249 48),Z3317⟩,⟨⟨Z318,Z5373,Z318,Z318⟩,⟨(R u32 Z1534 32),(R Z7351 u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u48 Z2410 48),Z3559⟩,⟨⟨Z557,(R Z6274 u118 118),Z557,Z557⟩,⟨(R (R Z1788 u33 33) u51 51),(R Z7529 u98 98),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,Z2807,Z3861⟩,⟨⟨(R u83 Z967 83),(R Z6801 u118 118),(R u83 Z967 83),(R u83 Z967 83)⟩,⟨(R u48 Z2048 48),(R Z7744 u98 98),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3075,Z4941⟩⟩,⟨⟨⟨Z152,Z5211,Z152,Z152⟩,⟨Z1363,(R Z7074 u77 77),Z1363,Z1363⟩,Z2305,Z3343⟩,⟨⟨Z366,Z5540,Z366,Z366⟩,⟨(R u32 Z1578 32),(R Z7389 u118 118),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u48 Z2466 48),Z3647⟩,⟨⟨Z634,Z6374,Z634,Z634⟩,⟨Z1871,Z7548,Z1871,Z1871⟩,(R Z2866 u52 52),Z3880⟩,⟨⟨(R u116 Z1030 116),Z6856,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z2112,(R Z7766 u98 98),Z2112,Z2112⟩,Z3139,Z4981⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z5262,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u32 Z1430 32),(R Z7130 u98 98),(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2342,Z3434⟩,⟨⟨(R u1 Z423 1),Z5951,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u32 Z1627 32),(R (R Z7440 u77 77) u89 89),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u113 Z2518 113),Z3708⟩,⟨⟨Z735,(R Z6566 u98 98),Z735,Z735⟩,⟨Z1934,(R (R Z7690 u89 89) u98 98),Z1934,Z1934⟩,Z2978,Z4763⟩,⟨⟨(R Z1142 u85 85),Z6924,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u74 Z2172 74),(R Z7823 u118 118),(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3182,Z5063⟩⟩,⟨⟨⟨Z267,Z5304,Z267,Z267⟩,⟨Z1485,(R Z7306 u77 77),Z1485,Z1485⟩,(R u112 Z2376 112),Z3465⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z6074,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u96 Z1654 96),(R Z7485 u77 77),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u113 Z2718 113),Z3822⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6737 u89 89),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z2010,(R (R Z7713 u89 89) u118 118),Z2010,Z2010⟩,(R (R Z3023 u51 51) u57 57),Z4924⟩,⟨⟨(R u32 Z1203 32),Z6958,(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2226,Z3251,Z5104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5184,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1309,Z7015,Z1309,Z1309⟩,(R u48 Z2260 48),Z3323⟩,⟨⟨Z330,Z5377,Z330,Z330⟩,⟨(R u96 Z1548 96),(R Z7355 u98 98),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2430 112),Z3566⟩,⟨⟨(R Z563 u67 67),(R (R Z6310 u77 77) u98 98),(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R Z1812 u115 115),(R Z7534 u118 118),(R Z1812 u115 115),(R Z1812 u115 115)⟩,Z2815,Z3866⟩,⟨⟨Z989,Z6805,Z989,Z989⟩,⟨(R u112 Z2064 112),(R (R Z7749 u98 98) u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u116 Z3093 116),Z4945⟩⟩,⟨⟨⟨Z158,Z5224,Z158,Z158⟩,⟨Z1383,Z7086,Z1383,Z1383⟩,Z2312,Z3378⟩,⟨⟨Z379,Z5712,Z379,Z379⟩,⟨(R u32 Z1582 32),(R (R Z7400 u77 77) u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2473 112),Z3665⟩,⟨⟨Z644,(R Z6498 u89 89),Z644,Z644⟩,⟨Z1899,(R Z7557 u118 118),Z1899,Z1899⟩,(R u113 Z2924 113),Z3885⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),(R Z6864 u118 118),(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z2133,Z7773,Z2133,Z2133⟩,Z3152,Z5013⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5266,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1444 96),Z7143,(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R Z2346 u77 77),Z3443⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5994,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u32 Z1636 32),(R (R Z7449 u77 77) u98 98),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u50 (R u49 Z2529 49) 50),Z3724⟩,⟨⟨Z740,Z6602,Z740,Z740⟩,⟨Z1959,(R (R Z7695 u89 89) u98 98),Z1959,Z1959⟩,Z2985,Z4779⟩,⟨⟨Z1148,(R Z6938 u77 77),Z1148,Z1148⟩,⟨Z2193,(R Z7844 u118 118),Z2193,Z2193⟩,Z3203,Z5067⟩⟩,⟨⟨⟨Z281,Z5340,Z281,Z281⟩,⟨(R (R Z1515 u77 77) u89 89),Z7312,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,(R u112 Z2387 112),Z3519⟩,⟨⟨Z518,(R Z6110 u77 77),Z518,Z518⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7515 u89 89),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u50 Z2745 50),Z3827⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6746,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z2018,(R (R Z7725 u89 89) u118 118),Z2018,Z2018⟩,Z3032,Z4928⟩,⟨⟨(R u32 Z1221 32),(R Z6988 u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2231,Z3260,Z5127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5141,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 Z1238 96),(R Z6994 u98 98),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2238,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R Z295 u66 66),Z5355,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1521 32),Z7318,(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u48 Z2402 48),Z3528⟩,⟨⟨Z533,Z6142,Z533,Z533⟩,⟨(R u50 Z1728 50),(R Z7521 u89 89),(R u50 Z1728 50),(R u50 Z1728 50)⟩,Z2750,Z3852⟩,⟨⟨(R u50 Z902 50),(R Z6769 u98 98),(R u50 Z902 50),(R u50 Z902 50)⟩,⟨Z2024,(R Z7733 u98 98),Z2024,Z2024⟩,(R Z3047 u115 115),Z4933⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5196,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u74 Z1347 74),(R Z7030 u118 118),(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R u112 Z2275 112),Z3328⟩,⟨⟨(R Z351 u67 67),Z5403,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1559 96),(R Z7361 u98 98),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2435 112),Z3616⟩,⟨⟨(R Z591 u10 10),(R (R Z6330 u77 77) u118 118),(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1822,Z7539,Z1822,Z1822⟩,Z2833,Z3872⟩,⟨⟨(R u116 (R u83 Z1019 83) 116),(R (R Z6843 u98 98) u118 118),(R u116 (R u83 Z1019 83) 116),(R u116 (R u83 Z1019 83) 116)⟩,⟨(R u112 Z2076 112),(R (R Z7759 u98 98) u118 118),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3115,Z4950⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5242,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u83 Z1406 83),Z7092,(R u83 Z1406 83),(R u83 Z1406 83)⟩,Z2326,Z3394⟩,⟨⟨Z403,Z5743,Z403,Z403⟩,⟨(R u96 Z1603 96),(R (R Z7406 u77 77) u118 118),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2480 112),Z3675⟩,⟨⟨(R Z693 u10 10),(R Z6535 u98 98),(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1920,Z7562,Z1920,Z1920⟩,(R Z2942 u89 89),Z4148⟩,⟨⟨(R u21 Z1100 21),Z6879,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R Z2158 u10 10),Z7795,(R Z2158 u10 10),(R Z2158 u10 10)⟩,Z3157,Z5044⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5272,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1452 96),Z7172,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2351 48),Z3452⟩,⟨⟨(R u74 Z492 74),Z6038,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u96 Z1646 96),(R Z7461 u77 77),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u116 Z2672 116),Z3760⟩,⟨⟨(R Z771 u77 77),Z6698,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1977,(R Z7702 u89 89),Z1977,Z1977⟩,(R Z2996 u114 114),Z4905⟩,⟨⟨(R Z1173 u19 19),(R Z6949 u98 98),(R Z1173 u19 19),(R Z1173 u19 19)⟩,Z2205,Z3228,Z5072⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5145,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u96 Z1247 96),(R Z6999 u98 98),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2242,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z308,Z5363,Z308,Z308⟩,⟨(R u32 Z1531 32),(R Z7345 u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u48 Z2407 48),Z3540⟩,⟨⟨Z548,Z6166,Z548,Z548⟩,⟨Z1765,(R (R Z7526 u98 98) u118 118),Z1765,Z1765⟩,Z2795,Z3858⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z6797,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z2029,(R Z7740 u98 98),Z2029,Z2029⟩,Z3052,Z4938⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5201,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u74 Z1353 74),(R Z7058 u98 98),(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R u112 Z2286 112),Z3337⟩,⟨⟨Z359,Z5463,Z359,Z359⟩,⟨(R u32 Z1574 32),Z7373,(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u48 Z2458 48),Z3620⟩,⟨⟨Z622,(R Z6362 u98 98),Z622,Z622⟩,⟨(R u116 Z1854 116),Z7544,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R Z2838 u115 115),Z3877⟩,⟨⟨(R u116 (R u83 Z1024 83) 116),(R Z6847 u98 98),(R u116 (R u83 Z1024 83) 116),(R u116 (R u83 Z1024 83) 116)⟩,⟨(R (R Z2108 u33 33) u57 57),(R Z7763 u98 98),(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,(R (R Z3130 u53 53) u57 57),Z4969⟩⟩,⟨⟨⟨Z194,Z5258,Z194,Z194⟩,⟨(R u32 Z1419 32),(R (R Z7123 u89 89) u118 118),(R u32 Z1419 32),(R u32 Z1419 32)⟩,Z2333,Z3424⟩,⟨⟨(R u1 Z417 1),Z5749,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u96 Z1607 96),(R Z7410 u77 77),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2485 112),Z3703⟩,⟨⟨(R u74 Z716 74),(R Z6554 u98 98),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1925,Z7566,Z1925,Z1925⟩,Z2959,Z4536⟩,⟨⟨Z1121,(R Z6896 u118 118),Z1121,Z1121⟩,⟨(R u74 Z2166 74),(R Z7810 u118 118),(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3175,Z5060⟩⟩,⟨⟨⟨Z262,Z5293,Z262,Z262⟩,⟨Z1466,(R (R Z7302 u77 77) u118 118),Z1466,Z1466⟩,(R u48 Z2361 48),Z3460⟩,⟨⟨(R u74 Z504 74),(R Z6062 u98 98),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1650 96),(R (R Z7480 u77 77) u118 118),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u116 (R (R Z2676 u114 114) u115 115) 116),Z3764⟩,⟨⟨Z775,Z6717,Z775,Z775⟩,⟨Z1996,(R Z7708 u89 89),Z1996,Z1996⟩,Z3006,Z4921⟩,⟨⟨(R u83 Z1192 83),Z6955,(R u83 Z1192 83),(R u83 Z1192 83)⟩,Z2217,Z3236,Z5091⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),Z5167,(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨(R (R Z1279 u17 17) u57 57),Z7008,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,(R u48 Z2254 48),Z3319⟩,⟨⟨Z321,Z5374,Z321,Z321⟩,⟨(R u32 Z1535 32),(R Z7352 u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u48 Z2411 48),Z3560⟩,⟨⟨(R Z559 u67 67),Z6282,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R (R Z1789 u33 33) u51 51),(R Z7530 u98 98),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,(R (R Z2809 u51 51) u53 53),Z3862⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z6802,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨(R u48 Z2050 48),(R Z7745 u98 98),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z3077 u52 52),Z4942⟩⟩,⟨⟨⟨Z153,Z5212,Z153,Z153⟩,⟨Z1372,(R Z7079 u77 77),Z1372,Z1372⟩,Z2308,Z3351⟩,⟨⟨Z372,Z5541,Z372,Z372⟩,⟨(R u32 Z1579 32),(R Z7390 u118 118),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u48 Z2467 48),Z3649⟩,⟨⟨Z639,(R Z6382 u118 118),Z639,Z639⟩,⟨(R (R Z1894 u33 33) u53 53),Z7549,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,(R u116 Z2873 116),Z3881⟩,⟨⟨(R u116 Z1031 116),(R Z6858 u118 118),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z2113,(R Z7767 u98 98),Z2113,Z2113⟩,Z3141,Z4994⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5263,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1431 32),(R (R Z7132 u98 98) u118 118),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R Z2343 u77 77),Z3436⟩,⟨⟨(R u1 Z424 1),Z5954,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u32 Z1628 32),(R (R Z7445 u77 77) u98 98),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z3710⟩,⟨⟨Z736,Z6574,Z736,Z736⟩,⟨Z1946,(R (R (R Z7692 u89 89) u98 98) u118 118),Z1946,Z1946⟩,Z2979,Z4769⟩,⟨⟨(R (R Z1143 u85 85) u118 118),(R Z6932 u77 77),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R Z2183 u98 98),(R Z7825 u118 118),(R Z2183 u98 98),(R Z2183 u98 98)⟩,Z3184,Z5064⟩⟩,⟨⟨⟨Z268,Z5305,Z268,Z268⟩,⟨(R u21 Z1486 21),(R Z7309 u89 89),(R u21 Z1486 21),(R u21 Z1486 21)⟩,(R u112 Z2378 112),Z3467⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z6076,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u96 Z1655 96),(R (R Z7512 u89 89) u98 98),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u113 Z2719 113),Z3823⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6738 u98 98),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z2014,(R Z7714 u89 89),Z2014,Z2014⟩,(R (R Z3025 u51 51) u57 57),Z4925⟩,⟨⟨(R u32 Z1209 32),(R (R Z6982 u89 89) u98 98),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2228,Z3252,Z5110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5185,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1312,(R Z7017 u118 118),Z1312,Z1312⟩,(R u48 Z2261 48),Z3324⟩,⟨⟨Z342,Z5379,Z342,Z342⟩,⟨(R u96 Z1549 96),(R (R Z7357 u98 98) u118 118),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2431 112),Z3572⟩,⟨⟨(R Z564 u67 67),(R (R Z6312 u77 77) u98 98),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R (R Z1814 u67 67) u115 115),Z7535,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,Z2817,Z3868⟩,⟨⟨(R (R Z1014 u19 19) u52 52),(R (R Z6829 u89 89) u98 98),(R (R Z1014 u19 19) u52 52),(R (R Z1014 u19 19) u52 52)⟩,⟨(R u112 Z2065 112),(R Z7750 u98 98),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3101,Z4946⟩⟩,⟨⟨⟨Z159,Z5225,Z159,Z159⟩,⟨(R u83 Z1394 83),Z7087,(R u83 Z1394 83),(R u83 Z1394 83)⟩,Z2313,Z3384⟩,⟨⟨Z380,Z5724,Z380,Z380⟩,⟨(R u96 Z1599 96),(R (R Z7401 u77 77) u98 98),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2474 112),Z3666⟩,⟨⟨Z671,(R Z6506 u89 89),Z671,Z671⟩,⟨Z1900,(R Z7558 u118 118),Z1900,Z1900⟩,(R u113 Z2927 113),Z3886⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z6865,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z2134,Z7775,Z2134,Z2134⟩,Z3153,Z5018⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z5267,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u96 Z1445 96),Z7144,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R Z2347 u77 77),Z3445⟩,⟨⟨(R u65 Z447 65),Z6002,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1642 32),(R (R Z7450 u77 77) u98 98),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u50 (R u49 Z2530 49) 50),Z3741⟩,⟨⟨Z741,(R Z6634 u118 118),Z741,Z741⟩,⟨(R (R Z1971 u98 98) u118 118),(R (R Z7696 u89 89) u98 98),(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,Z2988,Z4802⟩,⟨⟨(R u21 Z1151 21),(R Z6939 u77 77),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2201,(R Z7846 u118 118),Z2201,Z2201⟩,(R Z3208 u118 118),Z5068⟩⟩,⟨⟨⟨Z282,Z5342,Z282,Z282⟩,⟨(R (R Z1516 u77 77) u85 85),Z7313,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,(R u112 Z2388 112),Z3521⟩,⟨⟨Z522,Z6115,Z522,Z522⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7517 u89 89) u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u50 Z2746 50),Z3829⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6747,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z2019,(R (R Z7726 u89 89) u118 118),Z2019,Z2019⟩,Z3035,Z4929⟩,⟨⟨(R u96 Z1229 96),(R Z6990 u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2233,Z3261,Z5133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5142,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u96 Z1242 96),(R (R Z6996 u98 98) u118 118),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2239,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R Z296 u66 66),Z5356,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u32 Z1522 32),Z7319,(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u48 Z2403 48),Z3530⟩,⟨⟨Z534,(R Z6150 u118 118),Z534,Z534⟩,⟨(R u50 Z1729 50),(R Z7522 u98 98),(R u50 Z1729 50),(R u50 Z1729 50)⟩,(R u50 Z2753 50),Z3854⟩,⟨⟨(R u50 Z903 50),(R Z6779 u77 77),(R u50 Z903 50),(R u50 Z903 50)⟩,⟨Z2026,(R Z7734 u98 98),Z2026,Z2026⟩,(R Z3049 u115 115),Z4934⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5197,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1348,Z7033,Z1348,Z1348⟩,(R u112 Z2279 112),Z3331⟩,⟨⟨(R Z352 u67 67),Z5405,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1561 96),(R Z7365 u118 118),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2436 112),Z3617⟩,⟨⟨(R u74 Z593 74),(R Z6338 u77 77),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u116 Z1850 116),(R Z7541 u118 118),(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R Z2834 u115 115),Z3874⟩,⟨⟨(R u83 Z1021 83),(R Z6844 u98 98),(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨Z2083,(R (R Z7760 u98 98) u118 118),Z2083,Z2083⟩,Z3121,Z4951⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5247,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R Z1409 u89 89),Z7093,(R Z1409 u89 89),(R Z1409 u89 89)⟩,Z2327,Z3395⟩,⟨⟨Z404,Z5744,Z404,Z404⟩,⟨(R u96 Z1604 96),(R Z7407 u77 77),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2481 112),Z3677⟩,⟨⟨(R Z697 u10 10),(R Z6542 u98 98),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1922,Z7563,Z1922,Z1922⟩,Z2946,Z4172⟩,⟨⟨(R u21 Z1101 21),Z6882,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R Z2161 u10 10),Z7796,(R Z2161 u10 10),(R Z2161 u10 10)⟩,Z3158,Z5057⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5274,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1456 96),(R Z7293 u77 77),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2352 48),Z3454⟩,⟨⟨(R u74 Z497 74),(R Z6042 u77 77),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1647 96),(R (R Z7463 u77 77) u118 118),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u116 Z2673 116),Z3761⟩,⟨⟨(R Z772 u77 77),Z6710,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1989,(R Z7703 u89 89),Z1989,Z1989⟩,(R Z2998 u114 114),Z4910⟩,⟨⟨(R u83 Z1180 83),Z6950,(R u83 Z1180 83),(R u83 Z1180 83)⟩,Z2208,Z3233,Z5077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5146,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1255,(R Z7000 u98 98),Z1255,Z1255⟩,(R u48 Z2243 48),(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z309,Z5365,Z309,Z309⟩,⟨(R u32 Z1532 32),(R (R Z7348 u89 89) u118 118),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u48 Z2408 48),Z3555⟩,⟨⟨Z550,(R Z6254 u98 98),Z550,Z550⟩,⟨Z1783,(R Z7527 u98 98),Z1783,Z1783⟩,Z2796,Z3859⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z6798,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u48 Z2032 48),(R Z7741 u98 98),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3055,Z4939⟩⟩,⟨⟨⟨(R Z113 u19 19),Z5203,(R Z113 u19 19),(R Z113 u19 19)⟩,⟨(R Z1355 u89 89),(R Z7068 u77 77),(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u112 Z2287 112),Z3339⟩,⟨⟨Z360,Z5501,Z360,Z360⟩,⟨(R u32 Z1575 32),Z7375,(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u48 Z2461 48),Z3644⟩,⟨⟨Z628,(R Z6364 u98 98),Z628,Z628⟩,⟨(R u116 Z1863 116),Z7545,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R Z2839 u115 115),Z3878⟩,⟨⟨(R u116 (R u83 Z1025 83) 116),(R Z6851 u118 118),(R u116 (R u83 Z1025 83) 116),(R u116 (R u83 Z1025 83) 116)⟩,⟨(R (R Z2109 u33 33) u57 57),(R Z7764 u98 98),(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,(R (R Z3131 u53 53) u57 57),Z4974⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5259,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1425 32),(R Z7127 u89 89),(R u32 Z1425 32),(R u32 Z1425 32)⟩,Z2335,Z3427⟩,⟨⟨(R u1 Z420 1),Z5865,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u96 Z1608 96),(R (R (R Z7434 u77 77) u89 89) u98 98),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u112 Z2487 112),Z3704⟩,⟨⟨(R Z721 u77 77),(R Z6556 u98 98),(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1930,(R (R Z7688 u89 89) u98 98),Z1930,Z1930⟩,Z2962,Z4751⟩,⟨⟨Z1133,Z6918,Z1133,Z1133⟩,⟨Z2168,Z7813,Z2168,Z2168⟩,Z3176,Z5061⟩⟩,⟨⟨⟨Z263,Z5298,Z263,Z263⟩,⟨(R u21 Z1483 21),(R Z7303 u77 77),(R u21 Z1483 21),(R u21 Z1483 21)⟩,(R u48 Z2364 48),Z3462⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z6066,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u96 Z1652 96),(R (R Z7482 u77 77) u118 118),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u116 (R (R Z2677 u114 114) u115 115) 116),Z3820⟩,⟨⟨Z777,(R Z6721 u98 98),Z777,Z777⟩,⟨Z2004,(R Z7710 u89 89),Z2004,Z2004⟩,Z3009,Z4922⟩,⟨⟨(R u83 Z1193 83),Z6956,(R u83 Z1193 83),(R u83 Z1193 83)⟩,Z2219,Z3248,Z5093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5173,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1280 u17 17) u57 57),Z7009,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,(R u48 Z2255 48),Z3320⟩,⟨⟨Z323,Z5375,Z323,Z323⟩,⟨(R u96 Z1546 96),(R Z7353 u98 98),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2428 112),Z3561⟩,⟨⟨(R Z560 u67 67),Z6290,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R (R Z1791 u33 33) u51 51),Z7531,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,(R (R Z2810 u51 51) u53 53),Z3863⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z6803,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨(R u112 Z2058 112),(R Z7746 u98 98),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R Z3078 u52 52),Z4943⟩⟩,⟨⟨⟨Z154,Z5213,Z154,Z154⟩,⟨Z1376,(R Z7084 u89 89),Z1376,Z1376⟩,Z2310,Z3352⟩,⟨⟨Z377,Z5603,Z377,Z377⟩,⟨(R u32 Z1580 32),(R Z7391 u118 118),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u48 Z2471 48),Z3651⟩,⟨⟨Z640,(R Z6384 u118 118),Z640,Z640⟩,⟨(R (R Z1896 u33 33) u53 53),Z7550,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,(R Z2890 u118 118),Z3883⟩,⟨⟨(R u21 Z1044 21),Z6859,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2130,(R Z7768 u98 98),Z2130,Z2130⟩,Z3143,Z5004⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5264,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1432 32),(R Z7134 u98 98),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R Z2344 u77 77),Z3437⟩,⟨⟨(R u1 Z426 1),(R Z5986 u89 89),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u32 Z1629 32),(R (R Z7446 u77 77) u98 98),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u50 (R u49 Z2527 49) 50),Z3716⟩,⟨⟨Z737,(R Z6583 u118 118),Z737,Z737⟩,⟨Z1950,(R (R Z7693 u89 89) u98 98),Z1950,Z1950⟩,Z2982,Z4773⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R (R Z6935 u77 77) u89 89),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2189,Z7829,Z2189,Z2189⟩,Z3190,Z5065⟩⟩,⟨⟨⟨Z270,Z5306,Z270,Z270⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R Z7310 u98 98),(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,(R u112 Z2385 112),Z3510⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z6090,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1658 96),(R Z7513 u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u113 Z2724 113),Z3824⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6743 u118 118),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z2015,(R Z7717 u89 89),Z2015,Z2015⟩,Z3028,Z4926⟩,⟨⟨(R u32 Z1215 32),(R Z6983 u89 89),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2229,Z3258,Z5116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5186,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1316,Z7018,Z1316,Z1316⟩,(R u112 Z2269 112),Z3325⟩,⟨⟨(R Z347 u67 67),Z5380,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1556 96),(R Z7358 u98 98),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2432 112),Z3613⟩,⟨⟨Z565,(R Z6314 u77 77),Z565,Z565⟩,⟨(R (R Z1815 u67 67) u115 115),Z7536,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,Z2821,Z3869⟩,⟨⟨(R Z1015 u52 52),(R Z6830 u89 89),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u112 Z2067 112),(R Z7751 u98 98),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3105,Z4947⟩⟩,⟨⟨⟨Z164,Z5230,Z164,Z164⟩,⟨(R u83 Z1395 83),Z7088,(R u83 Z1395 83),(R u83 Z1395 83)⟩,Z2314,Z3385⟩,⟨⟨Z386,Z5727,Z386,Z386⟩,⟨(R u96 Z1600 96),(R Z7402 u77 77),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2476 112),Z3668⟩,⟨⟨Z679,(R (R Z6514 u89 89) u118 118),Z679,Z679⟩,⟨Z1912,(R Z7559 u118 118),Z1912,Z1912⟩,(R u113 Z2930 113),Z4056⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),(R Z6874 u118 118),(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z2135,Z7781,Z2135,Z2135⟩,Z3154,Z5031⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5268,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 Z1446 96),(R Z7164 u118 118),(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2348,Z3446⟩,⟨⟨(R u74 Z488 74),Z6022,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u96 Z1643 96),(R (R Z7451 u77 77) u98 98),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u50 (R u49 Z2531 49) 50),Z3756⟩,⟨⟨Z742,Z6642,Z742,Z742⟩,⟨(R Z1972 u98 98),(R Z7697 u89 89),(R Z1972 u98 98),(R Z1972 u98 98)⟩,Z2991,Z4854⟩,⟨⟨(R u21 Z1162 21),(R (R Z6941 u77 77) u118 118),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2202,(R Z7847 u118 118),Z2202,Z2202⟩,(R Z3210 u118 118),Z5069⟩⟩,⟨⟨⟨Z283,Z5344,Z283,Z283⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R Z7315 u118 118),(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,(R u112 Z2389 112),Z3522⟩,⟨⟨Z529,(R Z6126 u89 89),Z529,Z529⟩,⟨(R u50 Z1724 50),(R Z7518 u89 89),(R u50 Z1724 50),(R u50 Z1724 50)⟩,(R u50 Z2747 50),Z3830⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6764 u77 77),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z2020,(R Z7729 u89 89),Z2020,Z2020⟩,Z3037,Z4930⟩,⟨⟨(R u96 Z1232 96),(R Z6991 u89 89),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2235,Z3262,Z5138⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21393 ok21393)
