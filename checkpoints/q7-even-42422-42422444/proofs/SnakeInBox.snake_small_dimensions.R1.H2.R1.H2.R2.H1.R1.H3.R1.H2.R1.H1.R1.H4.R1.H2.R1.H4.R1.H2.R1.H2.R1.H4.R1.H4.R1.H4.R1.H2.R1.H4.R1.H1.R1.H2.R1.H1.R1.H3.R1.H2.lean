import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s26497 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 7379481334988652527632) (lf 2113540) (lf 2113540)) (node (lf 103915460010125) (lf 9372026963314640552008) (lf 103915460010125) (lf 103915460010125)) (node (lf 8191291231262545068174) (lf 7748398197666958622728) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727597867061) (lf 9224317875248083648534) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1216014783430770703) (lf 6862972505321892069400) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 31339772796951) (lf 1125988426924900364) (lf 31339772796951) (lf 31339772796951)) (node (lf 122609976631495) (lf 7305658327697637818380) (lf 122609976631495) (lf 122609976631495)) (node (lf 1056895) (lf 9224281854147646013476) (lf 1056895) (lf 1056895))) (node (node (lf 1270046982769180699) (lf 6862963500321660567580) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 16980091067) (lf 1157533966891794468) (lf 16980091067) (lf 16980091067)) (node (lf 6241869901) (lf 909805195020877838) (lf 6241869901) (lf 6241869901)) (node (lf 3375401) (lf 1098987168514752562) (lf 3375401) (lf 3375401))) (node (node (lf 99517413531813) (lf 9371765736944066543656) (lf 99517413531813) (lf 99517413531813)) (node (lf 1646665) (lf 17248632906) (lf 1646665) (lf 1646665)) (node (lf 1958119) (lf 108856349179924) (lf 1958119) (lf 1958119)) (lf 3490145))) (node (node (node (lf 1630375) (lf 6346382606463792283672) (lf 1630375) (lf 1630375)) (node (lf 131403384971431) (lf 9372026971011221946454) (lf 131403384971431) (lf 131403384971431)) (node (lf 14027448521) (lf 7748542312855034740744) (lf 14027448521) (lf 14027448521)) (node (lf 1117027414004367540) (lf 7305658335394219212826) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 82209907429036952849072136) (lf 7896026202248525037592) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639541) (lf 1071945231530573838) (lf 8120639541) (lf 8120639541)) (node (lf 5973286937) (lf 7453376395475658784780) (lf 5973286937) (lf 5973286937)) (node (lf 3318163) (lf 945847186716246054) (lf 3318163) (lf 3318163))) (node (node (lf 51129237069845) (lf 7600977378459460927516) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819325111) (lf 1157536166049300518) (lf 12819325111) (lf 12819325111)) (node (lf 16980353229) (lf 8781596013080202592270) (lf 16980353229) (lf 16980353229)) (node (lf 3391797) (lf 1126034055449444402) (lf 3391797) (lf 3391797))) (node (node (lf 15503581351) (lf 9372026947921477763116) (lf 15503581351) (lf 15503581351)) (node (lf 181425459003467) (lf 7305541231908302716936) (lf 181425459003467) (lf 181425459003467)) (node (lf 136355549610152) (lf 1071972167417741332) (lf 136355549610152) (lf 136355549610152)) (lf 3342709))) (node (node (node (lf 13490069641) (lf 7526983234382605828120) (lf 13490069641) (lf 13490069641)) (node (lf 7583703081) (lf 747686057956655112) (lf 7583703081) (lf 7583703081)) (node (lf 1089990970954121427) (lf 9224011624975863758860) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 140204713140467) (lf 137449289236506) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 10182981059645553156100) (lf 9371846792941266337816) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 34638576115755) (lf 10804936724) (lf 34638576115755) (lf 34638576115755)) (node (lf 67626206978075) (lf 909805195020632078) (lf 67626206978075) (lf 67626206978075)) (node (lf 3440913) (lf 9224317884044176670758) (lf 3440913) (lf 3440913))) (node (node (lf 52228882915343) (lf 7600833264370896437278) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564833) (lf 1071950180607967274) (lf 1564833) (lf 1564833)) (node (lf 14967038159) (lf 1098960780235292692) (lf 14967038159) (lf 14967038159)) (node (lf 3342663) (lf 9002956974950468698186) (lf 3342663) (lf 3342663))) (node (node (lf 11342749833) (lf 9372026949020989390894) (lf 11342749833) (lf 11342749833)) (node (lf 1679563) (lf 909801896485748744) (lf 1679563) (lf 1679563)) (node (lf 138554573144236) (lf 8781388851895389683734) (lf 138554573144236) (lf 138554573144236)) (lf 3441021))) (node (node (node (lf 112711552868493) (lf 7600815246673852039192) (lf 112711552868493) (lf 112711552868493)) (node (lf 64324987412517) (lf 1157507577001721868) (lf 64324987412517) (lf 64324987412517)) (node (lf 16443416787) (lf 9224047653772882788364) (lf 16443416787) (lf 16443416787)) (node (lf 14020102025499227422780) (lf 891802890870865956) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 13745439023113) (lf 6641539521041959993372) (lf 13745439023113) (lf 13745439023113)) (node (lf 1126003273486385306) (lf 945844442500841494) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 122610245066907) (lf 7305649321597894688782) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293467) (lf 9224263843047671382058) (lf 3293467) (lf 3293467))) (node (node (lf 270365) (lf 9371783745845017919518) (lf 270365) (lf 270365)) (node (lf 1671368) (lf 945864784204152902) (lf 1671368) (lf 1671368)) (node (lf 1810649) (lf 1125990074983677972) (lf 1810649) (lf 1810649)) (lf 3293523)) (node (node (lf 1417261) (lf 9298122883533751631926) (lf 1417261) (lf 1417261)) (node (lf 61028197556239) (lf 6272631650169745866760) (lf 61028197556239) (lf 61028197556239)) (node (lf 9372026984762365821102) (lf 909809593067388950) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 6862891436130552741904)))) (node (node (node (node (lf 1409392645) (lf 7896026197850478526480) (lf 1409392645) (lf 1409392645)) (node (lf 1433647) (lf 9372026965513663807564) (lf 1433647) (lf 1433647)) (node (lf 8781650092016033906830) (lf 891787497708077064) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389566517) (lf 134150485868566) (lf 8389566517) (lf 8389566517))) (node (node (lf 11745353871) (lf 8043564126041450856472) (lf 11745353871) (lf 11745353871)) (node (lf 34638307581975) (lf 1157507577135939598) (lf 34638307581975) (lf 34638307581975)) (node (lf 999917878962176150) (lf 765688905822715916) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2105599) (lf 9003083054849314373668) (lf 2105599) (lf 2105599))) (node (node (lf 102815008792731) (lf 9297933718055750565916) (lf 102815008792731) (lf 102815008792731)) (node (lf 12684992669) (lf 1098968476816801825) (lf 12684992669) (lf 12684992669)) (node (lf 8389369941) (lf 9529868302) (lf 8389369941) (lf 8389369941)) (node (lf 3244331) (lf 1071967769371164722) (lf 3244331) (lf 3244331))) (node (node (lf 12081004709) (lf 9150485872852442087464) (lf 12081004709) (lf 12081004709)) (node (lf 14027399367) (lf 14093918290) (lf 14027399367) (lf 14027399367)) (node (lf 16040911015) (lf 409620) (lf 16040911015) (lf 16040911015)) (lf 3424613))) (node (node (node (lf 22541129293829) (lf 7379400274593406222360) (lf 22541129293829) (lf 22541129293829)) (node (lf 131404458746023) (lf 9372081028500401651824) (lf 131404458746023) (lf 131404458746023)) (node (lf 16174948557) (lf 9224317867551502254088) (lf 16174948557) (lf 16174948557)) (node (lf 13872528070710125068344) (lf 7305676349792728727578) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 7674638256168252850316) (lf 7379535382582227583000) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416639157) (lf 10805690382) (lf 12416639157) (lf 12416639157)) (node (lf 16711885015) (lf 108861046964236) (lf 16711885015) (lf 16711885015)) (node (lf 3449251) (lf 7748524314949199642662) (lf 3449251) (lf 3449251))) (node (node (lf 85835946946058649289785356) (lf 8855419025868775440412) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12819292335) (lf 11141390374) (lf 12819292335) (lf 12819292335)) (node (lf 6376087639) (lf 9003083042754686468110) (lf 6376087639) (lf 6376087639)) (node (lf 3375425) (lf 9002920943954426413126) (lf 3375425) (lf 3375425))) (node (node (lf 22542605918217) (lf 7600896323561772761134) (lf 22542605918217) (lf 22542605918217)) (node (lf 129207314800843) (lf 76974940848136) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925291) (lf 15972810772) (lf 1925291) (lf 1925291)) (lf 3424633))) (node (node (node (lf 110512261243017) (lf 8043492068447412797464) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879702673) (lf 891801246032773128) (lf 11879702673) (lf 11879702673)) (node (lf 133055538446547) (lf 765688905285664780) (lf 133055538446547) (lf 133055538446547)) (node (lf 140204578857179) (lf 7453232293481722200100) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 47832447000599) (lf 8043708241229526974488) (lf 47832447000599) (lf 47832447000599)) (node (lf 67623924883483) (lf 111059332055060) (lf 67623924883483) (lf 67623924883483)) (node (lf 67626072694859) (lf 9529622542) (lf 67626072694859) (lf 67626072694859)) (node (lf 3277077) (lf 891806189405749290) (lf 3277077) (lf 3277077))) (node (node (lf 86441664369572614550798358) (lf 7600842271570151194654) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1548449) (lf 11409825834) (lf 1548449) (lf 1548449)) (node (lf 14966972575) (lf 747682203089190932) (lf 14966972575) (lf 14966972575)) (node (lf 3244363) (lf 130855440597066) (lf 3244363) (lf 3244363))) (node (node (lf 32438747504683) (lf 9371864822732938641460) (lf 32438747504683) (lf 32438747504683)) (node (lf 1712333) (lf 9126969352) (lf 1712333) (lf 1712333)) (node (lf 1957999) (lf 6272640665065582018582) (lf 1957999) (lf 1957999)) (lf 3383707))) (node (node (node (lf 112161729937549) (lf 8855193843688383250456) (lf 112161729937549) (lf 112161729937549)) (node (lf 93091568025198314593337364) (lf 1157516373094875148) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 84671790792716) (lf 1761367) (lf 1761367)) (node (lf 16980549853) (lf 11006263332) (lf 16980549853) (lf 16980549853))) (node (node (lf 84628054252200188107210760) (lf 7600770212876601507868) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094124077) (lf 1157515274522755098) (lf 4094124077) (lf 4094124077)) (node (lf 138003407855819) (lf 9224110705267177717774) (lf 138003407855819) (lf 138003407855819)) (node (lf 3473693) (lf 9224281857446180896810) (lf 3473693) (lf 3473693))) (node (node (lf 1319069) (lf 7896134291938117009438) (lf 1319069) (lf 1319069)) (node (lf 47834058006599) (lf 13288128545) (lf 47834058006599) (lf 47834058006599)) (node (lf 1777873) (lf 909818389160312852) (lf 1777873) (lf 1777873)) (lf 3473749)) (node (node (lf 90671650296583557193433100) (lf 9372062982216054931510) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912858300615) (lf 7748371176069194350600) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577380161132323012656) (lf 7453376400973216923670) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 6346391609265000529936)))) (node (node (node (node (lf 1237129) (lf 7600977371862391160848) (lf 1237129) (lf 1237129)) (node (lf 61026049810471) (lf 9298122896727891165262) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436465169) (lf 1098953083654127624) (lf 5436465169) (lf 5436465169)) (node (lf 136905641320629) (lf 6272631660065350516762) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1187857) (lf 7379508360984463310872) (lf 1187857) (lf 1187857)) (node (lf 855785096552431766) (lf 1157516373229092878) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1777753) (lf 9002776796880513089548) (lf 1777753) (lf 1777753)) (node (lf 3162371) (lf 137449960325156) (lf 3162371) (lf 3162371))) (node (node (lf 102265185861787) (lf 9371765730346996776988) (lf 102265185861787) (lf 102265185861787)) (node (lf 4228341815) (lf 11007172644) (lf 4228341815) (lf 4228341815)) (node (lf 8389369885) (lf 9002902898769591320590) (lf 8389369885) (lf 8389369885)) (node (lf 3391789) (lf 1071972167417741362) (lf 3391789) (lf 3391789))) (node (node (lf 161631296618535) (lf 7600842279266732589100) (lf 161631296618535) (lf 161631296618535)) (node (lf 1712329) (lf 1157562559160598638) (lf 1712329) (lf 1712329)) (node (lf 16712081609) (lf 1098987168514752532) (lf 16712081609) (lf 16712081609)) (lf 3342703))) (node (node (node (lf 40133852274697) (lf 8043483061248158040088) (lf 40133852274697) (lf 40133852274697)) (node (lf 8781505959783715651726) (lf 725156514947497992) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1728595) (lf 9224470989938833129480) (lf 1728595) (lf 1728595)) (node (lf 69827377979483) (lf 7748524308352129875994) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 29139004497941) (lf 8043618169236979400728) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416622761) (lf 88521021014036) (lf 12416622761) (lf 12416622761)) (node (lf 14564368537) (lf 115458116829196) (lf 14564368537) (lf 14564368537)) (node (lf 3383707) (lf 9224263840848648126502) (lf 3383707) (lf 3383707))) (node (node (lf 85837127663781805736230924) (lf 9372026939125384740892) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 17114325167) (lf 93469293297706) (lf 17114325167) (lf 17114325167)) (node (lf 6376054863) (lf 9224470993237368012814) (lf 6376054863) (lf 6376054863)) (node (lf 3506497) (lf 115462009143366) (lf 3506497) (lf 3506497))) (node (node (lf 97318121824421) (lf 9371783754641110941742) (lf 97318121824421) (lf 97318121824421)) (node (lf 128657491853515) (lf 8781289765007005958152) (lf 128657491853515) (lf 128657491853515)) (node (lf 16846250187) (lf 6125012669280108625942) (lf 16846250187) (lf 16846250187)) (lf 3187075))) (node (node (node (lf 42333143965709) (lf 9371657641756916432920) (lf 42333143965709) (lf 42333143965709)) (node (lf 32439284441139) (lf 945844441561317384) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135158293) (lf 945832893064839180) (lf 64327135158293) (lf 64327135158293)) (node (lf 9372081034555501134010) (lf 91270471270436) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1252047979033067543) (lf 8043744270026546003992) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 138001394393243) (lf 2105364) (lf 138001394393243) (lf 138001394393243)) (node (lf 104576584825608357357961290) (lf 9002686725987477143566) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3408153) (lf 1098971775351799850) (lf 3408153) (lf 3408153))) (node (node (lf 122608365592731) (lf 7896026205547059920926) (lf 122608365592731) (lf 122608365592731)) (node (lf 2105529) (lf 108862456250418) (lf 2105529) (lf 2105529)) (node (lf 761937) (lf 765702099425329172) (lf 761937) (lf 761937)) (node (lf 3391821) (lf 137452510462026) (lf 3391821) (lf 3391821))) (node (node (lf 163831125229611) (lf 9371846809433940754486) (lf 163831125229611) (lf 163831125229611)) (node (lf 1679501) (lf 7305586267904576503816) (lf 1679501) (lf 1679501)) (node (lf 69826438094895) (lf 7748380190965030502422) (lf 69826438094895) (lf 69826438094895)) (lf 6346364587667236257808))) (node (node (node (lf 1171471) (lf 6420241640352802766872) (lf 1171471) (lf 1171471)) (node (lf 103366442524836) (lf 891801246301208588) (lf 103366442524836) (lf 103366442524836)) (node (lf 52232641470535) (lf 7305649320498383061004) (lf 52232641470535) (lf 52232641470535)) (node (lf 115457138711704186097745982) (lf 8781541981979301953572) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 972878685320454294) (lf 8855148809891132719132) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4094074909) (lf 141297579343898) (lf 4094074909) (lf 4094074909)) (node (lf 9224371956933029675210) (lf 91268994875406) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3440927) (lf 9003083058147849257002) (lf 3440927) (lf 3440927))) (node (node (lf 24741763391493) (lf 9298140884738121613342) (lf 24741763391493) (lf 24741763391493)) (node (lf 179226167279687) (lf 1126008769299300422) (lf 179226167279687) (lf 179226167279687)) (node (lf 1712289) (lf 11140382740) (lf 1712289) (lf 1712289)) (lf 3424599)) (node (node (lf 103915460059301) (lf 9371864826031473524794) (lf 103915460059301) (lf 103915460059301)) (node (lf 131405532717255) (lf 9224110701968642834440) (lf 131405532717255) (lf 131405532717255)) (node (lf 1974449) (lf 9224263832052555104278) (lf 1974449) (lf 1974449)) (lf 7600770206279531741200)))) (node (node (node (node (lf 1368207) (lf 9372026932528314974224) (lf 1368207) (lf 1368207)) (node (lf 61026049777679) (lf 9298239990318203011150) (lf 61026049777679) (lf 61026049777679)) (node (lf 7583965257) (lf 8781541966586139164680) (lf 7583965257) (lf 7583965257)) (node (lf 136905641074869) (lf 90170288537626) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 44531361898505) (lf 7379517368183718068248) (lf 44531361898505) (lf 44531361898505)) (node (lf 3825655833) (lf 1157533965415399438) (lf 3825655833) (lf 3825655833)) (node (lf 5973401625) (lf 909804095509250060) (lf 5973401625) (lf 5973401625)) (node (lf 3252619) (lf 7748398214159633039398) (lf 3252619) (lf 3252619))) (node (node (lf 119859250970779) (lf 8855274910680699322396) (lf 119859250970779) (lf 119859250970779)) (node (lf 4228309023) (lf 1157518573862993958) (lf 4228309023) (lf 4228309023)) (node (lf 14832853149) (lf 8781559984283183562766) (lf 14832853149) (lf 14832853149)) (node (lf 3227955) (lf 1099009158747635762) (lf 3227955) (lf 3227955))) (node (node (lf 11745435815) (lf 8043618180232095678508) (lf 11745435815) (lf 11745435815)) (node (lf 1663051) (lf 16778535034) (lf 1663051) (lf 1663051)) (node (lf 136355549855944) (lf 1071967769371164692) (lf 136355549855944) (lf 136355549855944)) (lf 3457393))) (node (node (node (lf 9740205143287027277828) (lf 6641539518842936737816) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 3288719377) (lf 88519813005320) (lf 3288719377) (lf 3288719377)) (node (lf 185823505596499) (lf 639588116256112652) (lf 185823505596499) (lf 185823505596499)) (node (lf 1702429936701104218) (lf 111061009776666) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 46732801187861) (lf 8043681219631762702360) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622825) (lf 91270269943828) (lf 16711622825) (lf 16711622825)) (node (lf 1794139) (lf 675618010907705358) (lf 1794139) (lf 1794139)) (node (lf 3178765) (lf 111061815083046) (lf 3178765) (lf 3178765))) (node (node (lf 990895282853224588) (lf 7379454321087469649950) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 96718788214909369626001440) (lf 1157533967294447658) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070935) (lf 765694402843820052) (lf 14967070935) (lf 14967070935)) (node (lf 3211591) (lf 9224444002425929318470) (lf 3211591) (lf 3211591))) (node (node (lf 12416524455) (lf 8043708253324154880046) (lf 12416524455) (lf 12416524455)) (node (lf 1495245659191222284) (lf 747672307484491784) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 16980517037) (lf 738672805616582678) (lf 16980517037) (lf 16980517037)) (lf 3309947))) (node (node (node (lf 9887797112474236461060) (lf 6715371531134182948888) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 168229171806259) (lf 725157614727577612) (lf 168229171806259) (lf 168229171806259)) (node (lf 102762974726248130400632852) (lf 6124994649384040972300) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2072701) (lf 7453250307880231714852) (lf 2072701) (lf 2072701))) (node (node (lf 118209782161559) (lf 9372062965723380514840) (lf 118209782161559) (lf 118209782161559)) (node (lf 855787295844155546) (lf 1157518572789252118) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 138003542139083) (lf 84671925010446) (lf 138003542139083) (lf 138003542139083)) (node (lf 3522841) (lf 7748524317148222898218) (lf 3522841) (lf 3522841))) (node (node (lf 8191210140627843104918) (lf 8043618172535514284062) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9445588753034933305504) (lf 2105394) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827033) (lf 945846087204503572) (lf 1827033) (lf 1827033)) (node (lf 3162451) (lf 134154512400466) (lf 3162451) (lf 3162451))) (node (node (lf 102266259734699) (lf 8855364996966898057270) (lf 102266259734699) (lf 102266259734699)) (node (lf 52232104534087) (lf 6125012661583527231496) (lf 52232104534087) (lf 52232104534087)) (node (lf 140203773255855) (lf 9002776802378071228438) (lf 140203773255855) (lf 140203773255855)) (lf 7895891089861657165840))) (node (node (node (lf 43433863667727) (lf 7895981166252251250712) (lf 43433863667727) (lf 43433863667727)) (node (lf 134153036538020) (lf 945844441829752844) (lf 134153036538020) (lf 134153036538020)) (node (lf 12617996333166656897046) (lf 90169349013516) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 1153061709118423230) (lf 7748542328248197529636) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 32437673631771) (lf 6641584557038233780252) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389107741) (lf 10805788698) (lf 8389107741) (lf 8389107741)) (node (lf 9224362949183415074970) (lf 9002776797980024717326) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227943) (lf 137450362978346) (lf 3227943) (lf 3227943))) (node (node (lf 3557138469) (lf 7379481348182792060968) (lf 3557138469) (lf 3557138469)) (node (lf 14430052551) (lf 1157555959674814538) (lf 14430052551) (lf 14430052551)) (node (lf 1990891) (lf 909820588183601172) (lf 1990891) (lf 1990891)) (lf 3375457)) (node (node (lf 12684992683) (lf 9150566947541339553850) (lf 12684992683) (lf 12684992683)) (node (lf 131405532717199) (lf 7748380183268449107976) (lf 131405532717199) (lf 131405532717199)) (node (lf 137455330025682) (lf 9224281846451064619030) (lf 137455330025682) (lf 137455330025682)) (lf 6420241635954756255760))))) (node (node (node (node (node (lf 872488965) (lf 7600842263873569800208) (lf 872488965) (lf 872488965)) (node (lf 12684992677) (lf 9372081006510169096264) (lf 12684992677) (lf 12684992677)) (node (lf 8781587041621250719886) (lf 9002776794681489833992) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8121131061) (lf 9003083047152732979222) (lf 8121131061) (lf 8121131061))) (node (node (lf 11745239183) (lf 7379481339386699038744) (lf 11745239183) (lf 11745239183)) (node (lf 31339772698647) (lf 88520215658510) (lf 31339772698647) (lf 31339772698647)) (node (lf 122609976631447) (lf 7748380185467472363532) (lf 122609976631447) (lf 122609976631447)) (node (lf 1056893) (lf 8781596025174830497828) (lf 1056893) (lf 1056893))) (node (node (lf 1270064574955225115) (lf 7600833263271384809500) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12685058221) (lf 909817295487451172) (lf 12685058221) (lf 12685058221)) (node (lf 8389369947) (lf 945833992576712718) (lf 8389369947) (lf 8389369947)) (node (lf 3424553) (lf 13288128562) (lf 3424553) (lf 3424553))) (node (node (lf 98967590600869) (lf 8043618178033072422952) (lf 98967590600869) (lf 98967590600869)) (node (lf 44535120453641) (lf 1157559258746617938) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892551) (lf 111055640870932) (lf 1892551) (lf 1892551)) (lf 3514795))) (node (node (node (lf 891803995751956616) (lf 6420169582758764707864) (lf 891803995751956616) (lf 891803995751956616)) (node (lf 105015105904783) (lf 9372081014206750490710) (lf 105015105904783) (lf 105015105904783)) (node (lf 16174948559) (lf 9002920909869565952008) (lf 16174948559) (lf 16174948559)) (node (lf 1135043461982617780) (lf 7748380193164053757978) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 82209907429036952849055752) (lf 8043600154838469885976) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3825541145) (lf 1157555955648282638) (lf 3825541145) (lf 3825541145)) (node (lf 8120901657) (lf 7748524300655548481548) (lf 8120901657) (lf 8120901657)) (node (lf 3326211) (lf 1071947978161668134) (lf 3326211) (lf 3326211))) (node (node (lf 33537051025421) (lf 8043699236229295472668) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819325103) (lf 1071947981584711718) (lf 12819325103) (lf 12819325103)) (node (lf 14832738461) (lf 9002956941965119864846) (lf 14832738461) (lf 14832738461)) (node (lf 3424565) (lf 16778215474) (lf 3424565) (lf 3424565))) (node (node (lf 1035927981531660455) (lf 7600869301964008489006) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 181425459019851) (lf 7453115184498247565320) (lf 181425459019851) (lf 181425459019851)) (node (lf 1958123) (lf 1098993765584617492) (lf 1958123) (lf 1958123)) (lf 3252619))) (node (node (node (lf 11342651529) (lf 7600770210677578252312) (lf 11342651529) (lf 11342651529)) (node (lf 7583703057) (lf 1157516372826439688) (lf 7583703057) (lf 7583703057)) (node (lf 119861130461395) (lf 693631310173995020) (lf 119861130461395) (lf 119861130461395)) (node (lf 140204713140443) (lf 6272640672762163413028) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1237015) (lf 7896125281440327368728) (lf 1237015) (lf 1237015)) (node (lf 32439015923739) (lf 17247387668) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909905995) (lf 945833992576466958) (lf 52232909905995) (lf 52232909905995)) (node (lf 3457297) (lf 130853024677926) (lf 3457297) (lf 3457297))) (node (node (lf 52231030431771) (lf 8043555122140730982430) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105535) (lf 1157555957527330858) (lf 2105535) (lf 2105535)) (node (lf 17114587351) (lf 10066509844) (lf 17114587351) (lf 17114587351)) (node (lf 3424585) (lf 115462277578826) (lf 3424585) (lf 3424585))) (node (node (lf 12416524425) (lf 9372080992216517935150) (lf 12416524425) (lf 12416524425)) (node (lf 13758980237) (lf 945830694041583624) (lf 13758980237) (lf 13758980237)) (node (lf 131957100478636) (lf 9002749780780306956310) (lf 131957100478636) (lf 131957100478636)) (lf 3473789))) (node (node (node (lf 112711552966797) (lf 7822176175558769311768) (lf 112711552966797) (lf 112711552966797)) (node (lf 64324987412501) (lf 738678858970333196) (lf 64324987412501) (lf 64324987412501)) (node (lf 16443449557) (lf 6051225687487578062860) (lf 16443449557) (lf 16443449557)) (node (lf 14020102025498824769596) (lf 909817289648783396) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 31337759301653) (lf 6715326497336932417564) (lf 31337759301653) (lf 31337759301653)) (node (lf 1126004372998013082) (lf 1157555956185153558) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 138003676356811) (lf 7453223274187839537166) (lf 138003676356811) (lf 138003676356811)) (node (lf 3375389) (lf 7748542331546732412970) (lf 3375389) (lf 3375389))) (node (node (lf 270361) (lf 7600977379558972555294) (lf 270361) (lf 270361)) (node (lf 1736904) (lf 1071965573770756166) (lf 1736904) (lf 1736904)) (node (lf 1810641) (lf 765703198936973332) (lf 1810641) (lf 1810641)) (lf 3342675)) (node (node (lf 33538124898341) (lf 9150666024534118629430) (lf 33538124898341) (lf 33538124898341)) (node (lf 61029271330887) (lf 738665109035188232) (lf 61029271330887) (lf 61029271330887)) (node (lf 9372026984762097385646) (lf 945838390623223830) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 7600761199080276983824)))) (node (node (node (node (lf 2483134469) (lf 9371765723749927010320) (lf 2483134469) (lf 2483134469)) (node (lf 26941189349415) (lf 9372062994310682837068) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436465229) (lf 909801896485994504) (lf 5436465229) (lf 5436465229)) (node (lf 68727329169461) (lf 9224470997635414523926) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13892837519) (lf 9150368770466037219352) (lf 13892837519) (lf 13892837519)) (node (lf 855785096552431766) (lf 725164211931660302) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 972895731106496662) (lf 7305676342096147333132) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2105597) (lf 130852890460196) (lf 2105597) (lf 2105597))) (node (node (lf 120407194837147) (lf 7600842270470639566876) (lf 120407194837147) (lf 120407194837147)) (node (lf 16980091053) (lf 1098968477689872420) (lf 16980091053) (lf 16980091053)) (node (lf 6241820701) (lf 1125977980355887118) (lf 6241820701) (lf 6241820701)) (node (lf 3260715) (lf 1098989367538040882) (lf 3260715) (lf 3260715))) (node (node (lf 1368103) (lf 9298059825442386935848) (lf 1368103) (lf 1368103)) (node (lf 14564270279) (lf 17248698450) (lf 14564270279) (lf 14564270279)) (node (lf 16175128777) (lf 909835981346619412) (lf 16175128777) (lf 16175128777)) (lf 3539301))) (node (node (node (lf 40133315338245) (lf 7526974227183351070744) (lf 40133315338245) (lf 40133315338245)) (node (lf 7010555477762724118670) (lf 9372081032898448162936) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027432081) (lf 130851011411976) (lf 14027432081) (lf 14027432081)) (node (lf 16712114361) (lf 93468823470106) (lf 16712114361) (lf 16712114361))) (node (node (lf 7674638256168252850312) (lf 7527109335172172431384) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416639145) (lf 17248141326) (lf 12416639145) (lf 12416639145)) (node (lf 14564384921) (lf 9224263826554996965388) (lf 14564384921) (lf 14564384921)) (node (lf 3482023) (lf 8781541983078813581350) (lf 3482023) (lf 3482023))) (node (node (lf 85837127537679366701088780) (lf 9150566931048665137180) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12819292319) (lf 17248337958) (lf 12819292319) (lf 12819292319)) (node (lf 6376087631) (lf 130851414065166) (lf 6376087631) (lf 6376087631)) (node (lf 3408193) (lf 111063962566726) (lf 3408193) (lf 3408193))) (node (node (lf 26940786663433) (lf 8043618181331607306286) (lf 26940786663433) (lf 26940786663433)) (node (lf 1053962173398221003) (lf 639585915219591176) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16846282987) (lf 16375513108) (lf 16846282987) (lf 16846282987)) (lf 3449251))) (node (node (node (lf 900812294652559497) (lf 8855148807692109463576) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11879686313) (lf 1157533965012746248) (lf 11879686313) (lf 11879686313)) (node (lf 1744981) (lf 76969169551372) (lf 1744981) (lf 1744981)) (node (lf 140204578857147) (lf 7748380198661611896868) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 47832447049751) (lf 9150512885654113337368) (lf 47832447049751) (lf 47832447049751)) (node (lf 94905178124558541550665754) (lf 141300800765972) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 50033349713947) (lf 6272568603073497448462) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211543) (lf 909820588183666730) (lf 3211543) (lf 3211543))) (node (node (lf 86441664369572614550798350) (lf 6862999530218191224862) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105533) (lf 11409563690) (lf 2105533) (lf 2105533)) (node (lf 17114587295) (lf 765696601867108372) (lf 17114587295) (lf 17114587295)) (node (lf 3260747) (lf 9224444004624952574026) (lf 3260747) (lf 3260747))) (node (node (lf 1342104577880981547) (lf 9372026952319524274228) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 14027432077) (lf 6051207670890045292552) (lf 14027432077) (lf 14027432077)) (node (lf 69826572574799) (lf 747680004871340054) (lf 69826572574799) (lf 69826572574799)) (lf 3441023))) (node (node (node (lf 918828892453732493) (lf 9150341748868272947224) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 93091568025198314593222676) (lf 765700456734605324) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48934106587207) (lf 6125057699778824273932) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445872513900345000124) (lf 1125990074983792676) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 84628054252200188107194376) (lf 7822131141761518780444) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4094124061) (lf 747686059164614682) (lf 4094124061) (lf 4094124061)) (node (lf 120410684874907) (lf 7305658328797149446158) (lf 120410684874907) (lf 120410684874907)) (node (lf 3490077) (lf 9002956957358282653738) (lf 3490077) (lf 3490077))) (node (node (lf 1319065) (lf 8043744273325080887326) (lf 1319065) (lf 1319065)) (node (lf 1468220762757857351) (lf 13288874054) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2105561) (lf 945847186716147732) (lf 2105561) (lf 2105561)) (lf 3490133)) (node (node (lf 11068316686594672508940) (lf 9372080996614564446262) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 131405666967755) (lf 8781388844198808289288) (lf 131405666967755) (lf 131405666967755)) (node (lf 1657395039200477232) (lf 8781541974282720559126) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 6715326490739862650896)))) (node (node (node (node (lf 1368201) (lf 7896125277042280857616) (lf 1368201) (lf 1368201)) (node (lf 34637770743823) (lf 9371909873022863589454) (lf 34637770743823) (lf 34637770743823)) (node (lf 5436448841) (lf 9127215112) (lf 5436448841) (lf 5436448841)) (node (lf 139104664576213) (lf 738675004639838234) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9346855575561) (lf 7600869289869380583448) (lf 9346855575561) (lf 9346855575561)) (node (lf 1515577) (lf 765700456868823054) (lf 1515577) (lf 1515577)) (node (lf 5973401685) (lf 93467883945996) (lf 5973401685) (lf 5973401685)) (node (lf 3195139) (lf 765703199473877030) (lf 3195139) (lf 3195139))) (node (node (lf 119857371906203) (lf 7527109337371195686940) (lf 119857371906203) (lf 119857371906203)) (node (lf 4228341791) (lf 11006910500) (lf 4228341791) (lf 4228341791)) (node (lf 14832853205) (lf 108861181181966) (lf 14832853205) (lf 14832853205)) (node (lf 3457325) (lf 1098993765584617522) (lf 3457325) (lf 3457325))) (node (node (lf 161631833489447) (lf 8855220876281263800364) (lf 161631833489447) (lf 161631833489447)) (node (lf 14027399305) (lf 16375881844) (lf 14027399305) (lf 14027399305)) (node (lf 16712081577) (lf 13288128532) (lf 16712081577) (lf 16712081577)) (lf 3375473))) (node (node (node (lf 40134926016521) (lf 6198817661073102192664) (lf 40134926016521) (lf 40134926016521)) (node (lf 8781505959783715618958) (lf 1157502079175065608) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 50033618231379) (lf 137448081276936) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827377979451) (lf 9002902905366661087258) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 46731190542357) (lf 7600959361861928157208) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622745) (lf 141297579147284) (lf 12416622745) (lf 12416622745)) (node (lf 16711885001) (lf 9003083041655174840332) (lf 16711885001) (lf 16711885001)) (node (lf 3178761) (lf 7748542329347709157414) (lf 3178761) (lf 3178761))) (node (node (lf 103914386186381) (lf 6641584558137745408030) (lf 103914386186381) (lf 103914386186381)) (node (lf 17114325151) (lf 141298653085738) (lf 17114325151) (lf 17114325151)) (node (lf 8523604055) (lf 137448483930126) (lf 8523604055) (lf 8523604055)) (node (lf 3522881) (lf 9224317901636362715206) (lf 3522881) (lf 3522881))) (node (node (lf 101716168335525) (lf 9371864819434403758126) (lf 101716168335525) (lf 101716168335525)) (node (lf 128657491869899) (lf 78074452492296) (lf 128657491869899) (lf 128657491869899)) (node (lf 16846250155) (lf 84672461881366) (lf 16846250155) (lf 16846250155)) (lf 3219847))) (node (node (node (lf 42334217707533) (lf 6346436649659320827928) (lf 42334217707533) (lf 42334217707533)) (node (lf 1378133375436881971) (lf 1157555955245629448) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 64327403610133) (lf 1098955282677137420) (lf 64327403610133) (lf 64327403610133)) (node (lf 9372081034554964132026) (lf 9224119724561060380708) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1252047979033116695) (lf 9150548914451132366872) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 138001528610987) (lf 137449758998548) (lf 138001528610987) (lf 138001528610987)) (node (lf 104576584825608357357961242) (lf 82472901722126) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3424537) (lf 11408916522) (lf 3424537) (lf 3424537))) (node (node (lf 122606218043535) (lf 7379535385880762466334) (lf 122606218043535) (lf 122606218043535)) (node (lf 1450145) (lf 111061479538738) (lf 1450145) (lf 1450145)) (node (lf 1056861) (lf 90163309215764) (lf 1056861) (lf 1056861)) (node (lf 3457357) (lf 9003083080138081812562) (lf 3457357) (lf 3457357))) (node (node (lf 102816082665643) (lf 9371864823832450269238) (lf 102816082665643) (lf 102816082665643)) (node (lf 1695823) (lf 82472499068936) (lf 1695823) (lf 1695823)) (node (lf 1648379043718479918) (lf 91269531746326) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 6420151563962208682000))) (node (node (node (lf 25840603766799) (lf 7379472332187444281368) (lf 25840603766799) (lf 25840603766799)) (node (lf 1098981675520925860) (lf 1157533965281181708) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 52232641470487) (lf 7453223273088327909388) (lf 52232641470487) (lf 52232641470487)) (node (lf 14093889002892771967038) (lf 9002902910864219226148) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 7969822190145161576584) (lf 9150296715071022415900) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8389107765) (lf 891801247240732698) (lf 8389107765) (lf 8389107765)) (node (lf 8191345281055680184474) (lf 765690005334343694) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3522847) (lf 130853293113386) (lf 3522847) (lf 3522847))) (node (node (lf 3020234789) (lf 9371927861033094037534) (lf 3020234789) (lf 3020234789)) (node (lf 179226167328839) (lf 1157562556476244038) (lf 179226167328839) (lf 179226167328839)) (node (lf 9445732885817342951584) (lf 1125991174495322132) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3473751)) (node (node (lf 95119232770189) (lf 8043735281518988918842) (lf 95119232770189) (lf 95119232770189)) (node (lf 113813078204559) (lf 6272640657369000624136) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846332147) (lf 7748542320551616135190) (lf 16846332147) (lf 16846332147)) (lf 7895918111459421437968)))) (node (node (node (node (lf 1630351) (lf 9372080975723843518480) (lf 1630351) (lf 1630351)) (node (lf 97318524510351) (lf 9372026966613175435342) (lf 97318524510351) (lf 97318524510351)) (node (lf 5436416017) (lf 9002902895471056437256) (lf 5436416017) (lf 5436416017)) (node (lf 139104664330421) (lf 9224110711864247484442) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 44531361882121) (lf 7527091320773662916632) (lf 44531361882121) (lf 44531361882121)) (node (lf 8120639543) (lf 909815644944941070) (lf 8120639543) (lf 8120639543)) (node (lf 8120901717) (lf 945832893065084940) (lf 8120901717) (lf 8120901717)) (node (lf 3260675) (lf 93469628776486) (lf 3260675) (lf 3260675))) (node (node (lf 1286173) (lf 9150422815860589019164) (lf 1286173) (lf 1286173)) (node (lf 8523341879) (lf 891803996489564198) (lf 8523341879) (lf 8523341879)) (node (lf 14832804045) (lf 9002920913168100835342) (lf 14832804045) (lf 14832804045)) (node (lf 3277107) (lf 15972810802) (lf 3277107) (lf 3277107))) (node (node (lf 12282306727) (lf 7600977387255553949740) (lf 12282306727) (lf 12282306727)) (node (lf 50033081294923) (lf 16778272890) (lf 50033081294923) (lf 50033081294923)) (node (lf 136355549855912) (lf 1098989367538040852) (lf 136355549855912) (lf 136355549855912)) (lf 3482023))) (node (node (node (lf 9740205152083120300036) (lf 6715326495137909162008) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 3288702993) (lf 141296371138568) (lf 3288702993) (lf 3288702993)) (node (lf 120410953392339) (lf 7305550241306580729868) (lf 120410953392339) (lf 120410953392339)) (node (lf 1702429936701104186) (lf 115459056353306) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 46732801122309) (lf 8855337958876459368472) (lf 46732801122309) (lf 46732801122309)) (node (lf 16711622809) (lf 141298384551956) (lf 16711622809) (lf 16711622809)) (node (lf 51133398278219) (lf 738668406630416398) (lf 51133398278219) (lf 51133398278219)) (node (lf 3244301) (lf 8781596026274342125606) (lf 3244301) (lf 3244301))) (node (node (lf 1302559) (lf 8043537107742221467678) (lf 1302559) (lf 1302559)) (node (lf 1564861) (lf 909820594022334506) (lf 1564861) (lf 1564861)) (node (lf 14967070927) (lf 891795194289242132) (lf 14967070927) (lf 14967070927)) (node (lf 3227975) (lf 134153707094086) (lf 3227975) (lf 3227975))) (node (node (lf 11342766217) (lf 9150512897748741242926) (lf 11342766217) (lf 11342766217)) (node (lf 14027432139) (lf 765686706262409224) (lf 14027432139) (lf 14027432139)) (node (lf 16174915757) (lf 7305649325995941199894) (lf 16174915757) (lf 16174915757)) (lf 3342715))) (node (node (node (lf 9887797121270329483268) (lf 6862945483724127797272) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1482805) (lf 88520081440780) (lf 1482805) (lf 1482805)) (node (lf 12544308438262711230484) (lf 6272568601973985820684) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 14020102025499227619420) (lf 7748398213060121411620) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14429708439) (lf 9372080980121890029592) (lf 14429708439) (lf 14429708439)) (node (lf 1126004373065261226) (lf 1157533965952270358) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 121510733373595) (lf 6125057700878335901710) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195163) (lf 8781541985277836836906) (lf 3195163) (lf 3195163))) (node (node (lf 8191210140627843072142) (lf 8855274911780210950174) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 14295867593) (lf 141304022384690) (lf 14295867593) (lf 14295867593)) (node (lf 1827025) (lf 1071946878649925652) (lf 1827025) (lf 1827025)) (node (lf 3195219) (lf 137453047332946) (lf 3195219) (lf 3195219))) (node (node (lf 128654538801323) (lf 9298086854736732602422) (lf 128654538801323) (lf 128654538801323)) (node (lf 61028197556295) (lf 7305604282303086018568) (lf 61028197556295) (lf 61028197556295)) (node (lf 9372026984762366017742) (lf 93468555034646) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 8043465042451602014224))) (node (node (node (lf 1215997190170869775) (lf 8043555118842196099096) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 1098981675520925860) (lf 1071945231396356108) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 12617996333166656798742) (lf 9224110704167666089996) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 9445881521099197104318) (lf 8781559996377811468324) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 50029859676187) (lf 6862945485923151052828) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107381) (lf 17248239642) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956382669815962) (lf 93468018163726) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260711) (lf 909835981346619442) (lf 3260711) (lf 3260711))) (node (node (lf 3020201989) (lf 7379508369780556333096) (lf 3020201989) (lf 3020201989)) (node (lf 15503794375) (lf 1098989370558283850) (lf 15503794375) (lf 15503794375)) (node (lf 16242262246) (lf 1071950177184858132) (lf 16242262246) (lf 16242262246)) (lf 3408225)) (node (node (lf 11611234445) (lf 9298140900131284402234) (lf 11611234445) (lf 11611234445)) (node (lf 131405532684431) (lf 8781397851398063046664) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007157) (lf 8781596017478249103382) (lf 2007157) (lf 2007157)) (lf 7600833256674315042832))))) (node (node (node (node (node (lf 1409359877) (lf 7822203192758487072784) (lf 1409359877) (lf 1409359877)) (node (lf 11611185293) (lf 9371873843126332932172) (lf 11611185293) (lf 11611185293)) (node (lf 8781650092566125297806) (lf 93467615510536) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 66528305913909) (lf 130851950936086) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 13892722831) (lf 7600842268271616311320) (lf 13892722831) (lf 13892722831)) (node (lf 34638307680295) (lf 141296773791758) (lf 34638307680295) (lf 34638307680295)) (node (lf 999917878962176198) (lf 8781397853597086302220) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1056889) (lf 115459727441956) (lf 1056889) (lf 1056889))) (node (node (lf 1270064576834273307) (lf 7895981168451274506268) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12685058205) (lf 1157536165915082788) (lf 12685058205) (lf 12685058205)) (node (lf 6241869853) (lf 1071934784022134798) (lf 6241869853) (lf 6241869853)) (node (lf 3522857) (lf 1126008766681628722) (lf 3522857) (lf 3522857))) (node (node (lf 11544101029) (lf 7822320299542938452008) (lf 11544101029) (lf 11544101029)) (node (lf 1477229061658452038) (lf 14093533217) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 1892519) (lf 115454224252948) (lf 1892519) (lf 1892519)) (lf 3539297))) (node (node (node (lf 1122313) (lf 6715317487938654404632) (lf 1122313) (lf 1122313)) (node (lf 131404458746027) (lf 9372026973210245202010) (lf 131404458746027) (lf 131404458746027)) (node (lf 14027448465) (lf 111059801817096) (lf 14027448465) (lf 14027448465)) (node (lf 13872528070710125068344) (lf 8781397861293667696666) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 79724190736521) (lf 9150404799263056248856) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120639529) (lf 1098966829294845966) (lf 8120639529) (lf 8120639529)) (node (lf 14564384981) (lf 8781541968785162420236) (lf 14564384981) (lf 14564384981)) (node (lf 3350935) (lf 11140481062) (lf 3350935) (lf 3350935))) (node (node (lf 51129237069837) (lf 9371864809538799108124) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819325087) (lf 1157555957258895398) (lf 12819325087) (lf 12819325087)) (node (lf 16980353181) (lf 115458251046926) (lf 16980353181) (lf 16980353181)) (node (lf 3359035) (lf 7748542346939895201862) (lf 3359035) (lf 3359035))) (node (node (lf 1384489) (lf 7600878309163263246382) (lf 1384489) (lf 1384489)) (node (lf 120410416455883) (lf 7748263089678137262088) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056427) (lf 14093533204) (lf 2056427) (lf 2056427)) (lf 3375481))) (node (node (node (lf 13490135177) (lf 7822131139562495524888) (lf 13490135177) (lf 13490135177)) (node (lf 11879702701) (lf 765700456466169864) (lf 11879702701) (lf 11879702701)) (node (lf 133055269994707) (lf 738667307118788620) (lf 133055269994707) (lf 133055269994707)) (node (lf 139105067229371) (lf 747687701452734500) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 30238650343447) (lf 7822347312344609701912) (lf 30238650343447) (lf 30238650343447)) (node (lf 67623924949035) (lf 108862456250388) (lf 67623924949035) (lf 67623924949035)) (node (lf 67626341195851) (lf 1071934784021889038) (lf 67626341195851) (lf 67626341195851)) (node (lf 3490065) (lf 134151559610406) (lf 3490065) (lf 3490065))) (node (node (lf 34636696838159) (lf 6715398556030482104350) (lf 34636696838159) (lf 34636696838159)) (node (lf 1548473) (lf 1157559256062263338) (lf 1548473) (lf 1548473)) (node (lf 14967038111) (lf 1125982378402168852) (lf 14967038111) (lf 14967038111)) (node (lf 3457353) (lf 9224317903835385970762) (lf 3457353) (lf 3457353))) (node (node (lf 6789194545579406164104) (lf 9371765743541136310324) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14832738507) (lf 1071931485487005704) (lf 14832738507) (lf 14832738507)) (node (lf 138554170245292) (lf 90170020102166) (lf 138554170245292) (lf 138554170245292)) (lf 3506557))) (node (node (node (lf 94568470151309) (lf 7895963151853741735960) (lf 94568470151309) (lf 94568470151309)) (node (lf 64324987297813) (lf 1157515273583230988) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443482325) (lf 6125012663782550487052) (lf 16443482325) (lf 16443482325)) (node (lf 16980599029) (lf 945846087204618276) (lf 16980599029) (lf 16980599029))) (node (node (lf 48929945346069) (lf 6862900449926877265948) (lf 48929945346069) (lf 48929945346069)) (node (lf 1548349) (lf 10805755926) (lf 1548349) (lf 1548349)) (node (lf 122610245001371) (lf 7748371179367729233934) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391773) (lf 9002920928561263624234) (lf 3391773) (lf 3391773))) (node (node (lf 270353) (lf 7896125284738862252062) (lf 270353) (lf 270353)) (node (lf 1736908) (lf 1157555959406379078) (lf 1736908) (lf 1736908)) (node (lf 2105565) (lf 91262820859924) (lf 2105565) (lf 2105565)) (lf 3391829)) (node (node (lf 24741897609229) (lf 9298239977124063477814) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028197523471) (lf 7305649318299359805448) (lf 61028197523471) (lf 61028197523471)) (node (lf 9372022478413690945710) (lf 1071939182068645910) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 7895909104260166680592)))) (node (node (node (node (lf 2483200005) (lf 8043618164838932889616) (lf 2483200005) (lf 2483200005)) (node (lf 61026184060967) (lf 9372081008709192351820) (lf 61026184060967) (lf 61026184060967)) (node (lf 5436465225) (lf 945830694041829384) (lf 5436465225) (lf 5436465225)) (node (lf 13724936103172250435636) (lf 137449020801046) (lf 13724936103172250435636) (lf 13724936103172250435636))) (node (node (lf 13892968591) (lf 9371729699350954491928) (lf 13892968591) (lf 13892968591)) (node (lf 104465954168998) (lf 738678859104550926) (lf 104465954168998) (lf 104465954168998)) (node (lf 999917878962077846) (lf 7453250294686092181516) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 2105593) (lf 9224443983734231646244) (lf 2105593) (lf 2105593))) (node (node (lf 120409073885339) (lf 6862999529118679597084) (lf 120409073885339) (lf 120409073885339)) (node (lf 16980091037) (lf 1157559255659610148) (lf 16980091037) (lf 16980091037)) (node (lf 8389369933) (lf 7453376396575170412558) (lf 8389369933) (lf 8389369933)) (node (lf 3309867) (lf 13556596786) (lf 3309867) (lf 3309867))) (node (node (lf 30239724216359) (lf 9372026945722454507560) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646791) (lf 1157559260625666158) (lf 1646791) (lf 1646791)) (node (lf 16711999689) (lf 945864778902454292) (lf 16711999689) (lf 16711999689)) (lf 3285391))) (node (node (node (lf 40134925950981) (lf 7600761203478323494936) (lf 40134925950981) (lf 40134925950981)) (node (lf 8781505959783715651750) (lf 88520082333708) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027399313) (lf 9224443968341068857352) (lf 14027399313) (lf 14027399313)) (node (lf 1153058410180837560) (lf 891797393312727066) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 7674638256168252833928) (lf 7600896311467144855576) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416639129) (lf 1125988427059118094) (lf 12416639129) (lf 12416639129)) (node (lf 14564368585) (lf 9002920912068589207564) (lf 14564368585) (lf 14564368585)) (node (lf 3514795) (lf 9002902911963730853926) (lf 3514795) (lf 3514795))) (node (node (lf 85837127663781805736280084) (lf 9298140883638609985564) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 17114325175) (lf 1125991177113255974) (lf 17114325175) (lf 17114325175)) (node (lf 8523604059) (lf 9224443971639603740686) (lf 8523604059) (lf 8523604059)) (node (lf 3440961) (lf 9224281872839343685702) (lf 3440961) (lf 3440961))) (node (node (lf 10920724719606218145800) (lf 8855274920576303972398) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 119860593524939) (lf 6051171642093026263048) (lf 119860593524939) (lf 119860593524939)) (node (lf 16040943819) (lf 1126034055449444372) (lf 16040943819) (lf 16040943819)) (lf 3473785))) (node (node (node (lf 1155085) (lf 9150296712871999160344) (lf 1155085) (lf 1155085)) (node (lf 11879686289) (lf 909815644542287880) (lf 11879686289) (lf 11879686289)) (node (lf 48933972369429) (lf 891789696731086860) (lf 48933972369429) (lf 48933972369429)) (node (lf 138005018534075) (lf 8781397866791225835556) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 1252030385236410391) (lf 9371873814539030609944) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 103916399583387) (lf 141303619682324) (lf 103916399583387) (lf 103916399583387)) (node (lf 67626072694811) (lf 7453160223793056235534) (lf 67626072694811) (lf 67626072694811)) (node (lf 3277079) (lf 945849385739501610) (lf 3277079) (lf 3277079))) (node (node (lf 86441664369572614550765582) (lf 8043591150937750011934) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1515697) (lf 17248370730) (lf 1515697) (lf 1515697)) (node (lf 778329) (lf 10334978068) (lf 778329) (lf 778329)) (node (lf 3293515) (lf 134153975529546) (lf 3293515) (lf 3293515))) (node (node (lf 163830319906859) (lf 8043618185729653817398) (lf 163830319906859) (lf 163830319906859)) (node (lf 1810637) (lf 6124994647185017716744) (lf 1810637) (lf 1810637)) (node (lf 69826572574767) (lf 7305658333195195957270) (lf 69826572574767) (lf 69826572574767)) (lf 3539327))) (node (node (node (lf 112161730035853) (lf 9297915701458217795608) (lf 112161730035853) (lf 112161730035853)) (node (lf 134702591025317) (lf 1157518572118163468) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106587159) (lf 6272631652368769122316) (lf 48934106587159) (lf 48934106587159)) (node (lf 2089087) (lf 7453376408669798318116) (lf 2089087) (lf 2089087))) (node (node (lf 828750302635278472) (lf 7895918118056491204636) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8389107771) (lf 1157518573057687578) (lf 8389107771) (lf 8389107771)) (node (lf 138003407855771) (lf 7453232281387094294542) (lf 138003407855771) (lf 138003407855771)) (node (lf 3359007) (lf 115460130095146) (lf 3359007) (lf 3359007))) (node (node (lf 1319057) (lf 8855419026968287068190) (lf 1319057) (lf 1319057)) (node (lf 1468220762757857351) (lf 13288611910) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1777825) (lf 1071947978161569812) (lf 1777825) (lf 1777825)) (lf 3539285)) (node (node (lf 11068316686594672459788) (lf 8043681238323460374586) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 114912858300559) (lf 9002749773083725561864) (lf 114912858300559) (lf 114912858300559)) (node (lf 1974511) (lf 9002902903167637831702) (lf 1974511) (lf 1974511)) (lf 6862900443329807499280)))) (node (node (node (node (lf 1630345) (lf 9371864802941729341456) (lf 1630345) (lf 1630345)) (node (lf 61026049810447) (lf 8855419053356566134862) (lf 61026049810447) (lf 61026049810447)) (node (lf 7583965261) (lf 7453376393276635529224) (lf 7583965261) (lf 7583965261)) (node (lf 139104933028053) (lf 7305649328194964455450) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 26939175854093) (lf 7896017195049270280216) (lf 26939175854093) (lf 26939175854093)) (node (lf 3825655861) (lf 88520215904270) (lf 3825655861) (lf 3825655861)) (node (lf 5973401673) (lf 9224137725765430362124) (lf 5973401673) (lf 5973401673)) (node (lf 3219847) (lf 7305676356389798494246) (lf 3219847) (lf 3219847))) (node (node (lf 981886983952629915) (lf 7822257242551085383708) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8523341883) (lf 17248321572) (lf 8523341883) (lf 8523341883)) (node (lf 14832853197) (lf 9224263827654508593166) (lf 14832853197) (lf 14832853197)) (node (lf 3506477) (lf 14093533234) (lf 3506477) (lf 3506477))) (node (node (lf 161631833538599) (lf 9371729710346070769708) (lf 161631833538599) (lf 161631833538599)) (node (lf 1777865) (lf 17248977012) (lf 1777865) (lf 1777865)) (node (lf 16174882985) (lf 1126008766681628692) (lf 16174882985) (lf 16174882985)) (lf 3408241))) (node (node (node (lf 40134926082057) (lf 6346391613663047041048) (lf 40134926082057) (lf 40134926082057)) (node (lf 8781505959233624260750) (lf 725157614459142152) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 185823237144659) (lf 639588114242846732) (lf 185823237144659) (lf 185823237144659)) (node (lf 68727731871803) (lf 108861986488346) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 29138736029701) (lf 7822320290746845429784) (lf 29138736029701) (lf 29138736029701)) (node (lf 16711622837) (lf 90170758299668) (lf 16711622837) (lf 16711622837)) (node (lf 14564270233) (lf 130851279847436) (lf 14564270233) (lf 14564270233)) (node (lf 3211529) (lf 8781559997477323096102) (lf 3211529) (lf 3211529))) (node (node (lf 121506572230797) (lf 6715371534432717832222) (lf 121506572230797) (lf 121506572230797)) (node (lf 516145) (lf 891806195512819754) (lf 516145) (lf 516145)) (node (lf 6375989279) (lf 738672804676943892) (lf 6375989279) (lf 6375989279)) (node (lf 3547567) (lf 9003083073541012045894) (lf 3547567) (lf 3547567))) (node (node (lf 11342766245) (lf 7822347324439237607470) (lf 11342766245) (lf 11342766245)) (node (lf 1679437) (lf 675614712372822024) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 6125057705276382412822) (lf 15772246187) (lf 15772246187)) (lf 3244411))) (node (node (node (lf 42334217805837) (lf 6420223625954293252120) (lf 42334217805837) (lf 42334217805837)) (node (lf 168228903354419) (lf 1157559253780561928) (lf 168228903354419) (lf 168228903354419)) (node (lf 64327672045589) (lf 9395404812) (lf 64327672045589) (lf 64327672045589)) (node (lf 9298289549712696230074) (lf 765702099962249252) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10671562903) (lf 9298239960631389061144) (lf 10671562903) (lf 10671562903)) (node (lf 138001528610971) (lf 1157516373765963798) (lf 138001528610971) (lf 138001528610971)) (node (lf 121510733439179) (lf 9224047654872394416142) (lf 121510733439179) (lf 121510733439179)) (node (lf 3473689) (lf 1125993373518676010) (lf 3473689) (lf 3473689))) (node (node (lf 7010483411371519295630) (lf 7527109338470707314718) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 2105521) (lf 141303619682354) (lf 2105521) (lf 2105521)) (node (lf 106390194915959185433296928) (lf 891802890870751252) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3490125) (lf 130855977467986) (lf 3490125) (lf 3490125))) (node (node (lf 129205167038635) (lf 7896134305132256542774) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535523139655) (lf 9224047651573859532808) (lf 44535523139655) (lf 44535523139655)) (node (lf 1648386740299874350) (lf 7305676347593705472022) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 7526956208386795044880))) (node (node (node (lf 43432789811215) (lf 7527046284777389129752) (lf 43432789811215) (lf 43432789811215)) (node (lf 134153036562613) (lf 909815644810723340) (lf 134153036562613) (lf 134153036562613)) (node (lf 47834326425623) (lf 7748371178268217606156) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204578824415) (lf 108862657576996) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 972878685320454280) (lf 9297870667660967264284) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4094009373) (lf 1071945232335880218) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956933029675162) (lf 7453250295785603809294) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3309861) (lf 134151828045866) (lf 3309861) (lf 3309861))) (node (node (lf 3557105701) (lf 9372026940224896368670) (lf 3557105701) (lf 3557105701)) (node (lf 118211393167559) (lf 945866983227408458) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925351) (lf 93461844148244) (lf 1925351) (lf 1925351)) (lf 3359067)) (node (node (lf 11611234469) (lf 8043744288718243676218) (lf 11611234469) (lf 11611234469)) (node (lf 131406606491851) (lf 747672308289945608) (lf 131406606491851) (lf 131406606491851)) (node (lf 16443662547) (lf 9002920917566147346454) (lf 16443662547) (lf 16443662547)) (lf 8043492064049366286352)))) (node (node (node (node (lf 1368215) (lf 5829873772398985314328) (lf 1368215) (lf 1368215)) (node (lf 131403519221927) (lf 9372081009808703979598) (lf 131403519221927) (lf 131403519221927)) (node (lf 7583965201) (lf 108860778528776) (lf 7583965201) (lf 7583965201)) (node (lf 1135043461982863572) (lf 6272640667264605274138) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 82208726765350394861289480) (lf 7600878297068635340824) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 3825639465) (lf 1157536164438687758) (lf 3825639465) (lf 3825639465)) (node (lf 5973385241) (lf 1071933684510507020) (lf 5973385241) (lf 5973385241)) (node (lf 3285391) (lf 9224137740059081523238) (lf 3285391) (lf 3285391))) (node (node (lf 15944730714125) (lf 9297996768450533867548) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228243487) (lf 1157533967026012198) (lf 4228243487) (lf 4228243487)) (node (lf 16980353237) (lf 111060204470286) (lf 16980353237) (lf 16980353237)) (node (lf 3309875) (lf 1126030756914511922) (lf 3309875) (lf 3309875))) (node (node (lf 15503532199) (lf 8855364991469339918380) (lf 15503532199) (lf 15503532199)) (node (lf 1486237360290627659) (lf 17249026170) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 131956832010408) (lf 13556596756) (lf 131956832010408) (lf 131956832010408)) (lf 3506545))) (node (node (node (lf 9740205152083657170948) (lf 6862900447727854010392) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 7583703085) (lf 1157507576733286408) (lf 7583703085) (lf 7583703085)) (node (lf 133605361361107) (lf 7748272099076415275020) (lf 133605361361107) (lf 133605361361107)) (node (lf 1702428837122097210) (lf 130852219371546) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 10182981046451145187332) (lf 9150485864056349065240) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1531963) (lf 93469293232148) (lf 1531963) (lf 1531963)) (node (lf 67626206978123) (lf 78068681179150) (lf 67626206978123) (lf 67626206978123)) (node (lf 3211535) (lf 9002956955159259398182) (lf 3211535) (lf 3211535))) (node (node (lf 17044242358287) (lf 6862963501421172195358) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564857) (lf 1157536166317735978) (lf 1564857) (lf 1564857)) (node (lf 17114587355) (lf 909809593067159572) (lf 17114587355) (lf 17114587355)) (node (lf 3260743) (lf 9224471024023693590598) (lf 3260743) (lf 3260743))) (node (node (lf 11879653541) (lf 9298086850338686091310) (lf 11879653541) (lf 11879653541)) (node (lf 114912724082829) (lf 74770146295816) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980222125) (lf 7453223278585886048278) (lf 16980222125) (lf 16980222125)) (lf 3391869))) (node (node (node (lf 9887797121271134789636) (lf 7379454317788934766616) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 33538661834773) (lf 76974471151628) (lf 33538661834773) (lf 33538661834773)) (node (lf 14564368595) (lf 7305586270103599759372) (lf 14564368595) (lf 14564368595)) (node (lf 14020102025499227619388) (lf 93469494558756) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 963870386419859607) (lf 6198817663272125448220) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1126004373065261210) (lf 909815645481811990) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 122610245066955) (lf 6272631653468280750094) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244315) (lf 9002902914162754109482) (lf 3244315) (lf 3244315))) (node (node (lf 1318945) (lf 9150422816960100646942) (lf 1318945) (lf 1318945)) (node (lf 14228750536) (lf 909835987185123398) (lf 14228750536) (lf 14228750536)) (node (lf 2105567) (lf 1098968476816801812) (lf 2105567) (lf 2105567)) (node (lf 3227987) (lf 134156391448686) (lf 3227987) (lf 3227987))) (node (node (lf 128655344107691) (lf 9371900852629469298742) (lf 128655344107691) (lf 128655344107691)) (node (lf 43435743043599) (lf 84671522357256) (lf 43435743043599) (lf 43435743043599)) (node (lf 9372026984762366017710) (lf 9224137731262988501014) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 5829873768000938803216))) (node (node (node (lf 1216014782356914191) (lf 6641611576436974796824) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 1499191) (lf 1157559254048997388) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 6272640659568023879692) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153061708313116862) (lf 9002920925262728740900) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 50031738724379) (lf 7379454319987958022172) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107373) (lf 1157562553523453978) (lf 12685107373) (lf 12685107373)) (node (lf 1810525) (lf 9224137726864941989902) (lf 1810525) (lf 1810525)) (node (lf 3309863) (lf 945864778902454322) (lf 3309863) (lf 3309863))) (node (node (lf 3557072901) (lf 7822230227550390878248) (lf 3557072901) (lf 3557072901)) (node (lf 14430101703) (lf 1157559258209747018) (lf 14430101703) (lf 14430101703)) (node (lf 958501) (lf 1098971775351734292) (lf 958501) (lf 958501)) (lf 3440993)) (node (node (lf 97318390243469) (lf 9371927876426256826426) (lf 97318390243469) (lf 97318390243469)) (node (lf 131406606491791) (lf 91268592222216) (lf 131406606491791) (lf 131406606491791)) (node (lf 8389599349) (lf 9002956946363166375958) (lf 8389599349) (lf 8389599349)) (lf 7895981161854204739600))))) (node (node (node (node (node (lf 2483101701) (lf 7895990169053459496976) (lf 2483101701) (lf 2483101701)) (node (lf 6936768500368374268044) (lf 9371927886321861476428) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781650092566125265038) (lf 9224137723566407106568) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8389566549) (lf 9224443976037650251798) (lf 8389566549) (lf 8389566549))) (node (node (lf 113811198713999) (lf 7895990173451506008088) (lf 113811198713999) (lf 113811198713999)) (node (lf 30239992635415) (lf 725162012908371982) (lf 30239992635415) (lf 30239992635415)) (node (lf 8191327264458147414166) (lf 91268860657676) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1056881) (lf 9224317882944665042980) (lf 1056881) (lf 1056881))) (node (node (lf 1270064576834289691) (lf 8043555121041219354652) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 16980091061) (lf 1157540563961659428) (lf 16980091061) (lf 16980091061)) (node (lf 6241820749) (lf 1098956382189010958) (lf 6241820749) (lf 6241820749)) (node (lf 3195179) (lf 945866977925742642) (lf 3195179) (lf 3195179))) (node (node (lf 12080971941) (lf 7896107275837910876200) (lf 12080971941) (lf 12080971941)) (node (lf 1477229061658451976) (lf 14094180434) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 16040911047) (lf 130849266090004) (lf 16040911047) (lf 16040911047)) (lf 3391845))) (node (node (node (lf 13745036271621) (lf 6862891440528599253016) (lf 13745036271621) (lf 13745036271621)) (node (lf 131403384971407) (lf 9372063014101892137072) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027432137) (lf 115457848393736) (lf 14027432137) (lf 14027432137)) (node (lf 1693423836756377656) (lf 91269800181786) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 7674566190327676371080) (lf 9371765728147973521432) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8120639513) (lf 1157559254183215118) (lf 8120639513) (lf 8120639513)) (node (lf 14564384969) (lf 9002902897670079692812) (lf 14564384969) (lf 14564384969)) (node (lf 3416479) (lf 7453376409769309945894) (lf 3416479) (lf 3416479))) (node (node (lf 51131384569883) (lf 8043735265026314502172) (lf 51131384569883) (lf 51131384569883)) (node (lf 17114325179) (lf 1157559255793827878) (lf 17114325179) (lf 17114325179)) (node (lf 1826911) (lf 9224317870850037137422) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 8781560015069509140550) (lf 3350935) (lf 3350935))) (node (node (lf 31338833174565) (lf 9371765740242601426990) (lf 31338833174565) (lf 31338833174565)) (node (lf 129207314784459) (lf 8781280757807751200776) (lf 129207314784459) (lf 129207314784459)) (node (lf 1925323) (lf 1099009158747635732) (lf 1925323) (lf 1925323)) (lf 3408249))) (node (node (node (lf 13490266249) (lf 7895918115857467949080) (lf 13490266249) (lf 13490266249)) (node (lf 11879702697) (lf 1157518571849728008) (lf 11879702697) (lf 11879702697)) (node (lf 133055538430163) (lf 747674506507747340) (lf 133055538430163) (lf 133055538430163)) (node (lf 139105067032763) (lf 7305658340891777351716) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 47830836387863) (lf 7896134288639582126104) (lf 47830836387863) (lf 47830836387863)) (node (lf 67623924949019) (lf 111061479538708) (lf 67623924949019) (lf 67623924949019)) (node (lf 67626341195803) (lf 1098956382188765198) (lf 67626341195803) (lf 67626341195803)) (node (lf 3178773) (lf 137450094542886) (lf 3178773) (lf 3178773))) (node (node (lf 52228882882575) (lf 7379481342685233922078) (lf 52228882882575) (lf 52228882882575)) (node (lf 1548465) (lf 11408850977) (lf 1548465) (lf 1548465)) (node (lf 17114587343) (lf 738675003700232212) (lf 17114587343) (lf 17114587343)) (node (lf 3195211) (lf 9003083075740035301450) (lf 3195211) (lf 3195211))) (node (node (lf 1400875) (lf 8043618184630142189620) (lf 1400875) (lf 1400875)) (node (lf 13758980237) (lf 1098953083653881864) (lf 13758980237) (lf 13758980237)) (node (lf 138554572898476) (lf 9224110709665224228886) (lf 138554572898476) (lf 138554572898476)) (lf 3359103))) (node (node (node (lf 112160656195725) (lf 8043537104443686584344) (lf 112160656195725) (lf 112160656195725)) (node (lf 93089501971846011145191444) (lf 747686058225090572) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1098999269854716114) (lf 7305604284502109274124) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16980599005) (lf 1071946878650040356) (lf 16980599005) (lf 16980599005))) (node (node (lf 84628054252200188107210772) (lf 7526983236581629083676) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4094124085) (lf 17248206870) (lf 4094124085) (lf 4094124085)) (node (lf 138003676356763) (lf 90169483231246) (lf 138003676356763) (lf 138003676356763)) (node (lf 3440925) (lf 111062083518506) (lf 3440925) (lf 3440925))) (node (node (lf 1319071) (lf 8043699237328807100446) (lf 1319071) (lf 1319071)) (node (lf 1630279) (lf 1157559257941311558) (lf 1630279) (lf 1630279)) (node (lf 1810593) (lf 891803990382395412) (lf 1810593) (lf 1810593)) (lf 3424597)) (node (node (lf 33538124898317) (lf 9372026953419035902006) (lf 33538124898317) (lf 33538124898317)) (node (lf 100949364644900102929432590) (lf 7453223270889304653832) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1974385) (lf 10066739222) (lf 1974385) (lf 1974385)) (lf 8043483056850111528976)))) (node (node (node (node (lf 1171593) (lf 8043681215233716191248) (lf 1171593) (lf 1171593)) (node (lf 25841409253391) (lf 8043744299713359953998) (lf 25841409253391) (lf 25841409253391)) (node (lf 7583965263) (lf 1071931485487251464) (lf 7583965263) (lf 7583965263)) (node (lf 136905641320661) (lf 6125057707475405668378) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 927837191354318991) (lf 6715425574329711493144) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 104465954168982) (lf 747686058359308302) (lf 104465954168982) (lf 104465954168982)) (node (lf 999917328870719638) (lf 7748398199865981878284) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2105585) (lf 134151425392676) (lf 2105585) (lf 2105585))) (node (node (lf 120409073901723) (lf 8043591149838238384156) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564735) (lf 11006148641) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 7748524301755060109326) (lf 6241755165) (lf 6241755165)) (node (lf 3326251) (lf 1126010965704917042) (lf 3326251) (lf 3326251))) (node (node (lf 1324087980348211239) (lf 9372080988917983051816) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 13490512009) (lf 17248927854) (lf 13490512009) (lf 13490512009)) (node (lf 15503794345) (lf 1071965570347876372) (lf 15503794345) (lf 15503794345)) (lf 3309935))) (node (node (node (lf 22541666230281) (lf 7895909108658213191704) (lf 22541666230281) (lf 22541666230281)) (node (lf 8781442908838841073806) (lf 88520216551438) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16174948497) (lf 134149546344456) (lf 16174948497) (lf 16174948497)) (node (lf 2056315) (lf 10335174682) (lf 2056315) (lf 2056315))) (node (node (lf 15944596496389) (lf 7896044216647034552344) (lf 15944596496389) (lf 15944596496389)) (node (lf 16711622839) (lf 141297310679060) (lf 16711622839) (lf 16711622839)) (node (lf 16711885013) (lf 111060070252556) (lf 16711885013) (lf 16711885013)) (node (lf 3547567) (lf 108862791794726) (lf 3547567) (lf 3547567))) (node (node (lf 85837127663781805736280076) (lf 9371927859933582409756) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819226783) (lf 1157562554328760358) (lf 12819226783) (lf 12819226783)) (node (lf 6376087583) (lf 134149948997646) (lf 6376087583) (lf 6376087583)) (node (lf 3473729) (lf 9002956972751445442630) (lf 3473729) (lf 3473729))) (node (node (lf 10920724719606218129416) (lf 9297996778346138517550) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 128656686547147) (lf 7748272096877392019464) (lf 128656686547147) (lf 128656686547147)) (node (lf 16040943787) (lf 16778215444) (lf 16040943787) (lf 16040943787)) (lf 3506553))) (node (node (node (lf 24740957921293) (lf 9297870665461944008728) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174686353) (lf 1157536164036034568) (lf 16174686353) (lf 16174686353)) (node (lf 51132995624981) (lf 909804095509004300) (lf 51132995624981) (lf 51132995624981)) (node (lf 9372081034555501134042) (lf 9002758795676143108132) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1252047977422454807) (lf 7896161310237346398232) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 138001394393259) (lf 1318932) (lf 138001394393259) (lf 138001394393259)) (node (lf 67626072629275) (lf 8781325797102559870990) (lf 67626072629275) (lf 67626072629275)) (node (lf 3293463) (lf 1071950177184923690) (lf 3293463) (lf 3293463))) (node (node (lf 122606218076303) (lf 7600878300367170224158) (lf 122606218076303) (lf 122606218076303)) (node (lf 1515681) (lf 1157562554597195818) (lf 1515681) (lf 1515681)) (node (lf 778321) (lf 747687700647411732) (lf 778321) (lf 778321)) (node (lf 3342667) (lf 9224471026222716846154) (lf 3342667) (lf 3342667))) (node (node (lf 163831125213227) (lf 9371783759039157452854) (lf 163831125213227) (lf 163831125213227)) (node (lf 14832738445) (lf 6272568599774962565128) (lf 14832738445) (lf 14832738445)) (node (lf 62129856700463) (lf 7453232285785140805654) (lf 62129856700463) (lf 62129856700463)) (lf 5756068777307456864272))) (node (node (node (lf 918828892453732493) (lf 9371702677753190219800) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 134702859460773) (lf 88520081686540) (lf 134702859460773) (lf 134702859460773)) (node (lf 48934106488855) (lf 738667308058443788) (lf 48934106488855) (lf 48934106488855)) (node (lf 14093889002893577273406) (lf 7748524313849688014884) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 972865490711134344) (lf 8043492070646436053020) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4094074925) (lf 88521021210650) (lf 4094074925) (lf 4094074925)) (node (lf 138003407790235) (lf 8781397854696597929998) (lf 138003407790235) (lf 138003407790235)) (node (lf 3408159) (lf 9224317886243199926314) (lf 3408159) (lf 3408159))) (node (node (lf 1351717) (lf 9150566932148176764958) (lf 1351717) (lf 1351717)) (node (lf 179225630408775) (lf 17248600134) (lf 179225630408775) (lf 179225630408775)) (node (lf 2105553) (lf 1098969576328445972) (lf 2105553) (lf 2105553)) (lf 3359063)) (node (node (lf 11879686315) (lf 8043699252721969889338) (lf 11879686315) (lf 11879686315)) (node (lf 122609439695047) (lf 90169080578056) (lf 122609439695047) (lf 122609439695047)) (node (lf 1974481) (lf 108861718052886) (lf 1974481) (lf 1974481)) (lf 7526983229984559317008)))) (node (node (node (node (lf 1237135) (lf 7896134284241535614992) (lf 1237135) (lf 1237135)) (node (lf 34637770711055) (lf 9371927887421373104206) (lf 34637770711055) (lf 34637770711055)) (node (lf 5436448785) (lf 7748524298456525225992) (lf 5436448785) (lf 5436448785)) (node (lf 139104933028021) (lf 7748371185964799000602) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 26939175854089) (lf 6863008534118911098904) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825655849) (lf 891801246435426318) (lf 3825655849) (lf 3825655849)) (node (lf 8120901719) (lf 891789696731332620) (lf 8120901719) (lf 8120901719)) (node (lf 3227907) (lf 7453250308979743342630) (lf 3227907) (lf 3227907))) (node (node (lf 119859250954395) (lf 8043618171436002656284) (lf 119859250954395) (lf 119859250954395)) (node (lf 4228309039) (lf 765703206922960934) (lf 4228309039) (lf 4228309039)) (node (lf 16980353243) (lf 7748542316153569624078) (lf 16980353243) (lf 16980353243)) (node (lf 3195187) (lf 1126015363751493682) (lf 3195187) (lf 3195187))) (node (node (lf 100617059377319) (lf 9371765739143089799212) (lf 100617059377319) (lf 100617059377319)) (node (lf 1646729) (lf 1157562559563251828) (lf 1646729) (lf 1646729)) (node (lf 16711753897) (lf 945866977925742612) (lf 16711753897) (lf 16711753897)) (lf 3441009))) (node (node (node (lf 9740061028098951421956) (lf 6420178589958019465240) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 3288719405) (lf 1157503178686709768) (lf 3288719405) (lf 3288719405)) (node (lf 185823505580115) (lf 6051171644292049518604) (lf 185823505580115) (lf 185823505580115)) (node (lf 69827243499579) (lf 9224263834251578359834) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 46732801155093) (lf 7896107267041817853976) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416524441) (lf 141298250317844) (lf 12416524441) (lf 12416524441)) (node (lf 16711884953) (lf 134149814779916) (lf 16711884953) (lf 16711884953)) (node (lf 3293449) (lf 9002920926362240368678) (lf 3293449) (lf 3293449))) (node (node (lf 990895282853224602) (lf 6862945487022662680606) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 466993) (lf 891806193365336106) (lf 466993) (lf 466993)) (node (lf 8523603999) (lf 747680004065902612) (lf 8523603999) (lf 8523603999)) (node (lf 3162439) (lf 130855172161606) (lf 3162439) (lf 3162439))) (node (node (lf 11879653543) (lf 7896134300734210031662) (lf 11879653543) (lf 11879653543)) (node (lf 12249052440094493458444) (lf 738665108095533064) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16980517069) (lf 6272631657866327261206) (lf 16980517069) (lf 16980517069)) (lf 3277179))) (node (node (node (lf 9887652997286160605188) (lf 6641584554839210524696) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 168229171789875) (lf 10805641224) (lf 168229171789875) (lf 168229171789875)) (node (lf 12544200349672429731860) (lf 1125976880844013580) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 9372076526007534436538) (lf 7305676355290286866468) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 118208171548823) (lf 9372026936926361485336) (lf 118208171548823) (lf 118208171548823)) (node (lf 138001260044443) (lf 765700457405693974) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003542139091) (lf 6051225688587089690638) (lf 138003542139091) (lf 138003542139091)) (node (lf 3490073) (lf 7453376411968333201450) (lf 3490073) (lf 3490073))) (node (node (lf 8191075032088930599054) (lf 7822257243650597011486) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 2105505) (lf 1318962) (lf 2105505) (lf 2105505)) (node (lf 1827037) (lf 909817289648668692) (lf 1827037) (lf 1827037)) (node (lf 3457359) (lf 9224444009022999085138) (lf 3457359) (lf 3457359))) (node (node (lf 129205167055019) (lf 8043708257722201391158) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535523139599) (lf 6051225685288554807304) (lf 44535523139599) (lf 44535523139599)) (node (lf 132507192058031) (lf 7453250300183650320406) (lf 132507192058031) (lf 132507192058031)) (lf 7600743184681767469072))) (node (node (node (lf 43433863553039) (lf 7600833261072361553944) (lf 43433863553039) (lf 43433863553039)) (node (lf 134152768102564) (lf 1157536164304470028) (lf 134152768102564) (lf 134152768102564)) (node (lf 52232641372183) (lf 9002749775282748817420) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204578693311) (lf 9224263839749136498724) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 1269787) (lf 9371657643955939688476) (lf 1269787) (lf 1269787)) (node (lf 8389107757) (lf 1157559254988521498) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956933029609626) (lf 7748398200965493506062) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211559) (lf 9224471008630530801706) (lf 3211559) (lf 3211559))) (node (node (lf 2751766533) (lf 9372080983420424912926) (lf 2751766533) (lf 2751766533)) (node (lf 13893181639) (lf 1071967772794011722) (lf 13893181639) (lf 13893181639)) (node (lf 1990887) (lf 891806189405683732) (lf 1990887) (lf 1990887)) (lf 3318163)) (node (node (lf 103915460059277) (lf 8855419042361449857082) (lf 103915460059277) (lf 103915460059277)) (node (lf 122609439694991) (lf 7305658325498614562824) (lf 122609439694991) (lf 122609439694991)) (node (lf 16846315731) (lf 111060741341206) (lf 16846315731) (lf 16846315731)) (lf 6420223621556246741008)))) (node (node (node (node (lf 1630359) (lf 6198808653873847435288) (lf 1630359) (lf 1630359)) (node (lf 96218744414351) (lf 9372026969911710318676) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027448525) (lf 9224263824355973709832) (lf 14027448525) (lf 14027448525)) (node (lf 1135043461982863540) (lf 747682203894595610) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 82209907429036952849072140) (lf 7822239225953552613400) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825639449) (lf 945844441963970574) (lf 3825639449) (lf 3825639449)) (node (lf 8120901705) (lf 9395650572) (lf 8120901705) (lf 8120901705)) (node (lf 3293443) (lf 891803990382493734) (lf 3293443) (lf 3293443))) (node (node (lf 33537051025429) (lf 9371783744745506291740) (lf 33537051025429) (lf 33537051025429)) (node (lf 8523341855) (lf 909818394999078950) (lf 8523341855) (lf 8523341855)) (node (lf 14832803997) (lf 9224281842053018107918) (lf 14832803997) (lf 14832803997)) (node (lf 3326259) (lf 16375513138) (lf 3326259) (lf 3326259))) (node (node (lf 12282355879) (lf 9371873825534146887724) (lf 12282355879) (lf 12282355879)) (node (lf 181424653697099) (lf 630578715964833800) (lf 181424653697099) (lf 181424653697099)) (node (lf 136354878521512) (lf 1126010965704917012) (lf 136354878521512) (lf 136354878521512)) (lf 3539313))) (node (node (node (lf 11342585993) (lf 7379409281792660979736) (lf 11342585993) (lf 11342585993)) (node (lf 3288670225) (lf 738678858701897736) (lf 3288670225) (lf 3288670225)) (node (lf 133605361377491) (lf 78074720927756) (lf 133605361377491) (lf 133605361377491)) (node (lf 1702429936633724986) (lf 134150754304026) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 10182981059645284720644) (lf 9298059816646293913624) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 67624059232283) (lf 141298653020180) (lf 67624059232283) (lf 67624059232283)) (node (lf 51133398212635) (lf 891790796242714638) (lf 51133398212635) (lf 51133398212635)) (node (lf 3244303) (lf 115459861659686) (lf 3244303) (lf 3244303))) (node (node (lf 52228882915351) (lf 7527046288075924013086) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564849) (lf 945849391041364010) (lf 1564849) (lf 1564849)) (node (lf 14967070879) (lf 1071939182068416532) (lf 14967070879) (lf 14967070879)) (node (lf 3293511) (lf 137452242026566) (lf 3293511) (lf 3293511))) (node (node (lf 12416524453) (lf 9371873826633658515502) (lf 12416524453) (lf 12416524453)) (node (lf 14832738507) (lf 891787497707831304) (lf 14832738507) (lf 14832738507)) (node (lf 138554573144268) (lf 7748371183765775745046) (lf 138554573144268) (lf 138554573144268)) (lf 3416479))) (node (node (node (lf 95118293082253) (lf 7527028270378879615000) (lf 95118293082253) (lf 95118293082253)) (node (lf 29140480991253) (lf 141296639574028) (lf 29140480991253) (lf 29140480991253)) (node (lf 14832804051) (lf 82472767504396) (lf 14832804051) (lf 14832804051)) (node (lf 114852675792889672658288700) (lf 9224137738959569895460) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1253401) (lf 6346391615862070296604) (lf 1253401) (lf 1253401)) (node (lf 9224227824150619963546) (lf 1157536164975558678) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138003676356819) (lf 738668407570071566) (lf 138003676356819) (lf 138003676356819)) (node (lf 3277083) (lf 108863060230186) (lf 3277083) (lf 3277083))) (node (node (lf 270367) (lf 9297996769550045495326) (lf 270367) (lf 270367)) (node (lf 14228750536) (lf 1157536168196784198) (lf 14228750536) (lf 14228750536)) (node (lf 1826977) (lf 11006148628) (lf 1826977) (lf 1826977)) (node (lf 3277139) (lf 137455329034356) (lf 3277139) (lf 3277139))) (node (node (lf 128655344124075) (lf 8043744286519220420662) (lf 128655344124075) (lf 128655344124075)) (node (lf 52232104534031) (lf 6125057697579801018376) (lf 52232104534031) (lf 52232104534031)) (node (lf 8855513644349823500462) (lf 891795194289471510) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 6420169578360718196752))) (node (node (node (lf 1216014783430656015) (lf 6715398552731947221016) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 31339772796967) (lf 10805673996) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441748119) (lf 747674507313201164) (lf 119311441748119) (lf 119311441748119)) (node (lf 2105473) (lf 111061680865316) (lf 2105473) (lf 2105473))) (node (node (lf 50031738740763) (lf 8043537106642709839900) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107357) (lf 141298250432548) (lf 12685107357) (lf 12685107357)) (node (lf 6241869909) (lf 891790796242960398) (lf 6241869909) (lf 6241869909)) (node (lf 3326247) (lf 1071965570347876402) (lf 3326247) (lf 3326247))) (node (node (lf 10773132750418941878276) (lf 7379517376979811090472) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1035945575865450695) (lf 13557309514) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 23891705892) (lf 11408850964) (lf 23891705892) (lf 23891705892)) (lf 3473761)) (node (node (lf 11879686309) (lf 9372026955618059157562) (lf 11879686309) (lf 11879686309)) (node (lf 8781650092566125297862) (lf 7453250292487068925960) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727597867093) (lf 115458787917846) (lf 68727597867093) (lf 68727597867093)) (lf 6715398548333900709904))))))
set_option maxRecDepth 524288 in
private def p26497 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xab44998935203709441888ff18dce099a0fec1fd050600140038d611a9e1d362d2852a8d43367c3a682fd0d4107f60fe811b01220192464d01501ee367c7f888c91ae540560b580ec9fe3367c80a834901da20f417d8188919306d44194889868201c40ab832f0ab214fc2a4900d111201dc4644d9f82ce05526b4c5a50af5254e1a0807102ae0c9419785590a924034440c8ad00ee22023a6c2d91fe20554350c83d201e254a0fec283027a03dc061802b004e00a40388005004a08040fe833d069e0b640aa846f1ae606cc419850f927212d625a80ee88df24dc15b883c83fb07f4100813d01ee030c013802900e2009423781811ad2367c076883302ae0c9429f885b01fa219a237c187000a11bc141811b027a030c01580910a1e03f46b9806703c20ed41d080210e9a1a8438687470d2a1ce480d82c3039a360403b836ea03735dc80cc3dd06dd35ce6b282c31ac522ae55e82c315822b0c1ac450f840203dc013809702ca01c40028003004a4054187834101da35cc455883d108220e419083270a1e0bc441d885102620a5434090178dd60ce4356873091570d040ab83250a7e152445588b1073622b26b9c1e1076a06d40388005004a358c6b98f8907c2008c80b8d6ca02b0b647f8815501da20f27f8c16702d620f255dcab915760d624c5c86d201e262a6cfcd6902aa0d64419856b201935a60b3816b10651af658b8b1906b111be0f0811b027a0244002846f0d7a2b261e180668d7b35e46c182c3020e40540e7452b8b0a15ea237c50501fa0a0c08d809100ce04f41e180051fe20784013809902ca35a45648d9f039e1c1c01086951b161af43658081019e14ac23750178b5640024a3c947201e20da80ac6df20271e343854d9f878635a46cf8d79042a404c6cc4abf876a0e7a55ecabd157e0d627c4c39f1f12073a809c5ab0b1215ea808c5890345403e0b584b501e540360b580f2a01702041cf90098d7a1ecc3a350078e921d72802c0811fee1cea801cf6b0e8d2ba623a8ae906e10a0e1418ffca003161c2bd4fff8b6a15ea7fec003000a31527fdc2f90d393fe604086f91fef1e8c35f44738b6a0eca236c47308da15527fac36f1fe71ce434a8747073d3fc61e18d789fdf0f4403346998d7e1a6437c81908ce71a04339469d8d06144419c81310e561efc37244d186721e643cd872e85070a0c09e802700521344143869c89a3046c003809109a13fb63a583a29fd71d743dac7a30f6913462688fe987a201ba268c20503f63952237c47508de13442aa87750f921de237dc38d06fd1b360f980648d3b0334366869d0df6064a3b7c7c90edd3de67c483a085070a0c0148723841e3de40e64283812e05940028003000e0bd414181310dd21aac38981ec8aa73de47f24283827a009c014820f031e0a0c14482f5000e000c0b280970aa60ce439586a70e2207b2373c7210e461a9c354872b0dce0ce42a98130831f063c06686fb1fcf1e343664a198d1e1a2c3448a1d0b9a28627eacfd506dd1cfe3bb873e9fcb083c0e8470f80123f140008f910db91a96352870e9fc71c3434fc0010d421a7a7f0c3a31f1207427efc6a50dfd3f7637f83731fb71a943a04fd98f661af27d0cfa103293f5e347868d0b32166c1c081a506de06447eac73f0eee1bf27e9c5810b313f4622583649ee33dc41b74fcf86de3f3639c86950e8e0e8a7e5cad106e52e0e2c0857a960f0dcc574c43915a31ce43d9875a8e931e8c3a447618d161a242d28ae90ca6193c2f985f706960d0c16c876117063edc2be8b068ec30af41a5834305b22b443b086a10e3a2e545ac8f9b1f6e2c52568cb9515f62b447d68b8095a3132c21b845115a13f2623389dc95d315942ae8ae909e616947d64fc787860d927dbc68f0d163eda363c7b10d8d3f1608e810493b317442e689d89f8715dc346868b1f8610dc225861d17293f0e2bb868d0d161d84350871d04ae096c30f8b949f8318042ff8fbf84ae3ea421b4fbd8eee1d827ddc1d30b813ee63c6875e9f6f07d42e04fb5874a16fa7d9c38d0b313ec60d281929f5f08440e64fad8d1e1a2c1e085be9f5710e412c8fa98ec21ddc38e4fa7843206527c5c7b30e2d2bfe5c783db16dd2ba62d2868b0d1217dc3288f8b0d1e2ba42e081f515fe2bdc2be8b549f4b047400480c095d316942fb84e90d161a243288ae91f153e8e0c98fa18dee1a5438b825884a70a1c1294ae989722ba27cecf6b0e2d094e7ce82529f3f09547cec7170d2a1bdc0c94b7d850e2b9a574c68f0d162ba42e081f5160a2bdc2be8b7c95d30af4347868b15d23e661da85be95ef1a343458351069609c430f4ae987421d243a586990d3a1c6436f868f0d1a1a2c1a8834b0b8207d40fd82710c3e3e64574857d15ed3e660828f99159a2adc7cdc26104ad3e6608e8a7d04c6095a35cc7b10d713e5e3c6871a9f2b0e847c9c0010e923e463d186969f1f01040554f8d9f0e0e8a7c5c34b06860b627c4c70d1f0f1ddc3a64f8587b63e0e1d18f8186e63dfe7b987469efb07840e64f7b8d1e1a342cc4f798e0e1a5437b81909eef047402e4f758e1a07427b9c7b30e711c263d18708942b285c2e68a149ee30e042cc4f6f84223d940ca8f6d8e0e3dae3d986f69ed30f6c1b94ad995c6084456c4f678d1e1a2411085dc9ecb08440e84f63842206527b0c3db0745) (q (ReplayFast.packedGroup 6 0x4cc37390231f1504ce0b280710266091c499888104ce40d2099c359026640ae49b8c4494cb030c038816702b6152c2a2853f0aba155c293852502aa009c014809902ca00140018a652056207c437886710ca1a0428284570256218c37186e50d621a9c3ba877b0aaa11b424b84d310d618bc31b86310c32216c43682fb0cd540ae061807102ce056c2a585250056009c81590318d0223642cb88c0a057001c0018005012e009c01580c302aa1494532902b00e2367c0b3903102b5405e0b2888d11923fa4094831b0502405a815c07102ce056c2a585490aba149c0b282fb06b2092c12386e7111a23242cb887105ea04a437186e50dd21ac435386ab0f8e1cac38981e9205640d61478fe8a0570c6c3398339042a0a6c445487190e201dc43b4a65818601c40b3815b0a96151429f85270a4a055401580270052025c04c8165000a000c003902b11b2299442b881f10d6219c43282f120692366340868511b140de1628258a06b141409484970d2940ce357878494cb001c0018005012201c40618d9f02ce056c2ae8a65206314fc08b502f836a08aa815c0c300e2059c0ad854b0a8a14fc2ae85570a4e05948158857103e21bc433886505e204a434085050dc61b9422b86b10d4e218c3ba877b08da134c31786370c62216c4368301205b1854335502b80e2059c0ad854b0a9215740b2809114ca165c37388c1204640a63408f8aa047065c1454f8b9132224413388a894cb059c49a824b05fa0d6249ac06514c914960b380c300e20094292833d02b6156407746cb9f161b2a444c627109f1aa43d446db82561a562aa86e50f7e1dea292c16701d9115e27f845683fb405c0944155818600ac0138029012e02640b28071000a001c07b813d03fa055419e8345069e367c292881d10660ac415582b9107220ec426868504ce040436d86950d96033c09b84fd0a32147c424884508af14a422b431186b601a2133c31104cd1c860e98199045514961a780c3004a2222141c68504d709ac141872082ab07f409e80f7004e009449a8155103a05a4292833b026e147c420c52306c91e062ca85dc88af124c219855508ae1dec3b2c7bf0ec91d5635687810aa9149609e8027004a001c0018099012e00a407b81fd126a055440e816910661d5418281370a3e148c29290231082213c41a82f70e29409e2ac8400a04b0ddc011502392a6214603183648eab00940038003000a059404c80970052009c01580f7027a07f449a8155107e20cc40e883910a2408c1728309061a20d4427871510820d6c422860b03121d546ae502382d204dc1ac85230a4a092c420884f106a0bcc38a47558b2e188a38ac50d03da0ee438a87830ea94086394901f8f921f1a428c005000e19fc344868b0d1a2144427884d05e61804150826b0e421a9c3958339062a0c6c08080cd0db63fee3d986ca90970bcc150860110950556012802701ee07f449a80c300e2059c0aa8157065e0cec2ab8549026e2322373c88300ee22ca133c2e7052a094419c86e704cd23363df8720911b223403b88cc9fd321fc03b889c926f06d41c68022926721f403b88929193208c03b882c909709ac19c86e78e421efc39543218d0a116c3b282838d4e08063d3862483fb04f407b80c3004e00a404b816500e20014001800703fa18bc1008293067a0d146cf828310660ac41558839107622ac16e846e85070d1419e82b712660b7449b4201850604f40618027005200140018007004a0c8449a88330402407a36ec7a30db90806012802701860c8409e802b000e000c0028099005207f449a8283012e080419d86e704e202440b2813d01860c8449a8833107e046c0c0806f106a0d6c17a88450a1604c437286e90d4e1aac3ca871303d20b2441e8327064621444a38681042a16542f4884a8dcf001c001800502ca025c0138029106600ac41f834306760c3c317883905e2165c42682a11ff61b9c135884f0bf61814335851d108908060128027064200a4419811b012201c40028007040223247f4830300c92326419811b03021b344644201804e00a44198091000a001c1008fe900ca07dc17e90211aa13fa655a8ab706b2092c7f442018d9a062412582010c5e03dc55e82df20430b2441e41fd850604f407b80c30056009c0148071000a000c003802503fa408419e8d9f204620cc62281b3188d408e1a780c3111140860fe8283027a030c0138029000a000c003802506424054419901f988a40760da8c46a03716942e240ed818603b26b9c5a50b8529960c48c4492a7092c181818114ca298c1ac493581864052455c2f120351a860b5900d0ad60d620fec6a103f9222615b850e8d43046c04881fb00c91a762d9857a864303dc0388167111205520fec13d01ee030c0138029012e059403880050006001c0fe8293067a0d146cf82d908de0bac499883305620aac41c901b107507f60fe8283027a030c01580270052025c0b28071000a000c00380250d420cec1a080ed111220cc190869d031209d42f98dae86430cec07b8d531aa209c41618839064220f234ec0f7030220e4190883d036a35ca190c2f106760c3c17083210c8a20ec42782950d39222607b895301fa2222350c0f70186367c80a88330d4223246af46a181ee1a8412588ab0402354c1618d5084e70604181827292670bac14982b3056e) (ReplayFast.packedGroup 6 0x12c425b89851312142c34286da859704a408581550186009c014809100e200140018007004a403c419807300ea215443082cb0dce297c6228a5b030e06143748303048a045419183588dcf001c00280250186403c41988610596108403386e706820d0c1918329022a216429d8515019615cc25388648dcf019412280670dce0442187c5f30af50b2e0618ab11a8e2acc0c38185048a0c0c1ac8329050321640658865032f129c099c54106ea1232094c10b02aa030c0158027012e05940488071000a000c0038133025220fc4148073028a051c03a888311660a0452f8a5d188a296c0cb833b061d065e12382cb0e420d6443981f105fa08ac0cb8f8a8503001400380650e4a0a041bd472590520014001800704a61c948118891115222ac44c47218596254c439418f86461c82094c091000a000c094818f05023152292c73906e10a0619d8065030209c20d8c53b0ae5063e01280270056030c085813303620a041048129000e000c002809104a6019462280291896408c0c7901c89a712b423342818a4a0d7a129c24b09a506c6094825b0502042c014809100e2001400180070f020d4c1aa824b00ca31140d886e9188e045415e82531895154e10785528f03134c0328a5f14b60d6417d81150dd310843744775895a0d92269c1810606134a371c7750ce201d43c084210dc51e064168893115a22ac44e4775903a20ec41e88ab10711c961258005000e0bf40e9902f09a51b8e29d86e28dd314ec33886e38dc60672373c3b503c2001400382bd05fa134c3668abd1f121b9c1ac83c315951b9e1e18ac68a4b01dc03a8946825304cc140810b02aa009c04b8005000614940948323022104a61a1834100e2044c0888327025210841bb853b0802136c371d03d095a15ca094c1290d022232292c2810216001400180070a4919c6289851506c914960488111126a0bf412584d3040a297c52d835889a72adc55a835888db0e94200437b86620c8c194902886bf210c039888486571cac19c430f86620c8c19490452051063e143818f00ea2272094c30f02ca232449982f102521b94353872b06720a8481d42cb848e0bd409486e30dd21ac435587c70e2607a40e382310b92176433988c0850305540028d4c8373083c0c8419d884240fc2b94151907601cc43f41338186009480a412b888611142fb84f682170554061802b004e00a404b809902ca01c40028003000e00940b3852502160a4c19e8d9f02b6149c29f85450a92152c095810902662174437886710b61a0418a863702a20aa442b82e702af19bc810833882a321bc340886508ae218c31b831510b2099c33788570f8e0ad4358886b0ef2125c1ad85550a02217a099c34d067a059403882b105560ae481488d902660664011823304560dec2d785950bb504ce0b289331fd2099c440412b818601c40b3833d02b6152c2a2853f0aae149c1a8834502ca04cc40f886f10ce2194340850508ae04ac43186e30dca1ac435387750ef61554236849709a621ac3178631205a21b2099c0c300e2059c19e815b0a96152429f8d9f0526024415882ab0572236409982b1069a0cf408b893503a606e4115413382ca223446489331fd20bc418d90171fe1042e29280c30056009c0148071004a04cc195832f0216217442a807710c215242108377080e4044011410b850204cc199832f06560c941a1830f0a4a059c061802b004e025c04c816500e20014003802502a215240ab810b033a23044548883113240a445c86810c6e14b4165835f0ae6124433888bd053619bc3e386b10e521e9419c862505d217ec13988728ce312bc25488b508ae22da1afc52d0d02108c45d85cd0ce21f1c35887930bd10b2e28f852306bd067621083770802101c2d69025033a1e020a8c28102660cec0b382cb0aae054409b42cb804e1494099832f000e00140b28097064a22041958fe9066622343408267126600ac373802505020d0c0b3813b01860244038800302ae042c16584ad0e4a0ed4532806310e207641c58fc71afe364c6ce81c907ba402a532c4ad094e220463c838b0302110c654887103b232c464984750392221a165c09100e20b2c21387259abe31540c08068859715cc09a902a850304cc199832f06560c941a1830f0a4a059c0aa802b004e00a404b8165000a000c532885d103e21bc42d885910aa1a0417580770252218437186e50a92108435886a70e4a1cac19c829b050221ac16584b30c6e18cc2b988670a2e21b2532c1330676410c53250459052230445488990d020bac09486e30dca1ac435387250e560ce414d8281117a0b2c31786370c6622e445f86170a2e19aa821c091000a000c138818100ca315281dc597119601dc4454a6582660ccc197832b064a14940158027012e059403880050006001c53290290a9240ea814d029118141061e083b0a07f0e2c200503d874a0d9281dc4210b1e16541c690358802101c2d685dc94cb05947f48881119224cc455c295115504ce2928167018600ac0138029012e02640b2809100e200140018007004a367c0ad85570aba14fc2a285490a9629940848133060a0d6481a885d10de219c43288610d02115c03b886310aa091481cc311027140d61828359060a06f4138413382ca04cc42b886f10c2216c340807704ce215442c9031833e0a42099d03102ca))) (q (ReplayFast.packedGroup 6 0x83413989c4841b1a2434689e913a2127c34789e708321a2c4f5867f06aa0d0c30082a10c5216642c285810f522c9c5c686a90f2e17ac1068243134e202c041823283671a3c34581ed0b821a2434689e913d60d441a583430502163c2bd85f704e6271430081b305ca0bba0d9c1ed0d1e1a2c2e0835506a23edc0fd8a7d008e06cc00c81c4850317d411ec58f0af507f635786d883db07b42bc8af703f907b6344868d13d21a2c4f585fd050205bc344868f13ce1a2c4f5867f009a08144cb823d05ee07b438887130d4e1aac3ca87c30cc615442f54281850215e42ba86890d1a1a3c4f3868b13d619fc2b28357069604e4488851105f2198c3de86a70f2a0b2c30e8f7b06b6171c4e98181082a260412085ea85970d2c1a88274850315e4344868d13d21a2c4f589c50c3e1804165828085df0b6c4e742e5972e2d141628b5485971a3c34581fd052708141e885c683fb1a2434689e90d1627ac1a8834b04f627143008b0d03fa2b32141c5e30aea1782140c689069615941ab813912222b341a88267114e02c413a89c484cf15ac1ab835101e2004407a4253827224420fec25f16a906ce55386890ade0d5c1aa8a550156024c40541b186960d0c3b082dc82a317dc0a8419d96e60f6c5c841978d1e1a2c2d185be831f10e40abc0010ebe1e3434d41558f621aca0a8c68b0d12193c2768760828f1bfc7ed837082670a1c7d0412986aa0d0c00e80170455042e264843681db1a3c34585a90b7d02661258181038900ae01582ed05d22422015c90105ee2472014c55d0d1240d2013c02b004e00a404b809902ca01c40028007004a042c094816901da0a4c1a88155026620cc42e807300ea215443086e7028e218c14084910ab2158425384b310ca21ac065845710b2219c15488570c0a0c84283819d10bd051e210835102d2030c28f84ad0ae61504186413382aa030c0b2809100e20aac0a881fd028a051c03a813311321c84459413385720aac15883510526030c0998157031e065c371889511a6126c302828305de21e40d882e703a622ba0d8c34d068a0cf40d9418f85720aac158834d068a0cf41498893113a232c4628685093618141338283115a0bbc129887682af05a423480cb0dc6227444788a509361814190868509fa141c339889b0a760672099c2b905560ac41a68345018612b40ab81b10266228444a88d30d0a099c0c788ae83630ae415582b1069a0d14449889d11961a14133818f1159055e256851f05720aac1588351069a0d140b480cb113a223c4528421036215cc4518547114e055c0c7889683fb01c415c82ab05620d341a2833d0526059441f883910762134342826708de07f4422849b0c0a0a0c177883504a7074c0d9c22b0366214410341fd80e20d341a28091031f147c0b48139031e0c420a8c2ab02aa030c165815106be07f403980cb1106065c44341fd82aa030c0fe883e82ab05a406182b7055a094c0aa897f0196261c25580ee84a70adc0b480c30a1d05560b484b481db04a4085802b004e00a404b809902ca024403880050006001c012815501da20cc42e8073028a01d442a886104a60b9452f8ab70a1308140c242e581861b9c1728281094e0c3643280cb10b2067c81242e5860a10840b4851f095a15cc09c854110ca032c42c832906b2091418842538186215c129867f0d161a344c5884b10d5094e42b885d084205a406186e704a6218c14084910ab2129c259886510d6032c22b82a10c0a2164433832106521424283886d10be0c341d28359080a0874148428190c610840d8828110ce115c432425390ba12b41294281884205a42a088410ae5094e42e842102d2030c28f85730a82219406588590652094c1ac82450a3e05a481c425390ba0b94184830d10a6262c38a835b10bd055609481690216030c0158027012e05940488071000a000c003802501da0a0441f8073028a01d444188b3048e0554182825306b20ca444c8721819622dc1be819900450dee0b4813684a70d0c52f825307a201a20aac24702d222441bd815506b219fc345868d117e212c45e415585fe0c3445f868302aa3e2a371c89f0196233a36dc55511121df2339c0cb113e115c45142898aaa0a24337450b8aaa19cc144d01f0ef106c60b48519036106761d2819c82af0a843428156850300940038005018607f603889371abd055e173863702ad03b60b480ec82ab0ca4811412b825613ca094c10b02aa00ac0138029012e0594002800302520a4c0fe828110ba24e447e82b3057605144bd850b13110a0614982b1056e0ae4448883f10521b6c45e41fd82520a4c08581550186009c014809702ca0014001802505121b8c419881f028a01d443086e703fa0bc442b82a905011b9e342868710d6164443446e3869e12d606184b4851304a41a8834f069a0cf4149810b02aa009c04b816500e20014001800705620aac15b82b905121b9c3908c4503660624371822a8e4302447f746e383a61b8c08a46e782ca05443738073062e207441c850b10991b9e41b882310fa222c36dc1450a170bc434281fc859701dc03a883685130adc15582b1069a0cf41498165012201c46a38c4303661b346a48d4b0456083c0a8882310fa0a1c14482f11fe104a60858155018600ac0138029013205940028003004a04a4165885d127223f480681470922) (q (ReplayFast.packedGroup 6 0x2804018809d021204de347868d1fa5042651b8a4b0d1e1a242b7855d080e294c1f28a1a813b005c00c86e7147902660a281090d121a3c40c868d144e099c46b82a70946058c3458a290cfe15941ab835106960bcc03880170032027450d841107c6270404489750a6a0bdc19a823b134202644e58601016218a449887a5026e1ac407b85e085ef1a24347826711ae058c02683510686027c17b831906f10f8e344868f04ce235c0b1804d06a20d0c11c809f05ee0c5c1bcc29100c50276179801900e20514344868f04ce235c40c81090d1a289c15384a302c601343458a290cfe022c046897513820c7411c82f7013e02742a7841701c2017c0a6835b0dda287c35885ff0f4a18a217bc6890d1a1a3c51382a70946058c3458a290cfe0d4436086c30d521aac3d4872f0c520ce430082f7139602644d042f38d121a3c13388d7103205140d6856f0b1e15741aa835106861b94179840100520f0c0cc822b00d207cc0e242f3828a1a2434788190d1a289c13388d70946058c026868b145219fc50d826b13820a0c03b823915462a6404f83e307b61b0c54e86ab07861dfc02f850d0aa909ae347868906aa0d0c0cc822b046607a62d785da835b1a3c344868d0aba0d5c1a1801f0036056c4ba858306f216645108377018e286c03a8a88828b1a24347881904ce235c0b1804d131a00bc11f814508de06b435486c101460274208807114360ddc37241ad847e00bc344868d0d1e289c15384a302c61b4c38180e9018607a40d6818b0dcd07a634786890aba0d5c1a183770036286c51b815b00ea25d20a2c6890d1e20644c6823f04ce235c017868d144e0a9c2518163009a003c00880150026051405186c10d521b4c37380e8828b1a24347868d0ade15742088a1b080e16042cd41098d121a3c40c826711ae07a408484170822106c02f8a1b14020ddc135898d005e28ec0088013028909ae347868906ee1a2c514868d144e15bc2ae80470dca0d6c2c7808d0786287c1ff85ff0bba13f456641e98d121a3c13388d7047208fc11d89c1131a26840cc826b1476004400a81458dce2aba084c6890d1e20643468a2704ce235c15384a3009a1a2c514835506a21ab40128031005e28044c686d7038a09ac4d0806900ca04242ff835b143d04261a5856506ae04dc34586890d1e28a417b816f0d1a289c13388d7054e128c0b1804d0cfe18a43d387a9028a2b0c35386a912ea1c44396810903d20ce416089fe84d700941a883550d121a3c017898d0dae07140b7868d144e0a9c251868b145219fc17980991396180413546d78d1e1a242ae83570686006400e8199150a056c4e0807312e90bce34586890d1e28a42b2835706a20d2c17c82f305da24c44e589ff026e02640848019033225d4542807313811ab60b180eb01461b4c3d586c0828b058c3d487af0d521ab4360872d0dae027c19c814501cd1b9e34786890ad615741a88343091a0a4451080c900c50df6356876a86f31a3c344856f06ae0d541be801506f2286c0558a01103200c403a8a368dcb1a24347856f06aa0d5c05588190aba104420b8a1b00be0f0c20046e3842a2c9236cc35706a215ac078469582c203ec2978695025d1ace3c186d68ce72c7459c821116c904c617c8130836718040d946058d1e1a34345861d0af217022f1c5610ef103562b5855d06ae0d441a180d5201a003c0ad45e18dda052a2b0c7c90dd915462c085dc8a1f10d47d4825489fb15e430e44b58aaa18a4427877c89570d541a8834b0686004c00e86a089232d645be8b2a88df1a3c34685a088af0b740ef441586a20d2c138435f872e0d820ddc68f0d1a16140dd859a866f0ce439686a90f5218a2100c67f0401065e2d78f6681db1a3c3468585036a166a02fc19700be1a2c34785c70d1a03b40c085bf0aea166a0cbc05f0d161a3c2e386890d1a282c50689c90642180407681f5032e061c0da8b8d168a1a241aa8343045a2c9c10889b281db1a2c34780ed0b8d0c86347868d0d16187c2bc85be861b1b943df86d080bf1a343448a0b0d16283402f8601061a272202fc68b0d1e171c0fd804d0d12282433f856f0aba0d541a185bf032e16942d38321124a017c40a8165048610742f5879d0d5a1b1404f8071046210144d9807714090c86344868b141a19fc2b2855d06960d0c0b0851105f2198c3e286ad0dd604bc07b82df09ee27c407e8a0686231aac3cc430d8d161a3c2e3820506a20d2c2fd827a81db0d541a580ed040d0bbe3cd874484e71abc38241ed830209ea031c1ed0d121a344f4868f0d1616fc139806285cb090c20e85ea83670bcc331406383661a3c34581ed0b7e1704344856506ae0d2c17282ef1222018c09c42ef8d121a344f4868f13ce1a2c4f5867f0ad60d5c1a8851105f2198c14087bd066e0a9415386a71302229c3ca80f50bd6012420c89d085cb1a2434689e90d1627ac2b585650bf617fc7e4428185f21444129c6290cc61e9c106c7bf0f7906ce347868b03da16fc2e086890d1a27a44f389eb0cfe15941ab834b036626041528241041a0a0431487a70f521a9c35487bd0f2e17ac2a8841d0cc6202c17c806104a50a06347868b03da16fc344868d13d209ce24d849f13ba0d6c4e8420d8d161a2434689e90bfa27aa0d9c68b0d1a06cc2fa84610c3906ce34481b30d1e1a2c0f685c106a2) (ReplayFast.packedGroup 6 0xa440224047828e064a022c6890d160d5c1a88029002e15ac00780f311b600fc4f582530ad615742464043843e077a01fc38d0d1e1a342c1859880531a2c344855d0686011c009801500921a340148a0308321a3c33f856f06aa00fc2d0881b0086090c46d80a10bd2172420382330089028634586890d1a28ac153849f0cfe1e643cd87ad0c4d011e34586890052280c1ab856f0ad615741aa8351068602ac40d80470042007c079815b11b625dc0188a3700e604dc11989c2808f1a24345856f06aa0d5c055881b00521a3c346855d0686168409b8407008a066411940458d161a2450e80491386173c13540298d1e1a2c344856f0aba09ec40d80a107a60ddc200830d008a16040948028808b028418685c906ee0124344868b04f6206c20e824302ca1a34515867f06ae15ac2ae8343004a0044023804502b6263c46d8977054a128c2f487990f361b5416580e88253082413d868f0d1a0d541a883430b3606640e2822b0252067c0f48fd71486024c53441e99496024c539419f83e60f0c034412995323f5c54840a18d121a2c13d881b0d1e0d541a18a1d033e028400e826b046604a42c081e884d71a2c3448a1d0d1e270c1418077154502863458689143a02840cf827b10361a3c1ab856b0aba0d441a180f302b6236c4bb8075146e2a8c0178283131e163c13540a1833e012420786890d1609ec40d824302ca19fc1ab855d06860094008815b12ee01d42f480a10f3a0cd63c186c484f70d5c2b783551f1d067e3458689009215ac2ae8355068617242e789c3046612ac0cf801d0042236c13d89ea861b15bc2ae8377080d027e121841d013d0bde1ad86228597031c2468a2284f7123412941318a2204c413d866285430e3c1b042538d161a241298a2284f71f14133c7830dd5094e0648ae6825b04b4497891f01fe23da096c12d12c203ec4fe42018d161a242f985b30ca107b62c1857a835b06b40f682c705922cca0f6cb4f05862d6a0d9c6af0de506b65768afd058a2bc20a2c4d10bd504b607e80f912e5035e2d38fac81330b240e74095871a0d8a024c68f0d1215941ab834b0132012409c893080bf1694329404981321a24347856f06ae0d541a8834b068601240618095015a1a8440c88d701ae017c0288a3301c2297a06bc6890d1a1a3c513835506860d2c1a880490186025435088d70ade0d5c04c80ad10321a2c51480d7025a17fc3008a1f13960d6c500846f006228cc02781ed134104b6344868d0d1e289c1aa834306960d4402480c3012a1a8446b82a709461a2c514867f0501035e344868d0d1e289c1aa834306960d4402480c3012a1a8446b82a709461a2c51482f90a2219fc2fd8252812b1a2c344868f14521a34513867f0366235c25182a7012a17ec14040958d161a243478a290a220be40128095143e035c0d988d70d1a289c25182a7025a02c416589ca825b058409640d78092030c34786890ad615741ab8351068603dc0ac897501f6035c5124095812a0124061868b0d121a3c51482f90a221a34513867f0ad615942ae835706a20d0c2ff849b035a03dc0ac897501f6289427b84f30c5e10c432f87c10d521d9c22c80b3028906b6344868d0d1e289c3458a290092030c17c85110ad60d5c1a881450936058415380b3025b03ac186812c812b0254100868f0d12099c51284eb0092030c34786890ad615741ab83510686003c00a815b090e25d451080c702890256344868f06aa0d0c1a583510092030c35088d70ade0d5c04c80ad103208041338a2509d615ac2ae81ad090e025451080c712e9099e25c80d58b4e410204ac55d01860d0c1ab815b0d1e1a2406a801b00320252100c04901861a3c344855d06ae0d441a1815912ea06cc17b88d68367012406186d881af035c0a2c0f111ad035e344868f0686157402480c306ae05644ba856b01ad0366354876708b5035e0638a21012f10ec24440958dce235a024c0490d4e1ef434586890d1e28a417c85110d1a289c33f8351069606cc33181451395012634586890d1e28a417c816101321a34513856f06ae0d5436887a70092272c13388d709460a9c07480e7004a02cc0568a1f103200bc018898d140202540b781811342013c11d835b00be105c38a40958cfe0d441a5827b0bf61892024c72b0dde1b4434586890d1e28a417c816101321a34513867f0ade0d5c1aa82a106f2235c100854d092e127c5108a010db2035c06c897500c60c6419c814d00e202a440c80970d1e1a242b58351066a08fc04a898d029a01244ba80d72019025e344868f0d1a289c100849f1402125c510854d0da20de446b82a10e561bbc3458a2905f2058404c867f14c2035c06c897500c60c6419c814d047e025c4c6804914650806344868f0d1a289c150868b1452180410043798542058425180b101cd0bde062828f00c50bce2fa861c828b17ec13a41098b46176a04ec5a30bb90266344868f013200fc00d80170032020c04289c114360a0c04e8adb15aa2b8c56c83db15be16d40ed8061075d0276344868f0132099c46b803f0036006400b86e6807f1a34347856f06ae0d540558041007e168204cc6890d1e1a341aa83431032051404c800f002200540098047013a27047e98232813b1a24347855d06860d5c0ad897504ce235c03986e715110266344868f1032099c46b81ad0132)))) (q (q (ReplayFast.packedGroup 6 0x15ac2ae854d008e010c2da83b102a21a3c346844306b61662046c08d03bd011e0cb804715560e3c10044118bea15ea100c1511656189c7eb40638d16018c4ed863113ad011e2b781970aba0ffc00b8496808710442d981970ade15741008541040210442d9804702a2010c35590408403011c076855d0822159427e84f305ae080424d44fd808e10442d980ed0d161a2432785f309372e542be8b14808f011c5b744918bfa2c9a023c4110b660d0c317819702a21a3c34683551656197c16b81df046616642cd80170702069424d8491008d10465b785e30b6a19fc0cb84fd0bc616d42ae856509e215bc1ff8355068608cc2088b9c89fb15742b285e30b6a13f2356c007081d178e2f186ad0cfe065c2ae856f0a83101c2a0467f973a065c5c785650aba13c42b584850cfe007424d46af883a15543bf879b0f320b92356c1970bc62e3c55583e51656086414d45e39f5a15942ae84fd89e215bc0cb83ff171e2e7427e856b0aba12142f1801709351aae326857a8d5316cc353c5f70af51a5e34b8b808d4316a40fd81dc8d370e3c1ed8a9c8d2f178c1b984b91f9919fe2b781970aba0ffc27e85e28cc31a6c000465f8ec22e72141c0290505172e049807e8523046409d8080832f05440cb829116550a6e0a88fd685230544344868f0b5e177410485db07a63f5c5b741b1899a10da0a8c5830b0a05420d6cb4d171e085432f415182a2172c0d6415185360a4403885750ade15741aa83430b02101c11981df02a20e3c2f481b082a315d4148807106860d542c0823303be15742b78407053619842f482d7052201c41a18355046605440d2868b0d12189c5958b81173a26fc4de81910c621bfc1d187270e9d19861a18575052201c41aa8581046606c40ef462992a201d44044627965608645c741518b0a05442e585830359172e14d85770aea1a2c344834b0686194432784ed05b106b614885810c5215742b78071080e0d541a1822b053615d4345868906960b6c0d685e9071e26fc4de89a90c662e720d6c34b06860b6c14885810c5215742b78071080e0d54115868f0d1206b44d489ad1362172c313465f97022e741868b4c82a316140a846538d2e00020a8c29100e20d541a185eb02a118d63ab879b0ee505462c186350aea077c14d829100e21a3c346868b0d1215bc2ae81510362160420385e9071e26fc4de85a116de2e745c083810c623f3a31acb2b05220864313c581171d17a627583b285971e343db429b8b06161414880710d1a1a2433f856f0ad615741aa8351068612141468581080e08cc165862916de2cac5ac8b8b171e0f944db89a5137e26ec235847104fe0a1414d86270c5e1ea433787ab0f950b2e148807106860d542c082330aba15bc20385750d1a1a2c34481df057a17a45b78b8f16562e741f28219137e26ec4de8b5905962e2a2f4c575052201c41a183550b0208cc2f481de871f17fc1c78b6485371a2c1488b4d041e26f434689bb0d1226fc33f834b06862e74319863113523f944dc82df021a1c1c48587b30dee3e9c2fe829b050118a6314820f04322d0a314c6e31631188e1b986019ee61c1a2ffc3e107ca2d7a2f5c58104650e3e1ee8b78852316142c18291071e1a242bb85750d1619442f4c2d70ec1178e34586891422284c3188a0e8bc33f540ca45d18bfa2d9a208c68f0d122e3c5c08b8b07b6132420845cf8992153e7c983a28833133c1d14411942a26e21c7caab05221a2c2b5855d06a20d0c146858116de0e3c2428017092210444f0834306a20a340318b8f173a2cac5ac8b8b0a9e018c2ba868f0d1a1a2c10485cd03be27944f182bd059718c4165438f96de15bc2b5855d0832005c246838f07fe125a2a7c6331f41125e1a18351051a1244031868b173a2e3c5958b5917020f6c24b863313b5106620c849f8412127c00b84908a9b005c246454187820eba292c3d3081d13f61ed8b8089a30654255c69f0df9127e5ce8b2b16b22bec1638fa088330d0c1a8828d0aea15ac2ae834b03be0b7400b848d09220e3c5c7856f0aba0ffc031868f0831126e2088b6e892f1a3c7d089d900c511be0f281ce85231614148446d800207443848696884f11d4207429185222aac2c185750d1215dc34586510c9e16045c78355068608b4347856f0aba0d441a5828d05b213bc1ff80170922018c20cc9d9134a2bfc5c0429185222d32208cb8b08ea2b9a1f1c63f1fd610e21c7c57709d61122148c58505210b2e7e08fc285230a442c0834b06860b6c1aa822d173a0b2c5ac82c507c60e3a165c5810595103e1b9840b80021ce43d9869287c715d4347868b0d1226c44d786311f6a26aa1c7c68f0d1226a44d889ad0b962e3a1bcc7b30a490a465a6829117010c363458689137e26f431986311fc10a462c28581155615bc2ae8355068608b42c183ff05960d441a1801705222bfc24889a485972e3c1088b2a854b3f740ca40298c6e18d4014428380921a2450c8633142d09ee3d983810e720dba135c9930b962642129cf79039d01262e885cf0091087e09e81e9810200047c886be81530934054419f9eda072a0ccc42f049e02aa0a6c41f08d9051e21385150ae504e630d851d0cd504de0b4813882530be433040e9894e150421085728143057c20580790aaa178c0a6404584c209946c0402986a200a400b80190686) (q (ReplayFast.packedGroup 6 0x1a3c34585c706b61812186c13d01010a0e10c819084d716a42bd41ad8b5207ec0ed419d841a178a06bcf8d0e1900a601f8028813b0b5c0ef408d89920232024c4ab032500a604e8b8f0d1e054434685990702035c2b7809d0aba0ffc021868b06aa0d2c30081ad005203b410385c704d60ed402483db1fe901262018b0103ca29ca014c68f02a21a342cc80d7035a0e5c300859b034a0e042b7809d0aba0ffc021802900920674141821106de291c53687410527000c2ad42838d1e1a2c1aa835106960d0c35e8a691486000c1b787370e760554384874900760e7c1d183b500a612e42df81cf0b4a0a0c597419d8092027434781510d1a16641c0859b034a18040d680d7072e00a4021856f0aba0ffc345835506a20d2c1a189bd13760a6c35e830d165e169418784908093027434781510d1a16641c0859b034a18040d680d7072e00a42b7855d07fe1a2c3398293137a26ec2d2830f0ba100a6347868b00920f6c2018b1d149629cc00181910dfa1be434b8f870e1200ec0e681d103c2014c2e083a10b4a00a40ce4293880619cc1868b72835b1a3434781510b3616640d683970d1e1a2c1aa8351052607120d6c6010d1e15bc04e855d01ae0ffc34583d10b7e169400c81ad08062a645b985ff042a0c320d6c56f0aba0ffc02183db035a2aaa300c0d700862cf4300821504222a7400c8b208c03010c06b87c10f8e078459e8b5f0d1a1a3c0a8859907021f2459080190d360dbc30081cc8f931a3434781510b360d541a8818b05360714007869a8f8f035c3e08b0500862cf4347856f013a15741ff868b0b8e09ac0f283d114ed09ae347868904d51f060218b3d0d1a1a3c0a8859b034a1a2c07681c11642293c10881910dfa1be43848f7d0b8e0f4453b87bf80061a7a2e6c5a5061d09ae2e6826b13291736024868f0d1226742e6899e8f7b169c3dbc3c7075d02760a8868f0d1202723d9c5a7075d1ec62ec84fc8f57008402347a9895a12941bf47a58bee13b4223440b88160dba3d1c3810b391e6e00187808f330f6c1cf432986520a3a3cbc005081d1e4e0c2878d830e078412d875e8f17072412b47899fc6073a3c3c5ab17051e1627687308ddf078437747838cc219e408147819fc607323bfc2630dc11df615980f1896203c23bdc25b030d09b64278624837f06fc1368186815310ac0544197832e1b16386871d0d891de61da83648e371c6c3a7477788d23da23b9c461088d1dc616182008ed70e5c1b14767841207423b0cf970cc10abe157849e8d7f0f7435f475f839e1d5e0dd82568d7f1afc1b7475381fe02023a8c38d06c11d1623083648e8712e423487308e730ae424f41c38386127a26fc4d709be15ca39acabf06c11cce23084448e6317dc224472f800a1982396c3db073e1d1c7b98f688e570e041ae472987461c9e80384368e4b16ac1874135822605a409a85728e43114421a471f82ae10d238dc6a503991c561c6835c8e2708540e6436b87b60daa388c0070d3d023604683a08da70f4c3694705841e0652381c38108960d8a37fc0090d3d1bde25c83a08de7083c0e641979f7a3e1c26581968ddf06940c246ed87ba3e041cf46eb86c20d941c0844b06e21b9e56884348dcb038400286e381a23f9c33046e18d3e1c7412a46df8ab61b663a7839e8daf00142ad43cf879e0d9236ac0050d3d016e049805a8da719b42f246d188a2098c28746cf84120732364c0930006194c32f805a8d8b0b0c361c257039e1b0612d81e10311028618e80a08d7f0e7c35dc381076a0d821bcc3790a811ade26584388d6b0f741b9413182c204c2140c68305011a5628286948d37172434d41298d0604a2339c0430ce504be0b0812e8cdf1a0433746258d0a189232ec6830cb9028e0b280a281d7058c07540e782c6039a331c6830cc5196e341865a8ab71c9c2ad46b18e4e1c7a355c7770dc11a8e3bb86ce8d2f1ddc35b46938f361d4a348c79b0e2517f63d585fc8cff1eac3b8467d8f561d0a313c7bf0c4d19ee3df87508cf31e3436f466b8f1a1b2232fc7a30d7518b63d986b48aff1e2c2bf46278f0e15fa2fec7890afd15563c285548bd31df42aa45e38ef615522b5c7790aa90ce639883388acb1cbc19c40018d2200022adc6a30001150634980008293057c0a4414b82be052a0a6c53b029904e63458138815305b4054409f82ca027a172c68705c902b60b680ac814f05b405340ab82da02aa0adc16702b505660b3815881eb05ac07a40ef82d603ba078c16b01e113f6344867c893f1a3431644978d1219ea22bc6890cf11026345866a833305b40cc440380862ce21c7c2590376073a1abc3390aaa40cc39942358e520ce2117c3390e6a1cca100c25903a206ee809871a832f0e8421b83b51fa103ce1d1808da00e10e2031c4090ab6100a023c22f067e08d2021c04302a21aa45b785a9008e15742b78197011a1502023c04706a20d0c031801d051d018e023801d008e15742b78197011a101c0a8868f0d1a0d5c2b58343091a056c5c7869b173a2e04573869700c612e41d187470f661ce47b8406386ae15ac1a880630192032c0dd80f31085023600c804796de010c0cb856f0aba0d541a58343008e16d40468407046617a422b408d8086011c04685b50bd20d2c1a182dd093e077a046c343008e16d4021834b040213ac16e808c8403) (ReplayFast.packedGroup 6 0xa7c05b832b119a09a2091c123014504960b38169125203e44b64123912221240b6816b0b261644025812314ae00bc01a880e8247059c0b488ff01f224ea051c0a3115e27da051c16712b205a44488603110e227c09685370d020abc0b6880d02d622c448b815d04861074172879d0f3e0cd409189830b2e27b401884a1014604943aa4123805e0a8c0518123045d22be0b6880d02d622c42c98591130622b6025802f14ad226e448889b13f10a6e448816702d20a6a455c457025922a6265818e8c072e4c1a7856d093e0d2413a8602914f3e9436380008c0722440b38169114e22a407e80ff11c2180c47948a982ce05a444d8603129a03e4487489b82ce05a444d48a79122229c4fc8603138d229e0b381691142180c4a580fb12191ec63d8805e8c8316942f68b830aa219042df47738bea1dca452c4570aa3168c2f685508bbb17b42ee48a387f221c244fc55f0682115a448c16702d2045457c46e786a60d04115858904611ace2d18b8286af169c0a1c3c7076105060e08184827f1b9c1b9412187c2085419040e78b0a1a7204fc13f083a090c1ab83390242049419a86b3013e04f4073413f8486050c0a0813f06720cd4359889e855f059c4ac8169063e0c6409689cd0ada157c1a08891055d19fe2fd862488f317a433f84789143059c0b4895d01f6246a339c16702d219ca41ec16702d205ac41380fb1079227e04f811d01cd226e49580f912dd226607c851112e121260b3816902d6212407c88308db71a1415384a30db518ce0b381690c6e18cc14d463182ce05a431886738ce6257a426c3c30f6e0ec4426834506c10dae1ed836306ca0e041da8ff306d5225e28c837a912b14641844893842a174a448c4570dd213f2126c5b5075d02b612680ac88cb118c23282e2911f16bc11381de911b0f841d1854b0e8e009c7ec807e8f930f8410c87c891170c2c12282069113169432b48878b4a17cc3328654910319843358f97018221fe07e82568a970f842a742238a96115a10dc22304360b82041c1fb035a0f44041806890fb078443cc2bd03b921de2d4882890e711741b148718b5a0eca437c2bb0a760ec2436c583071a1672435c25f1f7d21a60b6816706a60d0404780190459121606e801f090903260b3816b108603244b4486788ea2b92368c475050e1b42432c475050e3eaa431c56d0ace119c1ae486184be095a42fc16d02d60694017804b14612176316854090b708140c444158a2614e420a41378222146409b48598b36167425982b50c22127a42bc3dd081d123e15481868917123c2ac848a90a7105c28385e890a3152c0ad484f87860d82183c20303fe0b8209cc307027121361f983ae909716b41fc83ae908f11d421a442d885a02aa422c53b080d20fe41f884190820f841f28efa90833c241ee8efe907f341467f83db1a0120ee0da82b5030d010e0f98042907307d40c2404383b607743478042906f12cc2578362865b151c19648358a8e20ce193845690470d941d88361095a14ec289842105c5051e29c8146848f07d42e2404383e6010c411824703111ca62648728905307740ed818503120ac417d8828848f0bec123482d8b5e076a414c323048f091c17045238a4604da412c51f026d0ac60c482b10309208e0f980430562062240fc51b05c50c0e0c28303030d206e0da818483e316a40f881dc9033132421c4817883e10123d8c5470f612056070803c81e71324079480b83be0bf40ed48098b5e16242f24147894e051a403c3e107450b3e2d982d700be077408a830b0d4204da04ec5b304420272086c1f9059e0772035c1fb0d4201ac17f810d06f51f2e2a2815a8f930e8c804808082b316bc0ac47c78b6a07723e0c24b05fa0b823d9caeb023a2ae23cdc475160d1dee16d81108e6f05b440b81670fe601e4403853f018a18a4061834f068240c229fc16d02ce05ac46387d900ea211a290c5c10b860c1c290840882b308840ef410f864a14fc08781588e370a1c024430986120dea37cc5b10761025e25280968dd316ac25bc581061d0cb6196845685770f043d940f5896e0aec07a424f849e02b234dc85712fa02cc47c469787a20d82347c1db06460772346c5ed0b0215cc19885da8ae716042f685de89bf01b4033824d015504d62f685c2805300a409a43598052137a0a3c029028d03a601480e8868b00a437442e3805215ca170c02906b109e6170833b05c509de13c834504ed07be0f781da8d1712e41e983b28d1312e4239429b853625c2339c0fb1239072e37781ca8c0b1d8412c45ff87860d7a144c537063e0a22066c72f1fce03322aac8e3018e209224dc4ed0225124646f894301fa24f220ac43b09e5100e2d982d703b90d5616481d086a30bb41ab434b850e09521a1c38106dd0bde2d9809c853727ec07c892c84030b141004181899610da0a8c38101db0f747fa404383e6061201fc1b30aa900a6014820902a21a3c346868b06aa0d2c1a1803f0b32010c1cb81810b8216fc0f083d1040e03b411685ff07a60a6c2018a4b0f3629ca14dc35506a20d2c1a1829b0d7a29a43cd8a42830300a41aa803f00860d0c2d1822d01da126c34781510d1a16642cd849105ee060420a46018daa3dd22ffc1510d1e1a2408445d185ae1a822b7c1a50ef515762d1857a86431c6c1cf42f78d1a1a2c17b83208923))) (q (q (ReplayFast.packedGroup 6 0xf7410f452f844e06b2296c55b07ba1b62286c74f0f31141613288a68a0710745688846896b1a7c16184b489ff114442344fb84c2097c6be407d9fb201f227cc6ab0e390ede13183b689eb40141b744c787ca086410f44c189de0eca25ac70d039d128e38686f289430c9c16e449d8586073a175c7410ec60baa24bc263017d12462ad88810ec610da247c4cb04d911661088780885f11d47e58846883b11d41b844178e4e0e82032c16902da0192184c30900d10ef617f837a876f0b0c12b434b849202aa199c333198e097c68343378442202a19ac1e1057a1f1a199c26104ca32f2195c2bd0d410c7e26582c31f7d0c5626583a08623144c28d83b0860309841a542f987d60ef41d742f181be00f2175c3730d1610e2172c20903590afe1048190855f132c7ca42ab8e9e0e82153c2c30ec23e6a151c2bd053f08240ef429b87a61a22144c4f500550a0616384cd1f7d09be23a871e84db055c21b42698d0e1aba058c1650161093e2bb885882bf057c144424382c61b6a111c823075d04c617c813081f3160407c40d9883e0362106c5f50e6507f6155848e83d70f04437405b8006016a0c1c39510e505160fa88768287168c2b940978a72025a096c5a30d1904362d9810c8253088440441278a2204a2092c5b50761048e1998222823f0ccc42840fd885e093a07dc5b503bd03e62f6859a81d709bc0c140d988420d82059c4fb0aae13e2051c5170811027e122822a81370c043228408805722440b6816702ba05a40b586030bf6221c04d802b11361a1405180b312b222c4406889f094604b429b809f05ea0bc4093811f05f226644e389fb0c3616f44f989ef01b2214a04fc02b02ce02cc4ac81691122180c443889f025a0c7c04d889b02d622c415384a302da203434285fb02ba027c4cc823b066d027e01580b302ba22440b3895902da2034051816b1162026c44d8685054e05a43018887113e04b418f84a3013e27dc29b85fb0b7216ec14d89ef0a22198c20b819c8167028c04d802b1136180c2fd88911092128c15380b305020a6a059c8910056057404d889b01460bac42482a702da059c07c87f502d2180c443889f025a0c5405981250d0a16dc2dc8967092201bc028823b15021594164869103d502ce34280b1848610740a240a3813600ac44d86850c06221c2fd889102da059c0ae816902d6245c3f3883111de128c153889f025a14dc05182e905da0b9c483892d121e16f430d8923124e09b442940a38162059c0b4802b11de22443018887113e04b429b89170626026c44d816b10620a9c251816d0fce1a142fd815d016608ec12180a3120e049414d85bb0cba248c10684170a1a178a059c68502ba0cda058c16702d2224430188870056227c096891711de0c4c04d889b02d620c415384a30d0a17ec0ae82bf0c660cdc051c16902da1f9c48b88910476090c48385b9024900ae30188871122157c0b38169068200ac05186371155028e448802b01fa059c0b5816901fe207404d88f3054e128c342816d0fba180c44385fb0abe05741a080a311ce105c28086250f5a1ebc188875505ca14b4478812d0bda125a051c16702d605a440e88f3054e128c2fd862502d205b40b387dd0f4e1eb41068311016623d42db82e511e100ae04d86030bf622440b68169107a228425182a701461f8401580b1122618943d387ad041a0c4417289190b6e19cc059c5030cb502c60b3816911ca14bc0b687e1107a0a9c251868502ba105c28084b48057059c0b480a311ca14bc0b687e1112220f404d88a1054e128c34286030bf60574260802b1226105c25a402b912213040b3816901462394297816d0fc220f404d88a109461a1430185fb02ba02c43d387af041a1d5420e89190b6e16ec339802b0cc502c6448883d0136228415384a30cfe180a051c891107a026c45082a709461a140b6816702ba03ec28287ed014619cc05884cf098e02cc4aa85b70d5e256a059c41700a2178c33d83b68163059c0b687ed0c06221c2fd889102d218943d6831105ca256c2db85b900de255424880531501028e448883d0136228415384a30c0617ec140409b8c06221c448816702d2028c091883d01d603ec44f812d013618c4058895701662b4a058c1670c32252c0588ad28137059c0b48891110e048c07580fb113e04b4296868102da1fb4282883d0bf6057430a861712ae252c24e80b3053e026a075c891024620f444385fb02da059c0ae81690fc2239444f852f025a1a0413486150c2e245448684ff093a0a7c05b809b95a6133c2668ac708b2169c0a1876d0eca296c0fe85e3013603aa134c16902da1f8441e816b0ce618c4281865b0f860c4417289190b26164445688fa8247221c2fd889102da059c0b4816b01fa03fc3ee881d113e04b431b812311ea0bb432e87c306220b9447885930b2222b446e412382ce05ac0b4881d0c2a185c47588e1016e2b4a051c603110e22442af816d02ce05a41a080a31092048c092868708ae04b418a832b0fce090c17282690f3e1e5410682af05da0b9c151892c86571a1c44888490bf605b40b3815d01f20bac3fa824305ca1e7c3ca822f041a0a7c4a686170536226433142af8bf605740b4865d045e24b414f82a38c2e243a134c16702d22244443889f025a23bc18988490bf6057415f8633058e185430b8927121e) (ReplayFast.packedGroup 6 0xffe0da858503450c861438b5684a7094c5ae88f716c5094e1ee83e516ed02be063840e813f027c00b80af165108b6479877b121902be4838b6b013e2dfc057816702d20c841ff8111045a059c0b48111057a12e40f0816d04a6073c1da870d1f0e0e8c2d183d3011e12c42df85d7121112c61a483410c8e0b6a1ffc321015e157c2b388f309e60d0e2d585f717050c860b3816906920d04015811305b108b656b877b057a12e459f8865166100d601a80330fa504860b38169121601cc47440ed8702102a04fc9070abe15c42008341013e050c057c90711e207842af834f02da05a41a4857106a60d041ff822d10d208140578b3b16821af45498a6b11ee0864485880300a203b2057c8f1040a157c2b8890707fe21a41a98341045a07840b68169015e04841908b6316462a8453d83dd041e0d0a190c12106a60d04116816d02d223dc1908a8f14b208441a1c90b00a2200a190c353068208b40b6816902d623f40e6890b110a200c38380511ee63dac5338a7103220d0c42f40af8abe15c41ff80af16ed04861908a9702422d8a076c353068208b42af857107fe0d3c0b6834902d62cec5a086bd166a2a4c47b84b1043203b40088885100600c452240af82d205ac5ae8b1f15360f9410c84a3121622140578ac68fff26943ff8075128924362af83490ace0d0416d84f10055241e2c1890712131dec483855f02ce05a42b3811309e219346b4477b82ce05a41a4834109361dea483c3410abe0d242b382d9005613dc27989018bee35a247fca93151e2a54545867f150d23f61a7834906a60d0447e48f182da05a41a48353040e23c403348fd842a086435e48fb827a03260b380c9129d23e61cb869691ef0f6c1f08a9681af035c0e648f5887600aa479c55f0ace13dc47048f186a60d241e8820691df157c0b381690ace044c08882d709e123ae5418ac70ae62b12472c475031d238e0e0804a91c300ac1a4834105b5237625c82bd005519362af816702d2159c27984f10c9a0442258c4b116c62a5c0908b3489630d3c0b3834906a60d040b5832116821af45498ad707c208643768885018e2522190c4b115422a3c10883db064112c61ee81210642083c59140ef896203ba28dc51b08cd236e28f83bc8f83061c3e0818891b333b467783db19d51f3616482c51c250bce179827487cf0da41f3427384e61f322cec5ed0b02167246bc5750b7d211e28f8466883b211c381841c860b0c144124757863a052a24ec2c30eae1272469c2110321233e33285a5110e194429e851309e52336161870d0e3a1274465c17904ad06de10e81b7034521fe43f8436919311d473a42478b52091a173c5b503b50a76173829d0469231e0338425010a137a462c0e1000a02fa460c5ed0b8616fc185851d081122fe28984a50a720b8a0a3c14706c518e62648638917b1d8412b414786ca051c223481f86c60d84252881e9177091445d46af841e086476745cb9fee172a343c2c51f7d14d637e871d0d5e0652050c535014109a60b2826881631a1c058415f8d02057a40ac00510290cde2d7833683d7169c0f542f98b5a0be245dc119065e08ca45cc2190cf522de1138142916b020425c82bd02760462459c4b9023122c6107867a9093062442481848267083c09948af84121a2a327c6650c9d22b60da85088d2312ac14386050d220652455c2c31fc9034e14384750cc2063c0698604914f16142d8830e9143082444fc3d30285226e0e081869133199480d48918bda1662440c5b30cca07ec2e2480b8afa3b423d1c57d1bd907ce2d981f28c93037c06e46159ee63dac1b787a30321176e1d986490bb513062d8861481ff16c426040d39fce03fc06941cb8396096205ec1610179072e12d8251101502f60b180bc833f067c12d82570e2e1c647b58709039606420cfc187031206940f0819f032118ee2d485a71dad159634086830c7510e60ab856485370a6c21c41318c7a1a0c098810490a316d40fd885090ef1bf414148738cca16fa166c5a903f20b340ee486f89960e8a42cc6d70ec5214e25c8fc48f4706943d14851878e1712424c25b034a3e7a41ec3b50629208e1618604903b17cc34e480f8d3e1e3a406c4ab1f4d202e7d88186901308240a140d181c203423f6c6450b89171e2ca85c68d971b2c12a47e7850e08442684727827a041a18ac4cb0e4e0c52302c2870c091f8610a81d08b2f0a1c2cb47c3858a18122cbc2c50b2d1ebe26482c51fc11dbe3b7847a8f5b132c2a7465b858a196a3d3c2110f3f0b1423642898682159c1a482dd05111e7613a879583ea06223b6c4c90a95148629081888eab16ac3534733850e3afa36cc6d90cc11b6e77485f31dc9180e09e86030cc11b667f380d28cbb12e432e4355842a0d52367c70903c2127235bc21508d906ce0d987cc8d5f0964348c209057a03ea346c211039a1bbc0c8468b8b66077a021c5af008507ce02181f300c91a266d982871c4d1a162d886a683b307840ec467f85860a1c7b7467b850e1342339c2631ce519761da81248cb73f8c7f2463784c618ce14386e08c63086404042fb85f609d2312c26304a9186e25582828c2f0784367461589de0ec2251c69f0945180e33c81068b730b0c7b245b7850e3e9a2cdc2c71dc1165e1088fa08b27114421b459187ba153a2b9c3dd1f05159623a86b6843f)) (q (ReplayFast.packedGroup 6 0x1cf42b6814d0abe025c246812b05161cdc1a7816d02ce0d0434d869d051e0a24353840f0a822aa43148f7301921ad41908589163d0a2e2fb84408257025c2b6814d0abe12342b3812a8513025c39b8af30876040454b409786920d0404b802b05b21aa416e40978abe159c04b828909ee13cc2fb81ec8513160c144855f029a15b42748489051617cc1c68863074a0dfa145c0970af50a2604b828b05110e9e010822a8517025421e81ec812f0d040a6834f051e05b400a873d02d215d42bc85551592006c1d485b11ffe16b41d387ab06ca008404b8813082a0a2a2aac55f0ace169427b440580361012145c34106920b7c39e834f02d20d4c0b58a67157629043d987eb01c2209a0eec3c10b4e16fa081c4c9074101760b4816d15921cdc39e8349068216d434d82dd0056077407d84b903c20824081805d15d619ec57741038e6e1cf4537867b14cd01760a6834f06820a2c39b873d00ba04743d9867b1581017639b86530dba197c39e816702d205ac081805d076a09341e9840f01961552409c14d11fe2a82064c2530abe15c4202873d02d6032429f80cb018e227239bc7370ff70f4440947378e6e1fec004800b15691fee39b8a63001a296a39bc82b0e6e1fea415c16d02d60e5c471482183ca1b223e8c7d50f9e014402ac0550fa11f3e0b6816902d61f5441080530f9d040639e86610cf20402409c16d02d2019a3f7c2bd115d1fa60b38169093623ba3eec7dd0fd11f560b4816b105605b40b58875009e1f52080c13d020223743c147dd82da059c0b487dd11ce013c3f747dd82da059c0b4805500a61f72408c16d02ce156c236874f04120e8c1e9808e8fd305b40b38169127e237c02887e88fff01e423647fd82da05a4408899b009e24823fbc4b90f351e0e09e87828fd72c5c57582c916591f96264879a8b97172c32947d38d4e103a395c43706de112c395479d89ee0b74015479782ce05a408844eb89d6071237cc4e907821be23bcc263117910561908779082a086457a477982da059c19088fb027a105403b87ea8d53160c2d9830f0ada159c04a86a908cd1a6e00780190d361bf438e873d0ef21dee1908b288ef316cc00c8779057a077c104819516511de612c8b568d371a6c52b473d829a2b9234dc69b0d3d1b360a688670d4e2b82356c85d00751a6e0018007000a05b40b48a5b0d9a2ad2345c5af170505360a68b568c8f112c13644ab895606422f5c3c106bd163e1da82ae890b0f84437443f801607943c4443b95e62b1408e8a70806325e43fb803110a910560b681670ffd0dc63f287fd00aa204a179c4b907420e8c1e9812085b71de41d0428d86920d04274828d005509c612f8fa4829b05343e941d584be1b820a6c271072e12141a78167068205ac0a681d5087610520eac48506920d0401581d5051b1dec16c41d580560d24242834f029a118413a827106b6005c3568381068204940e282dd0bee1a74398858f08d20dc40c3873d0d363e5c563879d16f507160b3816902250536242816702d20d241a0814d0056111c2fb811305b905362428349068205340e282d90f4a0b6a0e2c14d0972121400f8271002e1ab41a7816706920d040b5801d051a0d9406e83b508d210fc0ea82dd09d21a74323858f0b1a0bcc30e8911030e07120eac3b5097213ac0ea857b0b02244447582530f2e29320eac1d703aa23f20a6c017029a0074242855f069e059c0b4856706a60d040b5828d01ba10fc088868b09ee3ffc2f580fa8d170d4c1a0869d0bd61a2a0a6c4b9090a007c13880170d5a157c1a781670ace0d040b5801d051a0d9406e83b5029a11a421f877b057613dc01385a50d6608f427e81850ca2244433281c48ff7242c51c46ad84e20e0451a8a83000a1ab23cec263090a059c0b5862504ae09f415e88f501b91ab61a78167068205ac2ad874106e211a420ac7fb01b909c6242816706920d040b588f1121a217c06e8011002e09c401582bd05b20b743ce85f7088e118420a869b160629343b08b7a8d3711a41ee869b147228fc006840e8d371ab43cb8ab4882b28d45468761154909c620a8362838b0d4c1a781c5069209c40b4816b163e2b1c5818a4d0d7a06a434d491187ba1ad47bf839c921f0f041b0490d803a12141a78167068205ac14680dd01aa10ec1b1490b8006296a484ca8304be2a32483c46106c523c6242816702d2044c1a7801d068205ac1b1843b11e123f62d481da8f3b0d3c1a4836308c21e7234cc69900fd23de15e88bc8ec33e6c003876091e706a40c848f1851a0372242c56d0abe059c0b5848510bf0d3c1a087fb803a0a323fcc4b9031d1f7e25c826c8513157c14447d3803e2daa39bc005001228c2373c0090ab504860b6816702421b9c39b80550fd201e43fc473782da059c0b487df00f21f72373c16702d2014c03a805111bd048604f80510241027e0b681690ff601543f14027813e006401346bd96a62b1c1318b7a8d4f11d45c34623949a0384563453f8abe15c4200816704a614fc4ea80c512d108b62c4855c804f08b401344b18bee1d32116c01d013d009e04f8021068208b40f0856d0abe15c41a98401091a12c410482310dce16ac3538b6b004e2a1c56e8ad715c20f740e688670c45009e04f801303c2295c5a48aa9170e073423a87370e1a009c34f44b186820d3c14788f1013e) (ReplayFast.packedGroup 6 0x3c6013830681d3009c0a240e5804e086a071c027105103260138222818f009c1ac40c5804e03a2057c027068902b601382e2812f009c1704073804e01d4039806e80eb0e241dd836080e722fc1d9406587820aec1bb836080bb0f0438a405587e60aea029c2ad01e1014603080ac809f06140c3836106c616ec2d084af0c320ad424f402b8272171a014c3dd0815009e0b4816d1fde009c1da80290e6e156c3a78b7f00ba1bdc0e240298782009e013804f005201741cc88ee8053017439b873d00a20b5c260802b16ea12e4472802880a3014401484b9024a2dfa028c05d02ce05a402884b90225014602880650499014639e8b7508ea025a027c05d0e6e059c0b484eb038a044425c82bd0d3e156c028871d0e9e013c029805504ae1d1435e405580ba071425c80290e6e1642029c02916a60f741d1405182ce006439e805d02d2044415e84eb0e6e01445a98605163d014602e81c509720a2c3a4816702d2126c2b383490e8a10241d1805d02ce05a4088816d07a6023c0eb81d30b89013e02e81c50972059c0b48111057a126c39b8a95155a1a7c38e87b904ae18f44848659048d009e05781e7009e296401380c506be28d2013ca970e6e1cf40a6856d0abe2a7c24384750ab61d3c013812109720322013c169004e2a6c08080550742014c0288904809f079c05787370e7a01d453880e3009e29e423a823510ae29d2027ca7114d628b402e87370e7a157c0b6816702d215c40b584eb080229d452d83dd009e1a7c2ad84b90e1a1d3c08a839f057a11b40e780730fae1f8c06380e505ea104c34a40e383ce01d45388a6b145a02bc02e80f70e6e1cf42af816d02ce05740b4857102d608dc2758027080229d452d83dd12c6250402787f111d2194c11d82f50a023fdc09780811086099c10980e3067108de0f3807514e202bc39e814d0ada157c0b3857114f2121c23a8235080229d41ee8968846b079c538873d08ea1cdc3fc812080eb079c057805d029a15b42af816d02ce05a403a84eb0242121c25c802905760f4c11a86cd12ca23b402887f2846b0d841c0816d02d6031c36687d902d205ac41780511185031e39b873d018e027e2ad874106d901d60a6856d0abe15c401384010fba027c03a848d00ab1cf43ee8055018e05b40b4837080ab05b40b587d500aa1f3a0f3c16702d20d9c01484b902260172090c05d09822382080c7370d3e1c743868a2f1526059c0b4805d0972045415e80f702ba2a6c01384c30fba11b40e78237063a1d5c0f38a950ac208d412b829504b1031602e873d02da05ac2758027150603843e840af80ba059c0b48113020212e4090800f057a1cdc0b68167015e0f4c0478209018a29d44088a6a818b048415e802702da05ac3ee87d10e7a1cdc34f86fd0032188c062819510222c5a057c02702da05ac02787dd0fa21cdc01480af0e79027e0b487fd013e014c028890280cb0f4c032873c82431e5c02e410180ba130447084b910961cf4014805d10d20f4c27580658e6e1f4a014c02900ca2daa067c55b076a0aaa027c7371f26013a032c4690abe15c403280cf080a01ba067c05d02ce05a404a81130d6610f4326407788d201be2c186fa80cb01740b4846902ce044c2c1838d06fe0e941b0404f874629d2014c05d005213ac39b818f170d00a602e80290fd2013a014c04f00ba059c0b480290936006c39b818f16c100a6567804f00ba1cdc0a6856d0abe00a40c78b61091a1e12014caa9169200540138029057a019408040298e6e156c3a7805d02da059c03784ed005204841d1846d00ee1fd2014c73d0c4600a2037c7370e7a15047fd806f01c2033c090818f16e904862ad874f0ffe0e8a080c7370ab61d3c013805d06a60d0401584ed02022dd41448a7882031cdc0c7406f8e6e063c528404f8e6e157c0b681690ae204041468b5d16e2100454b855b0e9e1eec1d183a104a60ed416f8027166a01bc53881210412013c5a842df96e2017439b873d0f2e2d4415e863f0c0a19b40948b1a851b0a3400a8a570e7a1b94010877a851b01743cb82bd0e6e1cf4560860500422ae2027c7370f3d00a602e856d0abe05b40b381690ae205ac01488310fb621ec0278a7485130e9c17941018202006c144428b8e6e194a144c73d158a03840078a4882031cdc39e801b00322c6c371828716a1025e2af856709e2025a064c737031e2a7a04bc73d029a15b42af834f02ce0d040b5848911a225ac062828f13bd01762af83490ace0d04064879d01921cdc0b6816906920d045648b9915f229fc32986dd159e017416f8b4900560b24429405d82d205b45648af9012e2dac080801900b9032657c80c9012e1cdc39e82890d360a345c38b6b08ea149415d428982d205b40648ac9020103263fd80c882570f741cf40c995f2032434d81018e6e29fc5548acf023a0402064c12b0192118453f8b93004e1cdc330866b0192112c39b8acf0a0a3e94588825b031104ae064844b012e2dac39e86a70abe159c279802b057a1cdc34f85410cc21c347b98fb9025610d439b816d02ce103c1e986b5153e1a6c0478767167d04ae21a8b748193025c2b6814d0abe123439b873d069e0d242b88341025600ac14580c90aee15e4325828f05b21a6c20082890d4e2aa434f853f0dfa1794110820916520c840ca40c9825600ac1a4834105b2))))) (q (q (q (ReplayFast.packedGroup 6 0x18a638f870306f1188e002877e89370f2424d461987a61fda305c469041917c600685db84be171e16288bc8b870a1c6fb42c1892a0b022d0c25f11790b7e29c82de8b3739441308ec48ab33c3477381331ea114c62f68406826f04dc08c447b850e1562160c53106d20b0431a847a86db05ec0be836c8ab33f740c9453d99b20f7471c451b999637541ee8dd689030f6c2a7447d8b12146a04fc3dd013d0ad615a8fec88f30254224c3b508960e84803810a88473e743124347868e08ca1fac3eb07e90fde209847887df108c15d40c588c20834062835c87db0b1c12b40a38b4e077406a80a30b850c2e1f683f681470c2c05143898712086410a8e96871333b41088cf486eb0e241ba43ab8aae1564233438b8aee15e42ef438988ba0e2c1ae437586ea01d41d583ef0a790dd61ba8579088a0d841c4844908cb11741f843ad875a3b242cd8e28875b11941d682c91e09119671682c51c6d0fa608e846485f7062415882fa875b0b1c1618ee0874f12941d34375875a120423e83c507d20dd41d4835c875b120423e83c5075a0e241b043ad890211f41e283f107590eae03a83f1075516366fa8c2301c2366a1e7c45f079d15ce2c1830e8abf160c480453d85ea02b21c9c3c907260d8228dc5f50ab9135e23084c2888f17dc22f84d7088d120e0c1848302bb0f240ae44838bee02b406384830891137623a8572882b00240058003176d0fc626e855e878b0f1420a4133858a04ca18ecd4f0016311a17ec1bd012d08161f88143021217b428d82fd040a0c7228dc3f10a7a21c228cc3c1091203541b286710766119a146c0930519092e1b1851b06c10586125816088571cec3ae841c86e306140c381e104b60db20b5c20d0ee611a41b840a9843205ac2db406180c202a21fcc42b014d04d60a1810f07a62afa087c5a302690146451884b07f2223c113810f105a014404744d1841e12aa0cec3e1042a3f8203cc6d90ab61d041b9807909a104460918111023214640ce457587ca102a188c311095a0fde1fb80ac8ae30a1c7284491800a12421fac3f5015915b60068d828ad715ac78b84cf1e0d15ae26584cd1e1d15a60048660837716e40dd83b68acf132c2c9456190fe030201ac72f0cd62312018c031005f00d4400802f1105157e26a80ac8aab161c39242a9919e130a044c4ed01110a3e154828e80fb000c03e453f8b462302102c57704090c762d8900086370c6c18e453b8b0222420dbc585036d08162d685da80571a5c1e882050a12216c2ca8d73030a0d940158360849316d43db4207808e0924347823283a30b0c10381d089b3199426c4537858611b228ac2630a2914ce2be8d288a4b15f476e45238afa3ada022c5011e020114730451584be3a2221ec1e508790dee1a3837a881b14c420645119e0611d478a450b9ba63abc23a8ebe8a0b112c261429d8ac20a72280c50104be09846c845018ce6355227bc00d1b1113ce34f88cc89e315f47a644eb818e1cc2274cebf050e37fa206c49506d210343b7856a89c7139c05644d986620c8c32844c38cca16942f9861d0af616341b144b38caa14f4328449b8a2a14e405641278d06049a24cc4cb0a9512261e08775121d121e1f08753100d119604c82c9040d012e3be804a88af12e42a5444183820e5c027443d91a63db47d7443b8b060e342cc84af0129022616b82f70232022419787ca886b370c6dc82631a6910b634085330a1510962d883aa882b0eec05644058afa300a1a5c5b10f6e213c7e3842106950fce2f985a50c9d0f9e1f2842e8213160408443b383d604841f682ba875312041d3c45f0159019e033889500d10e960068bba810f1094043437f850e1dc21bbc4c90d0d0dc625c857286db0b143af433b903606d43c641bd837a0612147c28f067609d21acc569204d07be39f8f870d7d01f6049807d0a8107162d481ee82c7058c0e243538966127a1a7c44b10790d2e2d8812106b6138c1d843498312061412d81a5118a1c0c40a43458232044c17f8522810f021c1a5434186ae1ef429d83c7121e03641b284ad0ce202b219fc3c11095056e089815b022d036e06d811886730b5c44743258a76136c1f680ac86430924216431d8a6619ba10dc5b104350b0620682c0860f0b7413c832303b50bf6198845685eb117c1b242f38b7e222c2e142e38afa3c02170c5a30cd2079a16fc4a70159067629e84f082c30ae404b412782c214440ce812685b30e541b1414b8626052a0adc32502b501462158050858314c41f342b59f2e3ee41658257086e182c31e41098bda0422156c2bb01aa02bc48742ab81fe0bdc27782d70f610a562d683c301910a361f282190d310a2e12f8bc883670b0429b82c3058a05240d9866e851315f46974267858e22f2129c25f1f3d091e2be8ef484770f441b24237841208d60d480070955088e0f2800b0f01086e26c83b08427366c12f8f0a840f1c34355810483cf17b42df41d785fa0b6419f820683a717c42e041c58932178a0b6c2b3202905ae09e8ff882d3002408e878282cf059c5f18bed04c62eda0b3c167182209945de416784c2097c5e3415d87220d820a8c25b02fd05362fa8461004d03ce1ee80f2804f009c222414786ca0d8c1da8150828b3f740c84027804e051a09cc027103d04be01387c08087009c0214121804e1192080c0271099) (q (ReplayFast.packedGroup 6 0x13bc13885a5031617bc2b981ed03a63bb410785370d3117be2f7857d1e5e0f4444045ef9db2083c29b8efc870f0f441c3458f891e112c2c7836483a716940fd86a1035a1a3c325864503a608ca153c2a71e990e1e1c3836484e313bc13885d39a1e0dd4366427189de09c401983750b0610ec2f385ed1e863d5410c83e1101e174a138cca31dfa000436385ef0986112c1388d8c89df00cc27786ff0de20dd4380c57d1a351bfe27780f7006634342658cff0cfa17cc26182a908960af44358cbe8cfb15f468844ef806613bc33e86f1891e112c04a46918afa3c2a33ec5a5002a160c2b9843b0bda158661286951e9113be795848f0896130c37b440f8be60aa21d8c4c3070f112c24741618b3a058429d43758b06173218cc25f0ac100ce37c803280cf0f94207403380ce00cc742406783d2019a0f1c3c106e9019e03380330df238ea019c341006507161f281a78422128c0e2855b09a2150440681e306321e440d38fd9112602c403f423f870e19f4378403383d200cc11f8e1880a3005c028423f83d208fa1bdc28708ea0a9211fc23f006631a211fc23f0663002c08642ab89de130416b82f7080616f4155833100bd08fe01981e900ca38d20f4c3c10981071610781e8806710c428c8032821b156c11f40e5821a025c07281c4806716c4348803306f60f0c3db83b107a612e43cd80671b8a004436ccbef0c3700146af437b8066019c63c831b8012357a019c5b1015e0dec34880670d3e1c340198ce711560dea11fc7630e821aa2019c06719ce16c4033869f0ab618bc72e8c790a6a0bac13f80331d16000436386e91d1e357c08e826308a20302019c6531fee156c3c883e50c360864205807f006608fc0d78701203e0c6c2ea469186f61b640338691015600541d946918e56019c37f828710461a444068cdc8dff019c37f8e748e57019c73a82051d151bfe00f8dc48d03395c00f8db687672fbc0018c7886f7019c734431198da00246a840ab98e200246aa408589be0dec0554067862216c407b83c30f6e0ec403380850db20c4618882ad0afa0ecc65b43118df21a0418886ff0afa141600586610cd6141237fcd85078203541af84b9181a1c3c3f782348a0b3d642828da48d031a0415646a98782035415d84b907a61caa340c00b0d51037609d80dc86230c446498c55001a1a7c38e8c9f05862182188c75303ca0c4437c8da50dfe1c343408faf1ea91d4e18886f91dd90c46156831100161a7c38681e51f5e194c32f86f5001e1d5c2be8f770ea60ed40d4884b02fe097c78d47578eae3622188c31100163b4c06980171bb51d5e1538da90dd236aa3a9cc2f180a1ba40f28faf18551d160068c548e870034625450584be14147d2473d9e221ba434c46818b621a0239cc00b001a312239bc00d173d1cc6225876a8e2b19ec78a431180ca0c4237dc00b0dc51bde2be8f3a8d030f04179c5ed05e61902188c3110d02002c00385eb17411b8e0f284a28d030ab4354868087670ecc26146a985760f0406a821b09720c2c1ca86a88dbb15f460d43118b620c4436cc5b1015d05ce251817309a11af62c08f36815f213c1e187b7015e0ec2188c84f1f8e1edc06c83108d031a042c186f91e611a162be8f348d0316c4340830f0d0a17bc00d85b1061e1af4366c57d1a451af634a8015184d1a662be8f128d2b06a438888768d0316c418786850d0208142be8f528d0316c418785ef8afa3cba13dc227105903b6005854e816738e4059858101da38642f786811c8238f471d83db099209ea340c5831c6917be71785770afa38fc15482bd1a9a14f600685a0890321e412b436b841a1a043b940ed8166160c2c08e391c3238f471a8d4d07b600342be8e3f01da241a067c5ef11ad02ce05980cf00260dac24086951c3238e471a8e411c762f7426480070a791a56240836b019e004c70c8e3517ba001c29e84b90ee61a52245c2210286154441a81588903006406740b39c3202cc2d9830f0d290dae01080ce827f0f6c09f844b06d509e626484808167033c71c869904f21b3470c8e2b1c5e39046d986bd086202cc010848b1c6a11d436c46bd9c5e390471d86bd058a1d840a68e3e8db30b1426489f48d9b007406746bd80262f722e0c5ed0b811ad635d8ae884cb099401a40f388ea03ca29ece390a7a153a353c10f0c2e190234ec40f0e86153a344c00d0d3d14361e881fb0d4201b446d836488b306a4003871a882f0034319427b8e520e8c225874704f60d8a178c54108b23dac0b988d282af055c08541538ab61432067ce270d3238647208e390d3a38ec26480cf17ba1dac1af844b076a105a067ce2f1c76390426486a71c6a1a5400381a9019e3534129827d0d121aa41c08391005233641b286eb08960484234843702a61d6c06e862d05e11aa6323835c8d4f35340d48253003e1a2234ec14d0d291a6e1da835e88931dac224835e83ab00340ea443b90da3ecc21d8738813716a41e883cf03f61a8404d85c48d3338642e686958afa38fa343c3d10ca9070e2ce81c30a751a0625c84691f090fee1fd88b684d717d4135413583c204d231ac3b50c6919ce234872c8cb306942ce464b8bda169432586451f76154232ac5a503f61fb4350432d8aa20cb40a1464f81e21482326c7590d8e231231ec47507a21baa31ac1e1021d143e23a82870a1d) (ReplayFast.packedGroup 6 0x9145d942e38c5211d40088cd2847f08fc1128d13002a1a7c37e82b9976606a446983ca847f0894689858319f62074144422582e6089211bc39109bd089601980a90166036c1718237044a1a7c42b86fd08d21e1477682f7048a08246138715002237fa112c033015202cc0c58f43044a3b9a11bc079046e0f74014869f10ae15041c086fd08d611c47ec823f0412086417b8ef30dd20ae211fc235032a020403f82850292106c11f42379dce37dc11b8011184908de11b82f685c7036c19788b10dc60b8c2018015071a1a5c5d444039bde004460e439d88c21e92197c32f006602a4059869f0dfa0e7400a8583080615f4122881d185d100e00a8c050d2a3bcc3748246873b156c3a7869f0dfa3b7c2be8245183a3cec1af881d076a035c35e432f80663cac2c18ee7103a13c2171c1a909a10b3e1c08028857f04ec459408985ae13b4044878480f30a1c03c424583520afc17b422589da0d0c0f640db89ee036a0b0c007001a104a06dc4c7006602a405980db02c209120e9c3dd0bda160410786150e0e1d1c197416186ce17b421082d705ee100c1668209044a05841c082e3059e04240e285ed0b4a0f7427a81d302761d1c08c84b90c863e641ce44218b02108439281c4884316041ee872503a61c1c3a38ed3041e0cbe0e68635073d0b8e2d284c30cca0d6c2df42cf85ee176421084010aae139c2a482ce848b00cc05480b3098e036c2f68581048a155421d42458b021c9417140db81b634220e2c57d1a0d036e0e280da83db0b5c17b88bb080507160f681c51e3507b60f682338afa3c7a0f6ced3034f19942f985a505ae0bdc259865109b213f206dc0db03da069c2be8f18834f0f840d341ed8b4a17cc0f6883f034e3bfa06dc18b01b60b5c17b84030ba20b341228233065e04da26cc5a50be6136206dc5a51d9215cc405408981b60222263c0331e19107e2a881430c8219d420f840080f311d403c449f87a206b40fd86550aba175c6b9441391f22eaa1e5cd2b0dd20a221bfc3db10dd0d662be8daa854f156c0afc74f0e821afa06bc3e1073d02a61538359000e035c054815f06fe0c0424f437f89ae057a1acc0d70152057c0198359001600345d58cc1186a0d7c0c18343076a0f2c662867309d50d6605480d702be0dfc05484130066330466683591a01127e1a185328827035c054815f054e0dfc006801117550dfe18083431a550c061ed869c854f02a40198d1c81af057c054855f1a2502a606b82a7000e0034054815f00662f042be816b178d0a9e054815f0066035c28783430ac1035e054815f0abe0d0c60e86951e6d02a6180800d054e13740af85f70826004406b849f1a8602a43458da881af003410780d70afa0dfc25c87731a81127e69c80a9068635ea209c5f70826083c1bf80111a85104e00884130152127c00a868b1b1d127e00a8d7681530f840544413802a34ea180c2a709ba0c040af435984be18ca180c50f06b216cc20986611f2e17dc24f84c70602005435e830f1e75131e3598e04893f15047b585b703da37ba209c01f0ab61d3c24f83e108250d6628783590a823dac3308f97098e0c042db80151e6e1ba479d44c7898e0d0c70244c78ca61c242dc8dda86b3007c24f86530e1216e476f42a789ba057c01982a70b6617dc1ac800d002a362c5c1856c86b30d6400886611f2e37dc26383011e921ba47a643598b6617dc008835903da37a21acc5411ed616dc00a83431e4d0a9e26e803306b20a9c0068d9c854f174c77382a70dd23d222e9c1c51dcd0d6601985d3001a0d622e9c4dd00660d6412f85d3002a18cc6f445d3803e3caa26ec15f0066137427b850f1b0600340088de1098e0d0c784450f87ba1a7226ec15f002a1dac23082e2893f1af44804359802a362a0afc15f0016001c1ac849f187a23e45d7449f86b2057c0038bb306b2057c019849e808307ec1e88697008201a224fc00d069e330224ec17b02fa12721acc35902be00346d244138d360e7a1acc15f000e0d6424f84cb0826137428785d30dd215f461745d38016004447c8c5e8a1f001c70280111855035e1ee820f01ad127e019815f000e30940af83590066127c2e980110ed61ba42258f4d1bee098428745d3800e00340198c25006615b66cc83e50152004469e449f806615b40af417782f605dc39144858afa308a0b8c57d1be9035e06b83a302e21d1c7b581b886b30d6425f849f06b212140af85ab000e002c5c1834f0d0e2e821a7c35f069e1daa24fc359090a057c24f84bf8ea20d3c04a449f8b02001c00587251e76127c13084bf08961dac60e44bf863e3b7a24fcc9711f230221acc15f000e002c0198358890b057c003800b006612142098f370ea200541e88ba6890b001c005835986b21d4400a83d11745104e24287471ed605dc1414359994223e460a415f8ba6057c69242b986ce167429d81a50572127c1ac819083a70f747b98413070240620afc1d30066174c7a1815f00520e042a083dd0d6617cc209c58106ce167429d85ed0572127c30a835986b220220afc62f10ae00a424a85411fb2156c3c8874f07ba3d5410c8153100e02042ea8413097e057a2e9c5d300663474247844b0afa130c69745d38066074c27784f101ee17cc15482bd0d3e1c74786825704be3672277c4cb0b2109c61ee886e83a7074c27785d283a7))) (q (q (ReplayFast.packedGroup 6 0x78c64181e50afa3af42c185cd1d8235ac162825f0ebd15b60f18eec8ac30e3434b455f900e0f8410a88b50fc10afe03e82bf0a9d148e0028d5889bb2fe40548c28869f0b141a74049809215bc370434f850e13721a3c0a90db216cc15143238afa3b120ecc20903b1078e00d81e3069d0c1e2da82e70f8e0c8c1a38306869f148c1a78d1c8a47148c00f834f1bed156600184128a47148c2af834f0ab2008475c452381d2148a03bc3d300ed15562d482a28a47078c2aa81e30a460d3c786834f002a157600f8c250b8606a41298d9c8a47148c23d4555869e39fa291c1e3069e0534010852284cf097c133454985861ada299c2c50d6d04f609e84cf0f9105c60b88bbd000e354a0b8c00d02e110561d98415000e1cda130c261001a098c72742619a9e09846b7419f841e067a26ec38f03c221221a7c01f069d128e2518bad001a2eaa251c007000a32ea1a7c015069e00ac251434f89ba0d3c287cffd17a514165e6800318b1137600a84a300560d3c26e84f79ffa304a26ec4dd09460a1c424814d0ea216ec1d844dd802a128c015802109b9139e7fe8ba900122f2226ec34f09b32ff4263c003190d12965e580051a69128e1a784a3002a1b62251c00d000e00545e444858042391223dc0211ca110ee5ef80051a9d10a600680071791108663d800317e1106e37e870d0d19104e38d856f0c6510162f683b08807128c37784d087970f8431843bf9cd222e474542a38c0a0a8c33d43bb8e3a1c3416286c2869f0e341b08095029a0ed41d886df08520f4c1a7806e81470f0405143b18b0610ea1d4c3bb06c90d3e22e83a885eb0efc17a40a982de02a2169c3b50ea10ae609a81ce84cb12e42a74171800a2f8a0b0c00f177d053e24e84f2828b069c05940e5801a001c5e040a9828a02a407282f70572053c104857d046a30ba0a7c2d7111e069a0a2c0e502c21e143d284a5089611a427680a900660b4c2af800f0ee60d0c00b817104ca0d3c0a2800d04be000436380c10236053c2464145876206a400381450e3634fa1d8cbb5178a0a1c11f434f808a0d3c00683b1006a1e8a1d8c2a517a10d3e5df8d3b000e18ca132c03301ca05c43d2844b0f0a11a41a783b1001a0f2c0d481451e3209946f243cb8602303a1d8cbbd1b0e06a40a2c21107b605121a7c7a508960d3c0228c09006a377a0b8c691076212140d48253050e05c21d8c57d1b350d3e2af8d8085a703940b0878508d213b40548033069e003c3b9834305a6202c20281a9002e0dec143847b04a60f6c6bd437b8afa37620b0c1610152003c1bd83b1184e001c0d4871b0afa08d410880171bfa1ba46fd43b186f63bb21d2c28704a50dee0b080a9001e0dec17283a5001a2f221d2cbc904be18cc1cec01717a50b960d480070d3e1bd437e870d0e3a06440c982e502f209440e7437b82c202a40078033069e15f47738c0503523bd4374801706f6094c1438dda86f734e46bd847507b611ea1a7c0a900363b7a197c4750c510586054800f02c200340038bbc82c33b4c054800f0afa1a7c37e8c130352234c78d86e91e3d054634f870d0dfa06a40f2815102c2073a172c78b02fd0b8e1da8640854b0a1c2a086331ed605d40c9423f87b60844152414f89ce053c089416184a2064a0a8c1e50d3e1b8437a8223031a05fa072c0a902a20394006800702c2003c11bc14d0afa2f1a0b0c007001e309a072c0e50abe05841a18237060215f426b8f5c846f00cc2be84d71e9905862be84d71e7503960548161001e054401980b301ca15f46138505046a0b9465840e58d3e1bd42d98c0d035208d42be820901ca3c4a0b0c033016602a40b08237047e0b8c1a1830109e615f426b8f1885c700cc054823f06860c04779423f86860b4c34f870d047e13cc784423f842216e411a823e85a715f426b8ee4846f05841a1855f1dbe0ae411b821109ae1b740d484aa8573003c05442a98afa329a11bc4d70d09076e2be8d9082c3054401980b30152003c34f86fd0e1a3bb40b084f30e79058646985b9035230320a8c033016602a40b08151000e076c2658237093a0d3c00b8c0517a611d44328f85057a223c61542378036001c1a78c1c83b7054401980a9000e003411b415182c200cc059815103b613cc05482b90ab61d3c1bf82d30b562e0c154824685a715f47ae42b98152006c37b41db806602cc1d8815182c200cc05980a903b60542154c64b111d076e06980171bed054601984f100660dd479540e583b603940f0815081cb17cc33282a90c3e0b4c31580e4846f003c5e0410f8286185c0874161815205840068007046d08fe0078c0a846f003c5de416182c200cc05984c7046e10e46f342378de23c0a0b0c0170151054e005874481b7002c3a140a982a602a40b080da844b1a5c1e8823681b702a40a9800d001630d2054c15301b600cc05480b3044a08fc0bb800d00160ae417180891b490b8e003800d11f22eea15ccc49011232c211fc177047e23e42e88245800e0e9211fc007001608fc1ee873905ee08245d4801106f6317a11fc00b195d08960a98007001a2f2400a8d9282a708fc1128033015202cc12282b902a6345c27687730e010ae615c80891a490ae62be8cf7073a33e2122c033048a34740a9c57d0d3e1bf415c8d2f06be1ba41da81531a55091601980a901661a7c37e82e319f6) (ReplayFast.packedGroup 6 0x4f601880631cc239dc72b813d00c639bc73b82c50992067400c8ce08063018c0188113033200540ca4199882a0f0c3a880f4832b17fc05541139cda355c00a800517cd03d66aa800517c900c60318113032a094400a8063032a094402382731caa2f8c7228cdf042213440d2886d0b060e340cc859f01ea00c2139ce5d027e33a4130ce53101a007c13942519cc239dc72b8e470cb633820cac0630042398473b8e570a663382089c0630032044c7368e591cc63a047248015058a084432a8be68227018c0898055027b398472b87a71c8d044e00d8e7681f7008473a40e7894610ec09e84a4817717dc073408981762faa031ce8b01f600b41288113011209840ca85f705ce009c1c9845d00c613aa0cac00f002e129400c83470875022637c80891aae00241518c728227094407d802d02260652130cd53001231bc0208170822739a414b8399022602cc67382e706be0ed43cc874b0cf23a4426782c700221c9c6e2411386d60a5c16682e700260e4c0208ce703de051c328871d08be117441280ad09c2045c08982bd0276095c1e5826085cf01a420a42a3879e0f440fd86a1077a01b214bc00f01061052128c25101f60c0407d86f91cfd09460ca8251054e339a128c02d04a2006400b8e6904ef37141518e5084e7394c1438dc6832b39fc07d836704e603140ca427381f6099606a81eb07821354185845d0bdd081e2da835703f60f1c0d6820700d503ee74580fb1cd1096606a8619057509462d4802c847f000c639406987a21a5c0fd81ad064201a20f6c0030a9d065615d81eb02cf028c1f7840681f7059c07d8e850ce639fa07dc16703da3a142b8802d0b6a11d41758fdf0d62096415e80fb0412065472841ed9d0a004c00c8ce707ce112c7e383b30bb1059e0b3823f0c6a07b40598e851b8a39fc265837f0e963ee400b8437035e339a0f6c23f005a371473f8011002e2fbc0f68ce70972186c2a5424187b61eb211fc0330c6a3942107c20903c20b9a0fbc3c3049207dc0928897118d059e0b38dc5002e3a147488e7f19ce0f6c0ddc729035f112c0a3416782ce3714016836700220ecc00b83c30492049406c884482cf059c6e28e851d2239fc264854b002e339a0b3c10d1d0904fe2998ce6823f0854058408d88ea132435a808c82330f7410780b0817700146ad402d805a3a2a031c46900c500b60168e6880c71a6c396405390b213fa016ce5d04a211940168053016618ac0318013016a0dac12088f90375018e0598063023e02d669a867f1a9d018e05982c3003209ca029c2510c560f6c016846506ce0464007806306d609dc009804702ce08444d18435050e165c4d2813f07b6090405d80b5136a014c442416784ee336c2cd82648233046408f8d351a9e0a1c2cb813f827e08fa08fc36b048200145ef8bcb17da0a1c2118f6282330d9c00c806302ce2edc69a8cbb042a223425c8273057a0b1408c8d61023e17dc444416787b606bc13b82410946001410a8167134609cc0d082c512022fc20ddc00918d606ec63b427387b6191432184a284a300441284265842a268a128c465005a18ac00e836706d6005c031804704ee0f6c1328cbb1a9e08544d181ef0dfa1c347b182510fc1099613b83db0482128c002821502ce268a120c3db0c8906be0b587730946099209fc4690f0a3582058c0030b9500b62328641016239e47258e5b07b608440168dbf050e3d8c2f086fd07023e1c39a402d8022030c0588e5b0c82392c2328e7917d2005c672821107b607bc32286fd0e1a1e3c0dc87e10baa00b40d984f48163397432080b10c5604fc3398dc4827f0f6c01280171ca2084409f87af08e2339c10883db0c2a07bc37e878f03721c142ea829704820a143378273035d02c631586731b8a190431583db08ca0d9c00b8063008e394410887af0c8a175c673861503de179c37e870d0e0a3ebc3f0828504fe078417480b11ae6200c1e883f88baf175c5f8467388ea04fa32ac6011aad19467fb8fd90e761d1c35f46458dbe1aec20546418c823a12321c1ef0e1a1f82320c62b027e11d431ac01d1b8918c62f9852a856b132415a462b88ca39fa30fc5f30e9918561ed81ef0f1e224a2ebc0051ac111962eb83f18df203141e080d501460fbc1f884650bdf0e541ae45d79d0a0d042eb8013082a04321d7c2c7075d17661f284268baf3a2c72880331d22397410883c106be0d0420a879f1cd117466af8e190e1e31e217ac709085503161e082f501890f1622e84ea875f133438740c5818a0aea185c5a706160f141d74091812201a22b7c56f051617442e9c0070a45174600a8bc9001a097c319801f17a516e608584c905b7112c16d456f802a00845fe80070adb0a2c291c09508961d441da855b0e3e1d3c234839f07a601ba171c7630e4105960b280368447079411186c904120b8a26ec21504450a2e0f1828b1d090b4e2918be8851715b416984dd000e06a438886f50e3a0a2c2d781e31b4a097c12b887d02fd15b62b681e30036349226ec01509b915b60f182d3002a137434a8f5489bb078c61342d383c6137400380210cc23f9c16983d300de007c2348dd10e6603446b542d389ba001c2ad874f05a60e7a26ec01503c600845fc428b83c63a142b68021002a078c2b0856f0516001c0a88cb08517078c26e8ba5058a0794145875e8adf)) (q (ReplayFast.packedGroup 6 0xee4049821900722cdc0b1437d808a008415680cb0252365219acf2d182a3b5c00382ed858a074634f87890e3a232a094c00d02523cfc0e882e989920b6e2ad87630e9e0b6c0854251801a176c76d41d1801a176c76c4129801a3cb42ed8ed68197004c06582ad004201146ca857d1b1601a418581d10d3e1ee46c6855b0e9e1d8c26488190216153c1d0849307a6141c094845b0cda0df431c863f0f8a0bb433141d19b1a1db46c740cb801a097c06588f70d41032e00981d1055a00840228f310b52097c00682510d3e1c744308255057a05640ef82091e5613243b68541031e32947ec8093003a01ec0658dea84a33054264848b0a96094214fc5f90a5507461568021008a32ac0e88f2d04be003434f871d04ae0af40ac85a91e720f8414f80b0855711847e342a98b0a15ec24581eb0576101c1d4839107de183c2cc42a3814607ac15d83ef0a610a46162843e808b008473a861f004219f430f8013008a12c41124249801a001c5df42258d2e0f441128395108e0d92022c61f0089088e2c48724808b0084022857d194e004c60d84dd04463cd205dc0930d590226388870c808b01140108ec90b6602243188f00811315f4730405781fe0222022c057008a008472b40458042011405d8e6e808b00846aa80310b12088439282f7008a39cc70a84510922004c5f2423f8ca63fdc2a583e109720a420edc23f17cd040607f8d5a80af015c08082a3002a078c12481db1af2174c5dd41db83c60924006857d0a46047631785a505d1040602b80210765015e010810100ae229c33e405780ae229c28040578b66015c05788a70551015e00982ab0016076c45386dd01261c442be86530e3a38cc32f8257023a0cd402b41018202004c2c285b3061e15f40348ca6820302ec00985b302021614187867c820316cc08085b303b618c42d9852b077a02cc17b8209044215f460d8f3501620f8479443bd877a3c9460a8f2908a212421dec00b0afa3cbc24c8f350c9605620edc5b30b0a0c3c0ed41a785ee08840d3426b8b0a09aa1d9c8a70a490b2678e8c9d059210fa1c9c25f00690e261ed80070d390e1e2be814d1e010dae0318e7086ab17d4295434780c60c862c48754862b03fc73d430b8016001c5d04307801a001c5e142eb9bee0dfc70242e98db614aa166c5a50be6130c33284b302410a8e30f8524852f132c261844b062a10dc1da875d0d9e2262139c0ff1d05098607f8e8c84a3004c60c424d8016003462642499d9a0a2c7714219858a11ba108c57d1e7904160828e64819b038406641f7827e13e47e241d18026307a0d8c2411e350666068825f0d9505a60f283e8827f097c1f64031806239c2092c46306b903fe2e4803081cf02ac2ad409180123e4a03bc4c90a9e01dc0c7407f87c20afa018c0e7006200540ce4031827a03fc66f81711cca0674018807f00ca398c24c854b07c2384c25c854105ae0bdc7ec8209052101fe66f8be31caa08542ad85410ca61d3c7ec87090e26078409283e101ae02c403f83b5012231ba092ce630066121207fc19d024a03fc09e828b05ce148a092c19d00ca39fa07fc0ff033a0e3414585230d2e105208fc4d306c903fe09e819d0062018c1c6802101fe047c0198e5902260e2429b80b2823f390c21d8cdb0a92383a07fce7f006603fc4278e4319b62f7c1e9811f18d50406318850081cf078c0ce403180c600c405ac1e31ce900c60ce8015033a00c409e80b51cca354c73581710332337c7098e63099a156c3b181b108963f1c6378169003e36e205ac13d033a00c405a80b3020a04040598063004204fc0928113003e039a09fcce3094632ec1d78387186d049624c80b91aad04062eb8ce909323a0205ac13d033a00c405a8d591d0e2fa46728e17000a0b1c2a486610ca6396c33c865f0b6a04940808c74824b001408e80931f8a197402c40b9858e13342ad869f0cc21d8c38e8679017206c205ac031033a04f405a8125027e008418381f7058e13342e8413f8062067409e80b517ae335c01083071c1e078410c813f049a0f4c05881f718c504fe1da83c30d92318a092c5d719d2008413040b5827a067401881d1042204940318021027e354400f80b4827f0b1c2668005027e33743018680824b2f845db8125175908467088cd717ae351c3e682150c0107462eb8e1b19d2152472f4105851639e205cc0b9020904f600d819c824b13341aa82150e1a1c2c0e88fbd1f2e10dc05cc0b907d900c609e8015027a00c40318e771cde084405581251cda003c67083e10e621ca2092c3c30492049406c84e5001e101a108c0631cc2018c0098e47002215546dd413d827a067410881710bae007c14584c9094a094421d801b0946201c80185b684a300840ce42119cd204f42b6819c841f112c462419d80c639d209ec03100c604f40898415042203d209ec19d027a008410742118b6a0402107c01f1ca2339c1df8dc4833b006c09ec0631cda00c40318be51cde355409e8ce1033a1394108820f18e1084612480d9080d083e0318ce1033a12e42b48fb9086e112c1d48407057506760928473076a0f0c1e98c710d92083c058413d80c639845f28e6f0032391c00b8dbb050e14d435188c901a100c6031813d0db200c20cacd51000a2f8209ec0151ce900c6018813d032a15b40ccce651cd61db466f41958036) (ReplayFast.packedGroup 6 0x9c0318399013a13bc059417986ce0a8a0a3c027027f0ab473f411d88ea37da013c013004e128c08e8027000e003411b411d804e001c0068045023a051c2258415003a1a5c1c083070a062ed208ec027055a039203fc3d100cf14fc1b2402780ce3424022806700fe009c0b5811d1e2a088c08a8f22823b187c78a8f1b0eda3c8a013c045004e019c03f813f023a3c3209fcf0d06ce169c0f582bb080e0ea41f781dd0c2614aa07dc21d065a06da03fc23300cf019c0a6807f01f6011409f817903a20b14699417982f2122c67d4179976633ec0348d251a6634ac61f84c907b607b209fc61f00cd01fe07d806700fe0ab42c285cd05da347a03fc0fb00ce33ec01381a71a3a01fc02240fb80ce053402282a7008a03ec033813f03a20b1430f82ad1e8904fe2ad87630e820744162861f0d523d4207dc045054e03ea08ec2bb078203540f583eb09b602b408dc395024903ee07d82ad1dcd03ee02282a701f6019c0228027034e01fc7a140fb808a0a9c022802700ce069c245807f01f600746fb40fb88ea03ea03fc5b506ce0aa2033c289004e01fc02280670afa36ac1ee825f0d3e19842a788570e3a19ac25c846904ae110c15e81178896030408d811680cf019c278407f851215f403f804500ce0894153869f0e1a071c7a08c23195a020410c88211e8e3d3c1da815880ff15f41128027008a019c03f811d0b520a7a08eceeb1dca3bdc64883dd099203b208ac3dd0b9d01fe6178ef505ee0b5c104822100fe02c4656823f196501fe1f283dd1e8d019e022802706ce07a41514027804e05c40138e2f004e342408e8027008a04fc03f855b0e9e0d9c033817904462104784854f09721dca03fc13f008a047403f80270bea0aac0338115114e0b2208ec027023a07120bccf2303ee3c3209fc2ad00fe009c022813f0ad61644786413f8d3e1c34609813f07a21a5c1c085750d4e3c6a09fc55b0e9e071c09f8f1b02b20ed44108c9909de326a0acc5a505e504fe2a08fd9042a1adc26e8487193101fe0138e2f004e34240138045055a047403f8ecb027e156c033874f1d9e07dc1118ed4827f13bc766407f829a156c3a78f0d03ee01fc2778f16823b0ab408e8027008a04fc2be855b0e9e3c2c78c81f706863c8209fc0450afa156c3a78f0b03ee0c04790411d804e1a640228027023a156c3b18f0d0ace362208ec55b0e9e09c47854027827e0474013849d04890216042830909bd047608e813f855a02ca08ec11d004e13cc67d411d804e011415680b3027e047427984d702b20b3c483411d808a009c15680b3027e13cc059855b0e9e04740ac81f709de3bba0accee904ce35e208ec2a70bf6047209fc045055a02cc013813f0d3e23342ad874f0afa3b9460181f71dee17dc3c383891de104fe02282ad0166009c279857d1dca13bc77541158b1216b42bd40678c16019a05fc5890b5a1042040c5411fb2156c3c883e5042a1adc21385d50366020203fc5b30c61009e17380bf008a009c15680b300fe053419981150b6616bc5d88d2d1a520b1c3b0411582f2088447b81de80ff007403f8cb9198610e4660407f803a04542d7807e822b333c69084391a3101fe3308f9704be00742be807f027e095c15e81df02b206841878d2c80ff346c691843919a1009e05f8045055a02cc2ad874f00fe0534013857d1b4e366c0fb83211b59009e0a686610cd6007412f8267022a15e42d985af004e30b41078e06822b00742be821280ff045403f85af1b4213bc6cc407f803a15f410f807f0b12088419b822303be0b7419385dc843f366c2778da2822b099c08a85b30b5e3d2c2778f56822b00742be821304ce097c34f871d003a095c15e81df02b208240d08115103a381a109c25f0d3e1c7412b82bd03be056410481151c0501fe6d0807f1a7d02fe02285c9017e0ab4059821302f30534330857d02f23e5c698813f198d084e69282411a3902fe02282ad0166087c128814d0cc219ac2ba83810ab61d3c00e857d06c60d8422583b501ae16346cd8213017d09461f285750702156c3a7801d04a20d8c1b0844b076a035c6cb83931be509462e4842705d5087e128814d0afa087c1808c2284a31984335857507021a7c38e855b0e9e1d8c1b1836108960ed406b8bc10632308210fc57d1862099c5e341f787ba10620bccd1b060234a208ac5411fb2087c18683e51e9103ee0338f4880ff11d40338da8808b011407d40598972000435c85411fb2024c058807b073604ec02c811b0229011603f8021070e0114010807f1dfa3c146c082ad1df6132400682da825316b4057407f804201fc68940cb899a0b1c0fb407f8026032c1568021008a01fc09441638e1a1c740bc412984920cd42be81290d3e1c3438e8163058a05e612b8179039d058e6bb8edd08fa1dcc22b825082530cd47708f3d0d3e11f42ad85410e1a1c7479c874f1fb2157c77083ad0d6e3e6c79c847d1e7901fe06582ad004201142be816306aa15f417780070d3e1c7403f832b10c101fe17781c702520c2c34f871d04ce218405982bd02b209ac79a807f194d0d561358d9085df09ac60d416384d63cf2094cf290c760d52065c01300420ab402280cb02520cd41be8d8d0afa2efc00384c90d3e156c2a0854f031e1c343b1874f0c5a0f5c1ef810b0742124c283845b0ed21d941778693070a)))) (q (q (ReplayFast.packedGroup 6 0x3b7a077c01702b102de27380b680930b143bc402f80920dd4024812302ca007e0f18ecd09ee062c2ad869f0ec61d3c37e81b30732081403a8129003633cc02380a70d5e0a0c1c68095003e03bc01741b39daa16e476541658092048c27b869f083605941028403003634120b2c049024613dc201801b03c6342c681809d1a01048e091806502c9067e00f8dda82cb059477c418d87c202c20b2c1e31dce0274776412382ca048c0028c57058a0d3c0cf850f002e30d20b2c003016f1a7c20983bb080602da097c00500063122024c049193e05340248ed300923c0c27b8f150276100c6f380171a11012602481651926000c149876309ae130c22581bf02ba04bc77641658b4a17cc0b28b831ffa1a7c20d8cb482cb000c149869f0ec6106c26b84c3089616942f98b83037e05747aa812f82420b3421b82bd097222f41f9825b0cee04ba024c04902ca324a064c5a7078203220b2cffd02471a7c20984030776310400b8c60816f383400b8d32809302dc001814d02de17ec2fe8b4708260124776810d1dbd012676f8d7f02463bbc6ee80170091048e7738eed1696156c3b1810b0b9e113422783d907aa17a205bc14d0006048c05b80bd8a320ab205bc0030d3e05bc2fd857f017a06dc22580030ab61eec3a780b708260d941b18403076a0e040d9837908660e847a840b78d3e1c740008155058a40dc2368565117a0a1413f818d0416097405b8165045d02f634f80bd036f0eec6d740bd8d3e0004363855b0ec617ec0b78627017a104c1dd8403036610dc38f852908d62e6c7a884bb0c8a0f542f141b39c02005c69341238d3e104c1dd840301fb37c400b8d14811f048c07e808e834f0a1c7d141a18cc2194c1628f970e121b0a0cac3431e3505e62ce835301f105ae07881bd045505666498ddb0ab2301203ec28700f904660af8fdf0d4a04640dc415181e20bf20a4c1430a8e15420a3c1a90519012676a8cfd192a0124603413f89923d82024c003009200dc314407d8a6a11d403e413b80060cba095c79b0da60f8a094cecb040a3b3a08cc6ef0de5044e22384828177000c05d410588521b62079c5a510e5039e39c83108157093405540df82de15ba06ec0bf1c9503660b78026817f0064013407b8016054201fc5f50d6500c6673803f006201ec7378273040a0412018c07b004e00c472380bf002a10ea05fce4701fe393410285231c9100c603d8e75006203fc7454031817e16bc01884b7040a39fc2918015013a175a05fc0310dd201ec05f82051cb23a0473181130cb502fe00a852302e2175c0ca801f02661292018c07b1cea00c401980bf1cfd015e00a80570a4502fe07f80bf1ab6005473380570a2a18cc00f8dc0817f00fc2c38015071a1d4404a824b076a1ea41e9839f0e9e1b642ad409f8006148a04dc6d70ec6164a03fc4c9089100c604d8031013e098400a807f0842148a04fc09b013a00c2036c5a900d9027626484790ea100c604d807b006201fc7398e7701ce13243b185931aa9026e03d809b1cda101418a409b80ca01ec04d803080f700fc742807b027e02741ee81bb1d2102762f9809e80fb3ef439f829b06e501ee0138e5100fa01ec019809c80fb018c03d849f00f600cc73f8c7902be0c6c2ad407b817e018c01f802700f6392c72d809b03a639e203dc0bf1cd2009c06c807b1c86394c7278e49058a0f7415a407b80c601fc031807b00fa397c0e98e8080fb018c0338e59058a154c1cb865880f701ec03e8e5f1d0231ec08c8bf080fb019c32d8e5880f7076c0338420806f11a413e800102aa194c7fb8093006e0da401d8039031a037c06e807a806f09f4001800102aa024c058807d031a04ec324803681b3026c031406d87a21a840fd836500da171428f82ff081102fe01f80be80530f7401488570ab6153c29484950e9e12f41fb812a817f018c05ac5f90d1500fe05a803f0df2018c01f80a3818a026e2f680a2810b17d4345403f810a39fc0138e51017e39a4031802702d603cc07b80d9013616bc5898b0f1d223a3c6af8c7904c600243198277007e00445f740f39cd205ac05981ef0e3a3a447478d5f04c60fb206cc0630d1602fa01fc3dd0a9e02c403e802910ae12f42628217029212541c1803e817f009c04e8e50813f1e1c031409d9cfe39740e98062810b17dc3598062808b36fc0f18dba804f009c67380130089019e1ee81ba808b01140138063010a027404f83d108fa019a04fc09f008a009c20a82a71cfd027e042809d008a009c03180bf02f102760428045004e0d1a042c027013e0b4c042809d013e0114013801d01e600146ab83dd1d221f946e2409d82520272042c09f004e0b4c00e8045013a021401383d106ca112c73f8dc507ba10ba04fc09d013e04a40228027028d027e06c809d008a009c094801d02b20f742e7809f1b8d05661978dbc813f11d404f870304dd03ce5f88be701e62f2a094c045004e04a40314147854e39e206cc045004e02740428697070200a473f4085808a009c03183c305f2130410d8084813b10540138147013a05645f48c75008a0f741cc802700c60d9c0588209028615442a380d882b301141ee80270b9e3a4206cc0d908010276022814707ba0e64013806306ce02745f48c750162082420f409d808a051c3298749004e0f7404e839f076a0564031409d808a) (q (ReplayFast.packedGroup 6 0xfb476085b301c506de34f86c503ea3a620d9c0bf01ba10fc64141ad82323a7a0d1c0a90645056e2ab851302b5067e2be80f8832b01942c184311d7201bc04e85cd1d39048600685a1001a3b1415e82c51d620484443844b0fbd063633884e282cf059c8064179842a0632062c1e3018905c62be80dc819f0b342e686650792033a0b0c1611d4e0f84755416187ca0f7475a413b814a03e207dc0a502c903e60318e4681e3007c00a8bf8812f05346974027802603e40b880f1012e009c0da81770a120ab45d980fb06ce30e441f8d010006191207dcd3319f605e461f40f9827603c60108d1281d707d42d48520812f009c0da819502c2009c07d80f90b3a20ec1a980f101d6025a0cac1610b1208a419681a282c3168c0b0802682773494013802b187e004c00e8bb30276334a0bcc003034105de0da883882e312c4678816b803e02a4018412d825a3a520b3c2b3056e061a03ac551064e01d2019c01f0065059607f8e4c82c314ac0da85f301f220ec0bc41598bee0f1422241498ed60e5c29d84af038505160da8187045a013c07c883b0c220d4a0a1c0bf1c85050600f8e5c80eb0524452405d828204dc02e8f5101be3c8a02ec07500b905067af857d026f007c08b412f82520eea096c01f1cae02a47704051801e0142094cf871f7a16e2093cdcd002a078c6e880651b9e148c5e680051a6d049604180688247078c1458eb281af3e4c06b40a582de02fc75280a502de02fc09180df1d71048e052816f017e3b0c2be8ec502463afc7578eb907b635c40068125084e374a092c16f1d5e15f47628ec302463afc6b8800d024a005c67841259d72019c27781451d8d048e2d48eaf1d721044093812502461c72093c5f508c211143b9847f09360d741c8858b05be19a446b41258bea118410687730a72123425484a7024a188430e85a904b616f424041238e7e1ddc10641219d5a130c75840a580ca02940b780bf1d7e031615d81eb0df203141328166823f05bc006831c814b019415680d509720aec1e9816f017e3abc3cd8087802e374a035c1ad10a20f1c1ab87bd0a2e01ac10380a5010d01760f5812100b9046604d8561023e046406d81230152026c0b98d0b05e2027468282051a01048e08c809b03c63614006811f02e6340a08fc01b0135046600f809b022f006c018410f82c232fa077c3d30b46170430b81428137043c00f809b01dd043e04d8d0881df00c4060c17702e5029e03f8c088137029c04d80c11dfa03bc0078c0903520d041e08c97109610f477f40ef81523c1400f80b11df601fc60481a90b9e1a7c1e986fd05e206444048efe8183007c05880c1001e0cfc0868f11181a06a421e83411935030678a80171e1a02a479180b7811a379a058c00f02e101ce2e7855b0d3e0f4c3a7870d00e6043a053c0a70ee6083423082d90a721532053c2330137007c73440998c0e182401a401f805603a400f409587b60dfc3a3874b1ee63ee41b787030301022e0fa879505f60ac40f88274801300140048ba0805f00bc0458bc28127047c1b0408b805e00245d24073876a040a037c58300360e3404a875104960eac41b87a90a76205a030c4510c9a13fa029c5a30bda1482025c1c10282226c1cb835f0ed60184025401f8882007a023c8bd0d821e2200fc01f1826007c602801f09ce104c201839d176500de0648bfe805f00140018c50803f00dc037820500a6078c017818b011635d46448ed11d9a01d4228801b19e6011c05380930d5e02c4402801f07a616c4039406f80a613dc01b81e3005e022c6ba8ed11d9a156c3b1801b0e4211a40f180950ea201bc20283ab102d022e02984f7006e00bc00d869f0836100c2028d0480a700dc0178053025e104c0cf40538036139c34f841b080610146954037806e3b4c01b84f70116014c34f841b0329014e01b84f700a6100c6844053806e00bc6c48f031e3e3c5402980171bcd00de017808b006e026437c83c109120d9423383ab0ac619c433384250a62077204cc08b006e1be428c40378132026c09784130d3e1bf438e803703961b8201bcee71bb63b7c649803719f5026e04c808b016e026c0018c4f186a0464626409b8136367205bc0990116001404d84031a39026e34f841b0316100c6958d130b5619142c085ed07a604a42ef4099805e022c0778ffd0132005c2098d42813302dc34f84130e3a045c1db8099022636ca04cc69f0e3a045c1db8e390c5e098c34f871d076e0004363855b0f421d8c71d8e3508a21c8404d86450182125c235847109760f5404c41178d8a38fa05bc0170002104c3638e0904c622f415e8df7016e1e942768116816f1a7c38e862504c6104c6f780010d8e156c3d087630c5e062c32283d907aa13a422887210136030424b846b0976026609382430c1900de01b8856811702dc76980c9016e362405b84f703161a7c20d8403025a048c38680010d8e05541a481e1039a08240458f051e3a0564787408b816e13dc34f841b080600040aa818b025a048c363834903c21c3404c81cd0412073c15e82031c5e3c6c09b808b0285056644f8644825b34046828cff0c8a0f4c0a18129825a05ac1a6822a824700bc05b84f70d3e106c38680171bca377c6f085ed0b4619141e98143025a082432781cd03c20ac205bc0c9016e04bc2ad80ef1dce1d3c3a08cfb0d7e) (ReplayFast.packedGroup 6 0x37c6c9806707b63324076808318a9014e01c80a91b5d010e0a68039003e0d640804039807205dc05f803981d2023c1b3813b008600e437480951d8d010e0748043018e023c0648eb900a62ff467883dd0062001c2e7809880a703a47288043018e023c1b3808501923ae400b80a50b5e160419c888f044e3b1c15e84c900a62f34003850b031d014e26484750255010e063808f01923ae40218ec7012607cc04f8c6501f238940298d49037a33c204fc09f018e03242c78eb8813f024c0218ec703e6031c047836701923ae407c84d9001e33c40b0809e81f300e402186e91d8d024e01c804301263b1a04ac0c7011e032404a8eb88087010c063808f01923ae45fe8095801e019c678404381f2001c00180051ca2031c04780c91d72311c02180951a9103e606380c905d23ae206ec2a71d71031e0428ebe80733b1401c808501d205c201cc039011e0d9c19180e901f1027e437874b1f7206bc0c04053811e032475c8673002e36c201cc09f064600e40188e0f111e09ec15e80c91d72132c0fd8c6b0e1e353a01cc039004a023c0648eb903ea014c13d80c68073027c0648eb901ba163c01c40dd8882010c26c409f813e0c8c07480c91d72023c1b380f90062003c19c8bdf1d8e005c00184c911ca36d204fc32301d2015c0368c6a811f032475c808f01d211ec06f8ea48133015c7634091990a027c5fd408f81923ae40428ea9012238842658d6701863204047870f057a068c76383af1d3d02466b380c91d72021475480e900ae391c7638e9f014a132404883a307a614f415e8111021102466b380c301223202047cec501d20262045c581120201d2042c085004a022c2d781c302ce15dc06e827b044e07140fd838b011e17920e2c1c30116223c11383fd106615420e1c3430115021604580dd010a09ec762857d03ea067e0a48bde81bb022c0b385f70bea3b142be80dd0061059e345808b82ce078c0cf85fb0115012e008804a838315f4762814d0682320a063c0c7005633c402b81c117f2038e6418e230006038c75041c19c4e321c5fe800309dd06fe19f82ac8357080408c416182c2236207ac24901e906963f381188347015c207418d90460462099c1330231060e00f8eb882db01c401840598006016203dc07b023105ae172811882cf0534762416591f204920afc0571c41057605f8e4682b305346be41578056136201cc44117b100d601c8034829705ec1c740cd800a0a1c37280cd0c0a1c6c23b814b062606ac14e4139829a08ca04ac0951ad903ee00f8e7481e702fc6da40ef800a3512075c16f017d038606f8dee81bb17b407540c38056391c34b83d1018603cc19140c39d620374061802b1c8e001c75483411d7208ec225815681bb00ac0568e46818723e45fb40ad829a0c8a04dc3231c8d02662be8e468073001400081550e5e19ac22a8453089615f404c80390136391a01cc0990afa11542298451089617ec002800102aa1cbc33580e1004a030c05680f906c60d941a483810b760de440a803908ee0694134818702da16f446a40ad815a001400081550daa1c34397866b01ba0d8c1b28349070207d42de840b01de3a62056c343000a17b47528e511d8e06840758e9a81370014070802501860d8c1b2834902ba0f342de85bb05b20e0405681670072149c13488d481271ba407d406186060182037c01f0125018600c818704620cf413a405f836a0ffc00e828f030d015e04d857d0136017c05f81e900ae3ae40ac80df00c204e40378ea9014a3a540908d6682b3026c02f80bf00ae01842d28e9f0ae60c8a09cc09b00ae017c05f86e90645026e02b806100be02fc723809b02c9015e030806f00be07a4054813902b2067402b827282b31ba4054805f00c2101473a4139815239b418a809b8dd21012030c06102d6017c1b380a9033a0ce403786e9013604e46af8e8f0da2054600b8dc4827302a4742409b86ce024e04d8e5480c3017c05f806101263b1406782bd1d4a14f46b840938afa018602f80bf00de0d9c722803101ba03e437481491d8a166c6a78bdf00c2005c6da406f80be02fc02f814d03c60d0c0d1819c80bf1694317801f01d2017c0f1814d0bee1e94276878501263b140378ea5025a359c13181590cae150c0ae83a6812712c402f406f80be1e1423484ed003e07a475c802b018e003c26c837907020d841e483450a8a04e202fc15d00be0b3416882d5037e054202fc05f076a01bc0ad801f03d200ac75c8ec502be11040498183002e142c26c855b05c635c20c1ccf117fa131c29640939d4235ac01782630dc213a436f801707ba33c202fc5a506ca017c37480930a3a079a0afc01f1d5d017e0ae836506c212b40c6815b003e00ac2d280f301260eac28e85c50b7e080c2ca8441030e096c13a833d09fa017c15e8bfd098e22f475240f38b4a0c3c2c580f280df160c0f485a5061e01ba0adc02b0e9a17cc00c881b036a00740c3804f02b60d942dd824e82b70d6c182815b0125056615e82fb03c21d7a063c5f70f0e111c2d2814d19e23b140f1857d033a060c0ae815f02b202b406386b108d2150c3768657076a0af41b0823d030e096c12b8ea481af030c025835f01fe0ed400680d6837b1b9c0af41bb817e35920dcc1191d9506de75c81191dad062600680071771038e34f871d0d8a3a640db818904b6))) (q (q (ReplayFast.packedGroup 6 0x1b40cb812f00b20ed41b2844b012638dc00c8027008e09b415e839b057d024e0368197012d01660368197005a025c036812f032e000c71b8019004e024c2ad80470e9e0af40e480590741025e02b8e34805b001403680c9182a302460b8197025e00b2024c00500da007c0248ea8812701b409786c91a29023e00f88ad0185022e7f18044810b0b0c19d408380c2007c0368083010a0cfc0ce4085810600cc08c805f010a0b141d680330afa3cf4035c2bb01aa01ac1924085823230740d481a7087e020c1a0801718b9020e00f8031006604640608d15058a169c21f80af187501b602f8ede80c3003c009804b00620d7c02f83c11dae3ae40608d0c80bf01b40298f2b00be020c03f808300da00e403080a90022003c0218f391a2a035c6f840838b5201b401c806100863c0c12f800d0d3e1bf438e8257057a077c10488f3183901b601c806101063604006806d01523c1402f806f1df6029c34481a90dfa173c4508190810701b402f803900c202a46c9800d04be2db45b48f3f00de3cac26480751a26063c03f826d0b9e18cc0b28c1d089e32a40d4840d017501d6447822700e901be03582bb07820b841fa406d800a00e403080a90169018607d803880bf0014798404f80a2014a024c12f1d8d00b600280bf183e056c5ed4025803e039a004c0d919e100160048025000a053401681190afa024c0458f5e805b013c0024025815a0012004c0eb000b002400280bf029a01b40da881b028a0ffc0ff80608013002400280bf029a07f4194805e80130074002c1e3000a002401284411c8d0096002814d03c6007c0a4819c801300140a68009003e05240314009800a1104002814d004a027c0314005811601b40f183f1000a02140168e471d8e3a546b380c3058a0024023402d83c60534042801f1cee020c6aa8e7301ea0122002c06d03c60014037802d003e005c0184005829a022c0368eb91d8e3a94016808f0056025c5f980170009025e26c81a0811f020c21d859b0b8d022e0f1808b0686067425880a90159022e258801f1d4a044c016404f829a01b4123400599e201b415380051ac500b601680bf115a013c016801309cd013e01680bf028a053401680bf00da06d440d818703fe096c370827d00c20ffa022c3ff0c2e206a01fc097195500d602b8caa805b0fc4016803503c63aba01ac035005a0114143803f009e02a40f187c3029a0842027c0a903c6001c006810f0266365201fc01f005a078c018800f01ea078c00f802d006a0114143869f034a1f0c38e803f0c4a355201fc01f03c6013c0548e73007e0daa027c1e31e7a00fc79c4035805a01b40f18e9503c601b400f8e570afa053476e402d805a022c041806d006a013c2208bf2811702b4027c045005a053403681410afa023c27d8416805b00d4022804f029a007c036808b005a0d0c052814917e1029600f806d011600b414382c5206e3e8438e871904123e1c38482b91cfd022e14380a50152075404540a5858a052c3e1404f829a00d402780a5013e06841a18ec6813f027c76240a5809e05347628035014a027e2be819e809f05347628eb9009e027c052c44102ad027e2be8062809f01b42be80ab005900d60a6804f008a01b40f1809f003e3b140528d6304c600d2052c045009e027c05280ab000a000c00f802b188d02ae00f869f03423b1c18080570d8a3892052c01f004a0d0c76381a1014700ac273409f813e3b142be8e50813f0a1c03684590282027c311806d08b2050401682870686022c0d59037058a082438e838f1f0e04d204fc45902da2c2c5848d5d012b0a1c00286e1031a0332027c04503063ae4143814d009e06a42be82531b35013e73e8d57000a18da022c04507e2013c0c18dbd0afa05346fa404f808a0fc40368dd7017e025c2588df8808b025400f804f008a027c01585050342011c76382c300ae36c204fc44101290116022804e812f06d41b84045812a011400981b50f26006416284b119aa2f5407782a6809f02540228399003e01b46e481e3002606d4015804f179e006462d83810a36000c205409580da02fc04a8083029a0dea04ac04500da025404b809f005a00fc05183431b8d028e6e182c50ef20524252409f815215f40a685f11c15025e05f8096812b02fc04a8097815a03ca04acd3501523514049c2c506da0742022c1e300da37540228127017e06d41b884b11be10116218801f01c20112047c06d02b1022e00f8dad0afa3582042c06d03c606b4764408380da0504721406d829a023c03680850106001c0068bc700223502041c08301160a9c049808f012d024e00b808f00da0534704408f8afa0212045c14d010a078c37b406d807201b4045863302720212045c06d007202142be81750e36053478f406d810a00340058039015205342be806d18a5021601c801f0062022c04280628117078c01c801f0062022c297819c811700e400f81e31cc200c40ce8d550156223c15e814d0ef239ca041c083007200cc05180530107053427880830072007c0318031010b223c113808a810700e400f81e307e239b42be814d1e5101ae1e0811a80a7031405e404380a6010c04182590bd600e40c5806b003e04046d48bc91a8631540d4828d002e3322041cd9300ca014e0298d9c8087010c6d24053808636946c48039003e04046d480530992) (ReplayFast.packedGroup 6 0x2a47918d89001a0024684805f1e1a014c345806f0bf1000e00480010072062c012802d006600d400880030082008a001c03902a600dc01d857d000500ee01c807d00f23472001cdf70006382201bc0a9054a334c0338e0c8023001401a8001007200cc0548025005a002401e803f02a61a2c2fc8011006e00ec6d78115199100de0a9804304be01bc01b8c24808701bc6ce40378a7a0af401b403f80020044034403d805a014c021801100d200e401d8c251e9234740a38cae8077003412f8039015214f415e8037186604545d9403780721a7c37a81a9046a07640bf4035800200cc012802d001200d400b80430072007c0078105009e02a401b82a51c0a09e47064037823a30942e181991bed00d60008039015201d2019c025005a00240008039003e00c407f8e8b1c32013c19c888f1cfe3a4415e84c9005321940a84025800200e400f8025006203fc1fd8e8a804b000403280150072037c2ae4009800a000401c801f1e2a3a14004806501be3d0a004c0051b4a00e400f8e85001a062c0168009184e06a412983a509d204946588025002e3492012c005003e3a140d480a91eb62e145c48029051a3d0c0df8f548013001401c801f1d0a003400882a51bfd000e03780528003001400480251802000472d801f1d32008400c802b019200b467b8c8f1dc6000c1534025800a00240008e5b003e004c74c4009801200040128033005a00d40a18cf1088200ac5f98c7d00060cbc030403580020502019c001026e006c6784025800205b400f807100962fcc0158c7d0092000c016810d01b9002600e8ddb017e06d40c281e1004200b400c801308ea10ac375865f076a009c376803700561bb402d80c91919000601f800f02de02fc00380a91df2301402a802d007e01c40b780bf000e002401280330ca61d2433082cb1f7215047b5800102aa2d1c0d488f303260c5c01a84c90b9e042c40c810304f202341ec83d5058211ac283842d007a00ec31f8639053208e43418350806b00fc01a816f017e001c6bc81b9074a005c6eb4055803600fe01a8033007e00b402a809d1dcd01560b780bf000e00fc016804d8152017201fc16f017e001c0548ef919f600d4019816f017e001c0048025022a3b9a01ac16f017e001c0048025009a00ce0028eec80131a5c01f80051dda002400b8697070208ec22585031bb500260028eed00121584016400982de02fc00380a906823b9c77c806719f5001e2be8ec5006a00e401980571d8e015402c8009001e2fcc003806d00d63ae2036c0390992006c01688e500c3005c6e44059806a00e401980571d8e0154038805917e6001c0268eb900bf01dc033802c809b0194026405980fe0ab475c4035806a016475c80df0066015c763803500b200545fa800700aa01dc75c405980ca00d202ac00500a900ce002803300ab05bc01c8e99006a3a8409182051d7601541a08cf109ba320a019c03902de00cc02c805f016638741a083c1006a3194150821901122f6202fc039029e017c63e80cb1ac5017e01c823b0896358c12f828080b300cc01c8e931c3e00d4266856118fe05a46b240339d8e016475c816f00660c8a02ccea50072037c01a8e9a809b043401640498072065201fc38d005900ce01980390696012201ac02d006a00fc75c804d001a0432026cd65005a00d401f8eb9068201341988c46809b097c006834102de00e42be8ec50092171c76340498782130406781d71131011e0bd817d0ebd00fe75c803f009a070201fc0051d42320c00581e5096a011c7114035806a00147508d6b001a15f412f853d1d8a171c01f4047800a05bc02481b2806b00d40238059023e1a7c27981630092319202cc02d00be00240078189006a05bc1cc869f09e601640b1405f873205bc03084ef022a017a030c007001a2ee4008863d1a6d00d601680351c3e132c03080090b2200346b24061801e005c5fa8dcb000e10e201ac16f005a06ec0068057006a3b1a023c02d008e0794005839902de10fc25a805880bf02640594059816601261628098808f002c2be8ec5006a10fc01fc03f1d8d00d62ad874f027e01cc751402d800a011c01680bf00be00d474a85fb02ba3aa46b381210359011e01680bf006a026a01fc2bd019d00d60168e75007e00d4036807b0df602a40238d15001e307a023c291023100fe002805f008e3b6401f802d017e04b426480491aee0034323823a808f00140238049007e046402c82c500c214f46c64061858a04a40b14059808e012405481191b2a003412f81730c6603f2024c02d1ce900fe01f8047805a02fc061403f80c200b405f805f010639b460a8ed7036e039405481a902e63cb468682c5034e005c6f4403580be322c01680bf1902046463880a919560b1429e8c4c805b023c0168c4d011e00b464b801f190201b401a8ca7007e0014047802d192e328c0648ca100da0a5c02b8c66806b0014047802d192e328c0648ca100da098c228831f06ee00d4633402d805a011c0d6806c808f011c016806d0192007c75c819702be0122023c005003e3aa4016c013000a00b400180c9008e3bf477d80590b1e38b202cc00501923bec77e800300ae0ba47824047805a000c03680c900b2011c0428e3900ae06847964085810a01b202cc00500da01640428e3080b30014036805703423cca023c02d0006)) (q (ReplayFast.packedGroup 5 0x2c00480071865002e0058001058a004a005c0130002001402381d08013003c0048001002600140038cc90be234ca004c003000203040024007800602a400240038006001c002c009005a045c004802d00ca002400580050006007c0168ebf003e000c2c18183013a1734763400b801200b400f8003003633c40c180150762002c763800d097e000400f8003005617b402b809117b205e4632400d800a007c00180f10056015c071400b800a007c0018183013a3afa004c00b08820022005c031001e00260048bef00020024009800b02da00c46af8b0f162602540a8400b80063944004c00b0022004c00f800d000a0022006c01f00062ff400b82951d720a9c197800c802f000400f8003190e1efc0d086c51d8e015c71340138002000c08c8ea48023028c082400b80c6028c00f800300163a92006c08719e1002e000801f0006002c0068cf101023b0a006c01f0006005c1978dd28017001400f80099d7e000e009801d0002001405f802b000600840048045005a00bc17a850e80130004001808b017d000e00c8021017e012c0048003003a009c01682a70cc23f9c005832f021a3782005c00504fa30346c28de30a220342004c003017e00ac27b4003800600ac05f4003817e00b413e819b030e096c12a871d00061b8405f818704b609f412a871d1f7a1c5c7b9841d002600742874003800a1a7c009802e800300340008039003e002c73f80010072007c00580310046067444782bd005a00440048003099600a2011c0010072007c0058116801b000401c801f001600c4028813c80170034032802d0012002c086400d8022008c01680df001a008c0168001009a00e2011c00b0012000c2c78023000200e40548f50804700340088003058e002426680010072002c069848f11520abc3d6869f0cc222f424985070f7219e40ba8565020e0284255400d8022002c001800901723672005c001007202a400180f7001a002c011850d18ad008e008800300120b1c2be84cd001600340be83ed0e3a1c6435587b50261004600880230002000c07b850d01b5008e00880010072007c05880308023000401c801f1cd2000c0048001007202a401180250996004401685911a1100460048001002200e2012c025005a00242ad87630e821aa4786402580ca3c32011c001009e3c3400085a9007202a4004800301ee1eb41e980230b0209ec447822703f212842f240238046006c0164023801206c4001401180ee0172001c0010072007c00480031b1239a400680a91e4600440278f0d004601dc0164023800200e40278f0d003e39a40548f23002e02da008c0050006000401c801f1cd2) (ReplayFast.packedGroup 0 0x7000a00040b58002800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26497 : (runProg 6 (evenMask 217) (s26497,get4 s26497 0) p26497).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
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
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6487 := (m.poolC false [20, 58] [63] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6711 := (m.poolC false [58, 60] [63] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h59 h67 h74 h89 h98 h116 h118 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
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
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s26497 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z4816,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1138,Z5785,Z1138,Z1138⟩,⟨Z2025,Z6822,Z2025,Z2025⟩,⟨Z2959,Z7382,Z2959,Z2959⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4968,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1363,Z6098,Z1363,Z1363⟩,⟨Z2226,Z6962,Z2226,Z2226⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7545,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5091,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1549 96),Z6368,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2350 48),(R Z7120 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3508,(R Z7702 u89 89),Z3508,Z3508⟩⟩,⟨⟨Z920,Z5362,Z920,Z920⟩,⟨Z1818,(R (R Z6624 u59 59) u123 123),Z1818,Z1818⟩,⟨(R u116 (R u113 Z2602 113) 116),(R (R Z7239 u74 74) u89 89),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,Z3762⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4906,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨Z1187,Z5859,Z1187,Z1187⟩,⟨(R u112 Z2061 112),Z6856,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2996 u114 114),Z7414,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z378,Z4996,Z378,Z378⟩,⟨(R u32 Z1426 32),Z6154,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2260 48),Z7001,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3326,(R Z7581 u89 89),Z3326,Z3326⟩⟩,⟨⟨Z678,Z5157,Z678,Z678⟩,⟨(R u96 Z1599 96),Z6420,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2388 112),Z7154,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3564,(R Z7731 u89 89),Z3564,Z3564⟩⟩,⟨⟨(R u67 Z981 67),Z5505,(R u67 Z981 67),(R u67 Z981 67)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6722,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u116 (R Z2680 u114 114) 116),(R Z7274 u74 74),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,Z3849⟩⟩,⟨⟨⟨(R u67 Z174 67),Z4928,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨(R u32 Z1219 32),Z5978,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2130 u97 97),Z6900,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3132,(R (R Z7488 u59 59) u123 123),Z3132,Z3132⟩⟩,⟨⟨(R Z484 u9 9),Z5020,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1477,(R (R Z6190 u74 74) u89 89),Z1477,Z1477⟩,⟨Z2305,(R Z7045 u74 74),Z2305,Z2305⟩,⟨Z3394,Z7617,Z3394,Z3394⟩⟩,⟨⟨Z739,Z5214,Z739,Z739⟩,⟨(R u96 Z1646 96),Z6478,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2432 112),(R Z7185 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3651,Z7800,Z3651,Z3651⟩⟩,⟨⟨(R u116 Z1031 116),Z5583,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u118 (R u98 Z1956 98) 118),(R Z6756 u74 74),(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,⟨(R u118 (R Z2782 u114 114) 118),Z7316,(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩,Z3876⟩⟩,⟨⟨⟨Z289,Z4944,Z289,Z289⟩,⟨Z1316,Z6040,Z1316,Z1316⟩,⟨(R u98 Z2170 98),Z6931,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R Z3182 u54 54),(R Z7513 u89 89),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z567,Z5060,Z567,Z567⟩,⟨(R Z1517 u89 89),Z6266,(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨Z2334,Z7086,Z2334,Z2334⟩,⟨Z3447,Z7659,Z3447,Z3447⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5267,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z6574,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2477 112),(R Z7214 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3704⟩,⟨⟨Z1095,Z5696,Z1095,Z1095⟩,⟨Z1993,Z6794,Z1993,Z1993⟩,⟨Z2837,(R Z7345 u89 89),Z2837,Z2837⟩,Z4757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4843,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1148,Z5813,Z1148,Z1148⟩,⟨Z2029,(R Z6830 u89 89),Z2029,Z2029⟩,⟨(R u50 Z2964 50),(R (R Z7395 u59 59) u123 123),(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨(R u67 Z343 67),Z4974,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨Z1377,Z6108,Z1377,Z1377⟩,⟨(R Z2238 u123 123),(R Z6971 u89 89),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7561,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z647,Z5100,Z647,Z647⟩,⟨(R u96 Z1559 96),Z6389,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2360 48),(R (R (R Z7126 u59 59) u89 89) u123 123),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3521,(R Z7708 u89 89),Z3521,Z3521⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5379,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u98 Z1845 98),(R (R Z6647 u59 59) u123 123),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 Z2614 113),(R (R (R (R Z7246 u59 59) u74 74) u89 89) u123 123),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3778⟩⟩,⟨⟨⟨Z153,Z4911,Z153,Z153⟩,⟨Z1192,Z5871,Z1192,Z1192⟩,⟨(R u112 Z2070 112),Z6868,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3078 u52 52),Z7425,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z403,Z5002,Z403,Z403⟩,⟨(R u96 Z1440 96),(R (R Z6162 u59 59) u123 123),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2274 112),(R (R Z7007 u59 59) u123 123),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3333,Z7598,Z3333,Z3333⟩⟩,⟨⟨Z692,Z5183,Z692,Z692⟩,⟨(R u96 Z1603 96),(R (R Z6442 u59 59) u123 123),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2402 48),Z7167,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3614,Z7773,Z3614,Z3614⟩⟩,⟨⟨Z992,Z5534,Z992,Z992⟩,⟨Z1911,(R (R Z6729 u59 59) u123 123),Z1911,Z1911⟩,⟨(R u118 (R u113 Z2714 113) 118),(R (R (R Z7288 u59 59) u74 74) u123 123),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩,Z3860⟩⟩,⟨⟨⟨Z187,Z4932,Z187,Z187⟩,⟨(R u96 Z1235 96),Z5994,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z6905 u74 74),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3143,Z7493,Z3143,Z3143⟩⟩,⟨⟨Z522,Z5031,Z522,Z522⟩,⟨Z1486,(R Z6203 u74 74),Z1486,Z1486⟩,⟨Z2312,(R (R (R Z7051 u59 59) u74 74) u123 123),Z2312,Z2312⟩,⟨Z3417,(R Z7634 u89 89),Z3417,Z3417⟩⟩,⟨⟨Z747,Z5227,Z747,Z747⟩,⟨(R u96 Z1650 96),(R (R Z6486 u59 59) u123 123),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2436 112),(R Z7189 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3665,(R (R Z7813 u59 59) u123 123),Z3665,Z3665⟩⟩,⟨⟨Z1044,Z5624,Z1044,Z1044⟩,⟨(R u118 (R u98 Z1962 98) 118),(R (R (R Z6762 u59 59) u74 74) u123 123),(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,⟨Z2787,Z7320,Z2787,Z2787⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4948,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1330,Z6052,Z1330,Z1330⟩,⟨Z2189,(R (R Z6944 u59 59) u123 123),Z2189,Z2189⟩,⟨(R u118 Z3201 118),(R (R (R Z7520 u59 59) u89 89) u123 123),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z590,Z5065,Z590,Z590⟩,⟨(R u32 Z1521 32),Z6296,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2338,Z7094,Z2338,Z2338⟩,⟨Z3455,Z7666,Z3455,Z3455⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5286,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1770,(R (R Z6593 u59 59) u123 123),Z1770,Z1770⟩,⟨(R u112 Z2481 112),(R Z7219 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3712⟩,⟨⟨Z1116,Z5706,Z1116,Z1116⟩,⟨Z2004,Z6799,Z2004,Z2004⟩,⟨(R Z2865 u52 52),Z7362,(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z4769⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4868,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨Z1161,Z5826,Z1161,Z1161⟩,⟨(R u48 Z2039 48),(R Z6836 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2976,Z7399,Z2976,Z2976⟩⟩,⟨⟨Z353,Z4981,Z353,Z353⟩,⟨(R Z1411 u123 123),Z6120,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2242,Z6979,Z2242,Z2242⟩,⟨Z3317,(R (R Z7566 u59 59) u123 123),Z3317,Z3317⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5137,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1573 32),(R (R Z6394 u59 59) u123 123),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2364 48),Z7142,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3528,(R Z7714 u89 89),Z3528,Z3528⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5423,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u116 (R u98 Z1856 98) 116),Z6700,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨(R u116 Z2671 116),(R Z7262 u74 74),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3825⟩⟩,⟨⟨⟨Z159,Z4916,Z159,Z159⟩,⟨Z1198,Z5954,Z1198,Z1198⟩,⟨Z2083,Z6882,Z2083,Z2083⟩,⟨Z3108,Z7454,Z3108,Z3108⟩⟩,⟨⟨Z471,Z5007,Z471,Z471⟩,⟨(R u96 Z1450 96),(R Z6174 u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2281 112),(R (R Z7020 u59 59) u123 123),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3341,Z7604,Z3341,Z3341⟩⟩,⟨⟨Z697,Z5189,Z697,Z697⟩,⟨(R u96 Z1607 96),(R Z6450 u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2406 48),Z7171,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3618,(R (R Z7780 u59 59) u123 123),Z3618,Z3618⟩⟩,⟨⟨Z1016,Z5541,Z1016,Z1016⟩,⟨(R (R Z1922 u69 69) u97 97),Z6744,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u113 Z2724 113),Z7294,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3866⟩⟩,⟨⟨⟨Z262,Z4936,Z262,Z262⟩,⟨Z1255,Z6002,Z1255,Z1255⟩,⟨Z2146,(R Z6910 u74 74),Z2146,Z2146⟩,⟨Z3153,(R (R Z7499 u59 59) u123 123),Z3153,Z3153⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5042,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1502,(R (R (R Z6228 u59 59) u74 74) u123 123),Z1502,Z1502⟩,⟨Z2316,Z7065,Z2316,Z2316⟩,⟨Z3433,(R Z7640 u89 89),Z3433,Z3433⟩⟩,⟨⟨Z766,Z5252,Z766,Z766⟩,⟨(R u96 Z1654 96),(R Z6498 u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2462 48),(R Z7203 u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3672,(R (R Z7817 u59 59) u123 123),Z3672,Z3672⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5671,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u118 (R u98 Z1969 98) 118),Z6770,(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,⟨Z2807,Z7325,Z2807,Z2807⟩,Z4736⟩⟩,⟨⟨⟨Z300,Z4952,Z300,Z300⟩,⟨(R (R Z1354 u74 74) u89 89),Z6066,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2200,Z6950,Z2200,Z2200⟩,⟨Z3235,Z7535,Z3235,Z3235⟩⟩,⟨⟨(R Z614 u74 74),Z5069,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1531 32),(R Z6308 u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2342,(R (R Z7105 u59 59) u123 123),Z2342,Z2342⟩,⟨Z3463,Z7682,Z3463,Z3463⟩⟩,⟨⟨Z895,Z5305,Z895,Z895⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6598,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2485 112),(R (R (R Z7225 u59 59) u74 74) u123 123),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3719⟩,⟨⟨Z1126,Z5724,Z1126,Z1126⟩,⟨Z2015,Z6805,Z2015,Z2015⟩,⟨(R u118 (R u116 Z2879 116) 118),Z7369,(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩,Z4776⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4900,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1167,Z5833,Z1167,Z1167⟩,⟨(R u48 Z2047 48),Z6852,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2988,(R (R Z7409 u59 59) u123 123),Z2988,Z2988⟩⟩,⟨⟨Z360,Z4992,Z360,Z360⟩,⟨(R u32 Z1419 32),Z6136,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2249 48),(R Z6984 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3322,Z7571,Z3322,Z3322⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5144,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1578 32),Z6404,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2378 112),Z7148,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3557,(R Z7727 u89 89),Z3557,Z3557⟩⟩,⟨⟨(R u67 Z968 67),Z5459,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨Z1871,(R (R Z6710 u59 59) u123 123),Z1871,Z1871⟩,⟨(R u116 (R Z2675 u114 114) 116),(R Z7268 u74 74),(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩,Z3829⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4924,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u32 Z1209 32),(R Z5962 u74 74),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6890 u89 89),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R Z7466 u59 59) u123 123),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z478,Z5016,Z478,Z478⟩,⟨(R u96 Z1457 96),(R Z6182 u74 74),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2295,(R Z7037 u74 74),Z2295,Z2295⟩,⟨Z3372,(R (R Z7610 u59 59) u123 123),Z3372,Z3372⟩⟩,⟨⟨(R Z723 u74 74),Z5198,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1642 32),Z6460,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2428 112),(R Z7176 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3644,Z7793,Z3644,Z3644⟩⟩,⟨⟨(R u116 Z1024 116),Z5561,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R (R Z1950 u34 34) u54 54),(R Z6751 u74 74),(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R u118 Z2775 118),(R Z7309 u89 89),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3871⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4940,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6030,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2159,Z6919,Z2159,Z2159⟩,⟨Z3158,Z7504,Z3158,Z3158⟩⟩,⟨⟨Z548,Z5055,Z548,Z548⟩,⟨(R Z1513 u89 89),Z6248,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨Z2329,(R (R Z7080 u59 59) u123 123),Z2329,Z2329⟩,⟨Z3439,Z7653,Z3439,Z3439⟩⟩,⟨⟨Z773,Z5263,Z773,Z773⟩,⟨(R u96 Z1658 96),(R (R (R Z6528 u59 59) u89 89) u123 123),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2473 112),(R Z7208 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3697,(R (R Z7830 u59 59) u123 123),Z3697,Z3697⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5683,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1988,Z6780,Z1988,Z1988⟩,⟨Z2833,Z7340,Z2833,Z2833⟩,Z4745⟩⟩,⟨⟨⟨Z320,Z4960,Z320,Z320⟩,⟨(R (R Z1358 u74 74) u89 89),Z6074,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R Z2212 u59 59),(R (R Z6957 u59 59) u123 123),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R Z3260 u123 123),Z7539,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z621,Z5075,Z621,Z621⟩,⟨(R u32 Z1535 32),(R (R Z6342 u59 59) u123 123),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2346,Z7115,Z2346,Z2346⟩,⟨Z3501,(R (R Z7687 u59 59) u123 123),Z3501,Z3501⟩⟩,⟨⟨(R u50 Z901 50),Z5330,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R u67 Z1800 67),Z6616,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u113 Z2515 113),(R Z7230 u74 74),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3758⟩,⟨⟨(R u118 Z1130 118),Z5744,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z2019,Z6811,Z2019,Z2019⟩,⟨(R (R Z2942 u89 89) u123 123),Z7376,(R (R Z2942 u89 89) u123 123),(R (R Z2942 u89 89) u123 123)⟩,Z4799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4818,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u118 Z1139 118),Z5788,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2026,Z6826,Z2026,Z2026⟩,⟨(R u50 Z2961 50),Z7392,(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨(R u67 Z332 67),Z4969,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨Z1368,(R Z6102 u74 74),Z1368,Z1368⟩,⟨Z2228,Z6964,Z2228,Z2228⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7548,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5094,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1556 96),Z6370,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2351 48),(R Z7121 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3510,(R (R (R Z7703 u59 59) u89 89) u123 123),Z3510,Z3510⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5368,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1825,Z6644,Z1825,Z1825⟩,⟨(R u116 (R u113 Z2604 113) 116),(R (R Z7240 u74 74) u89 89),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,Z3763⟩⟩,⟨⟨⟨(R u67 Z139 67),Z4907,(R u67 Z139 67),(R u67 Z139 67)⟩,⟨Z1188,Z5862,Z1188,Z1188⟩,⟨(R u112 Z2064 112),Z6860,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2998 u114 114),Z7416,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z379,Z4997,Z379,Z379⟩,⟨(R u32 Z1430 32),Z6156,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2261 48),Z7002,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3327,(R Z7584 u89 89),Z3327,Z3327⟩⟩,⟨⟨Z679,Z5160,Z679,Z679⟩,⟨(R u96 Z1600 96),Z6434,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2389 112),Z7155,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3566,(R (R (R Z7732 u59 59) u89 89) u123 123),Z3566,Z3566⟩⟩,⟨⟨(R Z984 u81 81),Z5513,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6723,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u118 (R u113 Z2708 113) 118),(R Z7275 u74 74),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,Z3854⟩⟩,⟨⟨⟨(R u67 Z175 67),Z4929,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨(R u32 Z1221 32),Z5980,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6902 u74 74),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3134,Z7489,Z3134,Z3134⟩⟩,⟨⟨Z512,Z5023,Z512,Z512⟩,⟨Z1483,(R (R Z6192 u74 74) u89 89),Z1483,Z1483⟩,⟨Z2306,(R Z7046 u74 74),Z2306,Z2306⟩,⟨Z3395,(R (R Z7628 u59 59) u123 123),Z3395,Z3395⟩⟩,⟨⟨Z740,Z5217,Z740,Z740⟩,⟨(R u96 Z1647 96),Z6480,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2433 112),(R (R (R Z7186 u59 59) u74 74) u123 123),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3654,(R (R Z7801 u59 59) u123 123),Z3654,Z3654⟩⟩,⟨⟨(R u116 Z1035 116),Z5586,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u98 Z1957 98),(R Z6757 u74 74),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u118 (R Z2783 u114 114) 118),Z7317,(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩,Z3877⟩⟩,⟨⟨⟨Z293,Z4945,Z293,Z293⟩,⟨Z1317,Z6046,Z1317,Z1317⟩,⟨(R u98 Z2176 98),Z6932,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R Z3184 u54 54),(R Z7514 u89 89),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z568,Z5061,Z568,Z568⟩,⟨(R Z1518 u89 89),Z6280,(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨Z2335,Z7087,Z2335,Z2335⟩,⟨Z3451,Z7660,Z3451,Z3451⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5277,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z6586,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2478 112),(R Z7215 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3706⟩,⟨⟨Z1100,Z5702,Z1100,Z1100⟩,⟨Z1994,(R Z6795 u89 89),Z1994,Z1994⟩,⟨Z2838,(R Z7346 u89 89),Z2838,Z2838⟩,Z4760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4848,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1149,Z5815,Z1149,Z1149⟩,⟨(R u48 Z2032 48),(R Z6831 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2965,Z7396,Z2965,Z2965⟩⟩,⟨⟨(R u67 Z344 67),Z4976,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨(R Z1407 u89 89),Z6110,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R Z2239 u123 123),Z6973,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7562 u59 59) u123 123),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z648,Z5107,Z648,Z648⟩,⟨(R u96 Z1560 96),Z6391,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2361 48),(R Z7127 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3522,(R Z7709 u89 89),Z3522,Z3522⟩⟩,⟨⟨Z936,Z5380,Z936,Z936⟩,⟨(R u98 Z1846 98),(R (R Z6648 u59 59) u123 123),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u116 Z2660 116),(R Z7257 u74 74),(R u116 Z2660 116),(R u116 Z2660 116)⟩,Z3783⟩⟩,⟨⟨⟨Z154,Z4912,Z154,Z154⟩,⟨Z1195,Z5872,Z1195,Z1195⟩,⟨(R u112 Z2071 112),(R (R Z6879 u59 59) u123 123),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u116 Z3093 116),(R (R Z7432 u59 59) u123 123),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z404,Z5003,Z404,Z404⟩,⟨(R u96 Z1444 96),(R (R Z6164 u59 59) u123 123),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2275 112),Z7008,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3335,Z7601,Z3335,Z3335⟩⟩,⟨⟨Z693,Z5184,Z693,Z693⟩,⟨(R u96 Z1604 96),(R (R Z6444 u59 59) u123 123),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2403 48),(R (R Z7168 u59 59) u123 123),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3615,(R (R Z7774 u59 59) u123 123),Z3615,Z3615⟩⟩,⟨⟨Z995,Z5537,Z995,Z995⟩,⟨(R Z1918 u97 97),(R Z6731 u74 74),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2718 113),(R (R (R Z7290 u59 59) u74 74) u123 123),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3861⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4933,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u96 Z1238 96),Z5996,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2136,(R (R Z6906 u74 74) u89 89),Z2136,Z2136⟩,⟨Z3144,Z7494,Z3144,Z3144⟩⟩,⟨⟨Z531,Z5033,Z531,Z531⟩,⟨Z1489,(R Z6204 u74 74),Z1489,Z1489⟩,⟨Z2313,Z7056,Z2313,Z2313⟩,⟨Z3424,(R Z7635 u89 89),Z3424,Z3424⟩⟩,⟨⟨Z748,Z5236,Z748,Z748⟩,⟨(R u96 Z1651 96),(R (R Z6487 u59 59) u123 123),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2437 112),(R Z7190 u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3666,Z7814,Z3666,Z3666⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5649,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u98 Z1963 98),Z6765,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2795,(R Z7321 u89 89),Z2795,Z2795⟩,Z3883⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4949,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1333,Z6054,Z1333,Z1333⟩,⟨Z2191,Z6946,Z2191,Z2191⟩,⟨Z3207,(R Z7521 u89 89),Z3207,Z3207⟩⟩,⟨⟨Z591,Z5066,Z591,Z591⟩,⟨(R u32 Z1522 32),Z6298,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2339,Z7098,Z2339,Z2339⟩,⟨Z3456,Z7670,Z3456,Z3456⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5298,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z6594 u59 59) u123 123),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2482 112),(R Z7220 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3713⟩,⟨⟨(R Z1119 u54 54),Z5707,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z2006,Z6802,Z2006,Z2006⟩,⟨(R (R Z2866 u52 52) u54 54),Z7366,(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩,Z4772⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4870,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1162,Z5827,Z1162,Z1162⟩,⟨(R u48 Z2041 48),(R (R (R Z6837 u59 59) u89 89) u123 123),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2978,(R Z7400 u89 89),Z2978,Z2978⟩⟩,⟨⟨Z354,Z4983,Z354,Z354⟩,⟨Z1413,Z6122,Z1413,Z1413⟩,⟨(R u48 Z2243 48),(R (R Z6980 u59 59) u123 123),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3319,(R Z7567 u89 89),Z3319,Z3319⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5139,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1575 32),(R (R Z6395 u59 59) u123 123),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2375 112),(R (R Z7143 u59 59) u123 123),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3531,(R Z7715 u89 89),Z3531,Z3531⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5427,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u98 Z1857 98),(R (R Z6702 u59 59) u123 123),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u116 Z2672 116),(R (R (R Z7263 u59 59) u74 74) u123 123),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3826⟩⟩,⟨⟨⟨Z160,Z4921,Z160,Z160⟩,⟨Z1199,Z5956,Z1199,Z1199⟩,⟨Z2084,(R (R Z6883 u59 59) u123 123),Z2084,Z2084⟩,⟨Z3109,Z7458,Z3109,Z3109⟩⟩,⟨⟨Z472,Z5013,Z472,Z472⟩,⟨(R u96 Z1451 96),(R Z6176 u74 74),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2285 112),Z7031,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3351,Z7605,Z3351,Z3351⟩⟩,⟨⟨Z705,Z5195,Z705,Z705⟩,⟨(R u96 Z1608 96),(R Z6452 u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2407 48),(R (R Z7172 u59 59) u123 123),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3619,Z7781,Z3619,Z3619⟩⟩,⟨⟨Z1017,Z5558,Z1017,Z1017⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z6746 u59 59) u123 123),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u113 Z2725 113),(R (R Z7305 u59 59) u123 123),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3868⟩⟩,⟨⟨⟨Z263,Z4937,Z263,Z263⟩,⟨(R (R Z1275 u9 9) u17 17),Z6016,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2152,(R Z6914 u74 74),Z2152,Z2152⟩,⟨Z3155,Z7500,Z3155,Z3155⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5044,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1507,(R Z6230 u74 74),Z1507,Z1507⟩,⟨Z2318,(R (R Z7066 u59 59) u123 123),Z2318,Z2318⟩,⟨Z3434,(R (R (R Z7641 u59 59) u89 89) u123 123),Z3434,Z3434⟩⟩,⟨⟨Z768,Z5258,Z768,Z768⟩,⟨(R u96 Z1655 96),(R Z6502 u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2463 48),(R (R Z7204 u74 74) u89 89),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3675,Z7827,Z3675,Z3675⟩⟩,⟨⟨Z1070,Z5679,Z1070,Z1070⟩,⟨Z1977,(R (R Z6777 u59 59) u123 123),Z1977,Z1977⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z7330 u59 59) u123 123),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z4737⟩⟩,⟨⟨⟨Z308,Z4956,Z308,Z308⟩,⟨(R Z1355 u89 89),Z6068,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2202,Z6951,Z2202,Z2202⟩,⟨(R Z3236 u59 59),Z7536,(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨Z616,Z5070,Z616,Z616⟩,⟨(R u32 Z1532 32),Z6314,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2343,(R Z7107 u89 89),Z2343,Z2343⟩,⟨Z3467,(R (R Z7683 u59 59) u123 123),Z3467,Z3467⟩⟩,⟨⟨(R u50 Z896 50),Z5306,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6600,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2487 112),(R Z7226 u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3721⟩,⟨⟨Z1127,Z5733,Z1127,Z1127⟩,⟨Z2016,Z6806,Z2016,Z2016⟩,⟨(R u113 Z2924 113),Z7370,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4778⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4903,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨Z1177,Z5834,Z1177,Z1177⟩,⟨(R u48 Z2048 48),Z6853,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2991,Z7410,Z2991,Z2991⟩⟩,⟨⟨Z366,Z4993,Z366,Z366⟩,⟨(R u32 Z1420 32),Z6138,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2254 48),(R Z6985 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3323,(R (R Z7576 u59 59) u123 123),Z3323,Z3323⟩⟩,⟨⟨Z671,Z5145,Z671,Z671⟩,⟨(R u32 Z1579 32),Z6414,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2385 112),Z7149,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3559,(R (R (R Z7728 u59 59) u89 89) u123 123),Z3559,Z3559⟩⟩,⟨⟨(R u67 Z970 67),Z5473,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨Z1873,(R (R Z6711 u59 59) u123 123),Z1873,Z1873⟩,⟨(R u116 (R Z2676 u114 114) 116),(R Z7269 u74 74),(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩,Z3830⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4925,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u32 Z1215 32),(R Z5964 u74 74),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2110,Z6892,Z2110,Z2110⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z7472 u59 59) u123 123),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z479,Z5017,Z479,Z479⟩,⟨(R u96 Z1458 96),(R Z6184 u74 74),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2300,(R Z7039 u74 74),Z2300,Z2300⟩,⟨Z3375,Z7614,Z3375,Z3375⟩⟩,⟨⟨Z724,Z5203,Z724,Z724⟩,⟨(R u96 Z1643 96),Z6462,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2429 112),(R Z7179 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3645,(R (R Z7794 u59 59) u123 123),Z3645,Z3645⟩⟩,⟨⟨(R u116 Z1025 116),Z5563,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u98 Z1951 98),(R Z6752 u74 74),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u118 Z2776 118),Z7311,(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3872⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4941,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1307,(R Z6034 u74 74),Z1307,Z1307⟩,⟨(R Z2162 u34 34),Z6920,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R Z3179 u54 54),Z7505,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R u67 Z556 67),Z5056,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R Z1514 u89 89),Z6260,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨Z2330,Z7082,Z2330,Z2330⟩,⟨Z3443,Z7656,Z3443,Z3443⟩⟩,⟨⟨Z775,Z5264,Z775,Z775⟩,⟨(R u98 Z1749 98),(R Z6532 u89 89),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2474 112),(R Z7211 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3699,(R (R Z7832 u59 59) u123 123),Z3699,Z3699⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5685,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1989,Z6784,Z1989,Z1989⟩,⟨Z2834,(R (R Z7341 u59 59) u123 123),Z2834,Z2834⟩,Z4746⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z4961,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R Z1359 u74 74),Z6086,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R Z2214 u59 59),Z6958,(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z3261,Z7542,Z3261,Z3261⟩⟩,⟨⟨Z622,Z5077,Z622,Z622⟩,⟨(R u96 Z1546 96),(R (R Z6344 u59 59) u123 123),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2347,(R (R Z7116 u59 59) u123 123),Z2347,Z2347⟩,⟨Z3503,(R Z7697 u89 89),Z3503,Z3503⟩⟩,⟨⟨(R u50 Z902 50),Z5342,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R u67 Z1801 67),Z6618,(R u67 Z1801 67),(R u67 Z1801 67)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R Z7234 u74 74),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,Z3759⟩,⟨⟨(R u118 Z1131 118),Z5745,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z2022,Z6814,Z2022,Z2022⟩,⟨Z2946,Z7379,Z2946,Z2946⟩,Z4805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z4819,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u118 Z1140 118),Z5795,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2027,(R (R Z6827 u59 59) u123 123),Z2027,Z2027⟩,⟨Z2962,(R (R Z7393 u59 59) u123 123),Z2962,Z2962⟩⟩,⟨⟨(R u67 Z333 67),Z4971,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨Z1371,(R Z6104 u74 74),Z1371,Z1371⟩,⟨(R Z2236 u123 123),Z6967,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7550 u59 59) u123 123),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5096,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1557 96),Z6372,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2352 48),(R Z7124 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3515,(R Z7704 u89 89),Z3515,Z3515⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5375,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1839 u34 34) u52 52),(R (R Z6645 u59 59) u123 123),(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨(R u116 (R u113 Z2605 113) 116),(R (R Z7241 u74 74) u89 89),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,Z3764⟩⟩,⟨⟨⟨Z141,Z4909,Z141,Z141⟩,⟨Z1189,Z5865,Z1189,Z1189⟩,⟨(R u112 Z2065 112),(R (R Z6861 u59 59) u123 123),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3075 u59 59),Z7419,(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩,⟨⟨Z380,Z4999,Z380,Z380⟩,⟨(R u32 Z1431 32),Z6158,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2269 112),Z7005,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3328,(R (R (R Z7586 u59 59) u89 89) u123 123),Z3328,Z3328⟩⟩,⟨⟨Z680,Z5164,Z680,Z680⟩,⟨(R u96 Z1601 96),Z6436,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2390 112),(R (R Z7156 u59 59) u123 123),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3589,Z7769,Z3589,Z3589⟩⟩,⟨⟨Z989,Z5524,Z989,Z989⟩,⟨Z1899,Z6724,Z1899,Z1899⟩,⟨(R u118 (R u113 Z2712 113) 118),(R (R (R Z7276 u59 59) u74 74) u123 123),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,Z3858⟩⟩,⟨⟨⟨(R u67 Z176 67),Z4930,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨(R u96 Z1229 96),Z5982,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6903 u74 74),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3138,(R Z7490 u89 89),Z3138,Z3138⟩⟩,⟨⟨Z518,Z5029,Z518,Z518⟩,⟨Z1484,(R Z6198 u74 74),Z1484,Z1484⟩,⟨Z2309,(R Z7049 u74 74),Z2309,Z2309⟩,⟨Z3397,(R (R Z7630 u59 59) u123 123),Z3397,Z3397⟩⟩,⟨⟨Z741,Z5223,Z741,Z741⟩,⟨(R u96 Z1648 96),Z6484,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2434 112),(R Z7187 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3656,Z7802,Z3656,Z3656⟩⟩,⟨⟨Z1036,Z5597,Z1036,Z1036⟩,⟨(R u118 Z1958 118),(R Z6760 u74 74),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 (R Z2785 u114 114) 118),(R (R Z7318 u59 59) u123 123),(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩,Z3878⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4946,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1327,Z6048,Z1327,Z1327⟩,⟨(R u98 Z2179 98),Z6933,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R u118 Z3189 118),(R Z7515 u89 89),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z569,Z5062,Z569,Z569⟩,⟨Z1519,(R (R Z6286 u59 59) u123 123),Z1519,Z1519⟩,⟨Z2336,Z7088,Z2336,Z2336⟩,⟨Z3452,Z7664,Z3452,Z3452⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5279,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z6588,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2479 112),(R (R Z7216 u74 74) u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3708⟩,⟨⟨Z1101,Z5703,Z1101,Z1101⟩,⟨Z1996,Z6797,Z1996,Z1996⟩,⟨Z2839,(R Z7349 u89 89),Z2839,Z2839⟩,Z4762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4854,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1155,Z5816,Z1155,Z1155⟩,⟨(R u48 Z2035 48),(R Z6832 u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2969 u57 57),(R (R Z7397 u59 59) u123 123),(R Z2969 u57 57),(R Z2969 u57 57)⟩⟩,⟨⟨(R u67 Z345 67),Z4978,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨(R (R Z1408 u89 89) u123 123),Z6114,(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,⟨(R Z2240 u123 123),Z6974,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7563,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z654,Z5116,Z654,Z654⟩,⟨(R u96 Z1561 96),Z6392,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2362 48),Z7137,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3524,(R (R (R Z7710 u59 59) u89 89) u123 123),Z3524,Z3524⟩⟩,⟨⟨Z941,Z5414,Z941,Z941⟩,⟨(R u116 (R u98 Z1847 98) 116),Z6692,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R u116 Z2662 116),(R Z7258 u74 74),(R u116 Z2662 116),(R u116 Z2662 116)⟩,Z3823⟩⟩,⟨⟨⟨Z157,Z4913,Z157,Z157⟩,⟨Z1196,Z5879,Z1196,Z1196⟩,⟨(R u112 Z2074 112),Z6880,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3101 u123 123),(R Z7435 u89 89),(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨Z405,Z5004,Z405,Z405⟩,⟨(R u96 Z1445 96),Z6166,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2279 112),Z7013,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3337,Z7602,Z3337,Z3337⟩⟩,⟨⟨Z694,Z5185,Z694,Z694⟩,⟨(R u96 Z1605 96),Z6446,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2404 48),Z7169,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3616,Z7775,Z3616,Z3616⟩⟩,⟨⟨(R Z1014 u52 52),Z5538,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R Z1919 u69 69) u97 97),Z6734,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2719 113),(R Z7291 u74 74),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3862⟩⟩,⟨⟨⟨Z247,Z4934,Z247,Z247⟩,⟨(R u96 Z1241 96),Z5998,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2140,(R Z6908 u74 74),Z2140,Z2140⟩,⟨Z3150,Z7497,Z3150,Z3150⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5035,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1500,(R Z6224 u74 74),Z1500,Z1500⟩,⟨Z2314,Z7060,Z2314,Z2314⟩,⟨Z3427,(R Z7636 u89 89),Z3427,Z3427⟩⟩,⟨⟨Z749,Z5242,Z749,Z749⟩,⟨(R u96 Z1652 96),(R (R Z6488 u59 59) u123 123),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2457 48),(R (R (R Z7200 u59 59) u74 74) u123 123),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3668,(R (R Z7815 u59 59) u123 123),Z3668,Z3668⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5658,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u118 (R u98 Z1967 98) 118),Z6766,(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,⟨Z2796,Z7323,Z2796,Z2796⟩,Z3886⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4950,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1348,Z6056,Z1348,Z1348⟩,⟨Z2193,Z6947,Z2193,Z2193⟩,⟨Z3211,Z7531,Z3211,Z3211⟩⟩,⟨⟨(R Z612 u74 74),Z5067,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1523 32),Z6304,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2340,Z7099,Z2340,Z2340⟩,⟨Z3460,(R (R Z7671 u59 59) u123 123),Z3460,Z3460⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5303,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R Z6595 u59 59) u123 123),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2483 112),(R Z7223 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3715⟩,⟨⟨(R Z1121 u54 54),Z5712,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z2007,Z6803,Z2007,Z2007⟩,⟨(R u118 (R u116 Z2867 116) 118),Z7367,(R u118 (R u116 Z2867 116) 118),(R u118 (R u116 Z2867 116) 118)⟩,Z4773⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z4875,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨Z1164,Z5828,Z1164,Z1164⟩,⟨(R u48 Z2044 48),Z6848,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2984,Z7402,Z2984,Z2984⟩⟩,⟨⟨Z356,Z4985,Z356,Z356⟩,⟨(R u32 Z1414 32),(R Z6126 u89 89),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2247 48),Z6981,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3320,Z7569,Z3320,Z3320⟩⟩,⟨⟨(R Z668 u69 69),Z5141,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1576 32),(R (R Z6396 u59 59) u123 123),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2376 112),Z7144,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3533,(R (R (R Z7716 u59 59) u89 89) u123 123),Z3533,Z3533⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5430,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u116 (R u98 Z1858 98) 116),(R (R Z6704 u59 59) u123 123),(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,⟨(R u116 Z2673 116),(R Z7264 u74 74),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3827⟩⟩,⟨⟨⟨Z161,Z4922,Z161,Z161⟩,⟨Z1200,Z5958,Z1200,Z1200⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6884 u74 74),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3115,(R (R Z7459 u59 59) u123 123),Z3115,Z3115⟩⟩,⟨⟨Z473,Z5014,Z473,Z473⟩,⟨(R u96 Z1452 96),(R Z6178 u74 74),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2286 112),(R (R Z7032 u59 59) u123 123),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3352,Z7608,Z3352,Z3352⟩⟩,⟨⟨Z706,Z5196,Z706,Z706⟩,⟨(R u32 Z1629 32),Z6458,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2410 48),(R Z7174 u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3620,Z7791,Z3620,Z3620⟩⟩,⟨⟨(R u116 Z1019 116),Z5559,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1924,(R Z6748 u74 74),Z1924,Z1924⟩,⟨(R u113 Z2726 113),Z7307,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3869⟩⟩,⟨⟨⟨Z267,Z4938,Z267,Z267⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6020,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2155,(R (R (R Z6915 u59 59) u74 74) u123 123),Z2155,Z2155⟩,⟨Z3156,(R Z7501 u89 89),Z3156,Z3156⟩⟩,⟨⟨(R u67 Z543 67),Z5052,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨Z1508,Z6244,Z1508,Z1508⟩,⟨Z2326,Z7067,Z2326,Z2326⟩,⟨Z3436,(R Z7642 u89 89),Z3436,Z3436⟩⟩,⟨⟨Z771,Z5259,Z771,Z771⟩,⟨(R u96 Z1656 96),(R Z6524 u89 89),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2471 48),(R Z7206 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3677,(R (R Z7828 u59 59) u123 123),Z3677,Z3677⟩⟩,⟨⟨Z1077,Z5681,Z1077,Z1077⟩,⟨Z1978,Z6778,Z1978,Z1978⟩,⟨(R (R Z2813 u51 51) u53 53),Z7334,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z4742⟩⟩,⟨⟨⟨Z309,Z4957,Z309,Z309⟩,⟨(R (R Z1356 u74 74) u89 89),Z6070,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2204,Z6952,Z2204,Z2204⟩,⟨Z3251,(R (R Z7537 u59 59) u123 123),Z3251,Z3251⟩⟩,⟨⟨(R Z617 u74 74),Z5071,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1533 32),Z6334,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2344,Z7110,Z2344,Z2344⟩,⟨Z3495,(R (R Z7685 u59 59) u123 123),Z3495,Z3495⟩⟩,⟨⟨(R u50 Z898 50),Z5309,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨Z1796,Z6602,Z1796,Z1796⟩,⟨(R u113 Z2511 113),(R (R Z7227 u74 74) u89 89),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3733⟩,⟨⟨(R u118 Z1128 118),Z5738,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z2017,(R Z6807 u89 89),Z2017,Z2017⟩,⟨(R u113 Z2927 113),Z7374,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4779⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4904,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1181,Z5837,Z1181,Z1181⟩,⟨(R u48 Z2050 48),(R (R Z6854 u59 59) u123 123),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2993 u114 114),Z7411,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z374,Z4994,Z374,Z374⟩,⟨(R u32 Z1424 32),Z6140,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2255 48),(R Z6988 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3324,Z7577,Z3324,Z3324⟩⟩,⟨⟨Z676,Z5146,Z676,Z676⟩,⟨(R u32 Z1580 32),Z6416,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2386 112),(R (R Z7150 u59 59) u123 123),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3560,(R Z7729 u89 89),Z3560,Z3560⟩⟩,⟨⟨(R u67 Z972 67),Z5484,(R u67 Z972 67),(R u67 Z972 67)⟩,⟨(R (R Z1893 u5 5) u33 33),(R (R Z6712 u59 59) u123 123),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u116 (R Z2677 u114 114) 116),(R (R (R Z7270 u59 59) u74 74) u123 123),(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩,Z3831⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4926,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u32 Z1216 32),Z5968,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2115,Z6894,Z2115,Z2115⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7484 u59 59) u123 123),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z481 u9 9),Z5018,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨Z1466,(R Z6186 u74 74),Z1466,Z1466⟩,⟨Z2303,(R (R Z7042 u74 74) u89 89),Z2303,Z2303⟩,⟨Z3384,Z7615,Z3384,Z3384⟩⟩,⟨⟨Z735,Z5211,Z735,Z735⟩,⟨(R u96 Z1644 96),Z6464,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2430 112),(R Z7180 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3647,Z7795,Z3647,Z3647⟩⟩,⟨⟨(R u116 Z1028 116),Z5564,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1954,(R (R Z6753 u74 74) u89 89),Z1954,Z1954⟩,⟨(R u118 Z2780 118),Z7312,(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3874⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4942,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1313,(R Z6035 u74 74),Z1313,Z1313⟩,⟨(R u98 Z2164 98),Z6923,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R Z3180 u54 54),(R (R Z7510 u59 59) u123 123),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R Z561 u73 73),Z5057,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R Z1515 u89 89),Z6262,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2332,Z7083,Z2332,Z2332⟩,⟨Z3445,Z7657,Z3445,Z3445⟩⟩,⟨⟨Z777,Z5265,Z777,Z777⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z6570,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u112 Z2475 112),(R Z7212 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3701,(R (R Z7849 u59 59) u123 123),Z3701,Z3701⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5692,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1990,(R (R Z6791 u59 59) u123 123),Z1990,Z1990⟩,⟨Z2835,Z7342,Z2835,Z2835⟩,Z4751⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z4966,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1360,Z6092,Z1360,Z1360⟩,⟨Z2217,Z6959,Z2217,Z2217⟩,⟨(R Z3262 u123 123),Z7543,(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨Z628,Z5078,Z628,Z628⟩,⟨(R u96 Z1547 96),Z6348,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2348,Z7117,Z2348,Z2348⟩,⟨Z3505,(R Z7698 u89 89),Z3505,Z3505⟩⟩,⟨⟨(R u50 Z903 50),Z5345,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R u67 Z1809 67),Z6620,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z7235 u74 74),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3760⟩,⟨⟨Z1133,Z5746,Z1133,Z1133⟩,⟨Z2023,(R (R Z6816 u59 59) u123 123),Z2023,Z2023⟩,⟨(R u50 Z2957 50),Z7380,(R u50 Z2957 50),(R u50 Z2957 50)⟩,Z4807⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z4820,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1142,Z5810,Z1142,Z1142⟩,⟨Z2028,Z6828,Z2028,Z2028⟩,⟨(R u50 Z2963 50),Z7394,(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨Z336,Z4973,Z336,Z336⟩,⟨Z1374,Z6106,Z1374,Z1374⟩,⟨Z2237,(R (R Z6969 u59 59) u123 123),Z2237,Z2237⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7551,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5097,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1558 96),Z6376,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2359 48),(R Z7125 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3519,(R Z7705 u89 89),Z3519,Z3519⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5376,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1844 u34 34) u52 52),(R (R Z6646 u59 59) u123 123),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u113 Z2613 113),(R (R Z7244 u74 74) u89 89),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3776⟩⟩,⟨⟨⟨Z152,Z4910,Z152,Z152⟩,⟨Z1190,Z5870,Z1190,Z1190⟩,⟨(R u112 Z2067 112),(R (R Z6867 u59 59) u123 123),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3077 u52 52) u59 59),(R (R Z7421 u59 59) u123 123),(R (R Z3077 u52 52) u59 59),(R (R Z3077 u52 52) u59 59)⟩⟩,⟨⟨Z401,Z5001,Z401,Z401⟩,⟨(R u32 Z1432 32),Z6160,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2273 112),Z7006,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3331,Z7597,Z3331,Z3331⟩⟩,⟨⟨Z681,Z5173,Z681,Z681⟩,⟨(R u96 Z1602 96),Z6440,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2401,Z7157,Z2401,Z2401⟩,⟨Z3613,Z7772,Z3613,Z3613⟩⟩,⟨⟨Z991,Z5531,Z991,Z991⟩,⟨Z1905,Z6727,Z1905,Z1905⟩,⟨(R u118 (R u113 Z2713 113) 118),(R Z7287 u74 74),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,Z3859⟩⟩,⟨⟨⟨(R u67 Z177 67),Z4931,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨(R u96 Z1232 96),Z5984,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z6904 u74 74),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3141,Z7492,Z3141,Z3141⟩⟩,⟨⟨Z519,Z5030,Z519,Z519⟩,⟨Z1485,(R Z6202 u74 74),Z1485,Z1485⟩,⟨Z2311,(R Z7050 u74 74),Z2311,Z2311⟩,⟨Z3412,(R (R Z7632 u59 59) u123 123),Z3412,Z3412⟩⟩,⟨⟨Z742,Z5225,Z742,Z742⟩,⟨(R u96 Z1649 96),(R (R Z6485 u59 59) u123 123),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2435 112),(R Z7188 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3663,Z7812,Z3663,Z3663⟩⟩,⟨⟨Z1042,Z5603,Z1042,Z1042⟩,⟨(R u118 Z1960 118),(R Z6761 u74 74),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 (R Z2786 u114 114) 118),Z7319,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,Z3880⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4947,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1328,Z6050,Z1328,Z1328⟩,⟨(R Z2185 u74 74),Z6937,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R u118 Z3192 118),(R Z7518 u89 89),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z588,Z5064,Z588,Z588⟩,⟨(R u32 Z1520 32),(R (R Z6288 u59 59) u123 123),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2337,(R (R Z7093 u59 59) u123 123),Z2337,Z2337⟩,⟨Z3454,(R (R Z7665 u59 59) u123 123),Z3454,Z3454⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5280,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1765,Z6592,Z1765,Z1765⟩,⟨(R u112 Z2480 112),(R Z7218 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3710⟩,⟨⟨Z1103,Z5704,Z1103,Z1103⟩,⟨Z2002,Z6798,Z2002,Z2002⟩,⟨Z2840,(R (R (R Z7351 u59 59) u89 89) u123 123),Z2840,Z2840⟩,Z4763⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z4863,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1160,Z5823,Z1160,Z1160⟩,⟨(R u48 Z2038 48),(R Z6835 u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2975,Z7398,Z2975,Z2975⟩⟩,⟨⟨(R Z350 u69 69),Z4979,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R (R Z1409 u89 89) u123 123),Z6118,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨(R Z2241 u123 123),Z6975,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7564 u59 59) u123 123),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z660,Z5122,Z660,Z660⟩,⟨Z1572,(R (R Z6393 u59 59) u123 123),Z1572,Z1572⟩,⟨(R u48 Z2363 48),Z7138,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3525,(R Z7711 u89 89),Z3525,Z3525⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5417,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u98 Z1848 98),(R (R Z6696 u59 59) u123 123),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u116 Z2664 116),(R Z7261 u74 74),(R u116 Z2664 116),(R u116 Z2664 116)⟩,Z3824⟩⟩,⟨⟨⟨Z158,Z4915,Z158,Z158⟩,⟨Z1197,Z5883,Z1197,Z1197⟩,⟨(R u112 Z2076 112),(R (R Z6881 u59 59) u123 123),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3105,(R (R (R Z7442 u59 59) u89 89) u123 123),Z3105,Z3105⟩⟩,⟨⟨Z470,Z5006,Z470,Z470⟩,⟨(R u96 Z1446 96),(R Z6172 u74 74),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2280 112),(R (R Z7014 u59 59) u123 123),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3339,(R (R Z7603 u59 59) u123 123),Z3339,Z3339⟩⟩,⟨⟨Z695,Z5186,Z695,Z695⟩,⟨(R u96 Z1606 96),Z6448,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2405 48),(R (R Z7170 u59 59) u123 123),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3617,Z7779,Z3617,Z3617⟩⟩,⟨⟨(R Z1015 u52 52),Z5540,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R Z1920 u69 69) u97 97),Z6741,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u113 Z2720 113),(R (R (R Z7292 u59 59) u74 74) u123 123),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3863⟩⟩,⟨⟨⟨Z261,Z4935,Z261,Z261⟩,⟨(R u96 Z1247 96),Z6000,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2143,(R Z6909 u74 74),Z2143,Z2143⟩,⟨Z3152,Z7498,Z3152,Z3152⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5036,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1501,(R (R (R Z6226 u59 59) u74 74) u123 123),Z1501,Z1501⟩,⟨Z2315,Z7064,Z2315,Z2315⟩,⟨Z3428,(R Z7639 u89 89),Z3428,Z3428⟩⟩,⟨⟨Z765,Z5250,Z765,Z765⟩,⟨(R u96 Z1653 96),Z6492,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2458 48),(R Z7202 u74 74),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3670,Z7816,Z3670,Z3670⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5662,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u98 Z1968 98),Z6767,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2797,Z7324,Z2797,Z2797⟩,Z4733⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4951,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1351,(R Z6058 u89 89),Z1351,Z1351⟩,⟨Z2198,(R Z6948 u89 89),Z2198,Z2198⟩,⟨(R Z3234 u59 59),Z7532,(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨(R Z613 u74 74),Z5068,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1530 32),(R Z6306 u89 89),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2341,Z7103,Z2341,Z2341⟩,⟨Z3462,Z7672,Z3462,Z3462⟩⟩,⟨⟨Z883,Z5304,Z883,Z883⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z6596 u59 59) u123 123),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2484 112),(R Z7224 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3716⟩,⟨⟨(R u118 Z1125 118),Z5720,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z2014,(R (R Z6804 u59 59) u123 123),Z2014,Z2014⟩,⟨(R u118 (R u116 Z2878 116) 118),(R (R Z7368 u59 59) u123 123),(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩,Z4775⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4877,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1165,Z5831,Z1165,Z1165⟩,⟨(R u48 Z2045 48),Z6849,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2985,Z7404,Z2985,Z2985⟩⟩,⟨⟨Z359,Z4991,Z359,Z359⟩,⟨(R u32 Z1418 32),Z6134,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2248 48),(R Z6983 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3321,Z7570,Z3321,Z3321⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5143,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1577 32),Z6402,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2377 112),Z7145,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3555,(R Z7717 u89 89),Z3555,Z3555⟩⟩,⟨⟨Z967,Z5453,Z967,Z967⟩,⟨(R u116 (R u98 Z1860 98) 116),Z6708,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨(R u116 Z2674 116),(R Z7265 u74 74),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3828⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4923,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R u32 Z1203 32),Z5960,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6887,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3121,Z7460,Z3121,Z3121⟩⟩,⟨⟨Z475,Z5015,Z475,Z475⟩,⟨(R u96 Z1456 96),(R Z6180 u74 74),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2287 112),(R (R Z7034 u59 59) u123 123),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3357,Z7609,Z3357,Z3357⟩⟩,⟨⟨(R Z720 u74 74),Z5197,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1636 32),Z6459,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2411 48),(R Z7175 u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3642,(R (R Z7792 u59 59) u123 123),Z3642,Z3642⟩⟩,⟨⟨(R u116 Z1022 116),Z5560,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z1948 u54 54),(R Z6750 u74 74),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 Z2774 118),Z7308,(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3870⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4939,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z6022 u59 59) u123 123),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R Z2158 u34 34),(R Z6916 u74 74),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3157,Z7503,Z3157,Z3157⟩⟩,⟨⟨Z545,Z5053,Z545,Z545⟩,⟨Z1512,Z6246,Z1512,Z1512⟩,⟨Z2327,Z7068,Z2327,Z2327⟩,⟨Z3437,Z7652,Z3437,Z3437⟩⟩,⟨⟨Z772,Z5261,Z772,Z772⟩,⟨(R u96 Z1657 96),(R (R (R Z6526 u59 59) u89 89) u123 123),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2472 112),(R Z7207 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3684,Z7829,Z3684,Z3684⟩⟩,⟨⟨Z1083,Z5682,Z1083,Z1083⟩,⟨Z1981,Z6779,Z1981,Z1981⟩,⟨Z2820,Z7335,Z2820,Z2820⟩,Z4743⟩⟩,⟨⟨⟨Z310,Z4958,Z310,Z310⟩,⟨(R (R Z1357 u74 74) u89 89),Z6072,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2207,Z6956,Z2207,Z2207⟩,⟨Z3253,Z7538,Z3253,Z3253⟩⟩,⟨⟨Z618,Z5072,Z618,Z618⟩,⟨(R u32 Z1534 32),Z6340,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2345,Z7111,Z2345,Z2345⟩,⟨Z3500,Z7686,Z3500,Z3500⟩⟩,⟨⟨(R u50 Z899 50),Z5312,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u67 Z1798 67),Z6614,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u113 Z2512 113),(R Z7229 u74 74),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3756⟩,⟨⟨Z1129,Z5743,Z1129,Z1129⟩,⟨Z2018,Z6809,Z2018,Z2018⟩,⟨(R u113 Z2936 113),(R (R Z7375 u59 59) u123 123),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4785⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4905,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨Z1186,Z5849,Z1186,Z1186⟩,⟨(R u112 Z2058 112),Z6855,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2994 u114 114),(R Z7412 u89 89),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z377,Z4995,Z377,Z377⟩,⟨(R u32 Z1425 32),Z6142,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2259 48),(R (R (R Z6990 u59 59) u89 89) u123 123),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3325,(R Z7579 u89 89),Z3325,Z3325⟩⟩,⟨⟨Z677,Z5147,Z677,Z677⟩,⟨(R u32 Z1582 32),Z6418,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2387 112),Z7151,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3561,(R (R (R Z7730 u59 59) u89 89) u123 123),Z3561,Z3561⟩⟩,⟨⟨(R u67 Z979 67),Z5487,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6714 u74 74),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u116 (R Z2678 u114 114) 116),(R Z7271 u74 74),(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩,Z3832⟩⟩,⟨⟨⟨(R u67 Z173 67),Z4927,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨(R u32 Z1218 32),Z5974,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2121,(R (R Z6899 u59 59) u123 123),Z2121,Z2121⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7486 u59 59) u123 123),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z483 u9 9),Z5019,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1476,(R Z6188 u74 74),Z1476,Z1476⟩,⟨Z2304,(R Z7044 u74 74),Z2304,Z2304⟩,⟨Z3385,(R (R Z7616 u59 59) u123 123),Z3385,Z3385⟩⟩,⟨⟨Z737,Z5213,Z737,Z737⟩,⟨(R u96 Z1645 96),Z6466,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2431 112),(R Z7184 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3649,(R (R Z7796 u59 59) u123 123),Z3649,Z3649⟩⟩,⟨⟨(R u116 Z1030 116),Z5565,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u98 Z1955 98),(R Z6755 u74 74),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u118 (R Z2781 u114 114) 118),Z7313,(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩,Z3875⟩⟩,⟨⟨⟨Z287,Z4943,Z287,Z287⟩,⟨Z1315,(R Z6036 u74 74),Z1315,Z1315⟩,⟨(R u98 Z2167 98),(R (R Z6930 u59 59) u123 123),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3181,Z7511,Z3181,Z3181⟩⟩,⟨⟨Z565,Z5058,Z565,Z565⟩,⟨Z1516,Z6264,Z1516,Z1516⟩,⟨Z2333,(R Z7084 u89 89),Z2333,Z2333⟩,⟨Z3446,(R (R Z7658 u59 59) u123 123),Z3446,Z3446⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5266,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z6572,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u112 Z2476 112),(R (R (R Z7213 u59 59) u74 74) u123 123),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3703,(R (R Z7852 u59 59) u123 123),Z3703,Z3703⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5693,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1992,Z6793,Z1992,Z1992⟩,⟨Z2836,(R Z7344 u89 89),Z2836,Z2836⟩,Z4754⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4967,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1362,(R (R Z6094 u59 59) u123 123),Z1362,Z1362⟩,⟨Z2219,(R Z6960 u89 89),Z2219,Z2219⟩,⟨Z3264,(R (R Z7544 u59 59) u123 123),Z3264,Z3264⟩⟩,⟨⟨Z634,Z5083,Z634,Z634⟩,⟨(R u96 Z1548 96),(R Z6360 u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2349 48),(R Z7119 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3506,(R Z7701 u89 89),Z3506,Z3506⟩⟩,⟨⟨(R Z904 u17 17),Z5353,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R Z1812 u97 97),(R (R Z6622 u59 59) u123 123),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R (R (R u50 (R Z2548 u34 34) 50) u52 52) u54 54),(R (R (R Z7236 u59 59) u74 74) u123 123),(R (R (R u50 (R Z2548 u34 34) 50) u52 52) u54 54),(R (R (R u50 (R Z2548 u34 34) 50) u52 52) u54 54)⟩,Z3761⟩,⟨⟨(R u118 Z1134 118),Z5749,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2024,Z6821,Z2024,Z2024⟩,⟨Z2958,(R (R Z7381 u59 59) u123 123),Z2958,Z2958⟩,Z4814⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26497 ok26497)
