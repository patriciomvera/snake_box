import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s18659 : Store4 := (node (node (node (node (node (node (lf 1122313) (lf 9298239977124063477814) (lf 1122313) (lf 1122313)) (node (lf 8523341855) (lf 1126034055449444378) (lf 8523341855) (lf 8523341855)) (lf 9445732885817342951584) (lf 3506497)) (node (node (lf 50031738724379) (lf 891787497707782152) (lf 50031738724379) (lf 50031738724379)) (node (lf 128106595147913) (lf 1108019656671526962) (lf 128106595147913) (lf 128106595147913)) (lf 68726792233005) (lf 3449251)) (node (node (lf 128104447402121) (lf 135247849472012) (lf 128104447402121) (lf 128104447402121)) (lf 6107619411) (lf 66528440148023) (lf 8043537106642709839900)) (node (node (lf 16443220149) (lf 11006148634) (lf 16443220149) (lf 16443220149)) (lf 16711884953) (lf 1153061709118423230) (lf 9371927861033094037534))) (node (node (node (lf 42333143965709) (lf 9298239990318203011150) (lf 42333143965709) (lf 42333143965709)) (node (lf 1564861) (lf 1125991174495420454) (lf 1564861) (lf 1564861)) (lf 15906676901) (lf 3162443)) (node (node (lf 122058542678175) (lf 91268592222216) (lf 122058542678175) (lf 122058542678175)) (node (lf 1486246157188956235) (lf 9224480030123436720196) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 9298226494919463764140) (lf 3506559)) (node (node (lf 1532079) (lf 1126034055449444364) (lf 1532079) (lf 1532079)) (lf 119311307530437) (lf 2039929) (lf 8855364982673246896156)) (node (node (lf 3825655849) (lf 115454224252954) (lf 3825655849) (lf 3825655849)) (lf 6241755165) (lf 3178761) (lf 7896107275837910876200))) (node (node (node (lf 114361021759633) (lf 134148203487244) (lf 114361021759633) (lf 114361021759633)) (node (lf 178126521466949) (lf 945864778902454322) (lf 178126521466949) (lf 178126521466949)) (lf 1621361844068098088) (lf 3375457)) (node (node (lf 125905692598437) (lf 1125974681821200392) (lf 125905692598437) (lf 125905692598437)) (node (lf 129757137707204) (lf 14093533258) (lf 129757137707204) (lf 129757137707204)) (lf 8255365235) (lf 7527172381168909221904)) (node (node (lf 104465417232550) (lf 129749620244494) (lf 104465417232550) (lf 104465417232550)) (lf 119311441748167) (lf 114248065300118170422165562) (lf 7895963155152276619294)) (node (node (lf 16711622809) (lf 108856617779226) (lf 16711622809) (lf 16711622809)) (lf 8523604047) (lf 3473693) (lf 9150566937645734903848))) (node (node (node (lf 14362591384) (lf 108856349179937) (lf 14362591384) (lf 14362591384)) (node (lf 126458200129735) (lf 14093533234) (lf 126458200129735) (lf 126458200129735)) (lf 9150634525732254580904) (lf 3244397)) (node (node (lf 126455515512999) (lf 4966268940) (lf 126455515512999) (lf 126455515512999)) (node (lf 7583965201) (lf 9224471030620763357266) (lf 7583965201) (lf 7583965201)) (lf 13724918087124272185396) (lf 8043618169236979400728)) (node (node (lf 16174686381) (lf 1062964968028782606) (lf 16174686381) (lf 16174686381)) (lf 5973401673) (lf 139105067245805) (lf 9371783745845017919518)) (node (node (lf 12685058221) (lf 1098993765584617498) (lf 12685058221) (lf 12685058221)) (lf 761945) (lf 3424553) (lf 9298113871936450363438)))) (node (node (node (node (lf 40134926082057) (lf 8043735281518988918842) (lf 40134926082057) (lf 40134926082057)) (node (lf 17114325179) (lf 1044925280483164196) (lf 17114325179) (lf 17114325179)) (lf 1925349) (lf 3195205)) (node (node (lf 6107389979) (lf 74770146344968) (lf 6107389979) (lf 6107389979)) (node (lf 119310502109321) (lf 108864805060676) (lf 119310502109321) (lf 119310502109321)) (lf 132507057873069) (lf 3375485)) (node (node (lf 128105521160357) (lf 13288128524) (lf 128105521160357) (lf 128105521160357)) (lf 120410953392339) (lf 140204444672231) (lf 9297942725255005323292)) (node (node (lf 65424767508519) (lf 882796790993436698) (lf 65424767508519) (lf 65424767508519)) (lf 50033349713947) (lf 1056889) (lf 6715398561528040243240))) (node (node (node (lf 25840603766799) (lf 9298239993616737894484) (lf 25840603766799) (lf 25840603766799)) (node (lf 1548473) (lf 129753513033766) (lf 1548473) (lf 1548473)) (lf 9003074085041038983332) (lf 3342667)) (node (node (lf 270361) (lf 1044909887320375304) (lf 270361) (lf 270361)) (node (lf 59928820162635) (lf 1126008766681661510) (lf 59928820162635) (lf 59928820162635)) (lf 13577380161131920359472) (lf 9297861653864642740240)) (node (node (lf 59926403915789) (lf 115454224056334) (lf 59926403915789) (lf 59926403915789)) (lf 134704470319301) (lf 136905641238745) (lf 9371900838335818137628)) (node (node (lf 3825541145) (lf 134148203626522) (lf 3825541145) (lf 3825541145)) (lf 16980353243) (lf 3178765) (lf 7896134297435675148328))) (node (node (node (lf 12147990681) (lf 135250735710222) (lf 12147990681) (lf 12147990681)) (node (lf 125358554284229) (lf 1098987168514752562) (lf 125358554284229) (lf 125358554284229)) (lf 132506789404873) (lf 3490145)) (node (node (lf 125355869667493) (lf 9224434961141814099976) (lf 125355869667493) (lf 125355869667493)) (node (lf 43435743043599) (lf 1108015258624950346) (lf 43435743043599) (lf 43435743043599)) (lf 8255332403) (lf 9298059812248247402512)) (node (node (lf 7583703087) (lf 891820483057057806) (lf 7583703087) (lf 7583703087)) (lf 122609976631495) (lf 140204578791643) (lf 6862963501421172195358)) (node (node (lf 16845889723) (lf 13288128538) (lf 16845889723) (lf 16845889723)) (lf 14967070927) (lf 3522847) (lf 9372080988917983051816))) (node (node (node (lf 1253401) (lf 891820489163980868) (lf 1253401) (lf 1253401)) (node (lf 40136939708425) (lf 1062977062656868402) (lf 40136939708425) (lf 40136939708425)) (lf 8255266891) (lf 3457393)) (node (node (lf 26940786663461) (lf 213004) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027448465) (lf 137454523727976) (lf 14027448465) (lf 14027448465)) (lf 136905641205973) (lf 6346391615862070296604)) (node (node (lf 32439284441139) (lf 1126029657402867726) (lf 32439284441139) (lf 32439284441139)) (lf 5973385241) (lf 9445872513900345131228) (lf 9298059819944828796958)) (node (node (lf 16980091053) (lf 15570108442) (lf 16980091053) (lf 16980091053)) (lf 663585) (lf 3277107) (lf 9298239972726016966702)))) (node (node (node (node (lf 1188989886728962057) (lf 9371927876426256826426) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 12819226783) (lf 11006459940) (lf 12819226783) (lf 12819226783)) (lf 1990891) (lf 3342661)) (node (node (lf 10478164998020239958028) (lf 945830694041632776) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 7969930299079227113608) (lf 1126007667170033732) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 139104396091565) (lf 3473789)) (node (node (lf 8560118009301034123428) (lf 606220) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 133055538446547) (lf 136905775440055) (lf 9371765730346996776988)) (node (node (lf 12416639143) (lf 1062940778772611098) (lf 12416639143) (lf 12416639143)) (lf 138003676356819) (lf 2105593) (lf 9371729708147047514152))) (node (node (node (lf 1216014782356914191) (lf 9372081028500401651824) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 1515681) (lf 107757106135090) (lf 1515681) (lf 1515681)) (lf 16577781959) (lf 3375445)) (node (node (lf 1319065) (lf 1107960283043086344) (lf 1319065) (lf 1319065)) (node (lf 59928551710733) (lf 9224317901636362715206) (lf 59928551710733) (lf 59928551710733)) (lf 1153054011597390000) (lf 7379454313390888255504)) (node (node (lf 12684992677) (lf 135247849275406) (lf 12684992677) (lf 12684992677)) (lf 16443449557) (lf 9445854496202495295672) (lf 9298140883638609985564)) (node (node (lf 12416639145) (lf 107757106135066) (lf 12416639145) (lf 12416639145)) (lf 14832803997) (lf 3326223) (lf 7896161319033439420456))) (node (node (node (lf 14228357272) (lf 115457378631706) (lf 14228357272) (lf 14228357272)) (node (lf 1468220762757857351) (lf 127550328750130) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 136904835899561) (lf 3228003)) (node (node (lf 30239724216359) (lf 3355557900) (lf 30239724216359) (lf 30239724216359)) (node (lf 14899871951) (lf 1126034055449444426) (lf 14899871951) (lf 14899871951)) (lf 16443662547) (lf 8855391997673941401616)) (node (node (lf 7583703081) (lf 1044943972181000206) (lf 7583703081) (lf 7583703081)) (lf 14430134471) (lf 9298289549712696230074) (lf 7379508364282998194206)) (node (node (lf 4094074925) (lf 115454224449562) (lf 4094074925) (lf 4094074925)) (lf 17114587351) (lf 3309861) (lf 7379517380278345973806))) (node (node (node (lf 1253513) (lf 13288874054) (lf 1253513) (lf 1253513)) (node (lf 57729259970569) (lf 1126027458379579442) (lf 57729259970569) (lf 57729259970569)) (lf 1941613) (lf 3178869)) (node (node (lf 57727112224777) (lf 107756703334412) (lf 57727112224777) (lf 57727112224777)) (node (lf 16174948553) (lf 137455329034356) (lf 16174948553) (lf 16174948553)) (lf 9298276040563618513108) (lf 7822131141761518780444)) (node (node (lf 7717969971) (lf 747687700647411738) (lf 7717969971) (lf 7717969971)) (lf 14564384969) (lf 9445872510601273245884) (lf 8043735266125826129950)) (node (node (lf 4228341807) (lf 15838576666) (lf 4228341807) (lf 4228341807)) (lf 1827025) (lf 3359031) (lf 8043618185729653817398)))) (node (node (node (node (lf 109961364504713) (lf 9298239987019668127816) (lf 109961364504713) (lf 109961364504713)) (node (lf 516153) (lf 91264431570982) (lf 516153) (lf 516153)) (lf 15638241477) (lf 3293511)) (node (node (lf 52231030431771) (lf 1098953083653931016) (lf 52231030431771) (lf 52231030431771)) (node (lf 8560262142083443753096) (lf 127556503011396) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 9298240007368016167116) (lf 3383707)) (node (node (lf 8560118009301034107016) (lf 1126027458379579404) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 64327672045637) (lf 9372063017957968363734) (lf 9371783744745506291740)) (node (node (lf 16577454263) (lf 1125991174495322138) (lf 16577454263) (lf 16577454263)) (lf 137453853434066) (lf 3449251) (lf 9297978760649094119464))) (node (node (node (lf 82209907429036952849072136) (lf 891801246032773128) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 46734412161093) (lf 13153894450) (lf 46734412161093) (lf 46734412161093)) (lf 1908841) (lf 3539285)) (node (node (lf 160531650773029) (lf 945830694042025992) (lf 160531650773029) (lf 160531650773029)) (node (lf 130306960629957) (lf 137452242026566) (lf 130306960629957) (lf 130306960629957)) (lf 7986913395) (lf 7379481334988652527632)) (node (node (lf 1062952877965025444) (lf 108856349179918) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 1761367) (lf 69827377979451) (lf 6420223629252828135454)) (node (node (lf 12416622745) (lf 13153894426) (lf 12416622745) (lf 12416622745)) (lf 6376087639) (lf 3522833) (lf 8043744278822639026216))) (node (node (node (lf 14429708441) (lf 2105370) (lf 14429708441) (lf 14429708441)) (node (lf 118211393167559) (lf 135247849668658) (lf 118211393167559) (lf 118211393167559)) (lf 136904835670185) (lf 3178857)) (node (node (lf 100617059377319) (lf 91262015455244) (lf 100617059377319) (lf 100617059377319)) (node (lf 7583965263) (lf 134154512400466) (lf 7583965263) (lf 7583965263)) (lf 1126035163149394130) (lf 8043483061248158040088)) (node (node (lf 11879702673) (lf 1126008766681628686) (lf 11879702673) (lf 11879702673)) (lf 16577650887) (lf 114852675792889672658419804) (lf 8043600158137004769310)) (node (node (lf 8389107741) (lf 135247849668634) (lf 8389107741) (lf 8389107741)) (lf 17114587295) (lf 3227943) (lf 8855337970971087274030))) (node (node (node (lf 32437673631771) (lf 74770146230280) (lf 32437673631771) (lf 32437673631771)) (node (lf 128106595147973) (lf 1126029657402867762) (lf 128106595147973) (lf 128106595147973)) (lf 68726792478765) (lf 3211639)) (node (node (lf 101716168335525) (lf 127550328553484) (lf 101716168335525) (lf 101716168335525)) (lf 1728595) (lf 9298262528114529304756) (lf 9371657643955939688476)) (node (node (lf 11363464596172608782372) (lf 90164919828506) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 16711885013) (lf 140204578889951) (lf 9371909846634584522782)) (node (node (lf 4228309023) (lf 16375513114) (lf 4228309023) (lf 4228309023)) (lf 1810593) (lf 3375425) (lf 7896161326730020814902))))) (node (node (node (node (node (lf 22541666230281) (lf 9372026953419035902006) (lf 22541666230281) (lf 22541666230281)) (node (lf 12819325111) (lf 1126035154961088538) (lf 12819325111) (lf 12819325111)) (lf 942187) (lf 3522881)) (node (node (lf 3959676955) (lf 9126920200) (lf 3959676955) (lf 3959676955)) (node (lf 128107132035269) (lf 1126034055449444402) (lf 128107132035269) (lf 128107132035269)) (lf 13429788193594314408012) (lf 3187075)) (node (node (lf 97318121808009) (lf 137447141163020) (lf 97318121808009) (lf 97318121808009)) (lf 7718232147) (lf 69826975031351) (lf 9297915703657241051164)) (node (node (lf 16443154597) (lf 1098968476816801818) (lf 16443154597) (lf 16443154597)) (lf 9150562459341049888920) (lf 1153061708849987774) (lf 9298239963929923944478))) (node (node (node (lf 1207006483456327693) (lf 9372081009808703979598) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 1564857) (lf 107763280150566) (lf 1564857) (lf 1564857)) (lf 16443547845) (lf 3195211)) (node (node (lf 1318945) (lf 882780298319118344) (lf 1318945) (lf 1318945)) (node (lf 1486246157188972619) (lf 945864778902487110) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 9298240007367613317292) (lf 3539327)) (node (node (lf 128655344124076) (lf 3355656206) (lf 128655344124076) (lf 128655344124076)) (lf 14564368595) (lf 66528440393833) (lf 9298086840443081441308)) (node (node (lf 3825655833) (lf 127550328553498) (lf 3825655833) (lf 3825655833)) (lf 8389369885) (lf 3211529) (lf 8855337967672552390696))) (node (node (node (lf 417819) (lf 10804740110) (lf 417819) (lf 417819)) (node (lf 117111747322053) (lf 1044943972181000242) (lf 117111747322053) (lf 117111747322053)) (lf 1621357445551554600) (lf 3408225)) (node (node (lf 125906229469349) (lf 115457848393736) (lf 125906229469349) (lf 125906229469349)) (node (lf 1695823) (lf 15570108490) (lf 1695823) (lf 1695823)) (lf 7986896979) (lf 7600959357463881646096)) (node (node (lf 1450033) (lf 409614) (lf 1450033) (lf 1450033)) (lf 135804250415315) (lf 140204713140467) (lf 8043537107742221467678)) (node (node (lf 1531963) (lf 945864778902454298) (lf 1531963) (lf 1531963)) (lf 6375989279) (lf 3490077) (lf 9298239969427482083368))) (node (node (node (lf 117659959279768) (lf 108860308766770) (lf 117659959279768) (lf 117659959279768)) (node (lf 126458200178887) (lf 1098993765584617522) (lf 126458200178887) (lf 126458200178887)) (lf 1925227) (lf 3285391)) (node (node (lf 126456052383911) (lf 115454224056332) (lf 126456052383911) (lf 126456052383911)) (node (lf 14027448525) (lf 9224480037820018114642) (lf 14027448525) (lf 14027448525)) (lf 13724936101522781667380) (lf 9298059816646293913624)) (node (node (lf 11879653521) (lf 14093533198) (lf 11879653521) (lf 11879653521)) (lf 8120901719) (lf 139105067245789) (lf 7600959365160463040542)) (node (node (lf 12685058205) (lf 1108000964973576218) (lf 12685058205) (lf 12685058205)) (lf 761937) (lf 3522857) (lf 9371900848231422787630)))) (node (node (node (node (lf 1188972293469110281) (lf 8855419042361449857082) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 12819292335) (lf 1062939679261081636) (lf 12819292335) (lf 12819292335)) (lf 1990885) (lf 3227973)) (node (node (lf 1286173) (lf 882780298318921736) (lf 1286173) (lf 1286173)) (node (lf 128106595131529) (lf 1062957271447322692) (lf 128106595131529) (lf 128106595131529)) (lf 139104127639757) (lf 3391869)) (node (node (lf 128104447385737) (lf 1126008766681628684) (lf 128104447385737) (lf 128104447385737)) (lf 119861130461395) (lf 140204444672215) (lf 7379508363183486566428)) (node (node (lf 65424633258023) (lf 891803990382395418) (lf 65424633258023) (lf 65424633258023)) (lf 67626072694811) (lf 1056881) (lf 7379481348182792060968))) (node (node (node (lf 43432789811215) (lf 9372026969911710318676) (lf 43432789811215) (lf 43432789811215)) (node (lf 1548465) (lf 137450094542886) (lf 1548465) (lf 1548465)) (lf 16577798375) (lf 3457357)) (node (node (lf 270353) (lf 1062924286098292744) (lf 270353) (lf 270353)) (node (lf 51132458688581) (lf 8707809067571555745862) (lf 51132458688581) (lf 51132458688581)) (lf 111225898279994892218925104) (lf 6198817656675055681552)) (node (node (lf 11068532865974057410572) (lf 127550328356878) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 14295916741) (lf 9445854497302812360920) (lf 9298122869240100470812)) (node (node (lf 8120639529) (lf 135247849472026) (lf 8120639529) (lf 8120639529)) (lf 14832853149) (lf 3244301) (lf 8855364989270316662824))) (node (node (node (lf 14295474329) (lf 3355713562) (lf 14295474329) (lf 14295474329)) (node (lf 125358554316997) (lf 1107994367903711282) (lf 125358554316997) (lf 125358554316997)) (lf 132506789404841) (lf 3514795)) (node (node (lf 125356406538405) (lf 137448081276936) (lf 125356406538405) (lf 125356406538405)) (node (lf 12322848423588720590862) (lf 16375513162) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 7718199347) (lf 8855364976076177129488)) (node (node (lf 3288703017) (lf 13153894414) (lf 3288703017) (lf 3288703017)) (lf 135804653068499) (lf 140204578660539) (lf 8043555122140730982430)) (node (node (lf 137451705696443) (lf 1098987168514752538) (lf 137451705696443) (lf 137451705696443)) (lf 17114587355) (lf 3178789) (lf 8043618180232095678508))) (node (node (node (lf 1261056277933719577) (lf 1044942876494856260) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 57729796874311) (lf 15570108466) (lf 57729796874311) (lf 57729796874311)) (lf 16846266603) (lf 3482023)) (node (node (lf 22542605918217) (lf 134148203429900) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027432137) (lf 137454792163436) (lf 14027432137) (lf 14027432137)) (lf 136905641074869) (lf 6862900449926877265948)) (node (node (lf 3691421747) (lf 16375513102) (lf 3691421747) (lf 3691421747)) (lf 5973286937) (lf 9445872513900345131196) (lf 8043699237328807100446)) (node (node (lf 9298010295745849426076) (lf 1099005860212703258) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 106390194915959185433296928) (lf 3326259) (lf 9372080992216517935150)))) (node (node (node (node (lf 110511187435657) (lf 9298086864632337252424) (lf 110511187435657) (lf 110511187435657)) (node (lf 17114325167) (lf 127554355527716) (lf 17114325167) (lf 17114325167)) (lf 133056612319460) (lf 3162439)) (node (node (lf 14832607389) (lf 1044909887320178696) (lf 14832607389) (lf 14832607389)) (node (lf 8560226109437932765320) (lf 8707809066472044118084) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 132507057627309) (lf 3506557)) (node (node (lf 8560081976655523119240) (lf 14093533196) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1744981) (lf 136905775308983) (lf 7600896313666168111132)) (node (node (lf 135802102669479) (lf 11140382746) (lf 135802102669479) (lf 135802102669479)) (lf 122060556427474) (lf 2105585) (lf 7379517376979811090472))) (node (node (node (lf 1216014783430656015) (lf 10805583884) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 1450145) (lf 945863679390810162) (lf 1450145) (lf 1450145)) (lf 16577781927) (lf 3424597)) (node (node (lf 1319057) (lf 1125974681821003784) (lf 1319057) (lf 1319057)) (node (lf 59928551661581) (lf 129755660517446) (lf 59928551661581) (lf 59928551661581)) (lf 1153054011328954544) (lf 7600815242275805528080)) (node (node (lf 15906218149) (lf 11006148622) (lf 15906218149) (lf 15906218149)) (lf 14832804037) (lf 2056315) (lf 9371927859933582409756)) (node (node (lf 12416639129) (lf 945863679390810138) (lf 12416639129) (lf 12416639129)) (lf 16980353229) (lf 3440913) (lf 8855392010868080934952))) (node (node (node (lf 14228553880) (lf 129749620105242) (lf 14228553880) (lf 14228553880)) (node (lf 179225630408775) (lf 129749620441138) (lf 179225630408775) (lf 179225630408775)) (lf 136905372803273) (lf 3260771)) (node (node (lf 161631296618535) (lf 108856348885004) (lf 161631296618535) (lf 161631296618535)) (node (lf 14899863750) (lf 1126035154961088586) (lf 14899863750) (lf 14899863750)) (lf 16846348531) (lf 9298113855443775946768)) (node (node (lf 7583703057) (lf 1062958370958917646) (lf 7583703057) (lf 7583703057)) (lf 16577650899) (lf 9372076526007534436538) (lf 8043591150937750011934)) (node (node (lf 4094074909) (lf 127550328750106) (lf 4094074909) (lf 4094074909)) (lf 14967038111) (lf 3326245) (lf 7822239238048180518958))) (node (node (node (lf 1515673) (lf 127554154201162) (lf 1515673) (lf 1515673)) (node (lf 99135754527527676485861384) (lf 15838576690) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 68727060930667) (lf 3277173)) (node (node (lf 89464347826477860678582280) (lf 108856349179916) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14027399313) (lf 137455463252086) (lf 14027399313) (lf 14027399313)) (lf 9298276040563618513076) (lf 8043492070646436053020)) (node (node (lf 11289920815357227335731) (lf 90163309215770) (lf 11289920815357227335731) (lf 11289920815357227335731)) (lf 16711885015) (lf 115457138711704186634616894) (lf 8855392005370522796062)) (node (node (lf 4228341791) (lf 1099008059235991578) (lf 4228341791) (lf 4228341791)) (lf 1826977) (lf 3424567) (lf 7822347328837284118582)))) (node (node (node (node (lf 109962438312073) (lf 8855392031758801862734) (lf 109962438312073) (lf 109962438312073)) (node (lf 516129) (lf 1062940778772709414) (lf 516129) (lf 516129)) (lf 15638241445) (lf 3342663)) (node (node (lf 10551960982613844549658) (lf 1107960283042889736) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 58829174317131) (lf 129755526299716) (lf 58829174317131) (lf 58829174317131)) (lf 9298240007368016167084) (lf 3408255)) (node (node (lf 1433773) (lf 15838576652) (lf 1433773) (lf 1433773)) (lf 12544308438262711230546) (lf 9372063017957968363702) (lf 9298059818845317169180)) (node (node (lf 16577388711) (lf 107756703334426) (lf 16577388711) (lf 16577388711)) (lf 6241820749) (lf 3482023) (lf 9371765736944066543656))) (node (node (node (lf 82209907429036952849055752) (lf 88519813447688) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1459212463857270853) (lf 1098986069003108402) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 66528037642313) (lf 3359063)) (node (node (lf 160532187643941) (lf 1062924286098489352) (lf 160532187643941) (lf 160532187643941)) (node (lf 120960239378628) (lf 9224471024023693590598) (lf 120960239378628) (lf 120960239378628)) (lf 8255348851) (lf 8855220860888101011472)) (node (node (lf 1433647) (lf 4966465550) (lf 1433647) (lf 1433647)) (lf 65426781003847) (lf 68727732002875) (lf 7379454321087469649950)) (node (node (lf 16711622837) (lf 1098986069003108378) (lf 16711622837) (lf 16711622837)) (lf 6376054863) (lf 3424537) (lf 8855401018067335692328))) (node (node (node (lf 14429905049) (lf 134151224066074) (lf 14429905049) (lf 14429905049)) (node (lf 127007486189767) (lf 137447141359666) (lf 127007486189767) (lf 127007486189767)) (lf 9150666052579048063176) (lf 3211625)) (node (node (lf 127005875314855) (lf 3355656204) (lf 127005875314855) (lf 127005875314855)) (node (lf 7583965261) (lf 135254024044626) (lf 7583965261) (lf 7583965261)) (lf 2007157) (lf 8043492068447412797464)) (node (node (lf 16174686383) (lf 129749620441102) (lf 16174686383) (lf 16174686383)) (lf 9076798002144061571270) (lf 114852675792889672658288700) (lf 7600896314765679738910)) (node (node (lf 12685107381) (lf 1044950569250865178) (lf 12685107381) (lf 12685107381)) (lf 778333) (lf 3260711) (lf 9298059828740921819182))) (node (node (node (lf 50029859676187) (lf 1062924286097981448) (lf 50029859676187) (lf 50029859676187)) (node (lf 110514274869385) (lf 16375513138) (lf 110514274869385) (lf 110514274869385)) (lf 59930564993069) (lf 3252619)) (node (node (lf 92919941079177) (lf 129749620244492) (lf 92919941079177) (lf 92919941079177)) (lf 63227757764691) (lf 9298276040562678857908) (lf 6715371533333206204444)) (node (node (lf 11363716799950966136882) (lf 945846087204503578) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 14564368537) (lf 140204578889919) (lf 8855419026968287068190)) (node (node (lf 8523341879) (lf 16509747226) (lf 8523341879) (lf 8523341879)) (lf 1777873) (lf 3408193) (lf 8855392018564662329398))))) (node (node (node (node (node (lf 40133852274697) (lf 8043681238323460374586) (lf 40133852274697) (lf 40133852274697)) (node (lf 12819325103) (lf 91270471270436) (lf 12819325103) (lf 12819325103)) (lf 23757471850) (lf 3547567)) (node (node (lf 6107160603) (lf 738665108095582216) (lf 6107160603) (lf 6107160603)) (node (lf 114912455598217) (lf 1126035154961088562) (lf 114912455598217) (lf 114912455598217)) (lf 13429734148749316948012) (lf 3219847)) (node (node (lf 128104984289445) (lf 1062957271447273484) (lf 128104984289445) (lf 128104984289445)) (lf 7718264915) (lf 13798732086666477846614) (lf 9371702679952213475356)) (node (node (lf 1098981675520925860) (lf 1107975676205760538) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 1794139) (lf 1056895) (lf 9372026940224896368670))) (node (node (node (lf 1207006484530069517) (lf 9298122900026426048596) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 1564849) (lf 11140677670) (lf 1564849) (lf 1564849)) (lf 16443547813) (lf 3244363)) (node (node (lf 270367) (lf 891787497708077064) (lf 270367) (lf 270367)) (node (lf 1679437) (lf 1062958370958950470) (lf 1679437) (lf 1679437)) (lf 1974385) (lf 5829873768000938803216)) (node (node (lf 1417261) (lf 107756703137806) (lf 1417261) (lf 1417261)) (lf 134705007206611) (lf 136905775554793) (lf 7896161312436369653788)) (node (node (lf 8120639543) (lf 129749620244506) (lf 8120639543) (lf 8120639543)) (lf 14832853205) (lf 3293449) (lf 9298059825442386935848))) (node (node (node (lf 679963) (lf 107762944606222) (lf 679963) (lf 679963)) (node (lf 116561924391109) (lf 1062958370958917682) (lf 116561924391109) (lf 116561924391109)) (lf 1621361843598065704) (lf 3440993)) (node (node (lf 125906229502117) (lf 127552476479496) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535523106831) (lf 15838576714) (lf 44535523106831) (lf 44535523106831)) (lf 7986896947) (lf 8043681215233716191248)) (node (node (lf 3288719405) (lf 134148203626510) (lf 3288719405) (lf 3288719405)) (lf 14564384979) (lf 140204713140459) (lf 8855193846986918133790)) (node (node (lf 67624193450011) (lf 1044943972181000218) (lf 67624193450011) (lf 67624193450011)) (lf 8523603999) (lf 3359007) (lf 9372026945722454507560))) (node (node (node (lf 14362787992) (lf 1318962) (lf 14362787992) (lf 14362787992)) (node (lf 1646665) (lf 1108000964973576242) (lf 1646665) (lf 1646665)) (lf 8255283307) (lf 3375473)) (node (node (lf 126456052433063) (lf 127550328356876) (lf 126456052433063) (lf 126456052433063)) (node (lf 14027448521) (lf 129757942218856) (lf 14027448521) (lf 14027448521)) (lf 139104933028053) (lf 9298122867041077215256)) (node (node (lf 16174686377) (lf 15570108430) (lf 16174686377) (lf 16174686377)) (lf 5973401625) (lf 139105067245757) (lf 8043681222930297585694)) (node (node (lf 16980091061) (lf 1126015363751493658) (lf 16980091061) (lf 16980091061)) (lf 1056861) (lf 3391789) (lf 9298122879135705120814)))) (node (node (node (node (lf 1188989885655154697) (lf 9150566947541339553850) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 12819292319) (lf 11006263332) (lf 12819292319) (lf 12819292319)) (lf 1925351) (lf 3260741)) (node (node (lf 33537051025421) (lf 891787497707880456) (lf 33537051025421) (lf 33537051025421)) (node (lf 128107132035209) (lf 13153943620) (lf 128107132035209) (lf 128107132035209)) (lf 139104396091621) (lf 3416479)) (node (node (lf 128105521160329) (lf 115454224449548) (lf 128105521160329) (lf 128105521160329)) (lf 133055269994707) (lf 140204444672183) (lf 8855256896282189807644)) (node (node (lf 65425170161703) (lf 945847186716147738) (lf 65425170161703) (lf 65425170161703)) (lf 67626072629275) (lf 2105599) (lf 7822203205952626606120))) (node (node (node (lf 43433863553039) (lf 9372081013107238862932) (lf 43433863553039) (lf 43433863553039)) (node (lf 1548449) (lf 9224480013630762303526) (lf 1548449) (lf 1548449)) (lf 15638257863) (lf 3359055)) (node (node (lf 1319071) (lf 9127215112) (lf 1319071) (lf 1319071)) (node (lf 59928551710789) (lf 115462009143366) (lf 59928551710789) (lf 59928551710789)) (lf 132507057856689) (lf 7379409277394614468624)) (node (node (lf 11879686309) (lf 213006) (lf 11879686309) (lf 11879686309)) (lf 16443416787) (lf 9445854497302812229816) (lf 8855419025868775440412)) (node (node (lf 8120639513) (lf 137447141163034) (lf 8120639513) (lf 8120639513)) (lf 14832804045) (lf 3326221) (lf 9298086847040151207976))) (node (node (node (lf 14295670937) (lf 8657453082) (lf 14295670937) (lf 14295670937)) (node (lf 1630279) (lf 1126008766681628722) (lf 1630279) (lf 1630279)) (lf 136904835915977) (lf 3162467)) (node (node (lf 125356406571173) (lf 9224470989938833129480) (lf 125356406571173) (lf 125356406571173)) (node (lf 122059751022790) (lf 16778215498) (lf 122059751022790) (lf 122059751022790)) (lf 16577896691) (lf 9150512881256066826256)) (node (node (lf 3288702993) (lf 1107993268392067086) (lf 3288702993) (lf 3288702993)) (lf 14967038163) (lf 9372081034555501134042) (lf 7379481342685233922078)) (node (node (lf 4094124085) (lf 1107994367903711258) (lf 4094124085) (lf 4094124085)) (lf 14967070879) (lf 3195173) (lf 7896161321232462676012))) (node (node (node (lf 10330573028833030774792) (lf 1107993271278157892) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 57730333745223) (lf 1099005860212703282) (lf 57730333745223) (lf 57730333745223)) (lf 1941739) (lf 3506545)) (node (node (lf 57727112241189) (lf 90163309215756) (lf 57727112241189) (lf 57727112241189)) (node (lf 16174948557) (lf 9224471044914414518380) (lf 16174948557) (lf 16174948557)) (lf 139104664461493) (lf 7379409283991684235292)) (node (node (lf 63225610018867) (lf 16509747214) (lf 63225610018867) (lf 63225610018867)) (lf 8120901657) (lf 9445872513900345000124) (lf 9371873817837565493278)) (node (node (lf 1564735) (lf 1108013059601661978) (lf 1564735) (lf 1564735)) (lf 1827037) (lf 3391797) (lf 8043618184630142189620)))) (node (node (node (node (lf 110512261243017) (lf 9298113886230101524552) (lf 110512261243017) (lf 110512261243017)) (node (lf 17114325151) (lf 137449960325156) (lf 17114325151) (lf 17114325151)) (lf 15906709733) (lf 3211591)) (node (node (lf 120958896832669) (lf 1062924286098096136) (lf 120958896832669) (lf 120958896832669)) (node (lf 8560262138234951729288) (lf 115461874925636) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 139104127590573) (lf 3539325)) (node (node (lf 8560118005452542083208) (lf 1098993765584617484) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 64327135158341) (lf 135805995245751) (lf 8043618171436002656284)) (node (node (lf 12819292327) (lf 1098969576328445978) (lf 12819292327) (lf 12819292327)) (lf 137453853442267) (lf 3318163) (lf 7822239234749645635624))) (node (node (node (lf 1187857) (lf 88519812956168) (lf 1187857) (lf 1187857)) (node (lf 9445588753034933305504) (lf 1044942872669356082) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 15503777959) (lf 3473749)) (node (node (lf 1351717) (lf 8707745983091911983112) (lf 1351717) (lf 1351717)) (node (lf 100344827939109294114947084) (lf 9224434995226674561094) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 9445818463007429755056) (lf 8855193839290336739344)) (node (node (lf 130304007577765) (lf 11140382734) (lf 130304007577765) (lf 130304007577765)) (lf 16443416773) (lf 69827377979499) (lf 9298239962830412316700)) (node (node (lf 16711622839) (lf 1044942872669356058) (lf 16711622839) (lf 16711622839)) (lf 14832738461) (lf 3457297) (lf 9298113868637915480104))) (node (node (node (lf 14228553884) (lf 129751030005786) (lf 14228553884) (lf 14228553884)) (node (lf 179226167279687) (lf 606258) (lf 179226167279687) (lf 179226167279687)) (lf 136905372803241) (lf 3309923)) (node (node (lf 161631833489447) (lf 129749619949580) (lf 161631833489447) (lf 161631833489447)) (node (lf 1712209) (lf 129756465823826) (lf 1712209) (lf 1712209)) (lf 16577880275) (lf 9298122862643030704144)) (node (node (lf 11879702701) (lf 1098987168514752526) (lf 11879702701) (lf 11879702701)) (lf 14967038151) (lf 2072701) (lf 7379517371482252951582)) (node (node (lf 4094009373) (lf 606234) (lf 4094009373) (lf 4094009373)) (lf 17114587343) (lf 3162407) (lf 8043618181331607306286))) (node (node (node (lf 1777817) (lf 14094180434) (lf 1777817) (lf 1777817)) (node (lf 114912455614661) (lf 1099008059235991602) (lf 114912455614661) (lf 114912455614661)) (lf 62129722712141) (lf 3309941)) (node (node (lf 89464347826477860678565896) (lf 4966465548) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 16174948497) (lf 9224480056511715786868) (lf 16174948497) (lf 16174948497)) (lf 9298276040563618382004) (lf 8855148809891132719132)) (node (node (lf 1482805) (lf 882795691481792538) (lf 1482805) (lf 1482805)) (lf 14564384921) (lf 14093889002893577273406) (lf 8043744273325080887326)) (node (node (lf 8523341883) (lf 1108015258624950298) (lf 8523341883) (lf 8523341883)) (lf 1810649) (lf 3522871) (lf 9298086854736732602422)))) (node (node (node (node (lf 900812294652559497) (lf 9298122896727891165262) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 401441) (lf 11140481062) (lf 401441) (lf 401441)) (lf 16443613413) (lf 3375433)) (node (node (lf 10551960982613844549646) (lf 747672309900558344) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1486237360290627659) (lf 9224434994127162933316) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 8855504637150434525356) (lf 3441023)) (node (node (lf 1532077) (lf 1099008059235991564) (lf 1532077) (lf 1532077)) (lf 12544308436063486623812) (lf 9150697582724241866934) (lf 8043699236229295472668)) (node (node (lf 1107989974287311014) (lf 108856349179930) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 8389369941) (lf 3514795) (lf 8043618178033072422952))) (node (node (node (lf 96767761850504) (lf 1044923633363648520) (lf 96767761850504) (lf 96767761850504)) (node (lf 178125984563269) (lf 1126007667169984562) (lf 178125984563269) (lf 178125984563269)) (lf 66528037642281) (lf 3424599)) (node (node (lf 160532187676709) (lf 9127411720) (lf 160532187676709) (lf 160532187676709)) (node (lf 129756332400836) (lf 1044950569250865226) (lf 129756332400836) (lf 129756332400836)) (lf 7852679251) (lf 7379517363785671557136)) (node (node (lf 11879702695) (lf 115454224252942) (lf 11879702695) (lf 11879702695)) (lf 12618104422856315822162) (lf 68727731871803) (lf 7600815249972386922526)) (node (node (lf 12416524441) (lf 1107993268392067098) (lf 12416524441) (lf 12416524441)) (lf 8523604055) (lf 3473689) (lf 9298122875837170237480))) (node (node (node (lf 14429905055) (lf 135250735710234) (lf 14429905055) (lf 14429905055)) (node (lf 117661570236615) (lf 1044950569250865202) (lf 117661570236615) (lf 117661570236615)) (lf 9150666052579048063144) (lf 3309929)) (node (node (lf 127005875364007) (lf 107756703137804) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436448785) (lf 137453047332946) (lf 5436448785) (lf 5436448785)) (lf 66528305913909) (lf 8855193843688383250456)) (node (node (lf 11879686313) (lf 606222) (lf 11879686313) (lf 11879686313)) (lf 1777753) (lf 114852675792889672121417788) (lf 8043618172535514284062)) (node (node (lf 12685107357) (lf 1062964968028782618) (lf 12685107357) (lf 12685107357)) (lf 778329) (lf 3309863) (lf 9298086850338686091310))) (node (node (node (lf 3959660571) (lf 74768535633928) (lf 3959660571) (lf 3959660571)) (node (lf 128107132035271) (lf 16509747250) (lf 128107132035271) (lf 128107132035271)) (lf 68727060930605) (lf 3277175)) (node (node (lf 128104447402149) (lf 409612) (lf 128104447402149) (lf 128104447402149)) (lf 6107603027) (lf 2023543) (lf 7600815248872875294748)) (node (node (lf 12416622757) (lf 1044925280483049498) (lf 12416622757) (lf 12416622757)) (lf 16711885001) (lf 140204578693311) (lf 9150566932148176764958)) (node (node (lf 4228243487) (lf 16778215450) (lf 4228243487) (lf 4228243487)) (lf 1777825) (lf 3440961) (lf 9298113876334496874550))))) (node (node (node (node (node (lf 40134926016521) (lf 8043699252721969889338) (lf 40134926016521) (lf 40134926016521)) (node (lf 12819325087) (lf 90164919943204) (lf 12819325087) (lf 12819325087)) (lf 1892581) (lf 3178821)) (node (node (lf 50031738740763) (lf 747672307484540936) (lf 50031738740763) (lf 50031738740763)) (node (lf 128107668906181) (lf 8707755023276515573828) (lf 128107668906181) (lf 128107668906181)) (lf 13429788191944845393964) (lf 3244411)) (node (node (lf 101716168319113) (lf 1098986069003108364) (lf 101716168319113) (lf 101716168319113)) (lf 12470512453668972429395) (lf 13798705064518622036022) (lf 7822203199355556839452)) (node (node (lf 1499191) (lf 91262820859930) (lf 1499191) (lf 1499191)) (lf 67626072694859) (lf 1056893) (lf 9372080983420424912926))) (node (node (node (lf 1207006484530167821) (lf 9371909876321398472788) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 1564833) (lf 127554489745446) (lf 1564833) (lf 1564833)) (lf 15369543845) (lf 3293515)) (node (node (lf 270365) (lf 74771757154312) (lf 270365) (lf 270365)) (node (lf 44535388921925) (lf 13288161350) (lf 44535388921925) (lf 44535388921925)) (lf 13577380161132188794928) (lf 8855139796094808195088)) (node (node (lf 59926672416781) (lf 108856348983310) (lf 59926672416781) (lf 59926672416781)) (lf 14832804051) (lf 136905775554777) (lf 8855392004271011168284)) (node (node (lf 3825639449) (lf 409626) (lf 3825639449) (lf 3825639449)) (lf 14832853197) (lf 3326217) (lf 7822347321140702724136))) (node (node (node (lf 679987) (lf 127554154201102) (lf 679987) (lf 679987)) (node (lf 125358017413317) (lf 13288128562) (lf 125358017413317) (lf 125358017413317)) (lf 136905372803303) (lf 3473761)) (node (node (lf 98967590600869) (lf 129751499767816) (lf 98967590600869) (lf 98967590600869)) (node (lf 52232104534087) (lf 1099008059235991626) (lf 52232104534087) (lf 52232104534087)) (lf 8255332435) (lf 8855337954478412857360)) (node (node (lf 3288719401) (lf 137447141163022) (lf 3288719401) (lf 3288719401)) (lf 14564384967) (lf 139105067163867) (lf 9297915704756752678942)) (node (node (lf 16845873339) (lf 1062958370958917658) (lf 16845873339) (lf 16845873339)) (lf 14967070935) (lf 3490079) (lf 9298275998224501112872))) (node (node (node (lf 14362787998) (lf 2105394) (lf 14362787998) (lf 14362787998)) (node (lf 57729259987013) (lf 1126015363751493682) (lf 57729259987013) (lf 57729259987013)) (lf 7315742795) (lf 3408241)) (node (node (lf 1384489) (lf 129749620047884) (lf 1384489) (lf 1384489)) (node (lf 16174948559) (lf 135255500439656) (lf 16174948559) (lf 16174948559)) (lf 139104933028021) (lf 9298239960631389061144)) (node (node (lf 16174686353) (lf 15838576654) (lf 16174686353) (lf 16174686353)) (lf 5973385289) (lf 139105067049149) (lf 8855337962174994251806)) (node (node (lf 12684992669) (lf 1062977062656868378) (lf 12684992669) (lf 12684992669)) (lf 729169) (lf 3506477) (lf 9371909855430677545006)))) (node (node (node (node (lf 1188989886728896521) (lf 9298140900131284402234) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 17114325175) (lf 107763145932836) (lf 17114325175) (lf 17114325175)) (lf 1990887) (lf 3293509)) (node (node (lf 10478164998020239958042) (lf 74771756957704) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8560262142083443769540) (lf 1107993268392116292) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 139104396091597) (lf 3441021)) (node (node (lf 6789194545579406164104) (lf 129749620441100) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 133055538430163) (lf 136905775440087) (lf 9297978754052024352796)) (node (node (lf 11437512784544570728486) (lf 1044926379994693658) (lf 11437512784544570728486) (lf 11437512784544570728486)) (lf 138003542139091) (lf 2105597) (lf 9297942731852075089960))) (node (node (node (lf 43433863667727) (lf 9372081014206750490710) (lf 43433863667727) (lf 43433863667727)) (node (lf 1515697) (lf 891820483057057842) (lf 1515697) (lf 1515697)) (lf 15638257831) (lf 3277139)) (node (node (lf 1319069) (lf 1098953083654127624) (lf 1319069) (lf 1319069)) (node (lf 42336231399437) (lf 9002956972751445442630) (lf 42336231399437) (lf 42336231399437)) (lf 1153054011597586608) (lf 8043492064049366286352)) (node (node (lf 15906250925) (lf 134148203429902) (lf 15906250925) (lf 15906250925)) (lf 14564368581) (lf 9445854497302006923448) (lf 9150566931048665137180)) (node (node (lf 12416639157) (lf 891820483057057818) (lf 12416639157) (lf 12416639157)) (lf 16980353237) (lf 3244303) (lf 9371873823335123632168))) (node (node (node (lf 12080873624) (lf 115454224113690) (lf 12080873624) (lf 12080873624)) (node (lf 47834058006599) (lf 115454224449586) (lf 47834058006599) (lf 47834058006599)) (lf 136904835915945) (lf 3195235)) (node (node (lf 1368103) (lf 1744945164) (lf 1368103) (lf 1368103)) (node (lf 13960339654) (lf 1108019656671526986) (lf 13960339654) (lf 13960339654)) (lf 16846332147) (lf 9298086833846011674640)) (node (node (lf 3288670225) (lf 108856617779214) (lf 3288670225) (lf 3288670225)) (lf 135804116164807) (lf 9372081034555501134010) (lf 8043564129339985739806)) (node (node (lf 4094124061) (lf 1126008766681628698) (lf 4094124061) (lf 4094124061)) (lf 14967038159) (lf 3260709) (lf 9298122878036193493036))) (node (node (node (lf 10330573028833030774792) (lf 1044943976006484038) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 57729259986953) (lf 1108013059601662002) (lf 57729259986953) (lf 57729259986953)) (lf 2056427) (lf 3539313)) (node (node (lf 57727112241161) (lf 91262820859916) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027432081) (lf 9224480052113669275756) (lf 14027432081) (lf 14027432081)) (lf 139104664330421) (lf 7600770212876601507868)) (node (node (lf 7717953587) (lf 1126034055449444366) (lf 7717953587) (lf 7717953587)) (lf 14564384981) (lf 9445872513899808129212) (lf 7896161313535881281566)) (node (node (lf 4228341815) (lf 1126027458379579418) (lf 4228341815) (lf 4228341815)) (lf 1827033) (lf 3473717) (lf 9150485879449511854132)))) (node (node (node (node (lf 92369178460297) (lf 9298122893429356281928) (lf 92369178460297) (lf 92369178460297)) (node (lf 9371806279240076607646) (lf 9076897052742051069988) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 16443580645) (lf 3227975)) (node (node (lf 34636696870927) (lf 9127018504) (lf 34636696870927) (lf 34636696870927)) (node (lf 8560262142083443769480) (lf 9224317900536851087428) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 139104127393965) (lf 3359103)) (node (node (lf 8560118009301034123400) (lf 1126015363751493644) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 64327403610181) (lf 140204310323383) (lf 9297996768450533867548)) (node (node (lf 135802505322663) (lf 1107976775717404698) (lf 135802505322663) (lf 135802505322663)) (lf 137453719216338) (lf 3350935) (lf 8855256902879259574312))) (node (node (node (lf 9346855575561) (lf 882794046778015752) (lf 9346855575561) (lf 9346855575561)) (node (lf 1613893) (lf 1062957271447273522) (lf 1613893) (lf 1613893)) (lf 1108013067185733798) (lf 3490133)) (node (node (lf 1315079681447624741) (lf 9224263824355973709832) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 130306155323589) (lf 135253218738246) (lf 130306155323589) (lf 130306155323589)) (lf 1990771) (lf 9150341744470226436112)) (node (node (lf 130304812884133) (lf 107756703334414) (lf 130304812884133) (lf 130304812884133)) (lf 9003002018649834406084) (lf 69827377979483) (lf 9372080982320913285148)) (node (node (lf 12416622761) (lf 1062957271447273498) (lf 12416622761) (lf 12416622761)) (lf 1826911) (lf 3490065) (lf 9371900844932887904296))) (node (node (node (lf 12282224793) (lf 1318938) (lf 12282224793) (lf 12282224793)) (node (lf 179226167328839) (lf 134148203823154) (lf 179226167328839) (lf 179226167328839)) (lf 132506789159081) (lf 3342691)) (node (node (lf 161631833538599) (lf 90162369609740) (lf 161631833538599) (lf 161631833538599)) (node (lf 5436465229) (lf 9224435001823744327762) (lf 5436465229) (lf 5436465229)) (lf 16846315731) (lf 9298239956233342550032)) (node (node (lf 11879702697) (lf 1107994367903711246) (lf 11879702697) (lf 11879702697)) (lf 16577716439) (lf 68727732084845) (lf 7822239229252087496734)) (node (node (lf 8389107757) (lf 134148203823130) (lf 8389107757) (lf 8389107757)) (lf 14966972575) (lf 3211559) (lf 7600959373956556062766))) (node (node (node (lf 2080612379) (lf 74768535617544) (lf 2080612379) (lf 2080612379)) (node (lf 119310502125765) (lf 1108015258624950322) (lf 119310502125765) (lf 119310502125765)) (lf 68726792478797) (lf 3342709)) (node (node (lf 97318121824421) (lf 115454224252940) (lf 97318121824421) (lf 97318121824421)) (lf 8855378520966094717072) (lf 9150688575524852891828) (lf 9297870667660967264284)) (node (node (lf 64324987412517) (lf 891802890870751258) (lf 64324987412517) (lf 64324987412517)) (lf 14564368585) (lf 14093889002893308837950) (lf 9298122870339612098590)) (node (node (lf 4228309039) (lf 1126029657402867738) (lf 4228309039) (lf 4228309039)) (lf 1810641) (lf 3350935) (lf 9371873831031705026614)))) (node (node (node (node (lf 24740957921293) (lf 9371909873022863589454) (lf 24740957921293) (lf 24740957921293)) (node (lf 96718788214909369626001440) (lf 1107976775717503014) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 15906676933) (lf 3539273)) (node (node (lf 14966841503) (lf 8707610875103090622472) (lf 14966841503) (lf 14966841503)) (node (lf 1486246156383649867) (lf 9224471022924181962820) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 9298240007368015970476) (lf 3473791)) (node (node (lf 1925293) (lf 16509747212) (lf 1925293) (lf 1925293)) (lf 12544308438262509879364) (lf 9372058511608756486326) (lf 7822347314543632957468)) (node (node (lf 3825655861) (lf 4966465562) (lf 3825655861) (lf 3825655861)) (lf 6241820701) (lf 3547567) (lf 7600959370658021179432))) (node (node (node (lf 114359947894920) (lf 10805641224) (lf 114359947894920) (lf 114359947894920)) (node (lf 178126521434181) (lf 108856617779250) (lf 178126521434181) (lf 178126521434181)) (lf 62129453998121) (lf 3318163)) (node (node (lf 99517413531813) (lf 1107960283043282952) (lf 99517413531813) (lf 99517413531813)) (node (lf 129757137731789) (lf 1062964968028782666) (lf 129757137731789) (lf 129757137731789)) (lf 7852679219) (lf 8043618164838932889616)) (node (node (lf 12819226791) (lf 127550328553486) (lf 12819226791) (lf 12819226791)) (lf 12618104422856315822150) (lf 69827243499579) (lf 7822176178857304195102)) (node (node (lf 16711622825) (lf 1126007667169984538) (lf 16711622825) (lf 16711622825)) (lf 6376054815) (lf 3490073) (lf 9371909852132142661672))) (node (node (node (lf 12215107736) (lf 882796797234806822) (lf 12215107736) (lf 12215107736)) (node (lf 126457663258823) (lf 1062964968028782642) (lf 126457663258823) (lf 126457663258823)) (lf 8855486620552901755048) (lf 3178861)) (node (node (lf 100067236446375) (lf 108856348983308) (lf 100067236446375) (lf 100067236446375)) (node (lf 7583965257) (lf 9076897078030818508882) (lf 7583965257) (lf 7583965257)) (lf 13724936103172250681396) (lf 9297915701458217795608)) (node (node (lf 11879686289) (lf 137447141359630) (lf 11879686289) (lf 11879686289)) (lf 5973401685) (lf 114852675792886373586534460) (lf 9297996769550045495326)) (node (node (lf 16980091067) (lf 14093533210) (lf 16980091067) (lf 16980091067)) (lf 778273) (lf 3326247) (lf 9371873826633658515502))) (node (node (node (lf 6107144219) (lf 74770146246664) (lf 6107144219) (lf 6107144219)) (node (lf 128107668906183) (lf 16778215474) (lf 128107668906183) (lf 128107668906183)) (lf 62129722466349) (lf 3309943)) (node (node (lf 128105521160359) (lf 134148203626508) (lf 128105521160359) (lf 128105521160359)) (lf 7718215763) (lf 69827109511223) (lf 7822176177757792567324)) (node (node (lf 12685058213) (lf 1062939679260966938) (lf 12685058213) (lf 12685058213)) (lf 14564270233) (lf 9445881521099733975230) (lf 9298140884738121613342)) (node (node (lf 8523341871) (lf 1108019656671526938) (lf 8523341871) (lf 8523341871)) (lf 1712289) (lf 3473729) (lf 9371900852629469298742))))))
set_option maxRecDepth 524288 in
private def p18659 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa7a5bfc42701992dee1c0805296e705fc0664b6b84d20952339c67304bd2ce60a48636960b097c132823c8e332c1414f468581ce04ec0704683899e1c62340c1cd0d4112962aa84a5090519ee213824a8ce70b0c14f4671853e099415282468cd70ac414f46638592095a330c4a307d5192e0548b728b1b16345bd406f86d201ba31fc58b16fd15762c3855c8bef162c5b545918b222ce2047c0a7011d15ce2c285728aeb16142ba403b815600ea255c58b095501ae054806a8ab7161c2ad455f8b0e157a2acc5870ab1129e2c584a68b8f192c2e345eb8bee17aa2d6c5f70b59169e2fb85a68b4b18fc2d2462b8cd618aa31ec6810c7918ce34086328be71a042f9465b8cc619ca32cc67b0cc116ae33d85aa8cab1a1432d45a38d0a168a323c6830ce119163418658880b195420243eb8c8e0faa321c64507d5180632183ea843f180410f45ff8bfe087a04dc0a5013500e60558038813b029404e42df85be2e1a2c7c58d170913be2c784ee967f164459f415f8166057a5a4c0b317011a362c5868c968f02bc5a44b45815a2d1a598c1b716891d8e17587628b2706dc598403f816600fa01ec0b3007901060598040812b02bc04a44b38b2612ca258c593096112be2c984ae8ae3163c2b845318b2214c22c1c58d0b0514be2c8852e8a5b1644296452b8b2214aa050c0ad014116062c685808aff16342bf456f8b1e15ba2b6c58f0ad915ae2c7856a8ad3163c2b4460583ce17b22f0c6810bc1180e10f86050c052b8e07680d485a70b4c5d38a8509962b8a5d3c4c709922992169c4c3098a130453342cf85a60fc41674ba5855a08f2326c64d08092e8e1c28b0e97432d5c12a4b9f8c460a8a5accb5904a52e765ab823c8a2b017c28a80609737099c5ccc315047d08ee133823a816f05dc05b45b18bee16c25cbc5230a0d2c6e07780d48cfb198c33e4b11855a2c422e5c4051636172a5cac60704812e4e1c68b0e972311a41c682a2971f186412b46538ca610125c6cb1501a9195e32b84048c9f193c2024b8b84ce08f257fc40515fe094a5c4c6490d8501be05381a900dd2e1e2c58151087e12aa0afc15f00812e161e58582852b0f441ad429385260fec14a4b8385d60e9c20044a98b1612a25c0c2f300812dfe0a484a689df13bc1d7856c96fb163c0dd84e70a5915760ec855c96f710541ec82150b061604269842b16552d8620c8b6096f3107c123464186e20f3c172840087430fac320809c812302ac01083a101212dde05381d5003e02425bac4d1065a0c3a5b9c1ad06da16d61f585b500d5177e2ef80d496e319b42dbc64b0b6d01b6054806c96df0cd41244b6d899a105c408c42b08251cce1a880608b87192c2e147198846104a043c8110e661c6404386f890232db43b0807b102117262688afc8b3f167c2e44b6d810201e43c04699884e09222fec21f00da17f42ddc6810b7518de2fe821e8b3302a42cc459d8b3a18da2fac59f0be917c634c85f08b7f192c2df4b6b829212aa320c5c50c8116d62dd86810c89166e2cd85b48ccb19942e2c6990b892da620f824a8cf31a1433c4b67884a13ca5b2c07100c92d465a8823e96c710940654b5d866a2d725b0c28b048d2d7e1208b2596a202ea2dcc59f0b712bee57f84048cd3109459244fb880a2bec14f44a38b3619a224fc4a30812127a27ac4fb081613d22f1c59f0bc52d76211824a8b3300ec2d985990b7601b25adc25516b308fc5abcb030c251a360a982e109551a2e346868a96ab18445a9c5d301792c8e59180d496a31744307c63f0c1d2d3e05f8110969b08f4303c4050c0e2c6e341864c961b0abc58645a18d0616822efc5df163609525a5c35104c50f562c683d508012d261d58094968f081c0504b4582ba02fc0874b438832092a3ebc3eb0ae605e4320479b815e077410182348d2f1a5c1c947898836032a3a6c4cf082509de1e4874d04ed1d8e12183ad057512d62c984b48e9b0e941d3824a8bf717ec10f427785ca09dc200469786160c3426b83948c931924016802b0e9919263b180290fad067e0cf821e84ef09dc16645f98f3607fc3c445e58d1a17920b4c1ef02d117b605783b5012907362ce864907d5067e2fc81798d321a5a0b4c1cd033e05a410f85ed02f12d0610f85ed8bda1a342fd4b3f86fa14ba59ec41904912cee23584a0967311642984b3788d6127259ac4d308252cce2378412966302fc0f08184965f10bc2094b2d882a104a595c46b08252ca60be80f90195175e20285d701a516be2d786168bb317642d7c67b0b5d284e2168a128aef16142bb4b2786560c3a343c67b0d0d18ee34c863a8c5b199434c862c8cbf1a0c32f4b258306033230cc63f0c312c8e43385d4964301c40284b1f8c46094a2cbc5970bbd2c762ef82571637165c30d4b1986a2019a58bc2c908ce2c3e58784048c4b19ec31245d38b2e174a317c6630c5d2c5620285d78bae1a143274b1381da02ea08ec11d0199219e34185ca90b3216402188668b531a0c2d44b1188ce16562ca82a095f72bec31245e98cc617a2587c6550c4e0a8a586c2a1160b2c1411e46278c7e189a2cac627080a165432a4b0b84ae188e30a862296130ab4583c2a104822c163108b038d06181a580c2ad04812bfe32786158d0a1852328c65108092bf61a8831095f719ec3284af98d0a175a57bc4330a35) (ReplayFast.packedGroup 6 0xfcc113854516da160a379c0ad015e190e04186f2867b190c31e833c80f714cc1f982270b0201ea36dc72f00f21df236cc07907461dfa29fc0ad015e02c436d80790db112d61ff823308aa12d203dc0ad015e021c1fc822d0a6615bc29b807b015a1d7405780770e2914de05680af0a7e14e438b407b815a02bc29b807b0ebd285e26284bf142d1bb61728cb48d4b029c05580a50d4a004c3764bb384ce2eca172c26105ca098a23cc47909c531462668c5099d3134c235855299cf11ac26785610aa133961d382be99c719542e64ce184f6098266fc31300a90a6e11e829b04a5337619183450615336e09480b88e6702b4058873299b314942794bd78aae12ec5eb4cd780d616ec31b4cd583b2156a669c4170a4a118241cc27104ce20e2668c1b7035e038a667c2710a4608fc65f84448b830e941e385c0999b0a0412f415f802e006c179815e9997006c00b837105e61002664c15305c212a2663c02903fa0272662c1b102ae036408b4cc3840e02841a683cd06210dde1bb836f04c133061f683f705a104de09b8135046913be0f284ee997f183c32e42e785e20b9c2594c77886a31dc13183710531117e217845e997b0dcc2954cbb8b42003a65cc19501c90b0621380ca837332dc0dc81b30582032a65bc0171692316265ac29904c132ce4a18cb194aa0b2452343d9842a0f640504caf875215ba656c0e1080e0322655c13f0469300607e841b0192046c6004c9188363242654c41b194f10ac38e457f8796152c2bf4ca586fa0de434c4b25878e2c92651c2af047912860998421094132861e98c2c993f31242ad4c9d819a06dc0644c9b820e032a64cc2710479325e01b800e85e30bc42594c95948609a451a43ad875a1002649c35900c9324607e80c898e7108423681310456088409180cd019205040f280fd18e50b0620380e2857b0b041fb82bc991f146c28f83730a613236134823c991710d40724c8998f21112643c10101c12c961b88b24990b11b4209405d87ae0b3c168843505ca01741304c8381fa10bc230425984b20b32640c0b3016203ec00b4c438862310a63fc669066d31f624d849d03ca0ecc2b64c7b84ce110c1298c798c32197263bc43504bd31d6206840718e7128424d8c7185da12ca637caf90c2a095428080d498db0dcc2974c6b86a613541864591837e16425f9c5e50255125e0f484970add2d161e98b4497ab0e042984b2d874e0eb4187485988d62cb20aac85902a92e0e42c8bf296a721645ea4b2590b22e0a320c8590c8109de42c82768f3721643cd440190b2100211ac8590469201e32384de8e2f1cc43bf407b80f61c5a33bc4e316a619da3ebcb25047d1d2e1e282010fad1d2626b8b328e3b134c59946e98e3a1dac03c880681031ba43a580810e91170618483928b37166c2e04c69870e1652407c4c108091cc640780790e61319e23384fa98cb172c05d4c63855e13ea5ebcbd7090d318621f80b898bf03ac2ef47618a6e1d8262ec32d06190a7e164829e98b70a9414f4c5981f6006a323c6470c99315e07680d298ab03ec0644c5389721012628c41d0825313e1338afe8a0b148c2824b5596aa08f2626c61904a52e5e25c8b96989710842094c498d161802623c607047d2fe65fc8444988b0ce42834c4386b2098a620cb2301712c7e327865508890a7e58f829e987f169c30d469f89461a7a61ec0fb01c116ce01c81ad06da16cc2dd806c98770a9427d4c398116013a5cec267173930de5ab8252973b2e741294c35808200fc0b1801a986702540f1805298630ec40ee8094985f0e941ca415b82b612c2616c211014111062918440985726cc0218a32985300b401c467b865619ea613c18b01a9309602189b898470ce4610c3130619307e1c28b7497c30ab45f04bdd855a2f720aac1e102aa08d25f6c5530a9e0ea45f64c1d8a46111260dc52309bd306632884050c4a18643384c17808a305602389a6980310bc6004c13924a09a443e4c11926e09a443f4c0f80e2014a606c9df1817010c5304c09830e035249ec929008624f2603c2c9053d3016134889298070cec12a42e785ce097a600c0fd01c1067e0cf857497ff01144dc4bfd81aa062c4d34bfb85de057a5fcc265067209825fbc28b16792c161568b0497e70d445a5826105ca2fca5fac313061d2fce1308bcd04fe2f525f8c35117692fbe2a8854f041e163a0efc5530a9a077c2b84bed83ca15c25f5c1b50a5919c6164867104a52fa61568be78ca21014312860f17c30a841c28be097cb0cac59e4be3867209525f0c30f17bf0c4c1204b0597621014161860f16092f7614f82c316952f6e1a8826097b30c9c187467384ca19ca5e9c33917a52f5e32f864c97ab0e3c1c8840097a70e145e64bd18aa215c41108582979f0ca41864bcd89ae0c4217ec651080a189430782fc81ff10bc07f4b8f880a0b245c740ff81fe06440714bcb8c3209525e4c4cf178f105c2094bc5808a2f0e023899c8b5b16b43084bc18586099438c4bbf81d602e25dec2e3048d2ed62168bb497770e141514bb984ca0c4c59e4bb78316035a5dac27904c12ece57d825497630ab427d4ba58c0e2e925d7c41908252eb6133825485fb090417e82a08d03141c282858503f61a042ba4bab80e2006a5d4c26f04a92e9e138888c970f03ec0634b858a4613825c0c2c91616)) (q (ReplayFast.packedGroup 6 0x250a1a3c33917460c4213fc27f068e09822aec18b172d150e1a28323061914fe1a2830c8a7b08fc5ab8c028a6f0e94200451785020982289c047127514361ac82608a170d3c18644e78c32183c14d44e58176137422244b581da05dc05d4481891e129a23cc17708ef120423b82410c2218342e9865b08f202f223bc47b08ee19da240c6530cae2e5432d85d309c6120405e44a788ce0ab45ca449782ee124224ac267188d124e249846908ca256a249c95f08ce25a2248c0ed04ce1f5a247c31318d512360228922891309a407587d688ab03ec65b407980f2048a1ccc58b08a90e5e2338bb086db10b45c141b981f606e21b2c4b918350ba625c8b8485bb13445e742b588da150a10fc2e1096903d621580f4813310ac04c42198746335208ac42316dd044e08a822f022507d620d8c8283e30e8c2ae41ef885a33320e7c1c117a90716104857e834f0ecc24b4149884e091a095c267014731bc2224091870a0ce4188408f84e208fa044c0e301ca03e407b8caa80830ba4020408783d20ebc2b7408587360ad2040c39907da0e5a03cc07116ca2d1402f406f8866066c0724021829212a200ec3cb0b01002642b80090112002442b807f10ae002405680af010a1baa004c0af00121c5442b80ad0c85002642b806f08e202b42c8853f00f2023c010800904320714676853d06da02042b886d90aba1a3c2dd806d10ae164403c80ad01661abc29f808f0042002410c806f08e2071404086d90ae21574349875f0eca1a4425181f10e9e07bc3ac800100061d0c662843908ae1a3400e408190ae164429f8079011e008400480ad015e07d404381f10e9e07bc3ac80b30d5e073c0378471012200740518081092a0fcc11385810b06145c38e40a385c2007c09585e70bca16dc333803b095600040018439198a1d0a048c3f307fe08cc113848d096616046538582804302cc05688570b2201e4357806f0b16161c00e877f091e1dac0108832811f02cc05688570b2201e4357806f07e602bc113814d02a6020400e84890922023c2c0858309a61542047c0b3015a215c2c880790d5e054c00e806f015e053404084930ed6124436c8571039e11c4047855d0d26170c0484009815a215c2c88079039e14fc05180af045a0fe400483dd07c20d941b4836d06d61dd43b8853d0eca142c67780870c061df4299853709ca15b2004c0ad10ae164403c853f00de11c4057821f034606b40d387590a7a1d4c286808705ba15c436c85370aba1a4c3448179094e0ef43ba8513001232d400e44a7816602b442b859100f21abc05181cd05c215cc00e84fd00110b7603783fd045a0fe45be84e719d215b210fc0b3015a215c2c880790d5e073c29f80a30bfe17ec10f84a30ebe0b742fe88570b2201e405687430eca01bc23883ff0466129c00e845709650b7605980ad10ae164403c86af039e01bc23880af05ba0b84374801d0926020400f8bf28abf0e8c2af459190ae02b403b875c88ab0b84330868c803b02b4057872d00f21dea004c85707fa08c4297853f016602c422a8453003a164441f800300121b122c8c0ad015e1c0403c87428a7b215c29e880c8ae3215c05680af0e2d150e09981228a7b02b405786da8a7310cc20944ed8a862eba275c4d506a60c4225ac153094d11f619481d389a20c3a0d4c59b007504e608580c881eb105c292845a8133105c292845c812f11945eb408f811e14f429c8780811f1d843ae408d843e01ee2e1808e80df215c03d808900dd01ee03780ad015e01ec03f86ea80f70214037c6f307fe08cc07a80b10de61b84037880d06da06b409c80af0e2a02cc35f80ad0eba08c4051822d07f208cc0a982e100f61cc42b78571099e025c04c81d303aa02343f687cb0b3213b400080030f3a02fc5988119085e2cca04bc0b10dc202cc35f80ad0eba02bc100809703fa07e404385b30faa1fc43978001000633143ce409982a6335a03dc15306da06b40ec807b0132335a03dc3a305c2192a037c1390de602c437080af0e2a02cc35f80ad0eba01ec1fe8231014608b41fc8ceb00de06a40d181a70f3a1fc43f684b50a1a202c04382e1078a11f42b8852d0b221cc427e880507460dac3a5447d81621b840578715015a1d7405184db09d6139c4048731073e0da464f41398de60ffc119858b01eb12c4405406f8de633dc6758cf101621b84057871501661afc056875d00f60ff411880a3045a0fe4119821f0bf618dc2df875f0d1617844028cf50f3a000c037880919e615c429887310872114c1d1855d01ea202c05a847d02721f2a67ac6f319ee33ac678807b19e933de056875d015e08040fc80870a1a1fc2675c0af0de61c54056875d045a0fe40e981d90fda33ac3984cf581621b84057871501661afc056875d07fa028c10f85fb0b7e1a2c3af88050b2233cc404836900d51d7e2df836b0ebd33ce26d84e50e620e8c2ad4cf181661afc0a781530f3a12d44054cef87fa02b40d481a70e861d4c27585908efb0ff411880ad0d461a542b984fd0a5a136c272877c8a170fcc113850b0b0533b605680af03de07d43ac850d010d17f60d485fc99d7139c2b84cb5815a01e405986af039e0ff41188b7d0a5e2fac36c877f0872136c2ad869109463322286c3f3044e14342c1477d8ab61dfa3afc00500d91bce03e86f28bfb000c0a785fc8e5f) (ReplayFast.packedGroup 6 0x241ea43ff8012100211ac00904690ff6038857e87f30024203826307920b9418685c30a6d0fce203819b01c6147422881bf09d20de42984135826a0594192425b801209ec1a8825d04c2101c207825b04922bf459682e306422d8a12dc40704b6091a184c46508090b3620f8248846712ec2a04231883a2cea116c1330bdd089e2188a0883eb119c335411988ce25a2059c2af0c4502c607580ba8013002443240af8f1e1eb4017874680131ae4399887100120c2435c40ad88de04845f740098d7208c4056822d044e02c400481cb179a0d4c05780b3033a017a059c6b9179a0d4c26b846f07e60fe4113842f166621645e485830c5502be35c80af0e660ff405983ff01620a3c00c86b90e6602bc28383ff07fa0a3c1168009044e072c5e6835309ae0c3c18983390d3e0fcc056823301621ab4166883d00be061c09086491076046442481f50c1120f635c8227045a00240e584d7179a0d4c39983f307fe0b340578507061e0c4c19c82550c26186c5818597107604ec11f886d176e217a356c6b90e6602bc28383ff07fa0a3c113822d0012072c5e6835307e60b3435684369077141c1ff83fd051e192411f88448d5b02b4058805f01ba192435640af8d7202bc058832b00a1188e16486630c460a7241cc32b18d520de2d2800e8bb300cc2ec80d2906b11ac62846b9808e21d22efc0e704ca177a34fc69f098a010c42e469f897e1a7c635832d0086216a34fc4cb10e9141e35c869f10d107d664086150cf2141c2908837106a0954132826f03ea211a41bcc810cc6095441d826504de07d443946b98d3e21ac1378836861302b405780b100c20c2402846ad8086210a324c0b3015a192234fc839107a09a443746498c921a7c35c802f0d591a7e05980ad171118fe03a833100a10cbe1978333080115d60df856b82ba045a27ccca50a5d12a61bc8b7a87d30abc58341d38ad632bc0e9856e86f70dd41bd830c81fb03f43c440c1817e030427c4139883604e21efc20d00c908760f2856c84370fa410e821b07be12a434f85748bdf1084064447f89a213e2192c42701910b6e0968103820603220e9c32503a506960768267173a31ec23f825316b20b6c309861b10ce19142cb80bb088a035406981d1034a13740b5817b0bde128c31f447f973a11fc63d45e7835e179a60dc5a50c1e004411f806917e70c4c029415f80e2057a5f0c04f00a60ec404a46a3885a104a2fac46f0aa50176167805d07ae30b4645452b869a0c42250c46d094104f607b813c893b17d4351413d825a04f465643af89a20c342118b2486fb0df429541e9893a12640f483af0ad92c96592824897af0abc1504bd5835e06d42794b2584962c941874b63879210021d6c249048e0dbc1d6480983062d8a3b5c26918bd0e6605583988e5f20243b546eb8e5e1baa0dcc22f0371141625c8504973f105c5cf4b7d882e2df236cc4cb0db1008616c802084ff10b413f4517885a145a286c4310a192f3e2338be08a9b15842a6474d883a1d325d8c27101e2325a5d7c1330cd12e960ba806900a52e8e217810101c52e7e2668cd89677158459d4b3588562cd25c2c26701da177a5c1c36f0a3912c6230816509612df6266852509e1150623285408a73133429c4b6f88d227f25a2c46914fd2cc6207856119ce153c63a82250b1d085610a85829613133c59947ed8ac21fb46734ae18ac213e2532c8d7165208d250fc0e701a928262368c5092d32b142348aea92bf0a04448495b98fa0332482ca0309861dfa46bc13116e5167e26688d68aef15dc04e859f0d45235e29284f690af0b0c621483f8a4a1462419c38d0541203629280cd101713dc043c08709e509f613e84b0901313142648af2900b251c25d89448fe333440aa47ed8a9a1f5610485828f9713e4278879d837631b23c0c26504b91dfe4f184c113c91df653284b914c51dee51084c1143d1dd64d58771898226b23b5ca7d098229fa3b2c46716111d862618a588ebf102c20383590a391216159812909091d7615684670ce51d662338a248ce7183c313867304791d4e4e3841d13951d0e3a18423083e27ca3a7c1b50a611d2e1648b9f0cc518ae205840903bd0fae31583ea8e8726ec20e89b68e6318cc18d472d93ae105c4e946f38e5a1084379472f884a108c4ba472d92ea107c4bf45ad8b5a009a38ec71d083a1054536471d94d2105c53a47178846107448247158e2a105420b89f28e2b27ac20e89e68e0323b421388f08de7109c4db46eb9306109c4dd46e991ba109c46b46db946a109c504466f8db61932020c1630081178e00b8b49003503ce07985e30cdd1b861598b8a8db72c0c5c546d9897e132457046af84d21aba362c10702fa031a35fc4cb097a29b2357cc371919046607080e503620462272c0f109c919de1348252890b1014328864d0c1e1964433823d18c21212330c26710ce2c0c32280b9171611fc221464b879230ba321c18503c6014231bc0bd08f632322ffc04712c515062ab85408bfb0e1458845fb81da319217bc2cf05ed179e10182348bcb080c2f245c38816101c2e145e5840a322a2f0c3f7198231da2e1c34106ee0c320abc07100e6016c07180e502ae04622dfc46704d22e922dbc38d0b2916ce021892c8b37102c18645998336038a2b4c3a90ad116461a9851c8aff040400d45718086))) (q (q (ReplayFast.packedGroup 6 0x2fd23b5c89513ea1bce0c5876a8c6f0e145888637111d1bae2da826b05be010c4ca8991110e262c25f81770c6d172e1598b948a6b102c1888345082a09ac02185350b9625fc3b289788b97102c186831304d60b7c02185cb0d0326544c884bf08f1172e2da826b05be010c2e5817502de05dc4f989cb16a62264202826901d6306a2e5c40b061a0c4c2da826b05be010c24489cb0b96271a244c489112a17f644c85cb897e11da1a2c5b504d60b7c205804313d625f44c789c502ee0d14188830d06261224449853580e211ce3358365879a0f7a1a2c5b50086271416f89eb02ee09ac11b8339068a0d4c4f6818b0ed6224c038828f01ce2c5a135c2df0816101c023804304d60d9420c842713d625f44ed817706560c34635826d13da224c1d5898f088303ac59c43ab82ae014c0288cd116a10d9613582df008626ec4da84bf082a106c4db8975075605dc2e580bd02522372135c2df008e010c21c826b0de61bac23884bf054216d41b28429135e0eac202864f0c3219e4220833906a609544de826504de2e5c445818b00e231644c444418086011c13586eb097e1bcc15083650b6a26bc2058311070a17f21d5c46713610d962da84bf00860b7c2058427065625dc186826d0672221413782550c2a193c2338978854326cc213897a84d7010c02382df05421d0c25f817704d626cc20f89dc84d71d0c2da826b135e0d94035888a86cb16d405a8439081601c4136831306460a3c07380bb0b9a173c57c865b05d213844de852107e616446048988851f006c00b82f3051d09b6038830f061a014c028834d03c60eac0c281b709d109ae2da840b083e11cc42989c701760cac2e685cf10ce0c3463586150cf2196c326833913ea095412b850505d20d94291826d04d60f041ce85350d010a8605a8043008e0b7c21c840b08e210a422089e1164e0cac2da8385061a31ac4e5833913fe13145a984050c32189c12a8265048a0a9415089d696a7119c4eb444188720b7c05a84710852010c02384bf02ee277c23980bb0882219c326846710722762239c0b50872102c20380e701e203b423980e303220cac18681570c87190c0294b5183c60612239c887164e0cac038805300a2078c5a34441817617342e788670caa196c326844108e60d9259ec5b513160fcc4e64b3b81da2ce60c58b168ecb102c188830d070a0c4c3b2463784d22dac54f86130ba2101458186368a77148c591450189c2138c280853b02e52cb626484bf15a12c962348af295eb132425f8af4964709c407880bb19c61112551c46708160d4c5518c6a8b23102c2038590962f2c8c05d4aa3855a0c4c1888aa1870a2c1a54fc40b0c32183c12a8a658672308411f4a2785922e72502c3850b29274e115822f030916f623382ad0cdd0d8e156829e843f0d640cd8065039e14720d6c2b302522d52035c0f104de02ec2e686150b46195412a8011001e110c2228363035a01ac10f84a30b792386202861908162c3c048825687e7102c1a983f318d5199626484bf153d16d61a881a88aef191c27043c58992131455042df8aee16d41e282df0846010c1a8835316ea26bc4de8385098a17f64d88b17124915de33285b5078a0b7c19c80430aee0ab44e8835106a627345ba84c50bf915de1e282df06a219942da8339008627042bb88e093a3099c5d08b8a933f119c2058be8920b10145818627179d199620b8423008626d42da83c505be105c0218b7506a60e144f684c51622274a316cc3300a116d620e804313e10f161e2841d008e2b522bbc26717421b821e2c043008e238c0238043084626cc15982df0672101c1e289d112522e044e183590ce6278c262840487f3034c016800e878b119c560436b808e010c4e842df90de072e023804313bd06a620583f90621063e0ed82030395007e5bb801f035103ce0d080d1031d02a6054839f0b69001e16f8007087e03ca165c3c5005e15da087c1bd021d0086010802f03fa19920fcc2d9004218b4165406d83f20f0c04e4005800a068c1b5806c90eb0f24168403999922dc401c487388062e02438c1c9046921be2688c5c8abf07642af486d814e0e8c62481f085e3059422b82f090d7114c59f4869850e2cf2398c35106150e861e183a08a5b0e040e0852c85c3162c59c403985c200e22adc55b0e621a3a1a5c4d506960c42432c1db040a08d242fc2af173921762638c688bdf131c2f7485b808e01144cf4537841614da424c047008a26a2423c0bb047e05d45f9484589862bec60143af86520eba332c6650139210e51380f1140920f64518267114920ee64a87f184de09c4517477f96a202f2399c04715450f7e1ef80a086670ccc12546b9855a12f45ca407b80f61a4a140c2810a1900e60a9803880130cac00446ad80e2013c0f38be086430f241d2832107fe09dc5de469f885a2d2c1a8836d0c9119ae0388060848f0b8c14182468c970f3c12382e307591926186864b0621190626b88588c572414263877e8c4708a40db8be08bdf0e1c58745e79366170e023899a8aff2c3c19c838506150026004830c8a8303bc667400980122c9229bc0090fe10eb600483ac865f002419743af80120eba298c0090bcd141e0048a64811300240444137801204da274c00919950556004815486db00241b6445180122d4a200c0090c8109de004827687ab) (ReplayFast.packedGroup 6 0x17a23dc59b049111e623485ee88ef3384325825e88e711a416485ee866f0ec419b445d911e0ab444a43fd881e102c07180cb01c20374064430989760c221d6c38d16210e961e3839486c7119c1b1437984ce300a1b2c10501910d161648c3b04950c9e186826305ca0f241d2837707fd0c660ed8530862f0f2417183fe84fb10b4230827d08b90bd61e783ac85bf106c597429986f22e0a147c42b107d09ae1648252836b06d4288844d167d090e1598c8c83e712e42918b1e83ab11a42db40dd81ba14da0d7c18b163506b626284bf15bd05c60de811682df05c40b78b1682d703b40abc64f0c9a2be443386eb01a9002e01b800a821b0abc38c40ff848618b205bc053035e190a056c2610cd6018403a82988097010c02389df00862754025826b05be010c55181ab133d023629a853f064614d202dc0431325015e0c38a1e8097010c2058409080e012c62589f08097102c16f810d039609ac11b804b0852023402b80ff0b6a101c02180ad0672055c11f83130c8601a402d80e301ce02dc4e3889504aa30fc00840b7821a101c20582df039609ac11b804b0852023405680ff00ae0ce40ab823f0626190c02d80e301ce01a411e804307e606ac2da82ad138209543098619080a16844338b5308f6004405b8884815b043402182df03960fcc0d5805704d6102c1868313047e183c056876502d506ae26284bf13fd05ae13582df008610145a9847912f102b602b826b0396102c1868313047e183432d86110bd6055c307804b021a0fcc16f8407008625fc4f989f5097e05dc3eb84e3080a039c2aa850101c6038405689f682af015c02581cb0b6a09ac16f804302ae272c4bb89c702ee06b446f41578c12185402b8254811b01c41368101002e006c191832705e6052c1a683fe80af0b7c1358237009610a4086826507fa072c2058157061a0c4c02585b504d60b7c0218057011a05ac13581cb0eca16d402189c082af012c0e585b504d60b7c205804302ae0c3c136838500ae06ac4e584bf162227020d5c04305be09ac0e585b50816055c136808d0096015c187833904d2221444c84bf0c6d055e16f810d04d608dc0258429039609942da840700860c4c0ab80e300b6006c02b81ab1396270425f899e835709ac0218269112d055e073810100ae02340ab816b84d217f4442415792ee2d7c15988de811b023413489cb02ee25da046c88502ee226202bc9c704d22252025c0431302012c16f804302ee27e2025c41508e2072c2da826b05be102c021804b13061d4c38a826700ae01ac44c404b882a04340e583f30b6a09ac2058407008612fc025897d12ee26141338523153e197433a867f088a1384073831301c60c340c38c44809712fc20a81cb0b6a09ac16f840b0086012c132808d00e209b400d801906260c8c19380e716be02ec15285cf0cb6138c2aa814b069a0ffc17a849f0b261ab20a5c07108e60c42046c08d04ce3012046cba71389012e20a81cb0b6a0434067826b046e0b7c205804300ae0a4c0258b3d138a14ec4464057846e01c4136831306461f5c073828e809712fc20a810d03960fcc13582df0816101c021816b02ae14b41868313009601343eb823f0efe1fbc38580e70c2218340a585890356029c0ea80e30bd6196c0c3805709c605cc3a883a303e602320b5c16b062606161d5830c82d708fc304861504aa0ce4188836500c1043616f8047008605ac4f0897b131a05dc1a28313021a270c18b80bb0b9a168c57c8319112211dc132801100d2061223bc0470086143406a818b13c50616029805103c6061411181af00be01941e980a0863301c4029805103c6061411181af16ca017c1aa80a0862f03b4075848912be276a086c26b008e0b7c021816b13c225ec4c6834506320c5c189817710a2213c086847701da276c20a89dd035a238a23bc26b008e02ec2e685d10c2a2be430780d5031611da244c0e701d62eac448410d84ca043223bc25504a608f41dd82d706790436133826913b62244038801b00a601440868b50868b011c16f804313c205dc25f826b08ee02ec3eb85cd04ca2be406a818b13c614344e18267068911de076834593b6105423b89dc82d709ac11b80430b6a0d1421c849112e225dc1338a9f0bba19d42748313064605ac06a8b1b01ce14d4442416b80860b7c4c184bf030e05ac0c584e109122612274c26b008616d44bb82df04ce2a7c33f898308160c3463583390aba2612248c2df04d608dc1a28439085211c4021840b09d2099c54f85d10cba1244186826d067209543098b03047e1a040768b850dd705ac05d4681932a1394443449184d613a402182df04ce2a7c2ee85d1087216d411b8313064612444ca817700d602ec443859181ce14d6038828e892312440b58ae289d3010c16f85b51396262c25f817701da2cec05d89cd0b9a173c6358af90cb60c4c06a84e1030e12262908590868b1bac29a8353069a0ce41a2841504d60b7c2058043091201c41368313064e13a4073868104d60b7c02186f3017605bc0bb89f3094e1cb2379c0430b9a219c57c80d502e2062c32689f508ce2762375c53506a60d1420a826b05be010c4bf8a17133e25e2244c5b500861bac24489c7111a237c4e680eb0252062c620448984d60b7c021848911321bcc4ff4489808609ac3b582df081612fc0bb84890c6e)) (q (ReplayFast.packedGroup 6 0x29605283db0156199c34585590f5a0f0c3a340ab81560f0c359868d0f5502ae3a285f70e71029605286fd0f3e1acc3d587a70f5a0e8c1b38398814b02ac05287c30f1e00843a340ab8e7e02ac3c640a5814a075c0e2868906ce171439d878b198e1ac204ec02f099e10742b084f108d602742268412813b133c2b0855508d6107427881bb005e10e424c801308e2136c299809d02f20b54177815501a2029405787a90e821e843d887bd07860602057c0af07760efc39e40af833e07ec3d687c30f4a1e3c057824f03f1067e39f878d0f4e02ae01087b2814b029405586aa82ab05e416a802f083a027426785610aaa11ac27881bb16fa117c03184390932004c23884db0a66153c024860503ee067c1de820902aa161c0da85030df61e4c0ed8794836b08bc3db419f8f521efc3d087b10f7a1eec10d83c103030d9c0e24179805e107408a856108d612645be80f3057505563e485030f31054e08a82ba81e711ac26781b4813b00bc2b0846b083a1264267858d061a067a031cbef04060672024c20502a900be2b0841d0aaa133c27881bb005e14bc0e0879d07de012410a8583041e018a024c4cf0aaa10742b084f10376004c235802f0f3a153c0e081e1025e0122017c56108d6107424c85550026078426784f10376080411a857b09d20e9c0178c6b072500be2aa84cf083a158427881bb002611ac29c84990a4e08045a781e1046a15ec2a7860509d20e9c18b820710ca0c640f684fd08e2136c29983b7078e0824118815302f20d7c0c080a7073e03cc04e87870fd620c4017858b05b20e8204ec5850ae61a74350863d0b8e073419f82c505b202743c140f38fea208c3ee8573093a03ca0bcc35f03ae1a240bc85c50be218ec2b981ff0426029404e81c5067e03cc16287de8427161c37c878504261db20ffc5870fee1c44109880282a707840dd823503da136c0a981d70d1205e42e28573103e1de43f3802f0139054e3f28777105e07fc40e400782a6001a118c1e1037608d40f6823103420b2c2b987290fc620b441581d901e617cc05382e085971a6c34e868b0be603cc38381f10fc108c63ff87570fa607fc3f94209841208bc2b9869b0d421a2c2e381d70f321d1c057806d0f5908be3df87c90f5e1f14382835f0b0e084e16c886c84131edc39f878d03fe1e9a100c12f002507ee1af81c483b70d9c43641d7873a15620e2c587073a18043458558836b0fb41d387ec81a3084c0aa400783420344003419f89d20e9c1e68392803f0e9c1e383fe802711ac20e85610936133c2788013088e2162009c231003e13a41d3801308d610742b0849b05da0ffc1e68167099e13c42aa81bb0a5e143c288806683031c8c39b86f70e121c3c0fd82ca802708c400f84e900260be41f783a70725059e235874c803f08c4235841d0ac2126c17684cf09e2155400f83a707960ffc2948527038a104a00fc23108d610742b0849b05da06ec2678ce703b6082411a84ad003e1832009c46b083a133c0098412803f0fbc1174013899e10742b084f108d6126c2238013067208c4176801f07020704284851109d20e9c1ff83cd00cd007e2aa84cf083a1584278846b0936111c11881bb02ce007c2744167874e18b2024c2350632081c031401f8a1214bc1f787ec802711ac20e85610936133c2788555037606040b3835d002613a46738209046a12b42a2852e8027059c1f083dd06ba1554118846b083a158424d82ed099e13c40dd847109b614cc1d383ff07960f341e38013104a1dbc413855908261a2422381790a5e13f4100401385da0d741d383ff078e0f9c1f084db0a660d9c1b480130ab21a3c319831f046e0aea009c1bb102e1f3c372886b0a6a012400980010e56007c36a41678aaa060c0c0823108d610742b0849b05da133c27881bb08e2136c2998373076e0fbc2528237022a0994435845309fa15e429c84e90b9e0f341e38b470d0614d425981b50286059c00b86a507c6067c18e86310b3a05e434985590eee0804417419f8ff2209441387b10f9a07ec0eb81a1033d0f8e1f283e30c862094436872486e708c4235841d0ac2126c17684cf09e218dc1d383ff06e60c341c94643873e0e7439541c588d60714598463788d610742b084cf09e213a4306cce70412160c2a2c509082512961f6823108d610742b0849b05da0aea07acb7d094a03d20cbcbcb101d064e0cb8193046913b62a284ec8bfb13541884055830601522fcc26f189a203a2f7c43501c1091e2d08867160600440348846811709e4123401980e20062013c5a91606009c120808b19bd08be2bc822f0a5d173e0b281108007051c0018c288b6f0f7c030419f8b0a067a1dec3bb077a1eba0e0c381038214ba0fbc5f903f607dc3c841ff83fe0b2a2c4c589108622822c4c0eb01da23122bac4bf02ee201a117c22f0965122e1d9848b0add08061008572853b2c2c14e455d89ae0c322aac4cf083a2b822a6c0ed162d14fe263864c89d3133c235854c8643310c1ac843109aa31ac2da8afd064213a229dc1830cd220242ba84f68a6f1064004414d8972191c174401f829a007a29ac4d3166a104c21882968a63102c280c26714ca2eb2123c41904c2097c123841905e913a61bb869f0dd9138e26b800889c3108c194824884a309a414d825105460ce41c2823f09230c4c185448980e2) (q (ReplayFast.packedGroup 6 0x133c2b284f282a316d41a88b4b0e92192208cc33b0cc503c62338910811f04644b484651599021633085d48083012c47d804b0082101c2058409189623b2020c04b03e2107447f804103e20734042804b083e107421c840b11e2085404788790352054447780ed03fd023e20f88f1042a03c420f88f1011e182457c841d0872102c0a881fb181223ba10ac40b06260c5428588f6808307c420f841d039a02140258901008216d447b404191e223fc18a81f710f2085430780411731085647f88f1062a07dc43c867505d205d417c8214843309945d541ff80e207fc0ba87d700830994020421580e207fa020cbab080e097c020801884271914433827101e213946674201898211a432b41f781e2333a042c1cd0402012c0fb88ff042a084c1028085009623dc133840b080e2e6c30486150caa24042cc819b01ce11142908be30a39085602588f28427012c4798201040a012c0fb826711fe23dc104c3150a79081602581f711fe0814104804b120108260f88415040208dc025840b039a148c4798267153e197422280e701e2023443c420781e209bc6448ba8840b0fcc042c085009623ba042c04b010a23ca0acc07117c102160e6820715c6177430c860f010a14c404281cd040e2b8c2ee8619016a012c0ac820509b610e4205842906560c3419c8257121e0b2446a4085839a081c1008ae30baa191443385dd0c1e165c07681f704ce2e1405d823f088611142c584dd1082245404282fb0cad081e0e6804b11de012c10081f7030e03b447f88f304ce081c2e6860901762e6c11f88f709ba322429842078caa1854205840704ce2eb422283390a4231bc28e891e840b107c47842018402012c47842018096107c47d41ff880e07fa042c6110c36099c129825517160a6c11f83bb05ae02141cd835f07d5028603880190036058c0888223014107fe029804f06ee0cda0fdcc93039e1d7a0fcc2650a1907de20e81f1809623ea0acc717123a107c48340178036005c0ac8b4883db1354188842b00390786195834483b70ce41c2874a83b3131432641a9869e06a20e6c04b0399075e1348b98839b23ec20a88f8838b11a457441b580961c7200fc375003d06b61388c9683470cd402941a18342299c1c68a4e83430e241c58a5a833f12f42638a82832704fc11a41818326022207ac2ad160208f4189826501e9007629280f30a3a083c00e415382ee054a0bcc52317f22e5a051c26f01de1954051416185c60bd41e7825882ab099c11d8c2304a9054e07880ba82a310cc10f414f816a16220a4c46910b9051e3f8883c8117022c5bf403987e200e2009c1d90025050e0ae8b4e825f09ec23b40f3899a0a3a068c4c515e902be26581ac8157105c2cf40a9885e321a053c13d0a0d029629284cd082e13c40f2859e813b14741e8851a81170c945b4814909de0bc424f407b885a022a01fc2f3007d01b6108820b00bd0166258845a80930b24562403987f606641ad402f934e00ae0228a6080430dac52a401384320e8c03d400797fe2a52002cb1515c5000e0098003083a15540f084cf0ac213c40dd8161046a11ac209844709660fec297857b0392153a001c5550026133c20e856109e206ec235847109b614cc24c802f08722df429480f3013a029400284130d4610bc2268063000615442a780ab0b1a03442c783ff17f607b416a8039052a0be4302800700920e7c02c814300420c6c31886350b8a128c0aa8783100201b401586d680430f741b38769103200843ed4059873e029c02c81d903e206842ad868907ba0d9c2e286bd0eaa331c3e840598b0e07640f886910d2a128c3018155028e053c35d4049815207c434486910b8a128c0aa80ae800f054c0bc871b0d521cd438480070e1d00b61e887d48007133c017856116fa11ac01c800309d20f443f640038072133c20e856109e215540dd801303c211ac24c802f0a522df4079809d00922fec209842f00c6113435180a5000a10e423884db0a66007c1e3854b0c0a0b541ad82f9030204bc0a180a9073e00b402c8151063618e431a85b90946055436b87e900061b9a0a8c36906ce1b8a054c81510521ff436980070fc100b605384db073e067c0a880a90cda167418d83670fb600b4364419f8f06206436b87e9106207f401583670b0a0e82097c471074607c4344868f0d22171431984a3025e0554057831b07ba0d9c36387d9198e1d9a057c81b0ee61fec05786d0825f081c09782348303330c26d815302f2050c3548735005a1c220bcc55903ae0f6c393871f0e0e008437841538d121a442e284a302a605560a884aa82a71c8438686f50d4e02be015806c80731584235841d0932133c0178b7d01e602bc1f886970fd900b60168039126a060c07589328287204c3fa87dd0d9e001c41040af899e1584235841d09e200bc5be8413089a12640798152815715441e5854e81530b6425540a5883a113c584409d85c60c5c1ea84e8800b133c20e856109e200bc2948b7d087211ac24c8555002607840dd847109b614cc04e8413085e113403180f30156153c27480490c0a007c16a82ef014a016410382350286001405787b50f921e943cc87030dbe16141b381a30f5a0f0405440af83ae157c37f40058d1e1a442dd84a309561e8c36e86b5000a1e5a055c43908e214cc2c680d107a20ffc16a82ef0c0a) (ReplayFast.packedGroup 6 0x5dc44c815f00f10f9e5e789f087bb0f8c20884d107b90f8e20286270c9a2c0c1e68bcf11cd09460758c27133a16fc4d241c388da105420984d108da1014313864d1606195c2f585d30c9e2be430a83dd04a20f0c0c5817381ae04ec44b80bd02ea0dca05ec173017a070c09281228787267416483c284a303ac613899d059209421eec6570ba6193c57c83dd1246062c497887d01ae05dc09d80bd024a01e21eec0eb184e248a1e8cb4b16320d441eb82e505a10f3e0c58b4b05860f0e63188da8777134464243a382ea306a1bccae313dd04ae32a89a3133a03b4095435b896e054218fc33904ca065a0eccc4706261cc20d2c4b9098228020bcc4c50ee1059e1a8831e80c7018c2f383c900c706941db81a503b2059c4ea83a903f6018c0c383bf02f203b406a85dd0baa1864433837907a105e60c380ed01aa17542ed86450cfa05e4424406380c60d6c1df41a583b2059c0c381a5130a265c4f189ed09ae03b43a480d50bba1864307853102a227320d2c3a302ce07644c081a507860eec2da83dc879b0abc5f343c38e920eee4f083c307c50e6e26b8355839626820d2c9d500c606944c68991131e1d242da898b07ce261a0d2c063099e2c241cd8355079a06941f689da86ab05441aa83ce873727740a881a5138d018e23784cf0ac210745ea806283b330544fd89b913aa0e6c0ec898c8737059c0c389d513020eec1cc839b13ba278423382ad0972314c5c6860f01ce03ac11e821911210e6e4ea83bb07321d241ce83f308ce19342028b030c4e0e7c1cd43f3809626921aac4c51341006e30c825304ca006a0b3c16713f50a3e54f81770ba22c4a0b3c28f13aa0d544b8898907e60fac4c58989131e099c26b8987098a16f44c88167132a148c0bb83371646039c046888687e707641f5c3a91319076626b86411322119c4c384c5120a07621f2c0bb01ce2eaa1aacc1513aa0d541f289b512ea26cc07683f3136e119c1f5899a87e7135c235838908250f961aa898107ca0fcc214874907c50fce4ea835513020f9458483cd034a276c4ee83ed87ce26820d2c3d501da099c54f85d10bba02e461381a50592248a1e6c9c5138e0f344ce43eb831613145c643e7898a16f21f2c16707ba0f8e4e189db13c22684076826707c305dc19b43dd8e920f6c1ea80ed04ce2a7c2ee865d184e30744d443db809626721eac04b13450f464e289cb096a26721aac35513660f261cf899a86ab27541e483bb07320d5423389dd073e26921aac46f073a19342028b030c4e0e6c1cf835513c10e6e4d0839b13490eee32089de86ab05dc2208891098a062c0ec864f10ce2be405e80d7024a04ec03c428f851e0eec1db83a90b8627540fd83bf06aa0d6e02384c3134a119c24288da86ab07ec1df8167008e03b44d4831506b61504132835511110efe02389a287770eec1e089e287770eec1e089b287770a3c4ea83bb07920efc4c7899108ce261c262848511b10efe4ea846f07860efc58483cf098a16d44d043cf8b6a276c4d089dd01da062c2338b8c879b062c262846700090f264bd83bd85f61d221ddc46b077a0eec4c643bd82ce0ef423583bf07870f0c0c58177009615343a489da878726841e0c5b50e910efe1dd89e0877b11ac4bd83bb89ae16d420943b7808e26aa147cc15051d0ea60238986851f0a3c4fd43a78e92012c4d5428f87320a3c4dc43898096266a147c28f13aa0e241ce846716090a3e14789de874726341d0c987073f012c3a4439d898a12e44d4439b89ae2f3a1ccc46f17910e2e26289a687130db44ee438181d60dde0c58b8c86eb03ac5c6437380e21ab402780531862048a1b5c05f194201921b4c4330b310d9e0c18115002a068a1abc231045a04cc22b8c7c850f109c2668183066a02ac29d41e3884601c419a824b1642014c0f185ec814b10ac08a833516da0a1c1418b4316fa02941d9848b07fe13b41ab80f286bb0d7460141b184f606c21b1c33b04de2ea41aecc791839081e19d820682c700640b18baa836300645d5835502c7058c0d8811086ab2d94244835501410d6e5cc8cbf18390d66218835919261bb41c0851c841309a4104434f88661354635819b07e617f428f841306930f2c2a48c2e868b106c408420d96ca19ac106819d02fa1ab436241ed83da2db42a480f2816f01c45b2832b016d0d061e6866a867f0cac1364337983a338c05d432786562fda192c40f0011077e1a783490682108c194827503be0ffa18fc4d1064e172218ec1771675006e00d852d08c10c6e18983850e61056e0be8c9a813303840ad80988633066c5d1431783f625ea17dc04b12e50a56133836285130a2414a42f590f622d415788ba85e70f3c1ff42ed963a0352174c04713c50b8e1c3838d1341022e099808a85c314643a7851e80cf0d6403342d985aa0cac200824485af0d4416ac32b0b36092a165c32b08f50b1614d832b074e0f2434b41a7834e15bc0f28b7e85370cac1854275884613443e583a908f9077e13a8248805b077c0168bd0852b0a141ff428f885a1902138c2b7050a2de212cc2a50291093e21384e28477109c004423182662dfa117c4d707fe1144295421f98d60d4c1898aa10bf9086e26a8008842b22cc23288aa833f132c0cf41ff8b5a08f20fdc04712e507c65198045133503de07b80f90469073615684868353))))) (q (q (q (ReplayFast.packedGroup 6 0x269a0d2c9fd0992269a0cbc32d18d506364f284c9134106264f284bb13c105ee26a815082a7135434f412b93f2269c24b89c8810b305404240d788ce0c5435c4085810a0d5205bc1770bf502163a4838913aa00140428981016e1d2406b808107e5035e3a4883507aa27e44e489a70177099c14740b7800a134c0a8408593be0014320874907e60e244ea8081855a119c10f406386a607b4188403f8cb2183c07a4005800a0fac0028997007e263c4b8806313aa0e844cc8469098202dc4c58081110e05144ca8523130e05dc2ba814d0aae0c4c4c882cd16d20a9415c859505120e141a6830a8103265c0428081132902de06b8995010a096c443408593aa265c4c789990402174c0a98986807f00141f5800500c6265c4ea803f133202144c584c108d210645f2832b0496099415281970b2a0ce41c2829a810b2fc4031408193aa266423484e1063e0b7201fc06308321d22002c06313aa00fc0028a03130a11a44d584c9010205ac4f6408193560ba450184c913aa11a404289ff02ee0204193889a810303ac6324005807e018c4ea8981000a0be404081a516de02dc09580bb0986193c57c83bf01da0e1c33c817b031a011c4d481f304ca05820bdc0470362222205dc4c3077e03b4095864f15f206240d789a903e609940f740b793aa2dbc09580bb02f6130c09583870ca618bc3278af901d6309c05b807b133906964ea812b08460cd412c824a831b044c4468899079e224c19d80ed031a14120b0c16303bd02ee12c8b60816f130c19d819717720c1a002c981007e018c4ea80bb02c2069400289e513b62684234816a800b27540fd8b6f0312069405b8005080a189c3278615138a268c0258671125502de0c3818b134626a444480ed03e602dc2448265069a02820c4c1a50312081c234818b0c9e268c051899c840f06940c4846906e907ee16b8351058a2d2a0efc48916ca0f4c050416180c600fc4c080bb13aa05e40b089e513b6268423480ed06ed058601f80631302051405dc9d502f2058405d89e5134211a40c58375171a2244073828b175502ee4ea80bb17ca0a2c44b40bb81d62f941958265031208042d385d300222e9405d418981d626b4500818b02ee2c5a0b0c17913aa02144f289a108d20e04448828b0229051619482dd08fa09d41d2408589a214da01fc9fb031205144ea8085098600fc1df80ed008e269423386570ba6336c46d403f80c605140c4808503be00fc0b08271077e03b44248047133a0d7413281c282c30efc4248523008e26741038888807f018c20f8145031202140ef812f02260efc07688490a46011c44488db124600dc0b0837d007e1ada0b0c41f16f209840b0825e83bf108c58440858312051403189d504720e6c04281df03f62ccc025833f134107ee1ce8213166607ec13d84670c9e2be418b888903160f3a18bc0a307b509ee44a81d1134907ee4f3889303f6268a0efc063028a08e41cd808513aa077c670827b04be192c0a8804b1341077e1cd839d042605440ef88908473018c1d789de8313018c60a8188842727cc44c89a903f7119c1c041898312277a0efc9a103a305dc22041898832138a0a2c3bd062d035e0ef82dc810b107c5954063937202141db80850752018c04280d705f218ac4ea812b178611a4329862f070e0cec42283070472052206bc0d700c6021417c862b13aa06240958469070e10143138bd70402165c29f8867028a21dc0f78265077e2c4c0ba81d0828b219c0758145184e084c4d141ef86b6097a0e8cc470626303a0c6c4ff0a061f0465e87b88313275409581ef03f505ee0238888828b03ac1ba80b1177e309c2eb8189031a07440bd8145109a212c5a041fb8402165c0fd889683df07bc1adc2c308f107ee0758bfc838701c461a80188257011c4d640d783f602164fd8085132502f61578c06810b070c4ef818700c627544c080bd01ae10041ad80850982080432785d30b2e17ac09583e3082213440b583c313d502164f789f706f2273c076808486b710040c38179000a0f9a06bc18713aa035c1ad846913de0de44e785dd04ce139a1adc9d501ae0fb40c3864f06ea2be41e783dd07ea08661f7839519b9035e06b846913de03b44d6815106a213441308a0104ca0f8206bc3ed030e0f4205ec06313aa2dbc031817913aa26040c3864f15f20d6c05e80d701aa039c10c82ad07f70abc47340d7880a189c3268b0306ea2754446845d047a301c60940bd8cae17ac2e9864f15f2061c1ba846d04a2134444b80d501ae039c09d8219055e236c4758177017908663268b03043208f21e1c0d702ee04ec05e435b830e0dd41a88517112d094620a8c848387018c0e1835513aa26041e1817906b61004128435b88020d6c1fd440188d2119c4fb43fb880a189c1f380ed171a062c5ee89a487cf10143ae89e6878727541e183ed07ce11a44e789ef135a062c59d8b8502ee0ce44378a0087db12dc0d2841d19090f9e236864f0cae2be42e985eb0256062c0b580d7027602f44728177055e165460f89ea87bb164406a43c393aa2dbc1e143d1880a19cc5c682af01da23921e7cae311250f0e0bc8b4b05860f3c631800511c9070e03189df13aa05e45b7898107a227540e182518c9e2be412884050c4e193458186570bd6174c1ee83c30316309c06b80e702760f9c20884d1017a) (ReplayFast.packedGroup 6 0x1d2c14e861308ce0a94433864514d229d416c826f09ca1e9a008c24d017a135c149883b04d6184c30d85a10b2e003c00880d301aa00a403481870e760f6466185f500ca1704316408589ae0b2429b8a3901d609a433b82470c2500d60218023029a00d40b9808509ae0c842da835100120c344378a39062629ec53581f714f900d602184d70d3e291a011c04314aa05340118035017a11bc26b80710a860584316822f07b2330c1f885530b820f7a01ac2c9017a11bc26b80710a8618b4117832d051a00645d580350296039c2ec833902760bb41b981870b2601e20ecc19d06d505d615788fc80fb0ce4310830d16062f7a03bc0770dde01f43ad4161819e19ac0ba8161069a0a220bac24d019e19ac244808d067205840c385de804705340ba8022822304442f140238046053426b80cf017a01c40b08543045e18b4142832d011a188c08881af8456274c5f0417589ae2bf41a8807102ea0e441ef417586a219aa011c14d09ae14dc0a684d70d3e05340d78a2f017a135c0388543045e18b414688f306262eac00c82af0482039c01a860b16be16ac0ba8c39004502f626b80bc835f135c34f8a3e835b130c25e8a80810712f45244077810601dc38941ab8856334a0d2c04314a904be218812e82f332ec309417781de06b20b9c043115905360228c0a828b130c2658a4a810b010c523406b8396290200ec1ab000b00740d2801d13aa00140358b6f0866103c2038085028a05ca042c9d50402260400e8b6f035d01ae4ea8005003a07cc5b781450eea05e42648a02803b2754002810d1302080409581f303c607640a689a7081e27240a289fb010a16f41338237003a27e40bb833700d6039c0468896829b10d44c9412b93aa00144c08201029a10c40f9812b134e12fc4e489f9003a21bc4f88339055a2742095c9c90b7a27c400e848f0255053610089d5000a04344c080cf086e08140a6820786a221ba102c9a713f605ac042801d063a27e2100c10d13d107ce2078407001226e20f1c4331325077e4c98435139107664d384c513f506c61c2830d161e0c4c0c2c2c30f02311a0a2c40f0289043608681aa82e700244c4410d800a043420784070012275421589fb16de103c0bc89b9028b0f34474410d800a10bc4c98005021a10ac4fd410d871627540028981021a02144d3818b003a27e40bb8441162e225c0738005081e101c5d5815f04da1d8c2248b36821b103432686530c9e219c2f48af9134e062c1ba8172803b0cb40014005835604340d581b1003a07640a289d5000a05345b781848363269c0ec801d13aa078c0f9841916de077c100892d059206c2100c047138507ce0f1801d134e07644ea81f3139a24c450184c908d210640f041f383b205e40f1801d083227545b789c903c224b20f1c07b003907664d381d90395077e0ef82e9008e270c4948c530c32189c33841df909227820ecc39f134d06c62118335022a092c1328c5a8357072c4d3406780de066c621806707ae30b20c2c1850656102c12583ab054a0636502829a8313108c08a833503c6092c175829707ea01d4619863e830b14dc1958184829b0e740d589aa803b30541aa801d021b02dc00240f596b2094c189861701770c3c3128bba816f0d4c1a7401d86aa27ec4dc89d5017603d4200801d016e05e4086814d0b7a27220a6c9c707f619ba086c4050c4e27144f382ad180e24aa05bc9d5017603d420080b681eb02ec00e89d5130203d44df89b508d213042028619021a26bc4cd818902ee24940a682c90cc60c4c2bf410d898211a4086899a831311c44dd8743077504360a883511696134416189bb161e148c0bb8385092215da07ac9d5003a02ec07a8b6f13aa27a40bc84050c322724133866f04d60abc46740f593aa02ec5b780b782f202da05dc01d13aa02ec4de89ed135603d44fa83c1139a0a5449840f589ae11ac0258412817b0e3c5ec40bb89ae00744ea80bd0e920f041c483f308ce0fcc07a80bb098a248c14a899c81770fcc05d83da81eb268c4e284c5017502f626b846b0826012c4d3401d937203d400e89fb13aa27f423489c9101e189c49680bd11d103d64ef89b9003a27545b789d516962f6c1618265021a23a205bc35116962f6c172887504ca076200ec9df074e0e641e4864113aa1d241ce899f07e500164c98c1513be007441c8004810b119c4f8408187960b8201fc85708f1007660a89b9010a275405b8401003a00fc4ed89dd031a10142de875d138500fe00e89d5010a02dc0028081007d02ee1e685bd11c900fe26a89d5080213f44f3885510a602ec0d88151138d00764ea8085016e1004002801d12f62774156803f138626840c684050c9a183c433865f191a08f407a889104ca27840bb83e4807f277420089a1031a00fc0ef89e0807f194401f8404803b02dc0428005031200740f7c1ef040228020f7c4bb097e26b200ec4d506a60074188418993aa12044f840bb93ee13244d240b7810a001427e89d503de02ec4bd884f10a227944ed8469016e270c0c681b0816f276c113818913c202dc4d040bb88e2021400289d509aa2824642817b05f602ec23481f30976080626489a8817728044d689cf017627ba0f9c3cd040907be4ef81ed89aa09420efc1770c9a219c0588281112106c633784951766313c15382ab06be0b1c19e41af82d6)) (q (ReplayFast.packedGroup 6 0x29540148a7d063229aa054c101015201c400b4035806a2982180ca5708d22a0a0f0c2c903c109e6017827900490bf65a28a54838b071452a402f845600ba17dc85b149d02ee134867716b209ec30b8313096e02ea0a9c15304fd0a2652b84bb14b5067e0cf828885cf29fc2328a7283c7130c53041db950a119453b41298ec2293a059c2c903c502961648347171d00ae43781db16e9009611589a705ae08ac15d82e7014a00ac01282c905fa228c4378b7506720e140598878804b13444538a3110de0ce447a8b6b006e184c2d085a917620094528812914a502961d78423049a0114527833504960624152842f014a2c2416981d514cd0b9e15d822b05f60b9c52a82c906020bf651c826905fa23f2180c8af114602dc458887909720abc1cb8b9d03aa22ac454827d11650b9e17d82bb045629ec52a82c9016e29f417384b9168a078647081e085fb19dc5ab8ca285f708ac01542ed8812104400442e9899612fc56c42e789ae0cac1d784e30a6e157420383aa85c30b245c842dd996211e2128c06f03360daa094c42f04a1009609482b300490b661bf829685af08ac4a142c7808e2b72162c2af150d0aee115819d148d0a9e21782a6804f0abc01342ab80ba291a153c4d1178d054e0a98a5902a61324569429d8c0e32620d6c1ad1581052e0a58aa682df05bc45e4291808a27f2147c1b315810a3626584c714fd0a2636c8a670976298a0d5ca5d1466297c37088f6813304040d5828d013109de13b8a0c801b00dc006428784ce09fa140c26904ff193c30a82551846311a13ec42f0c810166148805884f72bec33b4279875e0cac038833f164218b420583b5049509de021898084bb0cac5b4425384de03bc1fc825282ab101430c860f02a9096e1378afe844b0abc17e419d844a06744d3422580ba072a106c2b10291081e11a81fb827e32e20e2c46714e506ce2348adc8363108409980cc835b119c56a419d808a0672088c111037a178a0cec05d181502be0d680ae82f7232c0e88af082cf08045124161855e075208cc11914b1054e26084c514b505462328a8a80bb017452a805d029d03c6078890e829f010c4ea413b898a04ea095c12b13a904ee25c8a568257010c50c40ed89aa104a030c043140d0176076825d01da135c030805d019e0d441b68afd061a0e442db820d009a01cc2da810f819615ac06640ed84f2043c0958b4514721cbc076412b8256043c612412b86a221bc0218b6f030a03b61a88167081e03b2087c5b5064a07ea076c1b1062102e62338469153902b60be878880c3017403080110256010c5064061840e01840568b45085a10c40c2840f081a29ac506805d0cae165c2e980ed18ae02e45c6813b024a061c0918cc3163102b60308431030a0174218840f080e02b4087814f08d228520a7c35115fa0c341c2831302c20024507410f82d611a4579831d15e102b6216840f038a284c067815706a22bf41868385062605840a7825b153101860bd810f015a017406783510b6a05441728bdb1696104443a82d119821cc41eb8b1900c206cc0ce8221044a15b417387630931043e0a9818506a22d2c5da82c3021a010c5a28b0f02ce0e3451e40ad821e0d441728b4b05a20f5c056410f82a6017406783510b6a09fc1728b4b0a2e0b441eb8b1900c22fac0d9819d044a043c13e426388ce11a4577423f94f612ec53f423994e212ec5364237899212fc4b741df88ce11a453c418581a208da0b0c185161d01760ef843502c22d2c02e80ad86a207ec0564205855e08120efc1df047e08e41e0425d88620f020efc043047e09340ef83c0847f09e411f8a210ef608e42348b4b05862c3c1c68986847f012c1318277081e08041a88afd061a0e1418980090c9a2c3c58182c304ba099411f8a2284ef09ec025835117b62d2c13b829a84f7010c13d8469133109ee1318167144509e6218817a84eb010c002427188ce259a11bc237097612e454242379502130454141e994f212ec53a4167880a183c5ed8b4b04ca0b0c11f831b161d05860b08c0103d20db40b341e9885a07a20b3c16708ce10b41568bdb17822d2a0b3c161180210b40b381e997b609e4511416782c2300420d842d046e0d44172815117b62d2c0b3841105a2330443a83d70e62018402680cb08ae09c415d81e884e3286c021899084c713142648a2c82c310e41b68160815b0b940564259899a09620dec1bd0c45018e26a806284c306dc14341a78766069a0d6c4cb035907b621581ec836f0d9c4044143836e050a12fc4691065004605a801084b3106c4064247884a14ea120c043143908062348a2a82c32fc4216820106a20984132826305860b9443a8731062605840218a7e82c32e443108b03047e058211cc435143908ae021801c844f028c453421388ce2a6a0b9c40302e50816339840482df119c463415782de055a0fbc047117107ce15788fa83c7193c58786150602095a0b9c2fd05fe0c145834161808628e20a6c0bd045d02be057877c8297119c5594119897e2b3a06ac0450039015e19c826500ad034e2b08b9e810b011c55640579756015c5b240658586310c65940118022007201ac4bd14f500a608c84c315f5008e6138a8e802315c4011814d09ae033c05e8043006a05cc07581a505920214089801106562c9c0048423083e0c341c283390cc6) (q (ReplayFast.packedGroup 6 0x2540568021046a072402e8cb3059e03fc4d382b5042201da08bc0d5022704440a781130b660b2402189e910be23a2089c5b305920e5c02189f111d204cc15781390d5e225a02ac32d00a904460028c24821b0174084c0431391041615681548183135c1968b750cd220240c180c109ee151c227841281eb03d44a040f3815603cc5228a2714d103ce233810501e624e2082c0b3044a23ca07fc1c5196613ec1cb81f281eb251406b893a81e716f449f40d5800a28e2055c2ad055e0102051c0710d5a014c02783b118fd02860c18c0f048d027e0de8116810701c41b5807880af193c57c84050c322e3c02b826a80b3235c16d815b046901461bb8ab68073084c5464025901204140858183015a106c267842b0156149419881a9046a15ec079851b0072016200fc043135d00160028011022a138c2138276803300640418a408033132c25f8aae802b057c064400f835a002602381c4800b001400c832b00ba1a6400a867b05d6002414b800f07ea18b2006c09f042d002600c832b000a1a6433d82eb002a0bb41d78025003e109c15f83b500a201a419c8009096e0994152805d011e0032045c25f0086189c522830914910036328864f0c4a18542d1825502760264006808b04be293204cc8d312a6249c04289588117010c006c88d001a237a026c17108ce11a455a4025884e0d5a00ac019000a0cac34c867b05d6009407f822d002a18b2012c32b0049007e16582d505d6007a012c2bf076a2c8200fc2d519ca0a6a007c32b00ba0b641658249048a102c00f8b26800b09dc0028019075e0cac02e80cf001e03fc12e82b7059a028410c8296801f009400c805d000a022c1d781850656033c05081130132003c205864f061a2c9c19c8cbd0ad2012c051804d149622945228a43149a148c07585570f8d0136327861503c2095449f826f10fd00960028019075e0cac02e80cf004a03fc12e82b7059a028414b83ef19ba0dc434b4025800a00641d7805d0116061406780a1009a0094232864f02ba012c04cc32b00ba092c12482eb052e0fd415f408b9072006201fcb2d0511003e233803e800b006400282770832086c1958bf7075e003c0458b44801f003c002408b88d205ec592400580320694002400f80320cac5fb805d04ee2d0c1528537096e2f94132864f0c2a168c045833904aa003c0ea810c81170cac5a182a50a6e12dc0c6404d95a6230452d81d115a100fe23481df04c623240e88aec804b294c56388bb03a22b2200cc0cf003200945d78108804b067c00c80b5007e109c067804d004a035455f8ad712c211a460c819d15550096213822d01fe11b4118813301160adc0de8c7d026a009408b404d8032109c46b80ad004208d40268099003202d401f8ad48133006421388d7015a008411a80d5009b08b407f846d046204cc0978c7d01320bc422586991896013426c809f0a29035600c80b5007e01ea010c12d06c900660108277003203540888a6081ab2d7415281490521006613b80cf01aa0a3c07a8019014103d646180eb02ae2982050c0f507e20a140508163091105e601b817904d505c65528465155100661458b610032070a007c959121622dc01b80eb001d0066177801880d72f14035413b829e28fa097c2b705062de208acc17181901ee0238045134900fe01f807a821306dc08a810880f7258c03d8513008e083446840858562075203dc047128d00fe13b807b007e067409d81b705a604bc0b8802108ca109c60c808482e30b4c0108465084e30640dc40a3949229b454080a3115d04ee067810905a604bc232864f0c2a168c57c813b02ba1ccc0e68171014607da0b8c253117d057651f8a59044e2942097c12f034d04263348809021205740b8403f84ee00fc0d78020839b011c55e41af819e09840cf812f084e119c0e6412f88ce067c2138c19035e293201fc27700f600fc0d3812f019e0984565412f86121694213812f10b62af445c890d01de00dc0fc800e807f09dc0678261033e08dc01f81f5122a0ac442b8c6683eb0c2431381f518860b0c5c888e2846f0a4456e41f590ae07d209dc427039901ee13b8021027611c408a819f08ca109c03d81cd983202140dcc2dd148104ee09d81a7858e296a09dc46708e204540cf8427183204ea08ac335022a20245ae818308b2069c27a41af808e2ac209dc13b00f62ac209dc04700f6293208cc13b0231068e23381cc82a708dc402412988aa000a088c0b5045504260c181a2820306e400140ad821202b207fc41f05720cca07ac00300e2070c0d7828b022102a61648b0e81330cbc43483fe805f099c07a40298c22186c2804003800609da012c07101fe070a001c003128609d40018943000617fa00dc27112b9000e15d822b049a32cc054802f00520094236800305fa04a421c842f020210540f682a70132006c202412985fa09346598a6b04ce313c5ac84b706260c341878339070a1d2c05b8152800709f453584d704ce2d64189800304d902a61158279147100a60148a730576009413c8029147202a41268cb302520a54535412991ea29441598b9c813302640c282a714dd026627e84c1030a0a9c538402984ea00a413c822b004a298451c84bd08060aec182830305fe1d2c5ad812914ae099c219809914a100a61158a6104f208ac15d8025049a07146598a39189e) (ReplayFast.packedGroup 6 0x4c002801500e6015c0738022809b004c0268051084a08fc0288013009a006402e805f149a108452284650ca6196c2128a490836290c32886870cb20c24307855710c6218420580b511e6172c159823d0626025c241830f024e10ec21f838509be08cc0b48b8c80bf0064028841b0842102c026801305ce017c20280a50c1e23d452986e114a1017e49d8941020a24fa028c04d00320174009805500be29344798a49097601444ce405f809a004c00c8055047e013402f801305f9017e026864f0c2a008400c805d002a039c5c6818716ca0ce4659825680a3058451f404d8096017c010801900ba004c16d805500a2118c026806d826602040d8405180be0084009801900ba0154051801500e6039c028405f8096017a00bc41b0816102402e8071002e02341b9810700e601b40ec405f8042006400988d700aa01e402f80d080ab235c5d781d300a901e646b80590032004c0678071002a01b45f0807301ce042c0a1808b08c6048c101807881172e340c3818b16ca0ce45d98ae680e713ac6358353068230ba02ac32d030611fa01fc22900e500860108421084a102c00c8013000a02b41738055000a004c00c8021084a108420d80ad05ce017405a803f0db6228c51e8a3b146e1c040a380ef006e20dc184403f815a004c010841b00321084212805d000a00fc5218a49114a293452288f3061216940bb403f80ba02cc11c81e9052a00fa02ac93700ba21fc49c81530501008601a80ad00260bf4009801900aa02b402e8005004224dc49c8c1102a6101430788d1194624ea010c0cf0026006402a80ad00ba0014010810f013e022c51788a3147a28ec5188a35059212ec12d408b8026006402a80ad00ba02ac0f7823903d200fc14a82ad01162932055c00500260064056805d01650086009801900aa02b446b805d000a008411a80ab145e28f451d8a3113360b2425d8b92815702b4009801900aa017400280ab03da06146598a5502ea13ea055c05d016602ac0c240b3816604ec4ce8a4d075a2912059c4050c1e02cc16488a714a6090c47a40b3816613ec13d839705e902ce5188a3f04f6229a04fc46d013d02ae21580ab09aa0d4c63584eb033202ca056c0ad0221027e099822d18fa059404f40b9895e0bda056c5b3015a004c0218b6f13a902b6009801900aa02b40c280b9021a006205cc64f080a189c30a80130172225c45e82e1119502e6134804304d62752056c0190026015402e84d5021202b414080a5117901563348b7500aa079c5a340b38692147a056c04303dd02ae26a8344814712fc2648aba814322bc25d88b2812b12fc26488cc8033001400c80951855021e05c8086812b001400c804703e1021e0a88a9080ff0b24544406580fe033202fc05f02b10066606819d00260a3400c403582fa06f406540198032106c2108013178a0194249804701e60bea00cc8d70032056400c803500260b6c0c1813308da020663e813900ed00d65e28065002600d200cc013003203340998bc5006a019602380650919006600c8013019e060c26c808701022f12043c18308da04cc1168c7d02ca104c225809e8103060c009804701ea01940ed821504120c0200cc01900260014040840900e2005c02980a306e60dbc1f78c2d0cd5005e03884090186031400b8079031e048a040c01911ae056402f801880ff31f403bc4b318e20fdc10e84a080bf060c0ad805900e2066402f806d07b2005405f810b00f210342088c8e804b0fbc1e380808033004c00c8421011e0064212802480e701cc5f0401980ee004c0668133006a033c0098077019a04cc00c802480ef01dc009804705f901de0c18025978a0094032c0b310b500d6148846500f50096202860f008e009200cc183101219a421284cd04b20062012c87f128a075c49c4019821e091c0df80868027004c212842100ee00140128035003201745178a45149228fc15684b9012a292a00cc0350026109403b819d003100d60128013084a108403b807f015a099c201803500ca02ac050829f11a1019647a811914a60acc0328b9c815b106c21284210806294435f8a5d14da29a425c82ad043e29ba03fc0d5004b012c009c0cf00ee12dc009807f00ba100c00280c1004a28bc5248a3f11e612e4157821f149500960608013019e01dc25b807f015a0304009805d00ee12dc2018ca91966034c52a8025005e23e2069c0d5018301dc25f8013019e12dc03f804313f102b653e84b914f50286157826713a22f4c58640958806087a03fc32d01820282012c2af043d004e03b84b7002601fc04a8025148d02560ce8145148101fe0098077096e132c0568aad004b10c4599401380ee14cc00280250396025426d8baf0cd2049451c8a5514d623f41338403055e2e2c58681ff0c160c1403f865914be004c0d14025800a01dc1268095004a034c0f18a7c81a700141268095004a01dc056c4c509962b6a04ac077006a0ba403b40258306034c0124077815a01dc210811500ba001404a8a2f147e267c52240ad80ee045426b80ad01fe012c20d84210156044c2338a69173a0b244a04113814a055449f40ff815a01dc20d809514a2099c210811509ae071413f40ad800a28e404ac04b00ef045402e8077148e04540868077822a0174089811714aa01dc6598a6b10be23f203bc1150226045c52a80bd11ae)))) (q (q (ReplayFast.packedGroup 6 0x159c04981ea800f10242038081013e02d401385e100c20fc41728393005a02bc203803f008a010406480068083010447580d70dd100fe489840701920a845498085152d009e057805b0396001c307804911fa02cc0d5400f813e006401f8081009603f409e823517c2034c09f8195197201c403a81c11916101c066811d0266003c006cb67101606242b1803d07fe15f4006400f813e0064040813d007e08d409f8cb9080e065406f80e719162f8403880d301fa000c013806b015e030c49e8045001e21f2013c003013e020406980af003204f401f8235027e32e420380cd024a06546458be100e203f402d80790c1e072c0038049004e0142010c09d0b022bda00cc04b0006020404f813d02fa05fc11a8183002e034c0578019081a10d402381cb1966021c1718020808f020409f809f027a02ac5f68123041e02fc06f4021834226b200cc1fb0101005600c83ff06460dec1a184a90705000e040809f002e300409e806d0096000c00a823b0a86017401e814d0042011a036c081013e04f402e8c01002e101c02c8427007a109420580030a8605340234059813e020409e810101f630f409f811b046a05fc0634047808e054c00f80a90129011e0528046802f027c0408c01027a04cc2108baf0362016464e801700ed012e04f8081081e102c011c1fb014d000e02e809f0102300405b813d0476150c01180bd045e00f42378002807b0af401e82930171008e02e8021030a008c04c807f121227240b08ab8804701b4312805d05f2020c01188df1722012a02cc09f010204cc2108baf00b2327400b407d896e025c03e88728113101c11481910111000e0518002812b025405040d3827a10cc0c040d1817e038c06e80e08093290c52488f3149628bc51f814709720abc02440cf81d602b2054c2c90175000600080a88193000410240578002015a015c0010055031600081e0805f000401740bb800202ea061c001183103060008b8e814b000405240b380020892058c00107d102b60008156812f0004603408f800217e2046c00102d5021e0008b0e8107000427d407b8002195a03cc0010c9901b6000865080cb000415140618bc210d463b82d107de0bcc376405b8002101202cc421026611b44ad400988422ca409b8008809300045a640398002193a01bc153006e000c127805d007200dc001894900b203ec024880912a9012602e803900b6255c01b80031292016407d84b9009208b44a9405b80ba00e401b80031292016407d836880b300e401b805d00b2016c05b895680b7017401c84c512710166000803700720174440894f0092254c13e8951053a0abc46940498002017401c894f09ae2fa2023c94b110616fc4b34039806e000c127894b006e000c60084d7007200d44b24039807225b42628942807302dc01bc079126900d60008286803703ec0654017827a02ac09e82b518e6064a000c0010036004400b814f05f9006e00b89d50002004c03040178002011c00b80131419005e000804700222d12000c001143a016c000c0010036118c0018035175e300409e8133002e019200dc4210005005e09e80a7015604fc15a400980120322007c92b124e24bc1b189308013108404340018036020c0a58059012e01ec00b800104de003c2178ac28003020c167814b00da016404b813d00f6023c00b800108c600240d684d705be12bc01c829301e200f415e80370d8e1b0c3608475009100e604784d7047601b2007c083029601b4047801704d200e42138749001d020e02e800e80f701b42338083027a3004138808d00ba01ec0d6408d802e119c48d803715ca12bc0a5826f015a02340bc84330d0902b600b826f00020b2401b8179059e00f436586c301ce10f414986cd058206ec27c408d802e0b2413780330b5e09aa041c46700b2286c02c8043010501b6001805904562864115800300b2119c50d4059811e004c008808d1421005e00b80588097242c02e8916802f004c02580170402004c095804b800601b4099842118aa012a036c017011d016600b82fd0006005c0b38047029d012e00b88bd08d2232a00bc017015a01b400980b1020e08b402c84670096286a02cc0131432012e111804b00b102c600b80ad00da004c44e84670162227a041c99108ce275200bc06d08c6005c0568013012e22840998421056a040c0a0820b0105005e056806d0026071c0e48097002e2282058c421006902b6231806d014602b407c822d02dd02b60368463014604f405580ad056a05ba056c13d027e08d4639816e8157071c43840a3827a03ec1fe8101002a101c61e80e3027e046c0908235170e07941b48bee80db01b404fc0030456287204bc7591451023623380471415022e21580ec810f03dc09b8b72802b03ec00a40818482264a023c04700f3004c036c01104ed011e02f80470365017e009827480ab004c115405191fe23dc0eb8878809b004c13b402581d609a41d180b080470ac416240178842005a00cc0250695005e11a81370205004e009801900420014026801f002d00862128054803f199451e84bb1475005e026801900ba001400b8a2f000a006402e801e802f00140118013004200640678016804700140268a390042013401180130032015416d800508c601b404340238032004c00286570b2e008c00a807301ce309c4a640238032) (ReplayFast.packedGroup 5 0x40608c67072e18541dc82b1055209ac1b08043015a003c07482730c3a187c2e285b9007600c401981fd0135005e00d80150822008400b80a5004a007e00f80238036008c00a402588220054005801b002e02940018011004a0ebc11f4025804a31ac1898021002a006c00b82c909d60e14032862116062c0451c4017804200944a1801d12d60ebc00b894a8043008423684110036000c0058011002a009c57584c90149009e2368a72804b00940068411003600540528942804b000c00580110e5d008e156807c804311b44b34017802a31ac189800b09d60e1405884d5003a006c0018011094e13244908063002d007e001800b002200143328197078900760018013002a0074006800b0036004400f805b00f2189c4338005004600940108057128e058446840238006004c00a801d001a006c0058011147a0b8449b401f802a000c00584db003600440c2803700e60b2400280950176007a010c8a31166058443c401b8556006602f8002802f000c00580111232000c01a80290ba6165c589816d15c500560068a54801f0234001400d80aa000a005c04d000500260678002800f0b2430d862900f6198c03284b70121000e04f80810006022459440038012020404f800701fa012c0068019084e006c09880c70006003c06c83590015003e001806f0101002e04f80070096003c04080fd0812109c00581cf0262031c1108017027a048406c803d013a008403a80268017020404f800701fa0a4c09880c7002e04f4027805303ba024c09180d9007a0a6400a8c7e8007001c04f801b0262031c07380810006012c006800f13aa002401180d9001601a41b540238006020404f80070036006409880c701ce1024025800d001e2754004813d01ca048c3cd804f00d2002a00dc00d013e020409e82068033003404f80230101003e2128669023e104a006c00313aa001c02580090102027c00b80fd027a101c21a843311ae029c06580cd023a2f8409f80e701b601a403a81c1001a002e08c805b0b4a010c47a893b0016229a004c081013e001c00d840700b1001e04f8081027a001c0388128800f027c0be8081027a05fc11a8009027e01bc0034009813e020421780191921001e04f81830006020400b8007027a05fc0be82350096011c040813f013e003c05f85ef00122752007c081027e048c00789d480330204068809e800f020404f813d02fe05f40038234801f1794004c043147e32cc52d88a714a2023c52c4007827e103465c40038102027c00c80fd000604f4025800f044204c446b80090cd22e1c5bf8407000e019c037819b04a200f40908075039e0274010802787fe)) (q (ReplayFast.packedGroup 2 0x7400084d114f5000600d8007002a002c16480030002005c00e8011014a00bc03e81b5055e23e4045872e800f00344a140018006004c16b801d003600541648001000e02941cb84d1018a28ea003c001004600740018007000a28ea003c01b00560052000c01f0036002c00a80070b620b2400180090072) (q (ReplayFast.packedGroup 1 0x45308003033a0014005801114aa001c468800708e6240a003c2af02e602ca002cbc5155a000600c8003000a000400a8007003a006c0158a3a8003) (ReplayFast.packedGroup 0 0xd000203540014001801a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18659 : (runProg 6 (evenMask 217) (s18659,get4 s18659 0) p18659).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6331 := (m.poolC false [12, 53] [63] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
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
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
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
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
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
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h55 h66 h69 h74 h75 h85 h89 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u70 := (R u85 (R u69 (R u65 Z226 65) 69) 85)
  have u71 := (R u85 (R u69 (R u65 Z232 65) 69) 85)
  have u77 := (R u85 (R u69 (R u65 Z237 65) 69) 85)
  have u101 := (R u85 (R u69 (R u65 Z239 65) 69) 85)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s18659 := ⟨⟨⟨⟨⟨⟨Z141,Z5703,Z141,Z141⟩,⟨(R u32 Z1582 32),(R Z7487 u77 77),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2487 112),Z3618⟩,⟨⟨Z628,(R Z6739 u71 71),Z628,Z628⟩,⟨Z1854,(R Z7730 u89 89),Z1854,Z1854⟩,Z2754,Z3861⟩,⟨⟨Z1025,(R (R Z6990 u70 70) u89 89),Z1025,Z1025⟩,(R u9 Z2096 9),Z3009,Z5083⟩,⟨⟨(R u74 Z1352 74),(R (R (R Z7407 u55 55) u77 77) u119 119),(R u74 Z1352 74),(R u74 Z1352 74)⟩,(R u112 Z2287 112),(R Z3261 u119 119),Z5306⟩⟩,⟨⟨⟨Z262,Z5833,Z262,Z262⟩,⟨(R u96 Z1643 96),(R Z7587 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u113 Z2555 113),Z3661⟩,⟨⟨(R (R Z774 u71 71) u77 77),(R (R Z6814 u55 55) u119 119),(R (R Z774 u71 71) u77 77),(R (R Z774 u71 71) u77 77)⟩,⟨(R (R Z1896 u5 5) u33 33),Z7768,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,Z2785,Z3885⟩,⟨⟨(R u85 (R u69 Z1082 69) 85),(R Z7035 u70 70),(R u85 (R u69 Z1082 69) 85),(R u85 (R u69 Z1082 69) 85)⟩,Z2164,Z3052,Z5168⟩,⟨⟨(R u32 Z1418 32),(R (R Z7437 u77 77) u89 89),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u48 Z2363 48),Z3351,Z5376⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),(R Z6089 u70 70),(R (R Z403 u70 70) u71 71),(R (R Z403 u70 70) u71 71)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z7698 u89 89),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R (R Z2650 u50 50) u51 51),Z3758⟩,⟨⟨Z922,(R Z6862 u101 101),Z922,Z922⟩,⟨(R (R Z1975 u70 70) u101 101),(R (R (R Z7799 u55 55) u101 101) u119 119),(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,(R u49 Z2904 49),Z4859⟩,⟨⟨(R (R Z1199 u71 71) u119 119),(R (R Z7123 u71 71) u89 89),(R (R Z1199 u71 71) u119 119),(R (R Z1199 u71 71) u119 119)⟩,Z2217,Z3130,Z5202⟩,⟨⟨(R u96 Z1458 96),(R (R Z7453 u77 77) u101 101),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2409 48),Z3455,Z5409⟩⟩,⟨⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),(R Z6497 u89 89),(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R (R Z1815 u67 67) u97 97),(R (R (R Z7714 u55 55) u89 89) u119 119),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,Z2678,Z3813⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R (R (R Z6938 u70 70) u77 77) u101 101),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R u48 Z2050 48),Z7831,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z2970 u50 50),Z5007⟩,⟨⟨(R u96 Z1242 96),(R Z7153 u71 71),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2247 48),Z3189,Z5267⟩,⟨⟨(R u96 Z1556 96),(R Z7471 u77 77),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u48 Z2461 48),Z3510,Z5570⟩⟩⟩,⟨⟨⟨⟨Z161,Z5733,Z161,Z161⟩,⟨(R u96 Z1602 96),(R Z7516 u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u113 Z2507 113),Z3633⟩,⟨⟨(R u9 Z637 9),(R (R Z6782 u77 77) u89 89),(R u9 Z637 9),(R u9 Z637 9)⟩,⟨Z1859,(R (R Z7737 u55 55) u119 119),Z1859,Z1859⟩,Z2764,Z3873⟩,⟨⟨Z1030,(R (R (R Z7005 u55 55) u70 70) u119 119),Z1030,Z1030⟩,Z2110,Z3030,Z5113⟩,⟨⟨Z1369,(R Z7413 u77 77),Z1369,Z1369⟩,Z2313,(R u48 (R u32 Z3283 32) 48),Z5328⟩⟩,⟨⟨⟨Z308,Z5848,Z308,Z308⟩,⟨(R u96 Z1648 96),(R (R Z7623 u55 55) u119 119),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2574,Z3670⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6833 u89 89),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1927,(R Z7775 u101 101),Z1927,Z1927⟩,(R Z2865 u55 55),Z4766⟩,⟨⟨Z1114,(R (R Z7075 u71 71) u77 77),Z1114,Z1114⟩,Z2170,Z3092,Z5177⟩,⟨⟨(R u32 Z1430 32),(R (R Z7441 u77 77) u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2377 112),Z3372,Z5391⟩⟩,⟨⟨⟨(R u74 Z497 74),(R Z6162 u71 71),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z7702 u89 89),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,Z2660,Z3762⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z6877,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1990,(R Z7810 u101 101),Z1990,Z1990⟩,(R u49 Z2911 49),Z4866⟩,⟨⟨(R u32 Z1210 32),(R Z7128 u71 71),(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2226,Z3145,Z5211⟩,⟨⟨(R u85 Z1507 85),(R (R (R Z7457 u55 55) u77 77) u119 119),(R u85 Z1507 85),(R u85 Z1507 85)⟩,(R u112 Z2429 112),Z3467,Z5417⟩⟩,⟨⟨⟨Z565,Z6534,Z565,Z565⟩,⟨Z1822,(R Z7718 u89 89),Z1822,Z1822⟩,(R u49 Z2698 49),Z3829⟩,⟨⟨Z990,(R (R (R (R Z6942 u55 55) u70 70) u77 77) u119 119),Z990,Z990⟩,⟨(R u112 Z2065 112),(R (R Z7839 u55 55) u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z2986,Z5058⟩,⟨⟨Z1255,(R Z7166 u71 71),Z1255,Z1255⟩,(R u48 Z2255 48),Z3205,Z5275⟩,⟨⟨(R u96 Z1560 96),(R (R (R Z7475 u55 55) u77 77) u119 119),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u48 Z2469 48),Z3559,Z5582⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5746,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1606 96),(R (R (R Z7542 u55 55) u101 101) u119 119),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u113 Z2515 113),Z3641⟩,⟨⟨(R Z697 u10 10),(R Z6786 u77 77),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1866,(R Z7747 u101 101),Z1866,Z1866⟩,Z2775,Z3877⟩,⟨⟨Z1037,(R (R (R (R Z7012 u55 55) u70 70) u101 101) u119 119),Z1037,Z1037⟩,(R (R Z2135 u73 73) u97 97),Z3034,Z5137⟩,⟨⟨(R u75 Z1394 75),(R Z7418 u77 77),(R u75 Z1394 75),(R u75 Z1394 75)⟩,Z2333,(R u112 (R u96 Z3309 96) 112),Z5339⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z5871,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1653 96),(R (R Z7689 u89 89) u101 101),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u113 Z2615 113),Z3707⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6837 u89 89),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1934,Z7781,Z1934,Z1934⟩,(R Z2890 u119 119),Z4789⟩,⟨⟨(R u85 Z1126 85),(R (R Z7080 u71 71) u77 77),(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R u74 Z2178 74),Z3104,Z5185⟩,⟨⟨(R u96 Z1444 96),(R (R Z7445 u77 77) u101 101),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2387 112),Z3390,Z5397⟩⟩,⟨⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R Z6323 u77 77),(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R Z7706 u89 89) u101 101),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,Z2669,Z3769⟩,⟨⟨Z941,(R (R (R Z6890 u70 70) u71 71) u89 89),Z941,Z941⟩,⟨(R (R (R Z2027 u71 71) u101 101) u119 119),(R Z7816 u101 101),(R (R (R Z2027 u71 71) u101 101) u119 119),(R (R (R Z2027 u71 71) u101 101) u119 119)⟩,(R u113 Z2927 113),Z4885⟩,⟨⟨(R u32 Z1219 32),(R Z7139 u71 71),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u75 Z2230 75),Z3156,Z5237⟩,⟨⟨(R u32 Z1530 32),(R (R Z7461 u77 77) u101 101),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u112 Z2433 112),Z3495,Z5522⟩⟩,⟨⟨⟨(R u75 (R u74 Z593 74) 75),(R (R Z6586 u55 55) u119 119),(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨Z1834,(R Z7722 u89 89),Z1834,Z1834⟩,Z2734,Z3842⟩,⟨⟨Z1005,(R (R Z6982 u70 70) u89 89),Z1005,Z1005⟩,⟨(R u112 Z2073 112),(R (R Z7850 u55 55) u119 119),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2993,Z5066⟩,⟨⟨(R u9 Z1270 9),(R Z7398 u77 77),(R u9 Z1270 9),(R u9 Z1270 9)⟩,(R u112 Z2273 112),Z3210,Z5293⟩,⟨⟨(R u32 Z1574 32),(R (R (R Z7479 u55 55) u77 77) u119 119),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u112 Z2474 112),Z3572,Z5658⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5784,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1628 32),(R (R Z7580 u89 89) u101 101),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u113 Z2551 113),Z3649⟩,⟨⟨Z740,(R Z6790 u77 77),Z740,Z740⟩,⟨Z1870,(R (R Z7755 u55 55) u119 119),Z1870,Z1870⟩,Z2781,Z3881⟩,⟨⟨Z1041,(R Z7026 u70 70),Z1041,Z1041⟩,Z2153,Z3046,Z5147⟩,⟨⟨(R u75 Z1405 75),(R Z7422 u77 77),(R u75 Z1405 75),(R u75 Z1405 75)⟩,(R (R Z2347 u77 77) u101 101),Z3333,Z5361⟩⟩,⟨⟨⟨Z378,Z5994,Z378,Z378⟩,⟨Z1723,(R (R (R Z7693 u55 55) u89 89) u119 119),Z1723,Z1723⟩,Z2628,Z3715⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z6856 u101 101),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1967,(R (R Z7793 u55 55) u119 119),Z1967,Z1967⟩,(R u49 Z2895 49),Z4816⟩,⟨⟨(R Z1147 u70 70),(R (R Z7119 u71 71) u89 89),(R Z1147 u70 70),(R Z1147 u70 70)⟩,Z2189,Z3109,Z5194⟩,⟨⟨(R u96 Z1451 96),(R (R (R Z7449 u55 55) u77 77) u119 119),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2402 48),Z3399,Z5403⟩⟩,⟨⟨⟨(R u75 Z545 75),(R (R (R Z6336 u55 55) u77 77) u119 119),(R u75 Z545 75),(R u75 Z545 75)⟩,⟨Z1796,(R (R Z7710 u89 89) u101 101),Z1796,Z1796⟩,Z2674,Z3793⟩,⟨⟨Z967,(R (R Z6933 u70 70) u77 77),Z967,Z967⟩,⟨(R u48 Z2038 48),(R (R Z7827 u55 55) u119 119),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R Z2942 u89 89),Z4916⟩,⟨⟨(R u96 Z1235 96),(R Z7144 u71 71),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u75 Z2235 75),Z3179,Z5253⟩,⟨⟨(R u32 Z1535 32),(R (R Z7466 u77 77) u101 101),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2437 112),Z3501,Z5547⟩⟩,⟨⟨⟨Z621,(R (R Z6720 u70 70) u89 89),Z621,Z621⟩,⟨Z1847,(R Z7726 u89 89),Z1847,Z1847⟩,Z2743,Z3852⟩,⟨⟨Z1017,(R (R Z6986 u70 70) u89 89),Z1017,Z1017⟩,Z2083,Z2997,Z5072⟩,⟨⟨(R Z1328 u10 10),(R (R Z7403 u77 77) u101 101),(R Z1328 u10 10),(R Z1328 u10 10)⟩,(R u112 Z2280 112),Z3249,Z5302⟩,⟨⟨(R u32 Z1578 32),(R (R (R Z7483 u55 55) u77 77) u119 119),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2480 112),Z3614,Z5687⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z5704,Z158,Z158⟩,⟨(R u96 Z1599 96),(R Z7488 u77 77),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u49 Z2499 49),Z3619⟩,⟨⟨(R u9 Z630 9),(R (R (R Z6744 u55 55) u71 71) u119 119),(R u9 Z630 9),(R u9 Z630 9)⟩,⟨Z1856,(R Z7731 u89 89),Z1856,Z1856⟩,(R Z2755 u50 50),Z3866⟩,⟨⟨Z1027,(R (R Z6991 u70 70) u89 89),Z1027,Z1027⟩,(R u9 Z2099 9),Z3018,Z5086⟩,⟨⟨(R u74 Z1353 74),(R Z7408 u77 77),(R u74 Z1353 74),(R u74 Z1353 74)⟩,Z2292,(R Z3262 u119 119),Z5308⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5837,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1644 96),(R (R Z7593 u55 55) u119 119),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u113 Z2556 113),Z3663⟩,⟨⟨Z777,(R Z6829 u89 89),Z777,Z777⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z7769 u101 101),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,Z2786,Z3886⟩,⟨⟨(R u85 (R Z1090 u81 81) 85),(R (R (R Z7071 u71 71) u77 77) u89 89),(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,(R u74 Z2166 74),Z3054,Z5170⟩,⟨⟨(R u32 Z1419 32),(R (R Z7438 u77 77) u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2364 48),Z3352,Z5378⟩⟩,⟨⟨⟨(R u9 (R u1 Z423 1) 9),(R (R Z6110 u71 71) u77 77),(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨Z1749,(R Z7699 u89 89),Z1749,Z1749⟩,(R (R Z2651 u50 50) u51 51),Z3759⟩,⟨⟨Z924,(R (R Z6865 u55 55) u119 119),Z924,Z924⟩,⟨Z1977,(R (R (R Z7804 u55 55) u101 101) u119 119),Z1977,Z1977⟩,(R u49 Z2907 49),Z4860⟩,⟨⟨Z1201,(R (R (R (R Z7124 u55 55) u71 71) u89 89) u119 119),Z1201,Z1201⟩,Z2218,Z3132,Z5203⟩,⟨⟨Z1466,(R Z7454 u77 77),Z1466,Z1466⟩,(R u48 Z2410 48),Z3456,Z5413⟩⟩,⟨⟨⟨(R u75 (R Z561 u73 73) 75),(R Z6499 u89 89),(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R (R Z1817 u67 67) u97 97),(R Z7715 u89 89),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,Z2681,Z3823⟩,⟨⟨(R (R Z986 u67 67) u81 81),(R (R Z6939 u70 70) u77 77),(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R u112 Z2058 112),Z7832,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R Z2971 u50 50),Z5019⟩,⟨⟨(R u96 Z1244 96),(R (R (R Z7154 u55 55) u71 71) u119 119),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u48 Z2248 48),Z3190,Z5269⟩,⟨⟨(R u96 Z1557 96),(R Z7472 u77 77),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u48 Z2462 48),Z3515,Z5571⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z5743,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u96 Z1603 96),(R Z7517 u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u113 Z2508 113),Z3635⟩,⟨⟨Z671,(R Z6783 u77 77),Z671,Z671⟩,⟨Z1860,(R Z7743 u101 101),Z1860,Z1860⟩,Z2768,Z3874⟩,⟨⟨Z1031,(R Z7008 u70 70),Z1031,Z1031⟩,(R (R Z2131 u73 73) u97 97),Z3031,Z5117⟩,⟨⟨Z1375,(R Z7414 u77 77),Z1375,Z1375⟩,Z2314,(R u48 (R u32 Z3284 32) 48),Z5330⟩⟩,⟨⟨⟨Z309,Z5849,Z309,Z309⟩,⟨(R u96 Z1649 96),(R (R Z7629 u55 55) u119 119),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u113 Z2603 113),Z3675⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6834 u89 89),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1929,Z7777,Z1929,Z1929⟩,Z2866,Z4768⟩,⟨⟨(R Z1119 u21 21),(R (R Z7076 u71 71) u77 77),(R Z1119 u21 21),(R Z1119 u21 21)⟩,(R u74 Z2171 74),Z3099,Z5181⟩,⟨⟨(R u32 Z1431 32),(R (R Z7442 u77 77) u89 89),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2378 112),Z3375,Z5393⟩⟩,⟨⟨⟨(R u74 Z498 74),(R (R Z6305 u77 77) u89 89),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z7703 u89 89),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,Z2661,Z3763⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R (R Z6880 u55 55) u119 119),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R Z2002 u55 55),(R (R (R Z7812 u55 55) u101 101) u119 119),(R Z2002 u55 55),(R Z2002 u55 55)⟩,(R u49 Z2913 49),Z4879⟩,⟨⟨(R u32 Z1212 32),(R (R (R Z7133 u55 55) u71 71) u119 119),(R u32 Z1212 32),(R u32 Z1212 32)⟩,Z2227,Z3147,Z5217⟩,⟨⟨(R (R Z1515 u77 77) u89 89),(R Z7458 u77 77),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,(R u112 Z2430 112),Z3488,Z5459⟩⟩,⟨⟨⟨(R (R Z588 u10 10) u11 11),Z6546,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨Z1824,(R (R (R Z7719 u55 55) u89 89) u119 119),Z1824,Z1824⟩,(R u113 Z2712 113),Z3830⟩,⟨⟨Z992,(R (R Z6943 u70 70) u77 77),Z992,Z992⟩,⟨(R u112 Z2067 112),(R (R Z7845 u55 55) u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2988,Z5062⟩,⟨⟨(R u9 Z1257 9),(R (R (R Z7167 u55 55) u71 71) u119 119),(R u9 Z1257 9),(R u9 Z1257 9)⟩,(R u48 Z2260 48),Z3206,Z5280⟩,⟨⟨Z1570,(R Z7476 u77 77),Z1570,Z1570⟩,(R u48 Z2471 48),Z3561,Z5586⟩⟩⟩,⟨⟨⟨⟨Z185,Z5766,Z185,Z185⟩,⟨(R u96 Z1607 96),(R (R Z7553 u55 55) u119 119),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3642⟩,⟨⟨(R u74 Z716 74),(R Z6787 u77 77),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1867,Z7749,Z1867,Z1867⟩,Z2776,Z3878⟩,⟨⟨Z1038,(R (R (R Z7018 u55 55) u70 70) u119 119),Z1038,Z1038⟩,Z2136,Z3035,Z5140⟩,⟨⟨Z1395,(R (R (R Z7419 u55 55) u77 77) u119 119),Z1395,Z1395⟩,(R (R Z2343 u77 77) u101 101),(R u112 (R u96 Z3310 96) 112),Z5353⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),(R Z5879 u70 70),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1655 96),(R Z7690 u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u113 Z2616 113),Z3710⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6838 u89 89),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1943,(R (R Z7787 u55 55) u119 119),Z1943,Z1943⟩,(R Z2891 u119 119),Z4791⟩,⟨⟨(R u85 Z1128 85),(R (R (R Z7091 u55 55) u71 71) u119 119),(R u85 Z1128 85),(R u85 Z1128 85)⟩,(R u74 Z2180 74),Z3105,Z5186⟩,⟨⟨(R u96 Z1445 96),(R Z7446 u77 77),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2388 112),Z3394,Z5399⟩⟩,⟨⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R Z6329 u77 77),(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z7707 u89 89) u101 101),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z2671,Z3771⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R Z6892 u70 70) u71 71),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z2029 u71 71) u101 101) u119 119),(R Z7817 u101 101),(R (R (R Z2029 u71 71) u101 101) u119 119),(R (R (R Z2029 u71 71) u101 101) u119 119)⟩,(R u113 Z2930 113),Z4887⟩,⟨⟨(R u32 Z1221 32),(R Z7140 u71 71),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u75 Z2231 75),Z3157,Z5242⟩,⟨⟨(R u32 Z1531 32),(R (R Z7462 u77 77) u101 101),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2434 112),Z3496,Z5525⟩⟩,⟨⟨⟨(R u75 (R u74 Z594 74) 75),(R Z6606 u101 101),(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨Z1844,(R (R (R Z7723 u55 55) u89 89) u119 119),Z1844,Z1844⟩,Z2736,Z3847⟩,⟨⟨Z1014,(R (R Z6983 u70 70) u89 89),Z1014,Z1014⟩,⟨(R u112 Z2074 112),(R (R Z7851 u55 55) u119 119),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z2994,Z5068⟩,⟨⟨(R Z1276 u17 17),(R (R Z7400 u77 77) u89 89),(R Z1276 u17 17),(R Z1276 u17 17)⟩,(R u112 Z2274 112),Z3234,Z5294⟩,⟨⟨(R u32 Z1575 32),(R Z7480 u77 77),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2476 112),Z3575,Z5680⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5819,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1630 32),(R Z7583 u89 89),(R u32 Z1630 32),(R u32 Z1630 32)⟩,(R u113 Z2552 113),Z3651⟩,⟨⟨(R Z747 u11 11),(R Z6791 u77 77),(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1874,(R (R Z7759 u55 55) u119 119),Z1874,Z1874⟩,Z2782,Z3882⟩,⟨⟨(R u85 (R u69 Z1071 69) 85),(R (R (R Z7027 u55 55) u70 70) u119 119),(R u85 (R u69 Z1071 69) 85),(R u85 (R u69 Z1071 69) 85)⟩,(R Z2159 u10 10),Z3047,Z5155⟩,⟨⟨(R u75 Z1406 75),(R (R Z7434 u77 77) u89 89),(R u75 Z1406 75),(R u75 Z1406 75)⟩,(R u48 Z2359 48),Z3335,Z5362⟩⟩,⟨⟨⟨Z379,(R Z5998 u101 101),Z379,Z379⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z7694 u89 89),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,Z2645,Z3716⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z6858 u101 101),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1972 u70 70) u101 101),Z7795,(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,(R u49 Z2898 49),Z4822⟩,⟨⟨Z1148,(R (R (R Z7120 u71 71) u89 89) u101 101),Z1148,Z1148⟩,Z2203,Z3114,Z5198⟩,⟨⟨(R u96 Z1452 96),(R Z7450 u77 77),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2406 48),Z3434,Z5404⟩⟩,⟨⟨⟨(R u75 Z548 75),(R Z6338 u77 77),(R u75 Z548 75),(R u75 Z548 75)⟩,⟨Z1797,(R (R Z7711 u89 89) u101 101),Z1797,Z1797⟩,Z2675,Z3794⟩,⟨⟨Z971,(R (R (R Z6935 u70 70) u77 77) u89 89),Z971,Z971⟩,⟨(R u48 Z2044 48),(R (R Z7828 u55 55) u119 119),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z2946,Z4932⟩,⟨⟨(R u96 Z1236 96),(R (R Z7147 u71 71) u101 101),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2236,Z3181,Z5260⟩,⟨⟨(R u96 Z1546 96),(R Z7468 u77 77),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u48 Z2456 48),Z3503,Z5549⟩⟩,⟨⟨⟨Z622,(R Z6726 u70 70),Z622,Z622⟩,⟨Z1848,(R (R (R Z7727 u55 55) u89 89) u119 119),Z1848,Z1848⟩,Z2744,Z3854⟩,⟨⟨Z1018,(R (R Z6987 u70 70) u89 89),Z1018,Z1018⟩,Z2086,Z2998,Z5076⟩,⟨⟨(R Z1330 u10 10),(R Z7404 u77 77),(R Z1330 u10 10),(R Z1330 u10 10)⟩,(R u112 Z2281 112),Z3250,Z5303⟩,⟨⟨(R u32 Z1579 32),(R (R (R Z7484 u55 55) u77 77) u119 119),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u112 Z2481 112),Z3615,Z5689⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z5712,Z159,Z159⟩,⟨(R u96 Z1600 96),(R (R Z7497 u55 55) u119 119),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z3620⟩,⟨⟨(R u9 Z631 9),(R Z6779 u77 77),(R u9 Z631 9),(R u9 Z631 9)⟩,⟨Z1857,(R Z7732 u89 89),Z1857,Z1857⟩,(R Z2757 u50 50),Z3868⟩,⟨⟨Z1028,(R Z6996 u70 70),Z1028,Z1028⟩,(R u9 Z2102 9),(R Z3020 u51 51),Z5087⟩,⟨⟨(R Z1355 u89 89),(R Z7409 u77 77),(R Z1355 u89 89),(R Z1355 u89 89)⟩,Z2295,(R u48 (R u32 Z3274 32) 48),Z5309⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5841,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1645 96),(R (R (R Z7608 u55 55) u101 101) u119 119),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u113 Z2557 113),Z3665⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6830 u89 89),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1924,(R Z7771 u101 101),Z1924,Z1924⟩,Z2840,Z4751⟩,⟨⟨Z1095,(R (R Z7072 u71 71) u77 77),Z1095,Z1095⟩,Z2168,Z3080,Z5172⟩,⟨⟨(R u32 Z1420 32),(R (R Z7439 u77 77) u89 89),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2375 112),Z3357,Z5380⟩⟩,⟨⟨⟨(R u9 (R u1 Z424 1) 9),(R Z6130 u71 71),(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z7700 u89 89),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,(R (R Z2652 u50 50) u51 51),Z3760⟩,⟨⟨Z927,(R (R Z6870 u55 55) u119 119),Z927,Z927⟩,⟨Z1984,(R (R (R Z7808 u55 55) u101 101) u119 119),Z1984,Z1984⟩,(R u49 Z2908 49),Z4863⟩,⟨⟨(R u32 Z1203 32),(R (R Z7125 u71 71) u89 89),(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u75 Z2219 75),Z3133,Z5204⟩,⟨⟨Z1482,(R Z7455 u77 77),Z1482,Z1482⟩,(R u48 Z2411 48),Z3460,Z5414⟩⟩,⟨⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),(R (R (R Z6518 u55 55) u89 89) u119 119),(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨Z1818,(R Z7716 u89 89),Z1818,Z1818⟩,(R u49 Z2686 49),Z3826⟩,⟨⟨(R (R Z988 u67 67) u81 81),(R (R Z6940 u70 70) u77 77),(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R u112 Z2061 112),(R (R Z7833 u55 55) u119 119),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z2984,Z5045⟩,⟨⟨(R u96 Z1245 96),(R (R (R Z7159 u55 55) u71 71) u119 119),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2249 48),Z3191,Z5272⟩,⟨⟨(R u96 Z1558 96),(R Z7473 u77 77),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u48 Z2463 48),Z3528,Z5575⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z5744,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u96 Z1604 96),(R (R (R Z7518 u55 55) u89 89) u119 119),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u113 Z2511 113),Z3637⟩,⟨⟨Z679,(R Z6784 u77 77),Z679,Z679⟩,⟨Z1863,(R (R (R Z7744 u55 55) u101 101) u119 119),Z1863,Z1863⟩,Z2771,Z3875⟩,⟨⟨Z1035,(R (R Z7009 u70 70) u101 101),Z1035,Z1035⟩,(R (R Z2133 u73 73) u97 97),Z3032,Z5134⟩,⟨⟨Z1378,(R Z7416 u77 77),Z1378,Z1378⟩,Z2315,(R u112 (R u96 Z3300 96) 112),Z5333⟩⟩,⟨⟨⟨Z310,Z5852,Z310,Z310⟩,⟨(R u96 Z1650 96),Z7632,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u113 Z2604 113),Z3680⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R (R Z6835 u55 55) u89 89) u119 119),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1930,(R (R Z7778 u55 55) u119 119),Z1930,Z1930⟩,Z2879,Z4774⟩,⟨⟨(R u85 Z1122 85),(R (R (R (R Z7078 u55 55) u71 71) u77 77) u119 119),(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R u74 Z2172 74),Z3101,Z5183⟩,⟨⟨(R u32 Z1432 32),(R (R Z7443 u77 77) u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2385 112),Z3380,Z5395⟩⟩,⟨⟨⟨(R u74 Z501 74),(R (R Z6307 u77 77) u89 89),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1765,(R Z7704 u89 89),Z1765,Z1765⟩,Z2662,Z3765⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z6882,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R (R Z2025 u71 71) u101 101),(R (R (R Z7814 u55 55) u101 101) u119 119),(R (R Z2025 u71 71) u101 101),(R (R Z2025 u71 71) u101 101)⟩,(R u113 Z2921 113),Z4880⟩,⟨⟨(R u32 Z1215 32),(R Z7135 u71 71),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u75 Z2228 75),Z3152,Z5225⟩,⟨⟨(R u32 Z1520 32),(R Z7459 u77 77),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2431 112),Z3489,Z5488⟩⟩,⟨⟨⟨(R Z590 u11 11),Z6562,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨Z1826,(R Z7720 u89 89),Z1826,Z1826⟩,(R u113 (R u85 Z2714 85) 113),Z3831⟩,⟨⟨Z993,(R (R Z6948 u70 70) u89 89),Z993,Z993⟩,⟨(R u112 Z2070 112),Z7847,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z2990,Z5063⟩,⟨⟨Z1258,(R (R (R Z7168 u55 55) u71 71) u119 119),Z1258,Z1258⟩,(R u48 Z2261 48),Z3207,Z5291⟩,⟨⟨Z1572,(R Z7477 u77 77),Z1572,Z1572⟩,(R u112 Z2472 112),Z3564,Z5603⟩⟩⟩,⟨⟨⟨⟨Z187,Z5772,Z187,Z187⟩,⟨(R u96 Z1608 96),(R (R Z7563 u55 55) u119 119),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u113 Z2549 113),Z3644⟩,⟨⟨(R (R Z721 u70 70) u77 77),(R Z6788 u77 77),(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,⟨Z1868,(R (R Z7750 u55 55) u119 119),Z1868,Z1868⟩,Z2778,Z3879⟩,⟨⟨Z1039,(R Z7019 u70 70),Z1039,Z1039⟩,Z2144,Z3041,Z5143⟩,⟨⟨(R u75 Z1403 75),(R Z7420 u77 77),(R u75 Z1403 75),(R u75 Z1403 75)⟩,(R (R Z2345 u77 77) u101 101),Z3326,Z5356⟩⟩,⟨⟨⟨Z353,(R Z5958 u71 71),Z353,Z353⟩,⟨(R u96 Z1658 96),(R Z7691 u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u113 Z2617 113),Z3712⟩,⟨⟨Z883,Z6843,Z883,Z883⟩,⟨Z1948,Z7790,Z1948,Z1948⟩,Z2892,Z4795⟩,⟨⟨Z1134,(R (R (R Z7103 u55 55) u71 71) u119 119),Z1134,Z1134⟩,(R u74 Z2182 74),Z3107,Z5188⟩,⟨⟨(R u96 Z1446 96),(R Z7447 u77 77),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2389 112),Z3395,Z5401⟩⟩,⟨⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),(R Z6331 u77 77),(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R (R Z7708 u55 55) u89 89) u101 101) u119 119),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z2672,Z3773⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z6896 u70 70) u71 71),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z2030,(R (R Z7823 u55 55) u119 119),Z2030,Z2030⟩,(R u113 Z2933 113),Z4892⟩,⟨⟨(R u96 Z1229 96),(R Z7142 u71 71),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u75 Z2233 75),Z3158,Z5248⟩,⟨⟨(R u32 Z1533 32),(R (R (R (R Z7464 u55 55) u77 77) u101 101) u119 119),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2435 112),Z3498,Z5537⟩⟩,⟨⟨⟨(R u75 (R u74 Z595 74) 75),(R (R Z6638 u55 55) u119 119),(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨Z1845,(R Z7724 u89 89),Z1845,Z1845⟩,Z2737,Z3848⟩,⟨⟨Z1015,(R (R (R Z6984 u70 70) u89 89) u101 101),Z1015,Z1015⟩,⟨(R u112 Z2076 112),Z7852,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z2995,Z5069⟩,⟨⟨Z1307,(R Z7401 u77 77),Z1307,Z1307⟩,(R u112 Z2275 112),(R Z3235 u55 55),Z5298⟩,⟨⟨(R u32 Z1576 32),(R Z7481 u77 77),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u112 Z2477 112),Z3579,Z5685⟩⟩⟩,⟨⟨⟨⟨(R Z193 u66 66),Z5826,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u32 Z1639 32),(R (R (R Z7584 u55 55) u89 89) u119 119),(R u32 Z1639 32),(R u32 Z1639 32)⟩,(R u113 Z2553 113),Z3652⟩,⟨⟨(R Z749 u11 11),(R Z6810 u101 101),(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R (R Z1893 u5 5) u33 33),Z7762,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,Z2783,Z3883⟩,⟨⟨(R u85 (R u69 Z1076 69) 85),(R Z7028 u70 70),(R u85 (R u69 Z1076 69) 85),(R u85 (R u69 Z1076 69) 85)⟩,(R Z2160 u10 10),Z3049,Z5160⟩,⟨⟨(R Z1408 u89 89),(R (R Z7435 u77 77) u89 89),(R Z1408 u89 89),(R Z1408 u89 89)⟩,(R u48 Z2360 48),Z3337,Z5368⟩⟩,⟨⟨⟨(R (R Z400 u70 70) u71 71),Z6006,(R (R Z400 u70 70) u71 71),(R (R Z400 u70 70) u71 71)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z7696 u89 89),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,Z2646,Z3719⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z6859 u55 55) u101 101) u119 119),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1973 u70 70) u101 101),(R Z7797 u101 101),(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,(R u49 Z2901 49),Z4839⟩,⟨⟨(R u85 Z1175 85),(R (R Z7121 u71 71) u89 89),(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R Z2212 u11 11),Z3115,Z5200⟩,⟨⟨(R u96 Z1456 96),(R Z7451 u77 77),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2407 48),Z3436,Z5406⟩⟩,⟨⟨⟨(R u75 Z557 75),(R Z6342 u77 77),(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z7712 u89 89),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,Z2676,Z3799⟩,⟨⟨Z980,(R (R Z6936 u70 70) u77 77),Z980,Z980⟩,⟨(R u48 Z2045 48),(R (R Z7829 u55 55) u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z2962,Z4948⟩,⟨⟨(R u96 Z1238 96),(R (R (R (R Z7148 u55 55) u71 71) u101 101) u119 119),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2242,Z3182,Z5263⟩,⟨⟨(R u96 Z1548 96),(R Z7469 u77 77),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u48 Z2457 48),Z3505,Z5564⟩⟩,⟨⟨⟨(R u9 Z624 9),(R (R Z6733 u71 71) u77 77),(R u9 Z624 9),(R u9 Z624 9)⟩,⟨Z1850,(R (R (R Z7728 u55 55) u89 89) u119 119),Z1850,Z1850⟩,Z2749,Z3855⟩,⟨⟨Z1019,(R (R (R (R Z6988 u55 55) u70 70) u89 89) u119 119),Z1019,Z1019⟩,(R u9 Z2090 9),Z2999,Z5080⟩,⟨⟨(R u74 Z1347 74),(R Z7405 u77 77),(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R u112 Z2285 112),Z3253,Z5304⟩,⟨⟨(R u32 Z1580 32),(R (R (R Z7485 u55 55) u77 77) u119 119),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2483 112),Z3616,Z5691⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z5720,Z160,Z160⟩,⟨(R u96 Z1601 96),(R (R Z7514 u89 89) u101 101),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u113 Z2506 113),Z3632⟩,⟨⟨Z634,(R Z6780 u77 77),Z634,Z634⟩,⟨Z1858,Z7736,Z1858,Z1858⟩,(R Z2759 u50 50),Z3869⟩,⟨⟨Z1029,(R Z6998 u70 70),Z1029,Z1029⟩,(R Z2104 u33 33),(R Z3023 u51 51),Z5108⟩,⟨⟨Z1360,(R (R Z7412 u77 77) u89 89),Z1360,Z1360⟩,Z2312,(R u48 (R u32 Z3280 32) 48),Z5312⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5842,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1646 96),(R (R Z7619 u55 55) u119 119),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u113 Z2558 113),Z3668⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6831 u89 89) u101 101),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1925,(R (R (R Z7772 u55 55) u101 101) u119 119),Z1925,Z1925⟩,(R Z2864 u55 55),Z4764⟩,⟨⟨Z1111,(R (R Z7073 u71 71) u77 77),Z1111,Z1111⟩,(R u74 Z2169 74),Z3081,Z5174⟩,⟨⟨(R u32 Z1425 32),(R (R (R (R Z7440 u55 55) u77 77) u89 89) u119 119),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2376 112),Z3359,Z5390⟩⟩,⟨⟨⟨(R u9 (R u1 Z426 1) 9),(R Z6146 u71 71),(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R (R Z7701 u55 55) u89 89) u119 119),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,Z2659,Z3761⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R (R Z6874 u55 55) u119 119),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1988,(R Z7809 u101 101),Z1988,Z1988⟩,(R u49 Z2910 49),Z4864⟩,⟨⟨(R u32 Z1206 32),(R (R Z7127 u71 71) u89 89),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u75 Z2224 75),Z3139,Z5206⟩,⟨⟨(R u85 Z1501 85),(R Z7456 u77 77),(R u85 Z1501 85),(R u85 Z1501 85)⟩,(R u112 Z2428 112),Z3465,Z5415⟩⟩,⟨⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),(R (R (R Z6520 u55 55) u89 89) u119 119),(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨Z1821,(R Z7717 u89 89),Z1821,Z1821⟩,(R u49 Z2687 49),Z3827⟩,⟨⟨Z989,(R (R Z6941 u70 70) u77 77),Z989,Z989⟩,⟨(R u112 Z2064 112),(R (R Z7838 u55 55) u119 119),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z2985,Z5052⟩,⟨⟨(R u96 Z1247 96),(R (R (R Z7163 u55 55) u71 71) u119 119),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u48 Z2253 48),Z3194,Z5273⟩,⟨⟨(R u96 Z1559 96),(R Z7474 u77 77),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u48 Z2465 48),Z3533,Z5576⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5745,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1605 96),(R (R Z7527 u55 55) u119 119),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u113 Z2512 113),Z3639⟩,⟨⟨(R Z694 u10 10),(R (R Z6785 u77 77) u101 101),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1865,(R Z7746 u101 101),Z1865,Z1865⟩,Z2774,Z3876⟩,⟨⟨Z1036,(R (R Z7011 u70 70) u101 101),Z1036,Z1036⟩,(R (R Z2134 u73 73) u97 97),Z3033,Z5136⟩,⟨⟨(R Z1385 u11 11),(R Z7417 u77 77),(R Z1385 u11 11),(R Z1385 u11 11)⟩,Z2327,(R u112 (R u96 Z3306 96) 112),Z5338⟩⟩,⟨⟨⟨Z320,Z5862,Z320,Z320⟩,⟨(R u96 Z1652 96),(R Z7688 u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u113 Z2605 113),Z3703⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6836 u89 89),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1931,Z7779,Z1931,Z1931⟩,(R Z2888 u119 119),Z4779⟩,⟨⟨(R u85 Z1125 85),(R (R Z7079 u71 71) u77 77),(R u85 Z1125 85),(R u85 Z1125 85)⟩,(R u74 Z2177 74),Z3103,Z5184⟩,⟨⟨(R u96 Z1440 96),(R Z7444 u77 77),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2386 112),Z3385,Z5396⟩⟩,⟨⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R Z6321 u77 77),(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1770,(R (R Z7705 u89 89) u101 101),Z1770,Z1770⟩,Z2663,Z3767⟩,⟨⟨Z936,(R (R (R Z6886 u70 70) u71 71) u77 77),Z936,Z936⟩,⟨(R (R (R Z2026 u71 71) u101 101) u119 119),(R Z7815 u101 101),(R (R (R Z2026 u71 71) u101 101) u119 119),(R (R (R Z2026 u71 71) u101 101) u119 119)⟩,(R u113 Z2924 113),Z4881⟩,⟨⟨(R u32 Z1218 32),(R (R Z7137 u71 71) u101 101),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2229,Z3153,Z5230⟩,⟨⟨(R u32 Z1522 32),(R Z7460 u77 77),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2432 112),Z3493,Z5497⟩⟩,⟨⟨⟨(R Z591 u10 10),Z6578,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1828,(R Z7721 u89 89),Z1828,Z1828⟩,(R u113 (R u85 Z2725 85) 113),Z3832⟩,⟨⟨Z999,(R (R Z6960 u70 70) u89 89),Z999,Z999⟩,⟨(R u112 Z2071 112),Z7848,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z2991,Z5065⟩,⟨⟨(R u9 Z1264 9),(R Z7171 u71 71),(R u9 Z1264 9),(R u9 Z1264 9)⟩,(R u112 Z2269 112),Z3208,Z5292⟩,⟨⟨(R u32 Z1573 32),(R Z7478 u77 77),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u112 Z2473 112),Z3568,Z5614⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5777,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1624,Z7564,Z1624,Z1624⟩,(R u113 Z2550 113),Z3645⟩,⟨⟨Z738,(R (R (R Z6789 u55 55) u77 77) u119 119),Z738,Z738⟩,⟨Z1869,Z7753,Z1869,Z1869⟩,Z2780,Z3880⟩,⟨⟨Z1040,(R Z7021 u70 70),Z1040,Z1040⟩,Z2150,Z3043,Z5146⟩,⟨⟨Z1404,(R Z7421 u77 77),Z1404,Z1404⟩,(R (R Z2346 u77 77) u101 101),Z3328,Z5359⟩⟩,⟨⟨⟨Z354,Z5990,Z354,Z354⟩,⟨Z1712,(R Z7692 u89 89),Z1712,Z1712⟩,(R Z2626 u119 119),Z3713⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z6855,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1962,(R (R Z7792 u55 55) u119 119),Z1962,Z1962⟩,Z2893,Z4796⟩,⟨⟨Z1139,(R (R Z7118 u71 71) u89 89),Z1139,Z1139⟩,Z2183,Z3108,Z5192⟩,⟨⟨(R u96 Z1450 96),(R Z7448 u77 77),(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2401,Z3397,Z5402⟩⟩,⟨⟨⟨(R u75 Z544 75),(R (R (R Z6334 u55 55) u77 77) u119 119),(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7709 u89 89) u101 101),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z2673,Z3774⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z6932 u70 70) u77 77),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2032 48),Z7826,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u113 Z2936 113),Z4899⟩,⟨⟨(R u96 Z1232 96),(R Z7143 u71 71),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u75 Z2234 75),Z3163,Z5251⟩,⟨⟨(R u32 Z1534 32),(R (R Z7465 u77 77) u101 101),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2436 112),Z3500,Z5543⟩⟩,⟨⟨⟨(R u9 Z619 9),(R (R Z6716 u70 70) u77 77),(R u9 Z619 9),(R u9 Z619 9)⟩,⟨Z1846,(R Z7725 u89 89),Z1846,Z1846⟩,Z2742,Z3849⟩,⟨⟨Z1016,(R (R Z6985 u70 70) u89 89),Z1016,Z1016⟩,Z2079,Z2996,Z5071⟩,⟨⟨Z1316,(R Z7402 u77 77),Z1316,Z1316⟩,(R u112 Z2279 112),(R Z3236 u55 55),Z5301⟩,⟨⟨(R u32 Z1577 32),(R Z7482 u77 77),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u112 Z2478 112),Z3613,Z5686⟩⟩⟩,⟨⟨⟨⟨Z261,Z5827,Z261,Z261⟩,⟨(R u32 Z1642 32),(R Z7586 u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u113 Z2554 113),Z3660⟩,⟨⟨(R u75 Z769 75),Z6813,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨(R (R Z1894 u5 5) u33 33),Z7767,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,Z2784,Z3884⟩,⟨⟨(R u85 (R u69 Z1078 69) 85),(R (R (R Z7032 u55 55) u70 70) u119 119),(R u85 (R u69 Z1078 69) 85),(R u85 (R u69 Z1078 69) 85)⟩,(R Z2161 u10 10),Z3051,Z5165⟩,⟨⟨(R u32 Z1414 32),(R (R (R Z7436 u77 77) u89 89) u101 101),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u48 Z2361 48),Z3339,Z5374⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u71 71),(R (R Z6014 u55 55) u119 119),(R (R Z401 u70 70) u71 71),(R (R Z401 u70 70) u71 71)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z7697 u89 89) u101 101),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,Z2647,Z3756⟩,⟨⟨Z920,(R Z6861 u101 101),Z920,Z920⟩,⟨(R (R Z1974 u70 70) u101 101),(R Z7798 u101 101),(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,(R u49 Z2902 49),Z4854⟩,⟨⟨(R u85 Z1185 85),(R (R Z7122 u71 71) u89 89),(R u85 Z1185 85),(R u85 Z1185 85)⟩,(R Z2214 u11 11),Z3121,Z5201⟩,⟨⟨(R u96 Z1457 96),(R Z7452 u77 77),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2408 48),Z3437,Z5407⟩⟩,⟨⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z6410,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R (R Z1814 u67 67) u97 97),(R Z7713 u89 89),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,Z2677,Z3810⟩,⟨⟨(R (R Z983 u67 67) u81 81),(R (R Z6937 u70 70) u77 77),(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u48 Z2047 48),Z7830,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R Z2968 u50 50),Z4950⟩,⟨⟨(R u96 Z1241 96),(R (R Z7151 u71 71) u101 101),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u48 Z2243 48),Z3184,Z5266⟩,⟨⟨(R u96 Z1549 96),(R (R (R Z7470 u55 55) u77 77) u119 119),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u48 Z2460 48),Z3506,Z5565⟩⟩,⟨⟨⟨(R u9 Z625 9),(R (R Z6737 u71 71) u89 89),(R u9 Z625 9),(R u9 Z625 9)⟩,⟨Z1852,(R (R (R Z7729 u55 55) u89 89) u119 119),Z1852,Z1852⟩,Z2750,Z3856⟩,⟨⟨Z1024,(R (R Z6989 u70 70) u89 89),Z1024,Z1024⟩,(R u9 Z2093 9),Z3006,Z5081⟩,⟨⟨(R u74 Z1350 74),(R Z7406 u77 77),(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u112 Z2286 112),Z3260,Z5305⟩,⟨⟨(R u32 Z1581 32),(R Z7486 u77 77),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u112 Z2485 112),Z3617,Z5692⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18659 ok18659)
