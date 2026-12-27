import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s25123 : Store4 := (node (node (node (node (node (node (lf 1122313) (lf 6862963506918730334248) (lf 1122313) (lf 1122313)) (node (lf 12685058205) (lf 137449758998554) (lf 12685058205) (lf 12685058205)) (node (lf 6375989279) (lf 945864778902454298) (lf 6375989279) (lf 6375989279)) (lf 3178765)) (node (node (lf 50029859676187) (lf 9150503893848021368884) (lf 50029859676187) (lf 50029859676187)) (node (lf 117661570236615) (lf 74767730311176) (lf 117661570236615) (lf 117661570236615)) (node (lf 136905372803273) (lf 882796791396335654) (lf 136905372803273) (lf 136905372803273)) (lf 3162443)) (node (node (lf 97318121824393) (lf 9298122896727891165262) (lf 97318121824393) (lf 97318121824393)) (node (lf 130855844044998) (lf 108856348885004) (lf 130855844044998) (lf 130855844044998)) (node (lf 68727597867093) (lf 9076870049835984470086) (lf 68727597867093) (lf 68727597867093)) (lf 3416479)) (node (node (lf 11363716799950966136868) (lf 91270269943820) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14564384967) (lf 1044926379994693646) (lf 14564384967) (lf 14564384967)) (lf 69827243696219) (lf 7526983236581629083676))) (node (node (node (lf 42333143965709) (lf 8855364989270316662824) (lf 42333143965709) (lf 42333143965709)) (node (lf 17114325179) (lf 891803996489564198) (lf 17114325179) (lf 17114325179)) (node (lf 1827033) (lf 1126015363751493658) (lf 1827033) (lf 1827033)) (lf 3359007)) (node (node (lf 10551960982613844549658) (lf 8855364999165921312826) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 114912455614661) (lf 738665108095582216) (lf 114912455614661) (lf 114912455614661)) (node (lf 200119438671916) (lf 1125991174495617062) (lf 200119438671916) (lf 200119438671916)) (lf 3408225)) (node (node (lf 15772115117) (lf 9298140915524447191126) (lf 15772115117) (lf 15772115117)) (node (lf 14027432137) (lf 891802890870751244) (lf 14027432137) (lf 14027432137)) (node (lf 1135043461982748884) (lf 1126034055449444426) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 8043483056850111528976)) (node (node (lf 1515703) (lf 90170758299662) (lf 1515703) (lf 1515703)) (node (lf 8120901717) (lf 1126008766681628686) (lf 8120901717) (lf 8120901717)) (lf 1144052860663316666) (lf 9297996768450533867548))) (node (node (node (lf 82209907429036952849055752) (lf 7527109346167288709164) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1548465) (lf 1157560357318737988) (lf 1548465) (lf 1548465)) (node (lf 1925351) (lf 9224119724561060380708) (lf 1925351) (lf 1925351)) (lf 3506473)) (node (node (lf 160532187643941) (lf 9150503904843137646664) (lf 160532187643941) (lf 160532187643941)) (node (lf 8560262142083443769480) (lf 747672309900558344) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 140203907735727) (lf 9224263857341322543172) (lf 140203907735727) (lf 140203907735727)) (lf 3342697)) (node (node (lf 11879702695) (lf 141302814277665) (lf 11879702695) (lf 11879702695)) (node (lf 120410953392339) (lf 1126008766681628684) (lf 120410953392339) (lf 120410953392339)) (node (lf 13798705064518622036022) (lf 9224480056511715786868) (lf 13798705064518622036022) (lf 13798705064518622036022)) (lf 7527109330774125920272)) (node (node (lf 8120639513) (lf 90170758299674) (lf 8120639513) (lf 8120639513)) (node (lf 67626341195803) (lf 1126030756914511886) (lf 67626341195803) (lf 67626341195803)) (lf 115457138711704186634616894) (lf 6862972508620426952734))) (node (node (node (lf 14429905049) (lf 9371783754641110941742) (lf 14429905049) (lf 14429905049)) (node (lf 117111747322053) (lf 1157555960211685458) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577781959) (lf 1107975676206071844) (lf 16577781959) (lf 16577781959)) (lf 3547567)) (node (node (lf 100067236446375) (lf 9150512914241415659596) (lf 100067236446375) (lf 100067236446375)) (node (lf 120960239378628) (lf 945830694042025992) (lf 120960239378628) (lf 120960239378628)) (node (lf 111225898279995991730552880) (lf 9076897070334237114436) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3162487)) (node (node (lf 11879686313) (lf 88519813447688) (lf 11879686313) (lf 11879686313)) (node (lf 14832804051) (lf 134148203429902) (lf 14832804051) (lf 14832804051)) (lf 66528306077785) (lf 7526974227183351070744)) (node (node (lf 16845873339) (lf 115459526115354) (lf 16845873339) (lf 16845873339)) (node (lf 8389369941) (lf 91264431472666) (lf 8389369941) (lf 8389369941)) (lf 2105593) (lf 7896107270340352737310)))) (node (node (node (node (lf 40134926082057) (lf 8043618178033072422952) (lf 40134926082057) (lf 40134926082057)) (node (lf 4228341815) (lf 1157532867380150308) (lf 4228341815) (lf 4228341815)) (node (lf 17114587355) (lf 1107994367903711258) (lf 17114587355) (lf 17114587355)) (lf 3293455)) (node (node (lf 3959676955) (lf 9372080995515052818484) (lf 3959676955) (lf 3959676955)) (node (lf 1646665) (lf 1125974681820692488) (lf 1646665) (lf 1646665)) (node (lf 9150666052579048063144) (lf 9076680881059448520742) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3293515)) (node (node (lf 128104447385737) (lf 9298140911126400680014) (lf 128104447385737) (lf 128104447385737)) (node (lf 1712209) (lf 137447140868108) (lf 1712209) (lf 1712209)) (node (lf 13724936103172250681428) (lf 9224480031222948347974) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 3506559)) (node (node (lf 12685058213) (lf 141300532297740) (lf 12685058213) (lf 12685058213)) (node (lf 135804116164807) (lf 1125991174495322126) (lf 135804116164807) (lf 135804116164807)) (lf 13946306041455445950522) (lf 9297870667660967264284))) (node (node (node (lf 25840603766799) (lf 8043744278822639026216) (lf 25840603766799) (lf 25840603766799)) (node (lf 17114325167) (lf 1157540564095877158) (lf 17114325167) (lf 17114325167)) (node (lf 1810641) (lf 1126027458379579418) (lf 1810641) (lf 1810641)) (lf 3195173)) (node (node (lf 1318945) (lf 8043744288718243676218) (lf 1318945) (lf 1318945)) (node (lf 114912455614601) (lf 74771756957704) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826572574799) (lf 9076743931454231822374) (lf 69826572574799) (lf 69826572574799)) (lf 3514795)) (node (node (lf 1925307) (lf 9372062999808240975958) (lf 1925307) (lf 1925307)) (node (lf 14027399313) (lf 945847186716147724) (lf 14027399313) (lf 14027399313)) (node (lf 1135041811574325428) (lf 9224416987425234813010) (lf 1135041811574325428) (lf 1135041811574325428)) (lf 7526983229984559317008)) (node (node (lf 1564855) (lf 107762944606222) (lf 1564855) (lf 1564855)) (node (lf 8120901657) (lf 134148203823118) (lf 8120901657) (lf 8120901657)) (lf 8389615733) (lf 8043699236229295472668))) (node (node (node (lf 936845490254913672) (lf 8043699245025388494892) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 1515681) (lf 1157552660871446598) (lf 1515681) (lf 1515681)) (node (lf 15638241445) (lf 8781532974780047196196) (lf 15638241445) (lf 15638241445)) (lf 3424565)) (node (node (lf 125906229469349) (lf 9298086864632337252424) (lf 125906229469349) (lf 125906229469349)) (node (lf 1486237360290627659) (lf 7305793433487435923464) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 140203773452495) (lf 1098986069003157572) (lf 140203773452495) (lf 140203773452495)) (lf 3342701)) (node (node (lf 16040583343) (lf 141296371073032) (lf 16040583343) (lf 16040583343)) (node (lf 14631485651) (lf 1098993765584617484) (lf 14631485651) (lf 14631485651)) (lf 136905775440055) (lf 7600959357463881646096)) (node (node (lf 16711622839) (lf 141298384551962) (lf 16711622839) (lf 16711622839)) (node (lf 67626072629275) (lf 747687700647411738) (lf 67626072629275) (lf 67626072629275)) (lf 140204578824383) (lf 8855220868584682405918))) (node (node (node (lf 117659959279768) (lf 9298077843139431333934) (lf 117659959279768) (lf 117659959279768)) (node (lf 116561924391109) (lf 1157560358258262098) (lf 116561924391109) (lf 116561924391109)) (node (lf 1908841) (lf 9002956954059747770404) (lf 1908841) (lf 1908841)) (lf 3260741)) (node (node (lf 1384489) (lf 8855419052257054507084) (lf 1384489) (lf 1384489)) (node (lf 44535523139655) (lf 1125974681821200392) (lf 44535523139655) (lf 44535523139655)) (node (lf 1153054011731607728) (lf 1044943972181033030) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3375481)) (node (node (lf 16174686377) (lf 1157552656710696968) (lf 16174686377) (lf 16174686377)) (node (lf 14564368581) (lf 891802890870751246) (lf 14564368581) (lf 14564368581)) (lf 113643749955257345633878072) (lf 8043492068447412797464)) (node (node (lf 4094124061) (lf 141302814277658) (lf 4094124061) (lf 4094124061)) (node (lf 14832853197) (lf 1098969576328445978) (lf 14832853197) (lf 14832853197)) (lf 3252619) (lf 8043708244528061857822)))) (node (node (node (node (lf 110512261177481) (lf 8043681228427855724584) (lf 110512261177481) (lf 110512261177481)) (node (lf 4228309023) (lf 1157552658589745188) (lf 4228309023) (lf 4228309023)) (node (lf 14967038111) (lf 130849266286618) (lf 14967038111) (lf 14967038111)) (lf 3408153)) (node (node (lf 1286173) (lf 9372026953419035902006) (lf 1286173) (lf 1286173)) (node (lf 40136939708425) (lf 891787497707782152) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846282987) (lf 9002902911963730853926) (lf 16846282987) (lf 16846282987)) (lf 3490133)) (node (node (lf 8560118009301034123428) (lf 9298276019115222040654) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5436448785) (lf 108856348983308) (lf 5436448785) (lf 5436448785)) (node (lf 139104933028053) (lf 1108000964973576266) (lf 139104933028053) (lf 139104933028053)) (lf 6862873421732043227152)) (node (node (lf 16443154597) (lf 141302814277644) (lf 16443154597) (lf 16443154597)) (node (lf 14967038151) (lf 1044942872669356046) (lf 14967038151) (lf 14967038151)) (lf 139105067163867) (lf 6715398554930970476572))) (node (node (node (lf 1216014783430770703) (lf 9150566937645734903848) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1056831) (lf 1157560355305472038) (lf 1056831) (lf 1056831)) (node (lf 2105561) (lf 1108019656671526938) (lf 2105561) (lf 2105561)) (lf 3162407)) (node (node (lf 270353) (lf 9150566947541339553850) (lf 270353) (lf 270353)) (node (lf 114912455598217) (lf 1098953083653931016) (lf 114912455598217) (lf 114912455598217)) (node (lf 1648386740367253582) (lf 9076870032243798425638) (lf 1648386740367253582) (lf 1648386740367253582)) (lf 3228003)) (node (node (lf 4094009381) (lf 9372026973210245202010) (lf 4094009381) (lf 4094009381)) (node (lf 5839167571) (lf 891820483057057804) (lf 5839167571) (lf 5839167571)) (node (lf 66528440377399) (lf 9076897078030818508882) (lf 66528440377399) (lf 66528440377399)) (lf 7379472327789397770256)) (node (node (lf 16577388711) (lf 17247584270) (lf 16577388711) (lf 16577388711)) (node (lf 14564368585) (lf 1071972167417741326) (lf 14564368585) (lf 14564368585)) (lf 1153060609606975676) (lf 8855419025868775440412))) (node (node (node (lf 14295670937) (lf 8043708252224643252268) (lf 14295670937) (lf 14295670937)) (node (lf 2105505) (lf 1157562556476244038) (lf 2105505) (lf 2105505)) (node (lf 1099005867796758692) (lf 7748524313849688014884) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3359035)) (node (node (lf 125356406538405) (lf 8855419050058031251528) (lf 125356406538405) (lf 125356406538405)) (node (lf 1679437) (lf 9224254817156718952456) (lf 1679437) (lf 1679437)) (node (lf 9372026984762366017710) (lf 8781596042767016542276) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3285391)) (node (node (lf 3288703017) (lf 141296371089416) (lf 3288703017) (lf 3288703017)) (node (lf 51132995625029) (lf 90162369609742) (lf 51132995625029) (lf 51132995625029)) (lf 1144050661371723990) (lf 9298077826646756917264)) (node (node (lf 12416524441) (lf 141300398063642) (lf 12416524441) (lf 12416524441)) (node (lf 122060556427474) (lf 945846087204503578) (lf 122060556427474) (lf 122060556427474)) (lf 9445881518900173848766) (lf 7527109338470707314718))) (node (node (node (lf 1261056277933719577) (lf 8043744282121173909550) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 1630279) (lf 1157560359734657128) (lf 1630279) (lf 1630279)) (node (lf 66527500509225) (lf 9003056033251550101540) (lf 66527500509225) (lf 66527500509225)) (lf 3211591)) (node (node (lf 57727112241189) (lf 9298239989218691383372) (lf 57727112241189) (lf 57727112241189)) (node (lf 43435743043599) (lf 9076743914961557405704) (lf 43435743043599) (lf 43435743043599)) (node (lf 7852679251) (lf 8560235114981610897478) (lf 7852679251) (lf 7852679251)) (lf 3473785)) (node (node (lf 1491124) (lf 1157560353292206088) (lf 1491124) (lf 1491124)) (node (lf 1761367) (lf 1071946878649925646) (lf 1761367) (lf 1761367)) (lf 9445854497302006923448) (lf 8043618169236979400728)) (node (node (lf 4094009373) (lf 134151224066074) (lf 4094009373) (lf 4094009373)) (node (lf 16980353237) (lf 107757106135066) (lf 16980353237) (lf 16980353237)) (lf 3449251) (lf 8855419026968287068190)))) (node (node (node (node (lf 109962438246537) (lf 8855355982071061905448) (lf 109962438246537) (lf 109962438246537)) (node (lf 8523341855) (lf 1125990077601628196) (lf 8523341855) (lf 8523341855)) (node (lf 778329) (lf 1044950569250865178) (lf 778329) (lf 778329)) (lf 3522841)) (node (node (lf 10478164998020239958028) (lf 8043699252721969889338) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 57729259970569) (lf 1071931485486956552) (lf 57729259970569) (lf 57729259970569)) (node (lf 8389533741) (lf 1044926379994988582) (lf 8389533741) (lf 8389533741)) (lf 3490135)) (node (node (lf 8560118009301034107016) (lf 9372026969911710318676) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14027448525) (lf 130849265893388) (lf 14027448525) (lf 14027448525)) (node (lf 139104664461525) (lf 1108013059601662026) (lf 139104664461525) (lf 139104664461525)) (lf 6862891436130552741904)) (node (node (lf 65424767508519) (lf 141303753916428) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973401673) (lf 945864778902454286) (lf 5973401673) (lf 5973401673)) (lf 140204578660539) (lf 7600896313666168111132))) (node (node (node (lf 44531361898509) (lf 9298239969427482083368) (lf 44531361898509) (lf 44531361898509)) (node (lf 1564857) (lf 1157540566109143108) (lf 1564857) (lf 1564857)) (node (lf 9445732885817342951584) (lf 747687703063347236) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3309863)) (node (node (lf 1319057) (lf 9372026955618059157562) (lf 1319057) (lf 1319057)) (node (lf 8560262142083443769540) (lf 738665110645800968) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 140203907735787) (lf 891820483325509700) (lf 140203907735787) (lf 140203907735787)) (lf 3178857)) (node (node (lf 103365905588388) (lf 9372063014101892137072) (lf 103365905588388) (lf 103365905588388)) (node (lf 6107619411) (lf 1044943972181000204) (lf 6107619411) (lf 6107619411)) (node (lf 65428660084791) (lf 9076897090125446414440) (lf 65428660084791) (lf 65428660084791)) (lf 7600842263873569800208)) (node (node (lf 3825639449) (lf 141303216979982) (lf 3825639449) (lf 3825639449)) (node (lf 1794139) (lf 1071984262045827086) (lf 1794139) (lf 1794139)) (lf 69827243729007) (lf 9372026939125384740892))) (node (node (node (lf 14228553880) (lf 9372080991117006307372) (lf 14228553880) (lf 14228553880)) (node (lf 1459212463857270853) (lf 141303619682378) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 15638257831) (lf 945846087204814884) (lf 15638257831) (lf 15638257831)) (lf 3408193)) (node (node (lf 161631833489447) (lf 9372081006510169096264) (lf 161631833489447) (lf 161631833489447)) (node (lf 6241755211) (lf 8781541966586139164680) (lf 6241755211) (lf 6241755211)) (node (lf 9372022478413690945710) (lf 9076843027138708570180) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3506545)) (node (node (lf 7583703057) (lf 882794046778015752) (lf 7583703057) (lf 7583703057)) (node (lf 12544308438262711230546) (lf 4966268942) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 1144050110474928310) (lf 9372026932528314974224)) (node (node (lf 67624059232283) (lf 10805133338) (lf 67624059232283) (lf 67624059232283)) (node (lf 137453853434066) (lf 1107975676205760538) (lf 137453853434066) (lf 137453853434066)) (lf 1056889) (lf 9150422816960100646942))) (node (node (node (lf 1777817) (lf 9372062977818008420398) (lf 1777817) (lf 1777817)) (node (lf 179226167279687) (lf 1157562559160598638) (lf 179226167279687) (lf 179226167279687)) (node (lf 136904835915977) (lf 9076897052742051069988) (lf 136904835915977) (lf 136904835915977)) (lf 3342663)) (node (node (lf 89464347826477860678565896) (lf 9372081008709192351820) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 131405666967751) (lf 9224416946743304585224) (lf 131405666967751) (lf 131405666967751)) (node (lf 2007157) (lf 9224317901636362715206) (lf 2007157) (lf 2007157)) (lf 3219847)) (node (node (lf 64325255864357) (lf 10804740108) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311441748167) (lf 882796790993436686) (lf 119311441748167) (lf 119311441748167)) (lf 69827377979483) (lf 9372026936926361485336)) (node (node (lf 12685107373) (lf 135250735710234) (lf 12685107373) (lf 12685107373)) (node (lf 6376087583) (lf 1098986069003108378) (lf 6376087583) (lf 6376087583)) (lf 3178761) (lf 9298239963929923944478))))) (node (node (node (node (node (lf 22541666230281) (lf 9297933724652820332584) (lf 22541666230281) (lf 22541666230281)) (node (lf 16980091061) (lf 137447611514906) (lf 16980091061) (lf 16980091061)) (node (lf 8523603999) (lf 1044943972181000218) (lf 8523603999) (lf 8523603999)) (lf 3293453)) (node (node (lf 3959660571) (lf 9371864822732938641460) (lf 3959660571) (lf 3959660571)) (node (lf 126457663258823) (lf 74771756843016) (lf 126457663258823) (lf 126457663258823)) (node (lf 136905372803241) (lf 7748515307749944885286) (lf 136905372803241) (lf 136905372803241)) (lf 3195211)) (node (node (lf 101716168335497) (lf 9371909873022863589454) (lf 101716168335497) (lf 101716168335497)) (node (lf 130856783577295) (lf 4966170636) (lf 130856783577295) (lf 130856783577295)) (node (lf 68727597867061) (lf 9224444002425929318470) (lf 68727597867061) (lf 68727597867061)) (lf 3441021)) (node (node (lf 12416622757) (lf 107762944606220) (lf 12416622757) (lf 12416622757)) (node (lf 122609976631495) (lf 1071947978161569806) (lf 122609976631495) (lf 122609976631495)) (lf 69827243499579) (lf 7600770212876601507868))) (node (node (node (lf 42334217707533) (lf 9150512894450206359592) (lf 42334217707533) (lf 42334217707533)) (node (lf 12819292319) (lf 1157533967026012198) (lf 12819292319) (lf 12819292319)) (node (lf 1827025) (lf 1071984262045827098) (lf 1827025) (lf 1827025)) (lf 3408159)) (node (node (lf 86441664369572614550798350) (lf 9298086856935755857978) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 119310502125765) (lf 747672307484540936) (lf 119310502125765) (lf 119310502125765)) (node (lf 200118633070636) (lf 8560235097389424853030) (lf 200118633070636) (lf 200118633070636)) (lf 3440993)) (node (node (lf 1532079) (lf 9371927891819419615318) (lf 1532079) (lf 1532079)) (node (lf 16174948557) (lf 945846087204503564) (lf 16174948557) (lf 16174948557)) (node (lf 1135043461982748852) (lf 1126035154961088586) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 6198817656675055681552)) (node (node (lf 16577405111) (lf 141298250317838) (lf 16577405111) (lf 16577405111)) (node (lf 5973385241) (lf 115454224449550) (lf 5973385241) (lf 5973385241)) (lf 1135045110511911098) (lf 9371783744745506291740))) (node (node (node (lf 114910844559497) (lf 8043618180232095678508) (lf 114910844559497) (lf 114910844559497)) (node (lf 1548449) (lf 1157562556342026308) (lf 1548449) (lf 1548449)) (node (lf 15705358564) (lf 7305793448880598712356) (lf 15705358564) (lf 15705358564)) (lf 3522857)) (node (node (lf 160532187676709) (lf 9371864833728054919240) (lf 160532187676709) (lf 160532187676709)) (node (lf 8560262142083443753096) (lf 7748380183268449107976) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132507191861423) (lf 945863679390859332) (lf 132507191861423) (lf 132507191861423)) (lf 3178861)) (node (node (lf 16040468655) (lf 141303619682337) (lf 16040468655) (lf 16040468655)) (node (lf 119861130461395) (lf 115454224449548) (lf 119861130461395) (lf 119861130461395)) (lf 13798732086116386258998) (lf 7600896307069098344464)) (node (node (lf 12416639157) (lf 141298250317850) (lf 12416639157) (lf 12416639157)) (node (lf 67626072694859) (lf 1108019656671526926) (lf 67626072694859) (lf 67626072694859)) (lf 115457138711704186097745982) (lf 7379481342685233922078))) (node (node (node (lf 14429905055) (lf 7600959373956556062766) (lf 14429905055) (lf 14429905055)) (node (lf 125907840344261) (lf 1157559258746617938) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577781927) (lf 1125990074983989284) (lf 16577781927) (lf 16577781927)) (lf 3178821)) (node (node (lf 126455515512999) (lf 9298086866831360507980) (lf 126455515512999) (lf 126455515512999)) (node (lf 14765654221) (lf 1044909887320571912) (lf 14765654221) (lf 14765654221)) (node (lf 132507192074449) (lf 9224471022924181962820) (lf 132507192074449) (lf 132507192074449)) (lf 3211639)) (node (node (lf 11879686289) (lf 141296371580936) (lf 11879686289) (lf 11879686289)) (node (lf 134704470319301) (lf 135247849275406) (lf 134704470319301) (lf 134704470319301)) (lf 113643749955258445950943288) (lf 8043483061248158040088)) (node (node (lf 1564859) (lf 115457378631706) (lf 1564859) (lf 1564859)) (node (lf 6241820701) (lf 945847186716147738) (lf 6241820701) (lf 6241820701)) (lf 2105585) (lf 7600977379558972555294)))) (node (node (node (node (lf 1188989886728896521) (lf 9297996775047603634216) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 4228341791) (lf 891802896977936420) (lf 4228341791) (lf 4228341791)) (node (lf 14967070879) (lf 1126008766681628698) (lf 14967070879) (lf 14967070879)) (lf 3440913)) (node (node (lf 6107160603) (lf 8043618185729653817398) (lf 6107160603) (lf 6107160603)) (node (lf 44535120453701) (lf 738665108095483912) (lf 44535120453701) (lf 44535120453701)) (node (lf 9150634525732254580904) (lf 9224254833649393369126) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3342667)) (node (node (lf 128104984289417) (lf 9371927887421373104206) (lf 128104984289417) (lf 128104984289417)) (node (lf 5436465229) (lf 90162369609740) (lf 5436465229) (lf 5436465229)) (node (lf 13724936103172250681396) (lf 1044950569250865226) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3539327)) (node (node (lf 1548469) (lf 17247584268) (lf 1548469) (lf 1548469)) (node (lf 14430134471) (lf 891820483057057806) (lf 14430134471) (lf 14430134471)) (lf 13946297033705831219258) (lf 9371657643955939688476))) (node (node (node (lf 43432789811215) (lf 9150548923247225389096) (lf 43432789811215) (lf 43432789811215)) (node (lf 17114325151) (lf 1157552658723962918) (lf 17114325151) (lf 17114325151)) (node (lf 2105565) (lf 1099009158747635738) (lf 2105565) (lf 2105565)) (lf 3227941)) (node (node (lf 270367) (lf 9298122885732774887482) (lf 270367) (lf 270367)) (node (lf 128107668906183) (lf 945830694041632776) (lf 128107668906183) (lf 128107668906183)) (node (lf 69826572574767) (lf 9224317884044176670758) (lf 69826572574767) (lf 69826572574767)) (lf 3539297)) (node (node (lf 128655344124076) (lf 9372081014206750490710) (lf 128655344124076) (lf 128655344124076)) (node (lf 16174948497) (lf 1044926379994693644) (lf 16174948497) (lf 16174948497)) (node (lf 2023543) (lf 9003083080138081812562) (lf 2023543) (lf 2023543)) (lf 8043492064049366286352)) (node (node (lf 1499303) (lf 141300398063630) (lf 1499303) (lf 1499303)) (node (lf 14564384981) (lf 135247849668622) (lf 14564384981) (lf 14564384981)) (lf 68727732084797) (lf 9298077833243826683932))) (node (node (node (lf 936845490254913672) (lf 9150503889449974857772) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 2105529) (lf 1157555959406379078) (lf 2105529) (lf 2105529)) (node (lf 16443547845) (lf 9002893903664964468772) (lf 16443547845) (lf 16443547845)) (lf 3506485)) (node (node (lf 125906229502117) (lf 9371873840927309676616) (lf 125906229502117) (lf 125906229502117)) (node (lf 181424653697099) (lf 882780298721918984) (lf 181424653697099) (lf 181424653697099)) (node (lf 140203773452463) (lf 1107993268392116292) (lf 140203773452463) (lf 140203773452463)) (lf 3162479)) (node (node (lf 1071961176731410598) (lf 74769005395976) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1744981) (lf 1108000964973576204) (lf 1744981) (lf 1744981)) (lf 136905775308983) (lf 7896107262643771342864)) (node (node (lf 12416622761) (lf 107756703195162) (lf 12416622761) (lf 12416622761)) (node (lf 138003542139091) (lf 882795691481792538) (lf 138003542139091) (lf 138003542139091)) (lf 9445881521099734106334) (lf 9297942726354516951070))) (node (node (node (lf 14362787992) (lf 7896134300734210031662) (lf 14362787992) (lf 14362787992)) (node (lf 125358017413317) (lf 1157562557281550418) (lf 125358017413317) (lf 125358017413317)) (node (lf 66528037642313) (lf 9076743930354720194596) (lf 66528037642313) (lf 66528037642313)) (lf 3293509)) (node (node (lf 26940786663461) (lf 9298140910026889052236) (lf 26940786663461) (lf 26940786663461)) (node (lf 61028331806795) (lf 8560235080896750436360) (lf 61028331806795) (lf 61028331806795)) (node (lf 1153054011328954544) (lf 1098987168514785350) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3408249)) (node (node (lf 16174686353) (lf 1071945231127920648) (lf 16174686353) (lf 16174686353)) (node (lf 14832804037) (lf 90164919828494) (lf 14832804037) (lf 14832804037)) (lf 136905775554793) (lf 9297870665461944008728)) (node (node (lf 4094074925) (lf 130852689133594) (lf 4094074925) (lf 4094074925)) (node (lf 16980353243) (lf 1107976775717404698) (lf 16980353243) (lf 16980353243)) (lf 3318163) (lf 8855364983772758523934)))) (node (node (node (node (lf 110512261243017) (lf 9150485872852442087464) (lf 110512261243017) (lf 110512261243017)) (node (lf 8523341879) (lf 1157555957124677668) (lf 8523341879) (lf 8523341879)) (node (lf 17114587343) (lf 134148203823130) (lf 17114587343) (lf 17114587343)) (lf 3424537)) (node (node (lf 33537051025421) (lf 9372080996614564446262) (lf 33537051025421) (lf 33537051025421)) (node (lf 57729796874311) (lf 74771756859400) (lf 57729796874311) (lf 57729796874311)) (node (lf 1958123) (lf 9076689888258703278118) (lf 1958123) (lf 1958123)) (lf 3539285)) (node (node (lf 8560081976655523119240) (lf 9372062995410194464846) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7583965257) (lf 4966268940) (lf 7583965257) (lf 7583965257)) (node (lf 139104933028021) (lf 1126015363751493706) (lf 139104933028021) (lf 139104933028021)) (lf 8043465042451602014224)) (node (node (lf 2007221) (lf 130849265950732) (lf 2007221) (lf 2007221)) (node (lf 16577650887) (lf 1098986069003108366) (lf 16577650887) (lf 16577650887)) (lf 139105067163835) (lf 6862972507520915324956))) (node (node (node (lf 1187857) (lf 9298140890235679752232) (lf 1187857) (lf 1187857)) (node (lf 466993) (lf 1157562554328760358) (lf 466993) (lf 466993)) (node (lf 1777825) (lf 1126034055449444378) (lf 1777825) (lf 1777825)) (lf 3211559)) (node (node (lf 1319071) (lf 9298140900131284402234) (lf 1319071) (lf 1319071)) (node (lf 119310502109321) (lf 1107960283042889736) (lf 119310502109321) (lf 119310502109321)) (node (lf 1648386740367253550) (lf 9076897053841562697766) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 3260771)) (node (node (lf 3020201997) (lf 9298276025712291807322) (lf 3020201997) (lf 3020201997)) (node (lf 6107603027) (lf 945863679390810124) (lf 6107603027) (lf 6107603027)) (node (lf 69827109511255) (lf 9224471030620763357266) (lf 69827109511255) (lf 69827109511255)) (lf 8043555114444149587984)) (node (node (lf 3825655861) (lf 115459526115342) (lf 3825655861) (lf 3825655861)) (node (lf 16711885013) (lf 1098993765584617486) (lf 16711885013) (lf 16711885013)) (lf 1153060609606779068) (lf 9150566931048665137180))) (node (node (node (lf 12080873624) (lf 8043744281021662281772) (lf 12080873624) (lf 12080873624)) (node (lf 9445588753034933305504) (lf 141301337702474) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16040927463) (lf 9002902910864219226148) (lf 16040927463) (lf 16040927463)) (lf 3506491)) (node (node (lf 125356406571173) (lf 9298239987019668127816) (lf 125356406571173) (lf 125356406571173)) (node (lf 51132458688581) (lf 891787497976676360) (lf 51132458688581) (lf 51132458688581)) (node (lf 8855513644349823500462) (lf 9002956971651933814852) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3309935)) (node (node (lf 3288702993) (lf 88519813054472) (lf 3288702993) (lf 3288702993)) (node (lf 64327135158341) (lf 91262015455246) (lf 64327135158341) (lf 64327135158341)) (lf 1144050661371723958) (lf 9371864802941729341456)) (node (node (lf 16711622825) (lf 108862456250394) (lf 16711622825) (lf 16711622825)) (node (lf 1126021967399051474) (lf 1044925280483049498) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 2105473) (lf 7600896314765679738910))) (node (node (node (lf 10330573028833030774792) (lf 9150548926545760272430) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 47834058006599) (lf 1157562558757945448) (lf 47834058006599) (lf 47834058006599)) (node (lf 1621361844068098088) (lf 9076843009546522525732) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3227975)) (node (node (lf 57727112241161) (lf 9372026965513663807564) (lf 57727112241161) (lf 57727112241161)) (node (lf 61029271330891) (lf 9224317867551502254088) (lf 61029271330891) (lf 61029271330891)) (node (lf 8255365235) (lf 8781596043866528170054) (lf 8255365235) (lf 8255365235)) (lf 3506553)) (node (node (lf 1523892) (lf 1125988426656464904) (lf 1523892) (lf 1523892)) (node (lf 65426781003847) (lf 1098968476816801806) (lf 65426781003847) (lf 65426781003847)) (lf 9445854496202495295672) (lf 8043699234030272217112)) (node (node (lf 8389107757) (lf 134149076582426) (lf 8389107757) (lf 8389107757)) (node (lf 14832803997) (lf 945863679390810138) (lf 14832803997) (lf 14832803997)) (lf 3482023) (lf 9150566932148176764958)))) (node (node (node (node (lf 109962438312073) (lf 9150503887250951602216) (lf 109962438312073) (lf 109962438312073)) (node (lf 12819325111) (lf 1157562554194542628) (lf 12819325111) (lf 12819325111)) (node (lf 761945) (lf 1071972167417741338) (lf 761945) (lf 761945)) (lf 3375389)) (node (node (lf 120958896832669) (lf 9298077849736501100602) (lf 120958896832669) (lf 120958896832669)) (node (lf 99135754527527676485877828) (lf 1098953083653832712) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7583932461) (lf 1071947978161864742) (lf 7583932461) (lf 7583932461)) (lf 3539287)) (node (node (lf 12550791341) (lf 9372081013107238862932) (lf 12550791341) (lf 12550791341)) (node (lf 14027448521) (lf 134148203429900) (lf 14027448521) (lf 14027448521)) (node (lf 139104664461493) (lf 1108016358136594506) (lf 139104664461493) (lf 139104664461493)) (lf 7379400270195359711248)) (node (node (lf 65425170161703) (lf 141304022384652) (lf 65425170161703) (lf 65425170161703)) (node (lf 8120901719) (lf 1044943972181000206) (lf 8120901719) (lf 8120901719)) (lf 138004481663163) (lf 8043618171436002656284))) (node (node (node (lf 26939175854089) (lf 9372026945722454507560) (lf 26939175854089) (lf 26939175854089)) (node (lf 1564849) (lf 1157552660737228868) (lf 1564849) (lf 1564849)) (node (lf 2900082) (lf 7748380198661611896868) (lf 2900082) (lf 2900082)) (lf 3326247)) (node (node (lf 1351717) (lf 9298276008120105762874) (lf 1351717) (lf 1351717)) (node (lf 7969930299079227113608) (lf 7748371176069194350600) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132507192090831) (lf 7748524331441874059332) (lf 132507192090831) (lf 132507192090831)) (lf 3211625)) (node (node (lf 1433647) (lf 9372081028500401651824) (lf 1433647) (lf 1433647)) (node (lf 7718232147) (lf 1071965570347876364) (lf 7718232147) (lf 7718232147)) (node (lf 69826975031351) (lf 9224471042715391262824) (lf 69826975031351) (lf 69826975031351)) (lf 8043564121643404345360)) (node (node (lf 8120639541) (lf 141303619682318) (lf 8120639541) (lf 8120639541)) (node (lf 67626206978123) (lf 1099005860212703246) (lf 67626206978123) (lf 67626206978123)) (lf 69827243728991) (lf 9372080982320913285148))) (node (node (node (lf 14228553884) (lf 7896026214343152943150) (lf 14228553884) (lf 14228553884)) (node (lf 178125984563269) (lf 141303753916490) (lf 178125984563269) (lf 178125984563269)) (node (lf 16577847527) (lf 1044925280483360804) (lf 16577847527) (lf 16577847527)) (lf 3440961)) (node (node (lf 161631833538599) (lf 7822347340931912024140) (lf 161631833538599) (lf 161631833538599)) (node (lf 5167996941) (lf 9002902895471056437256) (lf 5167996941) (lf 5167996941)) (node (lf 1974385) (lf 9224416979728653418564) (lf 1974385) (lf 1974385)) (lf 3539313)) (node (node (lf 11879702697) (lf 1157532865501102088) (lf 11879702697) (lf 11879702697)) (node (lf 119311307530437) (lf 115454224056334) (lf 119311307530437) (lf 119311307530437)) (lf 2039929) (lf 9372080975723843518480)) (node (node (lf 67624193450011) (lf 8657649690) (lf 67624193450011) (lf 67624193450011)) (node (lf 1810525) (lf 1125990074983677978) (lf 1810525) (lf 1810525)) (lf 1056881) (lf 9297996769550045495326))) (node (node (node (lf 12416393353) (lf 9372080992216517935150) (lf 12416393353) (lf 12416393353)) (node (lf 179226167328839) (lf 1157560360539963508) (lf 179226167328839) (lf 179226167328839)) (node (lf 128108608430249) (lf 9224471005331995918372) (lf 128108608430249) (lf 128108608430249)) (lf 3375433)) (node (node (lf 97318121824421) (lf 8855392031758801862734) (lf 97318121824421) (lf 97318121824421)) (node (lf 131406606491847) (lf 9224470989938833129480) (lf 131406606491847) (lf 131406606491847)) (node (lf 68727597867123) (lf 8781695123058330501190) (lf 68727597867123) (lf 68727597867123)) (lf 3244411)) (node (node (lf 64325524299813) (lf 17247191052) (lf 64325524299813) (lf 64325524299813)) (node (lf 135804250415315) (lf 891803990382395406) (lf 135804250415315) (lf 135804250415315)) (lf 69827377979451) (lf 9372080980121890029592)) (node (node (lf 12685107357) (lf 135248588226586) (lf 12685107357) (lf 12685107357)) (node (lf 6376054863) (lf 1107993268392067098) (lf 6376054863) (lf 6376054863)) (lf 3211529) (lf 9372026940224896368670))))) (node (node (node (node (node (lf 40133852274697) (lf 7379535391378320605224) (lf 40133852274697) (lf 40133852274697)) (node (lf 12684992669) (lf 141304022384666) (lf 12684992669) (lf 12684992669)) (node (lf 14967070935) (lf 1071965570347876378) (lf 14967070935) (lf 14967070935)) (lf 3326221)) (node (node (lf 6107144219) (lf 9298140896832749518900) (lf 6107144219) (lf 6107144219)) (node (lf 126458200129735) (lf 945830694041518088) (lf 126458200129735) (lf 126458200129735)) (node (lf 136904835670185) (lf 8781532975879558823974) (lf 136904835670185) (lf 136904835670185)) (lf 3244363)) (node (node (lf 128105521160359) (lf 8855419053356566134862) (lf 128105521160359) (lf 128105521160359)) (node (lf 1071978771065200838) (lf 115454223958028) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 66528305913909) (lf 9076897071433748742214) (lf 66528305913909) (lf 66528305913909)) (lf 3359103)) (node (node (lf 1515701) (lf 141300398063628) (lf 1515701) (lf 1515701)) (node (lf 135804653068499) (lf 1098969576328445966) (lf 135804653068499) (lf 135804653068499)) (lf 67627683373115) (lf 8043492070646436053020))) (node (node (node (lf 42334217805837) (lf 8855392010868080934952) (lf 42334217805837) (lf 42334217805837)) (node (lf 17114325175) (lf 141298384846886) (lf 17114325175) (lf 17114325175)) (node (lf 2105567) (lf 1099005860212703258) (lf 2105567) (lf 2105567)) (lf 3490079)) (node (node (lf 10551960982613844549646) (lf 9371873833230728282170) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 128106595147973) (lf 882780298318921736) (lf 128106595147973) (lf 128106595147973)) (node (lf 200119438377004) (lf 8781596026274342125606) (lf 200119438377004) (lf 200119438377004)) (lf 3473761)) (node (node (lf 15772115119) (lf 9372026971011221946454) (lf 15772115119) (lf 15772115119)) (node (lf 14027432081) (lf 891803990382395404) (lf 14027432081) (lf 14027432081)) (node (lf 1135043461982617780) (lf 9003056058540317540434) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 6862900443329807499280)) (node (node (lf 12416639143) (lf 91270269943822) (lf 12416639143) (lf 12416639143)) (node (lf 8120901705) (lf 127550328750094) (lf 8120901705) (lf 8120901705)) (lf 1144052309766652090) (lf 7527172387765978988572))) (node (node (node (lf 114359947894920) (lf 7527172396562072010796) (lf 114359947894920) (lf 114359947894920)) (node (lf 2105533) (lf 141300532330566) (lf 2105533) (lf 2105533)) (node (lf 16443580645) (lf 882795691884707876) (lf 16443580645) (lf 16443580645)) (lf 3359023)) (node (node (lf 99517413531813) (lf 8855365006862502707272) (lf 99517413531813) (lf 99517413531813)) (node (lf 50033081294923) (lf 8560036922513145774088) (lf 50033081294923) (lf 50033081294923)) (node (lf 140203773485263) (lf 1044942872669405252) (lf 140203773485263) (lf 140203773485263)) (lf 3244397)) (node (node (lf 12819226791) (lf 137449759055994) (lf 12819226791) (lf 12819226791)) (node (lf 14363033811) (lf 1044950569250865164) (lf 14363033811) (lf 14363033811)) (lf 140204444672215) (lf 8043618164838932889616)) (node (node (lf 12416639145) (lf 91262015512602) (lf 12416639145) (lf 12416639145)) (node (lf 50033349713947) (lf 1126034055449444366) (lf 50033349713947) (lf 50033349713947)) (lf 115457138711701987074490430) (lf 7600842271570151194654))) (node (node (node (lf 12215107736) (lf 7600977388355065577518) (lf 12215107736) (lf 12215107736)) (node (lf 125908377215173) (lf 1108000964973576225) (lf 125908377215173) (lf 125908377215173)) (node (lf 15503777959) (lf 8560235096289913225252) (lf 15503777959) (lf 15503777959)) (lf 3195205)) (node (node (lf 126456052383911) (lf 8855392030659290234956) (lf 126456052383911) (lf 126456052383911)) (node (lf 120960239378628) (lf 1071931485487448072) (lf 120960239378628) (lf 120960239378628)) (node (lf 132507192074417) (lf 9224480030123436720196) (lf 132507192074417) (lf 132507192074417)) (lf 3252619)) (node (node (lf 16174686381) (lf 945844441561317384) (lf 16174686381) (lf 16174686381)) (node (lf 14295916741) (lf 137447140966414) (lf 14295916741) (lf 14295916741)) (lf 113643749955258445950812216) (lf 6198817661073102192664)) (node (node (lf 16845889723) (lf 141301337702426) (lf 16845889723) (lf 16845889723)) (node (lf 8389369885) (lf 1044926379994693658) (lf 8389369885) (lf 8389369885)) (lf 3187075) (lf 8043699237328807100446)))) (node (node (node (node (lf 1188989886728962057) (lf 9371783751342576058408) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 8523341883) (lf 141298250629156) (lf 8523341883) (lf 8523341883)) (node (lf 14967038159) (lf 115454224449562) (lf 14967038159) (lf 14967038159)) (lf 3490065)) (node (node (lf 50031738740763) (lf 9150485880549023481910) (lf 50031738740763) (lf 50031738740763)) (node (lf 48933166964805) (lf 747672307484442632) (lf 48933166964805) (lf 48933166964805)) (node (lf 9150666052579047833768) (lf 891803990651093030) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3277139)) (node (node (lf 128105521160329) (lf 9150666037728258162766) (lf 128105521160329) (lf 128105521160329)) (node (lf 5436465225) (lf 91262015455244) (lf 5436465225) (lf 5436465225)) (node (lf 13724918087124272185396) (lf 1071972167417741386) (lf 13724918087124272185396) (lf 13724918087124272185396)) (lf 5756068777307456864272)) (node (node (lf 16443220149) (lf 115459526115340) (lf 16443220149) (lf 16443220149)) (node (lf 16577650899) (lf 107757106135054) (lf 16577650899) (lf 16577650899)) (lf 13946306040905085960250) (lf 7379472334386467536924))) (node (node (node (lf 43433863553039) (lf 9371909852132142661672) (lf 43433863553039) (lf 43433863553039)) (node (lf 516153) (lf 1157555957258895398) (lf 516153) (lf 516153)) (node (lf 1810593) (lf 1108016358136594458) (lf 1810593) (lf 1810593)) (lf 3309861)) (node (node (lf 270365) (lf 9371909862027747311674) (lf 270365) (lf 270365)) (node (lf 128106595147913) (lf 1044909887320178696) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129856700463) (lf 9003056034351061729318) (lf 62129856700463) (lf 62129856700463)) (lf 3162467)) (node (node (lf 1417261) (lf 9150666044325327929434) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 1071947978161569804) (lf 1728595) (lf 1728595)) (node (lf 69827109511283) (lf 9076870056433054236754) (lf 69827109511283) (lf 69827109511283)) (lf 8855148803294062952464)) (node (node (lf 16577388711) (lf 108862456250382) (lf 16577388711) (lf 16577388711)) (node (lf 14564384969) (lf 137447141359630) (lf 14564384969) (lf 14564384969)) (lf 8389615709) (lf 8043708243428550230044))) (node (node (node (lf 679963) (lf 9298077842039919706156) (lf 679963) (lf 679963)) (node (lf 1450145) (lf 1157559257941311558) (lf 1450145) (lf 1450145)) (node (lf 16443547813) (lf 9076680879959936892964) (lf 16443547813) (lf 16443547813)) (lf 3359031)) (node (node (lf 98967590600869) (lf 8855401035659521736776) (lf 98967590600869) (lf 98967590600869)) (node (lf 181425459003467) (lf 7748515291257270468616) (lf 181425459003467) (lf 181425459003467)) (node (lf 140203773255855) (lf 1126007667170033732) (lf 140203773255855) (lf 140203773255855)) (lf 3211631)) (node (node (lf 3288719405) (lf 88519812956168) (lf 3288719405) (lf 3288719405)) (node (lf 48933972369477) (lf 1126015363751493644) (lf 48933972369477) (lf 48933972369477)) (lf 140204310323383) (lf 7600977371862391160848)) (node (node (lf 12416622745) (lf 107762944606234) (lf 12416622745) (lf 12416622745)) (node (lf 138003676356819) (lf 891802890870751258) (lf 138003676356819) (lf 138003676356819)) (lf 9445881521099733975230) (lf 9371729702649489375262))) (node (node (node (lf 14362787998) (lf 8043708253324154880046) (lf 14362787998) (lf 14362787998)) (node (lf 125358554284229) (lf 1157555961688080488) (lf 125358554284229) (lf 125358554284229)) (node (lf 66528037642281) (lf 9224317882944665042980) (lf 66528037642281) (lf 66528037642281)) (lf 3342661)) (node (node (lf 31338833174565) (lf 9371927886321861476428) (lf 31338833174565) (lf 31338833174565)) (node (lf 52232104534087) (lf 8781596009781667708936) (lf 52232104534087) (lf 52232104534087)) (node (lf 7986913395) (lf 1107994367903744070) (lf 7986913395) (lf 7986913395)) (lf 3424633)) (node (node (lf 12550856885) (lf 1157559253780561928) (lf 12550856885) (lf 12550856885)) (node (lf 16443416773) (lf 945846087204503566) (lf 16443416773) (lf 16443416773)) (lf 9445854497302812360920) (lf 7600842268271616311320)) (node (node (lf 4094074909) (lf 141303216979994) (lf 4094074909) (lf 4094074909)) (node (lf 14832853149) (lf 1125991174495322138) (lf 14832853149) (lf 14832853149)) (lf 3350935) (lf 9298086841542593069086)))) (node (node (node (node (lf 92369178460297) (lf 9371846801737359360040) (lf 92369178460297) (lf 92369178460297)) (node (lf 4228243487) (lf 1157559255659610148) (lf 4228243487) (lf 4228243487)) (node (lf 14966972575) (lf 135247849668634) (lf 14966972575) (lf 14966972575)) (lf 3473689)) (node (node (lf 10478164998020239958042) (lf 8043681238323460374586) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 57730333745223) (lf 945830694041534472) (lf 57730333745223) (lf 57730333745223)) (node (lf 2056427) (lf 9224263840848648126502) (lf 2056427) (lf 2056427)) (lf 3359063)) (node (node (lf 8560118005452542083208) (lf 9372081009808703979598) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5436416017) (lf 115454224056332) (lf 5436416017) (lf 5436416017)) (node (lf 136905641205941) (lf 1071984262045827146) (lf 136905641205941) (lf 136905641205941)) (lf 5829873768000938803216)) (node (node (lf 16443154597) (lf 141303216979980) (lf 16443154597) (lf 16443154597)) (node (lf 9076798002144061571270) (lf 1107993268392067086) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 139105067032763) (lf 7600842270470639566876))) (node (node (node (lf 9346855575561) (lf 9371927866530652176424) (lf 9346855575561) (lf 9346855575561)) (node (lf 96718788214909369626001440) (lf 1157533969039278148) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 2105553) (lf 1126035154961088538) (lf 2105553) (lf 2105553)) (lf 3227943)) (node (node (lf 1319069) (lf 9371927876426256826426) (lf 1319069) (lf 1319069)) (node (lf 128106595131529) (lf 1125974681820807176) (lf 128106595131529) (lf 128106595131529)) (node (lf 1648379043718479918) (lf 9224471006431507546150) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3309923)) (node (node (lf 4094009357) (lf 9372063002007264231514) (lf 4094009357) (lf 4094009357)) (node (lf 7718215763) (lf 108856617779212) (lf 7718215763) (lf 7718215763)) (node (lf 69827109511223) (lf 9224480037820018114642) (lf 69827109511223) (lf 69827109511223)) (lf 7379481334988652527632)) (node (node (lf 3825655833) (lf 115457378631694) (lf 3825655833) (lf 3825655833)) (node (lf 16711885001) (lf 1108000964973576206) (lf 16711885001) (lf 16711885001)) (lf 1153060609204125884) (lf 9298140883638609985564))) (node (node (node (lf 14228357272) (lf 9298140892434703007788) (lf 14228357272) (lf 14228357272)) (node (lf 1613893) (lf 141302814277706) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 9076689887159191650340) (lf 16577798375) (lf 16577798375)) (lf 3350935)) (node (node (lf 1368103) (lf 9372026963314640552008) (lf 1368103) (lf 1368103)) (node (lf 5167996997) (lf 7748524298456525225992) (lf 5167996997) (lf 5167996997)) (node (lf 9372026984762365821102) (lf 9076743947946906239044) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3457393)) (node (node (lf 3288670225) (lf 747686057956655112) (lf 3288670225) (lf 3288670225)) (node (lf 64327403610181) (lf 107756703137806) (lf 64327403610181) (lf 64327403610181)) (lf 1144050661371592886) (lf 8043708236831480463376)) (node (node (lf 16711622809) (lf 141300532297754) (lf 16711622809) (lf 16711622809)) (node (lf 137453853442267) (lf 1071946878649925658) (lf 137453853442267) (lf 137453853442267)) (lf 1056895) (lf 8043618172535514284062))) (node (node (node (lf 10330573028833030774792) (lf 9371909855430677545006) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1468220762757857351) (lf 1157559260625666158) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1621357445551554600) (lf 9003083054849314373668) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3260743)) (node (node (lf 57727112224777) (lf 9298276018015710412876) (lf 57727112224777) (lf 57727112224777)) (node (lf 61028197556239) (lf 8781695088973470040072) (lf 61028197556239) (lf 61028197556239)) (node (lf 7986896979) (lf 9002956972751445442630) (lf 7986896979) (lf 7986896979)) (lf 3539321)) (node (node (lf 1523894) (lf 1157562552315494408) (lf 1523894) (lf 1523894)) (node (lf 12617996333166656897094) (lf 1107975676205760526) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 2056315) (lf 9298077831044803428376)) (node (node (lf 8389107741) (lf 141303619682330) (lf 8389107741) (lf 8389107741)) (node (lf 14832738461) (lf 1044942872669356058) (lf 14832738461) (lf 14832738461)) (lf 3514795) (lf 9298140884738121613342)))) (node (node (node (node (lf 900812294652559497) (lf 9298077839840896450600) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12819325103) (lf 882796797234806822) (lf 12819325103) (lf 12819325103)) (node (lf 106390194915959185433296928) (lf 1098993765584617498) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3440925)) (node (node (lf 34636696870927) (lf 9371864826031473524794) (lf 34636696870927) (lf 34636696870927)) (node (lf 99135754527527676485877768) (lf 1107960283042791432) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8389238829) (lf 1098969576328740902) (lf 8389238829) (lf 8389238829)) (lf 3318163)) (node (node (lf 1433773) (lf 8855419057754612645974) (lf 1433773) (lf 1433773)) (node (lf 16174948559) (lf 135247849275404) (lf 16174948559) (lf 16174948559)) (node (lf 139104664330421) (lf 1126030756914511946) (lf 139104664330421) (lf 139104664330421)) (lf 7526974222785304559632)) (node (node (lf 1396180759832100919) (lf 10804740110) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 5973401625) (lf 1098987168514752526) (lf 5973401625) (lf 5973401625)) (lf 1144052860663447770) (lf 8855274910680699322396))) (node (node (node (lf 44531361898505) (lf 9298275998224501112872) (lf 44531361898505) (lf 44531361898505)) (node (lf 1564833) (lf 1157555959272161348) (lf 1564833) (lf 1564833)) (node (lf 1892581) (lf 9002758795676143108132) (lf 1892581) (lf 1892581)) (lf 3424553)) (node (node (lf 29140078370853) (lf 9372062984415078187066) (lf 29140078370853) (lf 29140078370853)) (node (lf 8560226109437932765320) (lf 8781388844198808289288) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 140203907735783) (lf 8781541999571487998020) (lf 140203907735783) (lf 140203907735783)) (lf 3260777)) (node (node (lf 61026049777679) (lf 9372081032898448162936) (lf 61026049777679) (lf 61026049777679)) (node (lf 7718264915) (lf 1098987168514752524) (lf 7718264915) (lf 7718264915)) (node (lf 13798732086666477846614) (lf 9224480049914646020200) (lf 13798732086666477846614) (lf 13798732086666477846614)) (lf 8855220860888101011472)) (node (node (lf 3825541145) (lf 141303753916430) (lf 3825541145) (lf 3825541145)) (node (lf 67626206978075) (lf 1108013059601661966) (lf 67626206978075) (lf 67626206978075)) (lf 69827243663455) (lf 7379454321087469649950))) (node (node (node (lf 12282224793) (lf 9150404811357684154414) (lf 12282224793) (lf 12282224793)) (node (lf 178126521434181) (lf 141304022384714) (lf 178126521434181) (lf 178126521434181)) (node (lf 16040911047) (lf 1071946878650236964) (lf 16040911047) (lf 16040911047)) (lf 3506497)) (node (node (lf 100617059377319) (lf 8043708269816829296716) (lf 100617059377319) (lf 100617059377319)) (node (lf 5167947789) (lf 9076689871766028861448) (lf 5167947789) (lf 5167947789)) (node (lf 7584211049) (lf 9003083072441500418116) (lf 7584211049) (lf 7584211049)) (lf 3178869)) (node (node (lf 11879702673) (lf 891801246032773128) (lf 11879702673) (lf 11879702673)) (node (lf 14564368595) (lf 127550328356878) (lf 14564368595) (lf 14564368595)) (lf 66528440393833) (lf 6198808653873847435288)) (node (node (lf 11585104751533025091610) (lf 17247584282) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 6241869853) (lf 882796790993436698) (lf 6241869853) (lf 6241869853)) (lf 2105599) (lf 9371783745845017919518))) (node (node (node (lf 2080612379) (lf 8043618184630142189620) (lf 2080612379) (lf 2080612379)) (node (lf 118211393167559) (lf 1157562559563251828) (lf 118211393167559) (lf 118211393167559)) (node (lf 136904835899593) (lf 9224480012531250675748) (lf 136904835899593) (lf 136904835899593)) (lf 3457353)) (node (node (lf 92919941079177) (lf 8043744299713359953998) (lf 92919941079177) (lf 92919941079177)) (node (lf 1071978771065200838) (lf 90162369511436) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 68727329415253) (lf 9003056051943247773766) (lf 68727329415253) (lf 68727329415253)) (lf 3277179)) (node (node (lf 11363716799950966136868) (lf 90170758299660) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14564384979) (lf 91264431472654) (lf 14564384979) (lf 14564384979)) (lf 68727732068443) (lf 6420178592157042720796)) (node (node (lf 16980091067) (lf 141303753916442) (lf 16980091067) (lf 16980091067)) (node (lf 6376054815) (lf 1126007667169984538) (lf 6376054815) (lf 6376054815)) (lf 3293449) (lf 9298275992726942973982))))) (node (node (node (node (node (lf 40134926016521) (lf 7527109343968265453608) (lf 40134926016521) (lf 40134926016521)) (node (lf 16980091037) (lf 882795697723179044) (lf 16980091037) (lf 16980091037)) (node (lf 14967070927) (lf 1098987168514752538) (lf 14967070927) (lf 14967070927)) (lf 3244303)) (node (node (lf 50031738724379) (lf 9372026952319524274228) (lf 50031738724379) (lf 50031738724379)) (node (lf 126458200178887) (lf 1044909887320064008) (lf 126458200178887) (lf 126458200178887)) (node (lf 9150666052579048063176) (lf 9002893904764476096550) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3260747)) (node (node (lf 128104447402121) (lf 9150566958536455831630) (lf 128104447402121) (lf 128104447402121)) (node (lf 130856783569094) (lf 134148203331596) (lf 130856783569094) (lf 130856783569094)) (node (lf 68727329169461) (lf 9224471024023693590598) (lf 68727329169461) (lf 68727329169461)) (lf 3383707)) (node (node (lf 16443187381) (lf 108862456250380) (lf 16443187381) (lf 16443187381)) (node (lf 14967038163) (lf 1107976775717404686) (lf 14967038163) (lf 14967038163)) (lf 13946306041455445950554) (lf 8855148809891132719132))) (node (node (node (lf 1207006484530069517) (lf 9150539916047970631720) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 12819226783) (lf 945847192018108454) (lf 12819226783) (lf 12819226783)) (node (lf 1826977) (lf 1108013059601661978) (lf 1826977) (lf 1826977)) (lf 3178789)) (node (node (lf 122058542678175) (lf 8043735281518988918842) (lf 122058542678175) (lf 122058542678175)) (node (lf 110514274869385) (lf 891787497707880456) (lf 110514274869385) (lf 110514274869385)) (node (lf 1957999) (lf 9002956955159259398182) (lf 1957999) (lf 1957999)) (lf 3490145)) (node (node (lf 1925295) (lf 9298276023513268551766) (lf 1925295) (lf 1925295)) (node (lf 16174948553) (lf 91264431472652) (lf 16174948553) (lf 16174948553)) (node (lf 1117027413064843444) (lf 9076843034835289964626) (lf 1117027413064843444) (lf 1117027413064843444)) (lf 7379409277394614468624)) (node (node (lf 12819292327) (lf 141298384551950) (lf 12819292327) (lf 12819292327)) (node (lf 5973286937) (lf 130849266286606) (lf 5973286937) (lf 5973286937)) (lf 2072701) (lf 7600977378459460927516))) (node (node (node (lf 114361021759633) (lf 7600977387255553949740) (lf 114361021759633) (lf 114361021759633)) (node (lf 1515697) (lf 1157540566243360838) (lf 1515697) (lf 1515697)) (node (lf 15638241477) (lf 7748515306650433257508) (lf 15638241477) (lf 15638241477)) (lf 3391797)) (node (node (lf 125905692598437) (lf 9150512912042392404040) (lf 125905692598437) (lf 125905692598437)) (node (lf 1486237360290627659) (lf 9002758780282980319240) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 140203773485231) (lf 1071964470836281412) (lf 140203773485231) (lf 140203773485231)) (lf 3309933)) (node (node (lf 16040452263) (lf 88519812939784) (lf 16040452263) (lf 16040452263)) (node (lf 14631469267) (lf 1071972167417741324) (lf 14631469267) (lf 14631469267)) (lf 140204444672183) (lf 7527172381168909221904)) (node (node (lf 12416639129) (lf 91270269943834) (lf 12416639129) (lf 12416639129)) (node (lf 67626072694811) (lf 1126035154961088526) (lf 67626072694811) (lf 67626072694811)) (lf 140204578889967) (lf 8043564129339985739806))) (node (node (node (lf 14362591384) (lf 8043699246124900122670) (lf 14362591384) (lf 14362591384)) (node (lf 1026937276964864197) (lf 1108000965712068690) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 9076870068535266164902) (lf 8781596025174830497828) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227973)) (node (node (lf 126456052433063) (lf 8855401037858544992332) (lf 126456052433063) (lf 126456052433063)) (node (lf 1695823) (lf 1098953083654324232) (lf 1695823) (lf 1695823)) (node (lf 132507191877809) (lf 945864778902487110) (lf 132507191877809) (lf 132507191877809)) (lf 3277175)) (node (node (lf 11879653521) (lf 1157540562082611208) (lf 11879653521) (lf 11879653521)) (node (lf 16443416787) (lf 882795691481792526) (lf 16443416787) (lf 16443416787)) (lf 113643749955258445145505848) (lf 6862900447727854010392)) (node (node (lf 2056379) (lf 127554154201114) (lf 2056379) (lf 2056379)) (node (lf 14832853205) (lf 1071947978161569818) (lf 14832853205) (lf 14832853205)) (lf 3219847) (lf 9150503881753393463326)))) (node (node (node (node (lf 110511187435657) (lf 7600959370658021179432) (lf 110511187435657) (lf 110511187435657)) (node (lf 4228309039) (lf 945846092506480676) (lf 4228309039) (lf 4228309039)) (node (lf 17114587351) (lf 127550328750106) (lf 17114587351) (lf 17114587351)) (lf 3358995)) (node (node (lf 6107389979) (lf 9371864823832450269238) (lf 6107389979) (lf 6107389979)) (node (lf 57729259987013) (lf 882780298318823432) (lf 57729259987013) (lf 57729259987013)) (node (lf 9150666052578913616040) (lf 7748524314949199642662) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3293523)) (node (node (lf 6789194545579406164104) (lf 9298239990318203011150) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5436465169) (lf 107756703137804) (lf 5436465169) (lf 5436465169)) (node (lf 13724936101522781667380) (lf 1098993765584617546) (lf 13724936101522781667380) (lf 13724936101522781667380)) (lf 5829855753602429288464)) (node (node (lf 1482917) (lf 141301337702412) (lf 1482917) (lf 1482917)) (node (lf 135804653068487) (lf 945863679390810126) (lf 135804653068487) (lf 135804653068487)) (lf 140204713140459) (lf 7527046286976412385308))) (node (node (node (lf 43433863667727) (lf 8855419032465845207080) (lf 43433863667727) (lf 43433863667727)) (node (lf 516145) (lf 1157559255793827878) (lf 516145) (lf 516145)) (node (lf 1777873) (lf 1126030756914511898) (lf 1777873) (lf 1777873)) (lf 3326245)) (node (node (lf 270361) (lf 8855419042361449857082) (lf 270361) (lf 270361)) (node (lf 128107132035269) (lf 1071931485487054856) (lf 128107132035269) (lf 128107132035269)) (node (lf 69826438094895) (lf 9076843010646034153510) (lf 69826438094895) (lf 69826438094895)) (lf 3195235)) (node (node (lf 3288703013) (lf 9298239996915272777818) (lf 3288703013) (lf 3288703013)) (node (lf 63227757764691) (lf 1098969576328445964) (lf 63227757764691) (lf 63227757764691)) (node (lf 66528440377431) (lf 9224444009022999085138) (lf 66528440377431) (lf 66528440377431)) (lf 9297870661063897497616)) (node (node (lf 2023607) (lf 141300532297742) (lf 2023607) (lf 2023607)) (node (lf 16711885015) (lf 1044950569250865166) (lf 16711885015) (lf 16711885015)) (lf 114852675792889672658288700) (lf 8043744272225569259548))) (node (node (node (lf 18388500506) (lf 9371864818334892130348) (lf 18388500506) (lf 18388500506)) (node (lf 2105521) (lf 1157560357452955718) (lf 2105521) (lf 2105521)) (node (lf 15369543845) (lf 891802891139465252) (lf 15369543845) (lf 15369543845)) (lf 3522871)) (node (node (lf 125355869667493) (lf 9298122893429356281928) (lf 125355869667493) (lf 125355869667493)) (node (lf 181425459019851) (lf 8560172030501967134728) (lf 181425459019851) (lf 181425459019851)) (node (lf 9372026984762366017742) (lf 8560235113882099269700) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3244399)) (node (node (lf 3288719377) (lf 74775447846920) (lf 3288719377) (lf 3288719377)) (node (lf 64327403610195) (lf 1126035154961088524) (lf 64327403610195) (lf 64327403610195)) (lf 140204310192311) (lf 8043699229632225706000)) (node (node (lf 16711622837) (lf 107760797122586) (lf 16711622837) (lf 16711622837)) (node (lf 1126021967399051474) (lf 90164919828506) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 9445881521099197104318) (lf 9297978755151535980574))) (node (node (node (lf 1253401) (lf 9371873826633658515502) (lf 1253401) (lf 1253401)) (node (lf 125358554316997) (lf 1157559260223012968) (lf 125358554316997) (lf 125358554316997)) (node (lf 62129453998121) (lf 8781695104366632828964) (lf 62129453998121) (lf 62129453998121)) (lf 3162439)) (node (node (lf 22542605918217) (lf 9150666036628746534988) (lf 22542605918217) (lf 22542605918217)) (node (lf 61028197556295) (lf 9002956938666584981512) (lf 61028197556295) (lf 61028197556295)) (node (lf 8255348851) (lf 1126008766681661510) (lf 8255348851) (lf 8255348851)) (lf 3449251)) (node (node (lf 12483739828) (lf 1107974028146950152) (lf 12483739828) (lf 12483739828)) (node (lf 9003002018649834406084) (lf 1044925280483049486) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9445854497302812229816) (lf 7527109335172172431384)) (node (node (lf 8389107765) (lf 134148203487258) (lf 8389107765) (lf 8389107765)) (node (lf 14832804045) (lf 891820483057057818) (lf 14832804045) (lf 14832804045)) (lf 3416479) (lf 9371873817837565493278)))) (node (node (node (node (lf 109961364504713) (lf 8043699242826365239336) (lf 109961364504713) (lf 109961364504713)) (node (lf 8523341871) (lf 1157560355171254308) (lf 8523341871) (lf 8523341871)) (node (lf 17114587295) (lf 137447141359642) (lf 17114587295) (lf 17114587295)) (lf 3490073)) (node (node (lf 85837127663781805736280076) (lf 7600977394952135344186) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57729259986953) (lf 1044909887320080392) (lf 57729259986953) (lf 57729259986953)) (node (lf 8389533773) (lf 945847186716442662) (lf 8389533773) (lf 8389533773)) (lf 3424599)) (node (node (lf 8560118009301034123400) (lf 9298140914424935563348) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7583965201) (lf 127550328356876) (lf 7583965201) (lf 7583965201)) (node (lf 136905641074869) (lf 1099005860212703306) (lf 136905641074869) (lf 136905641074869)) (lf 6198808649475800924176)) (node (node (lf 1499191) (lf 141303619682316) (lf 1499191) (lf 1499191)) (node (lf 5973401685) (lf 1126007667169984526) (lf 5973401685) (lf 5973401685)) (lf 140204578791611) (lf 7527109337371195686940))) (node (node (node (lf 26939175854093) (lf 9150666016837537234984) (lf 26939175854093) (lf 26939175854093)) (node (lf 1564861) (lf 141300398112836) (lf 1564861) (lf 1564861)) (node (lf 1712289) (lf 7305658340891777351716) (lf 1712289) (lf 1712289)) (lf 3260711)) (node (node (lf 1319065) (lf 9298239979323086733370) (lf 1319065) (lf 1319065)) (node (lf 128107132035209) (lf 6125057697579801018376) (lf 128107132035209) (lf 128107132035209)) (node (lf 1648386740299874350) (lf 9224480013630762303526) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3342691)) (node (node (lf 11879686309) (lf 9298276037806919712880) (lf 11879686309) (lf 11879686309)) (node (lf 63228026216531) (lf 945864778902454284) (lf 63228026216531) (lf 63228026216531)) (node (lf 66528440148023) (lf 9224444021117626990696) (lf 66528440148023) (lf 66528440148023)) (lf 7527055287578597376016)) (node (node (lf 8120639543) (lf 141302814277646) (lf 8120639543) (lf 8120639543)) (node (lf 16711884953) (lf 1126015363751493646) (lf 16711884953) (lf 16711884953)) (lf 2089087) (lf 9371927859933582409756))) (node (node (node (lf 116560313417880) (lf 9372026947921477763116) (lf 116560313417880) (lf 116560313417880)) (node (lf 46734412161093) (lf 141303216980042) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257863) (lf 9224263839749136498724) (lf 15638257863) (lf 15638257863)) (lf 3375425)) (node (node (lf 161631296618535) (lf 9298276015816687157320) (lf 161631296618535) (lf 161631296618535)) (node (lf 42336231399437) (lf 8560181037701221892104) (lf 42336231399437) (lf 42336231399437)) (node (lf 9372026984762097385646) (lf 9224317900536851087428) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3482023)) (node (node (lf 7583703081) (lf 1157516372826439688) (lf 7583703081) (lf 7583703081)) (node (lf 64327672045637) (lf 108856348983310) (lf 64327672045637) (lf 64327672045637)) (lf 1117028512710705334) (lf 9371873810140984098832)) (node (node (lf 1531963) (lf 4966326298) (lf 1531963) (lf 1531963)) (node (lf 137453719216338) (lf 1098968476816801818) (lf 137453719216338) (lf 137453719216338)) (lf 1056893) (lf 8855274911780210950174))) (node (node (node (lf 1253513) (lf 9371927869829187059758) (lf 1253513) (lf 1253513)) (node (lf 179225630408775) (lf 1157560360137310318) (lf 179225630408775) (lf 179225630408775)) (node (lf 1621361843598065704) (lf 9224443983734231646244) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3293511)) (node (node (lf 89464347826477860678582280) (lf 9372062994310682837068) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 61028197523471) (lf 9076842994153359736840) (lf 61028197523471) (lf 61028197523471)) (node (lf 8255332435) (lf 9076743949046417866822) (lf 8255332435) (lf 8255332435)) (lf 3187075)) (node (node (lf 1482805) (lf 17247092748) (lf 1482805) (lf 1482805)) (node (lf 12618104422856315822162) (lf 1125990074983677966) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 69827377979507) (lf 9371864807339775852568)) (node (node (lf 12685107381) (lf 135247849332762) (lf 12685107381) (lf 12685107381)) (node (lf 16980353181) (lf 1071964470836232218) (lf 16980353181) (lf 16980353181)) (lf 3547567) (lf 9371927861033094037534)))) (node (node (node (node (lf 24740957921293) (lf 9371864816135868874792) (lf 24740957921293) (lf 24740957921293)) (node (lf 12819325087) (lf 1157532867514368038) (lf 12819325087) (lf 12819325087)) (node (lf 1827037) (lf 1108000964973576218) (lf 1827037) (lf 1827037)) (lf 3490077)) (node (node (lf 52231030431771) (lf 8043708259921224646714) (lf 52231030431771) (lf 52231030431771)) (node (lf 99135754527527676485861384) (lf 1125974681820708872) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 200119438671948) (lf 1107976775717699622) (lf 200119438671948) (lf 200119438671948)) (lf 3375457)) (node (node (lf 1532077) (lf 9150566962934502342742) (lf 1532077) (lf 1532077)) (node (lf 14027448465) (lf 137447140966412) (lf 14027448465) (lf 14027448465)) (node (lf 134705544077493) (lf 1108019656671526986) (lf 134705544077493) (lf 134705544077493)) (lf 7600761199080276983824)) (node (node (lf 12416639143) (lf 17247191054) (lf 12416639143) (lf 12416639143)) (node (lf 5973385289) (lf 1107994367903711246) (lf 5973385289) (lf 5973385289)) (lf 1144052860663447738) (lf 9150422815860589019164))) (node (node (node (lf 82209907429036952849072136) (lf 9372080988917983051816) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 2105535) (lf 1157559257807093828) (lf 2105535) (lf 2105535)) (node (lf 1925349) (lf 9076545771971115532324) (lf 1925349) (lf 1925349)) (lf 3457321)) (node (node (lf 160531650773029) (lf 8855355999663247949896) (lf 160531650773029) (lf 160531650773029)) (node (lf 8560262138234951729288) (lf 9076536749378697986056) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 140203907735759) (lf 9076689904751377694788) (lf 140203907735759) (lf 140203907735759)) (lf 3309929)) (node (node (lf 11142328850567662002190) (lf 10805583898) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 12470512453668972429395) (lf 1107994367903711244) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 13798732086666477846582) (lf 9224471046013926146158) (lf 13798732086666477846582) (lf 13798732086666477846582)) (lf 9371729694952907980816)) (node (node (lf 8120639529) (lf 141304022384654) (lf 8120639529) (lf 8120639529)) (node (lf 67626341195851) (lf 1126027458379579406) (lf 67626341195851) (lf 67626341195851)) (lf 69826975227967) (lf 7527046288075924013086))) (node (node (node (lf 14429708441) (lf 8043618181331607306286) (lf 14429708441) (lf 14429708441)) (node (lf 178126521466949) (lf 1157552661676752978) (lf 178126521466949) (lf 178126521466949)) (node (lf 16040911015) (lf 1098968476817113124) (lf 16040911015) (lf 16040911015)) (lf 3522881)) (node (node (lf 127005875364007) (lf 8855365009061525962828) (lf 127005875364007) (lf 127005875364007)) (node (lf 120960239378628) (lf 9224263824355973709832) (lf 120960239378628) (lf 120960239378628)) (node (lf 7584211025) (lf 9224444001326417690692) (lf 7584211025) (lf 7584211025)) (lf 3277173)) (node (node (lf 16174686383) (lf 1157533965012746248) (lf 16174686383) (lf 16174686383)) (node (lf 134705007206611) (lf 130849265893390) (lf 134705007206611) (lf 134705007206611)) (lf 66528440393817) (lf 6862891440528599253016)) (node (node (lf 1548475) (lf 115454224113690) (lf 1548475) (lf 1548475)) (node (lf 6241820749) (lf 891803990382395418) (lf 6241820749) (lf 6241820749)) (lf 2105597) (lf 7600959365160463040542))) (node (node (node (lf 32437673631771) (lf 8855355988668131672116) (lf 32437673631771) (lf 32437673631771)) (node (lf 1035945575865450695) (lf 1157562559697469558) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 128108474212521) (lf 7305793449980110340134) (lf 128108474212521) (lf 128108474212521)) (lf 3490121)) (node (node (lf 128104447402149) (lf 8855401038958056620110) (lf 128104447402149) (lf 128104447402149)) (node (lf 122059751022790) (lf 91262015356940) (lf 122059751022790) (lf 122059751022790)) (node (lf 64329148440629) (lf 9224416980828165046342) (lf 64329148440629) (lf 64329148440629)) (lf 3391869)) (node (node (lf 1387172460931514421) (lf 141298250317836) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 135804250415303) (lf 945847186716147726) (lf 135804250415303) (lf 135804250415303)) (lf 68727731871803) (lf 6862900449926877265948)) (node (node (lf 12685058221) (lf 137447141023770) (lf 12685058221) (lf 12685058221)) (node (lf 8523604047) (lf 108856617779226) (lf 8523604047) (lf 8523604047)) (lf 3326217) (lf 9372080983420424912926))))))
set_option maxRecDepth 524288 in
private def p25123 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17842f189390376177c49d850303ea0f94127824b013201dc05d8949023203d441d4e2f837602b41d48070912717842ee8463112518fe30a86d70c7d36262f085df1b11184e37786128cb7196c11a49318aea0f4c4984e2d888e121a6f2c5e30bba11746f24691815e38522fac5f50d2138ae22484868c9f177c2ee85e31276178449c85010a06246402888868bef17dc327464d8e0e1932714c43508560b82713c6a90c2d23de23788f69bd7292452a82ef14d9224e0d885528eef1ddc4498a35052e28ea495c5e30bba24ac2358dea9257178c2ee892b11a9378e127824b1bc5106e236841a9c4b184c37786a28c431c1c3104e2380ee1dea371c6f90dc53886128870500c9387e128870500cd387621a8251049e011c00b4e198bc2177470c4e1b835605c2702c17d1afe381270cc3930aa1207e03b806a8eef224c14c87768ea7178c2ef85dd0ea6207c49d4e059c0a125c4414e058bc6177c2ee893b12be1d4a6f5c4711075351e22680d0949b290416a8a5a925711b440a48f7800e25a2479c5e10bbe177449e85371255230e20e85690dda1a8a441c5df0bba178c49d824f048a04e440fc49b10b11d4e2f185dd0ea51dde1488a488ea7125c24e88568cc706c42aa45e5856a09aa23dce05018105f6127817d0bba177c47c85e311e6091409c847a8ac703bc515441b800625a20f7cd5308750266056809882fb02ec2f085dd11ee178c479817d08d611b4461881f08361d4c2b180b10bca031406388830bc2177447b81bb0bbe23e40f785e311e611b440f846b1186060432385ef0c22198c00080130eee213e1d480748cc711a421a8431049e092c16182c1022e09bc232836d09ba29d42f3c4931a8d17962ee85e311e6177c23d88f88ac717742f088f70bc623cc0be846d103e177c47c85031106031423dc499109d106e21a8251049e0044025417d8bba05f40c7888281ff11242f185e108b203fc244417d9afe17742ef88f90bc223dc0dd81ef0a0605dc70c84490176174c0be86470c9217bc2f886eb0e0615a42b1841b074a16bc46184f30876034423d86af0bce19c431986ad0bca198c2f085dd11ee177c47c8503128607bc70c84490bc623cc21a8251049e122424380e9021203fc144804b145e1d4c06b80d902b2096c6f58a3f04f20a945264e198bba177c47c8d7f1c2f29bc2d48d9514e5360621d8d81059523b612d8e05017d17ce2f986d4913b22742bf88ec92bf093c1228138891f123c21e848c9127257c4ad828f12d1224636b867c911f177470b888f0bba178c44885df092e224a70bc43508560b8a70ac0410c1617c430980729c2709e4708c25d1c1f35743374e0d8792294a380c6eb0dff1c0437f4e099c12097a705c5e50c4e030a704c66d1c0f18bc0614db59b6a0362702c62d1c071a743354e0188f6110a30cc5f70c3137fe12d8dfd8876198c26bc6f70d59135626b844109a937ee52882ef14f135fe2268d7e9bf306bc2a94df788b6133a6bac2d71ae937d600586310bf31bdc2fc4dad8c7636b413c4df387160a1a6f8c3ed013537be10f80a69bdb0584062810e9bd70e6c2ec81b7041e14dc11a85670dda196a382c23f084a029a2e0c41d0e0a17022e2c41d0b8a1c16382869e9bd302d40fd821b04a5379e22480d08547101c6f382a29307260c4c2825289d7178c2754de787ce0fa41374de589261342431c65904691f7e26e84b485470c6c15184388f871f7c016802b0f851f7e3ef802910c5378e062811885470a8c17f4de18bee1aaa376c5f10dd9377e2ca83d487eb02d41fa809a8d4f17d4353841c8e0b1c1c3824ddd98da0f1463143b5876a15c26edca09140e094a6ecc44704d9375e0f281a702e91216242857292fb05840ff80c512fe25f41294a199432286c12940998132060430e86ef0c9137560ff816104a5374e22782de9b9712446e54dd189ca134a6e7c18f00a5366e21d8d9b01ad37366a486829b9711742214dc98926371e22d84428c0f00c431a86e50c0d371622784429b87171c22d85588ca31c1c3284c6f88ba115c63745c58baa17126e0c365068d36fe37286fa9b7b113422146958e0e1a52361c6f70d8536ee2f185df0bba2454255890e9b4f369c13b4db98d3a19da6dbc0d7018236d66c386309b6701dc02a4db19aca09da2f6c5ed0c7536be31d827b1b5b17b433c4dab871601b26d4c2f11af9369e33b869d0c71369622984869afb35f421d46858dca1a126d1c9ed009a2982317c5ed0c5d368624a84428d1f1a743474d9f88761acc346c6d10d19367621d8d9b8c661be43574d9981e203026cbc13d01b5365624a8d938bbe17746c8c1e70b3d363e14782769b1b0b6c6c14d8b823e034a6c4c3630a41361e37b86268c031bdc3004d8586ca016a6c1c5eb059936066a5868490f314ec43c4d7f8bc2177c0c885229afb1ad46bdcd71059d35e63588d549aef0b546bac2cd1ae7357c12d4d718d3a1a226b7ca0d01e229526b6c4fb0bd71a2421d85eb0d6935ae1778d69859e359e13d8d659aa21a0a6b1c2d51ac30b3412f8d5f8d02357637b86629ab717842ee83890aa135662f085df0326148a6abc2d504bd3556276843a9aa71abc6a8c6f90ce117a62f48d4f8d6210ea6a6c90b095624126a5c6e50d61352637c86329a8f178c2ee814709a1351617782ce9a8710d4218827d0571) (q (ReplayFast.packedGroup 6 0x11a427084a702960c0c323461d801e010430e80ff0892193c15284188c9f187422b863f071606dc4b685e30bc2122407489570c3e25c427688f30c93367406c46438d6e10ea31fc95b036e25b42ef85dd086210ac4b3836f06a6246a30ec1b712da177c2ee85e1127a00dc127824b12d211b42ae883f12e2045c1c98662801f02ec2ef85dd0bc224f401b80010c3a055c3218011001e20fc3bd846d037e193c05783a90c7e01d2321c61d00820a9c3c581570002177c2ee85e1127a00dc3ad864308da20fc306c0130ef607041d486910bbe177421a842b0c1a0b943dd802111f1190e2ee85df0eb602c430e878b02ae000405d85e1127a00dc2e98649094e138436a86db0dae198430a86430c9e20fc00987590ef5193e0df80f88c93010430e82ad0c2203f403b80148c2329b44db85df0bba093c11f861114551876000804104e2177c2ee85e1127a00dc2e9824f047e2364189846b074a0a7433f86a90db210644db86eb0eb600640ac80fd09c228ac2538611827a192220cc5e30bc2115c715404188321844127823f0bba177c21a8251008201243ad8425060a245405387ff0056196220cc5dd0bbe10d41278251008201243ad86110832187422c85e68c3b18742ee85df086a093c128804100921d6c20c84470bc61784125864f021e114c24446118bba177c21a824f04a20104024875b0bc610c42128611058203fc327845309260bfc26746118bba177c21a824f04a20104024875b0bc224f401b88d908d618444db89690e0700d44c846118c3a113c2ee85df086a093c128804100921d6c2f185e101fe184230ec5dd0bbe10d41278251008201243ad85e30bc210c415d826111b21ddc07f84490c2336943274261886a177c2ee842b05ca220c47c40418bbe17742f0893d006e0004020846b08da236441f8157002600443bd875b015e07041d4831704c23852306c2510856091404d4261806e17742ef85e1127a010423588d908da20fc008875b002610d4218846905720944215824504c2026c02a42618bbe1774128842b048a098447c802101361eea020c5df0bba178449e87030c221c0c0ab8779056a1e2c2ee85df0dd61d6c05880010f461aa4306803f0082187436d86610c86185c2f0893d0f6e20fc009884f0ef5187601b85df0bba174c21a842b09c21d4c30e8a348f6f177c2ee84350856093c12280f901760b9409c88f9004621623d1c5dd0bbe1bac3ad87030ef21e2c0ab80010bc224f401b85d30c821b6427084a70c9e0354083883f037e03da3c5c5df0bba00dc1288435049e1e2a3bcc70302ae00dc2ef85dd0ba6094421a824f136e29243a9877909c21e2e18b80470eb51de600085df0bba1b5436b8e230c2a25042ef85dd0bc224f43acc1c1109d055e01b85df0bba055c0ac883f00221d6a381c5df0bba1c0c71147538bbe177421a8425094e0bdc18289148c9f10d4212824f047e193a381c06f1c391bae21a824f04a2011a32cc9a30bbe17744af8859026625da327c3050296191a324c14b10f5191e2ef85dd122a00dc43d84ad0bbe177448a85e310f6135401689b88c471b64354860c80e702bc039461f8bc2177422a855088371d6c20d883e8c3b0b7417288f88c2306fc0e0883f0be3004c3bd41b79c0a356421e843f036d17be22284550885106601b85df0bba10d4218824f04960464160883f11ee23621cdc38b00cd0c56153826a8467112c6c4422f8d52187a0ddc457058506de21a842b0303110c22582e4812302443db87a3011a1e2a048c0910fba020445a4153832605ca04cc0370bc2177445e846d10190246043807f0fed012e2258442807b137401bc245085609442ee85e3006e026c3dc403b93ba0b6c4bd4037885610d41718037049e09140be81390ea500e63a9817c806f02ec01b85ef0c8e177c2ee85e3127607d42f089390072063c44340398a0606ec0c040378bba178c05685e11272184401b87790752070403840378bba178c21a8251049e00dc3ac8077009500de2ee85e10bc624e4048892507361a8431185df12760f9405685d3006e08b40db888f00ba01dc3fd83fd083a029401e8039129100de37585dd0bc600dc44385e112720244492839b007619642ef893b03ea02b42e982350c9e159429b888f00ba1fec105816d117100ee2f185dd046605540a9883b10ae17742f085e31272174c3278077007615a2048c5dd0bc600dc44386eb0cb2177c49d81f5015a178449c85d3086a0944127805f00c21fec44781b7042208d4327807700a2012c48c8759074205540a985691076215c01dc4691bc500de32c86230c22177c2ee85e3127607d405685e11272174c21a8251049e06ec7178779012210641cd892500be01843fd888f042208d402387590076178c2ee822f006e029402f87fa807717742f185e1127202441d288d50736249420c86111c5e1de40dd86590c46177c49d81f5015a174c02f80610ff6223c1088235014a055401d883b00262522048c5dd0bc2178c49c81bb0bbe24ec28185d30dd615a43088e2f0ef21a8404c84690bba17842f189390376177c49d850302ee07d41f280ad0122174c21a842b084a0944127824b00ee012c3ac802102fa38c446a892b062a046420e80bb00b60604714864906ca17c430e8703012a16bc1e089309c6310d421882c304c2016a04cc4690bba) (ReplayFast.packedGroup 6 0x17746dd857b1215191e2ef85dd113e22942bc88a28c83177c0be889b0af2226231fc5dd001e21dc2bf8860807700ec1e486148c3b0a3c12d461785b6265230ac2db133512b625784ad006d0b864f683c914f1047e39b874d005e1ca208ec5dd0882177c6c882510e0a093c21a8047087a178c2ee842b084a0f5408f845308be116c22e82ff09aa04ec08e812305c60b8430b861514ba289452d84f308761abc37c863301ae03a40678d6e8c2b10ac12282510136185430e863f07921ccc3a780250e41185e08f85e30bba10d4212845d05fe135408e82e108560b8c091813b08b6117c1ea82510e0a185c074864114ba289452d80d709e63672320c42b048a094404d86410c2b25ec4cd89990c2a2622320c61d0c7e0f2432088510f5a009446e463f94a20bc416d88dd0f4e02043f1461d940a275417882db02fa23742c188968c2f047c2f185dd086a109422e82ff09aa047421e85df05c210ac171812308b6117c22983d504a21c14122809b019e185c30e89dd14ba289450680911ade04cc401857b1001187630e863e8c2f185c4c4461d8bc6177c30e83c90c822414484849910a1190601582db0fc91876127824b048a08fc528861d143118fe4bd89d51386187617882db0266211a30bc97b1316266c4cc8615879213cc6d442e1886a10ac171842507aa178c2ef89771362267c4df83c905b6183208fc42b084a0f541288705048a026c1278435008e177411f8303023e277452e89b114ae0b84091814b0122118c2dc8a5a85c3178c2ee82e10c2a289409e873d0e7212a439f46158bba11942318a4514b60bdc2dc875685c3178c2ee8617005600b43e484a90f99047e215842507aa0944382824f086a011c11f811f05c20bd417889ed14f2292c1e4846502961854395802f0e751856015802d0f8d0b862ee824f047e26e44cf89bf05de0f244d7846508c2052c4de85b9006e12b443b411f884a10d4181842b07aa094438282450136093c02385df0bba047c4f68995137229e41e489090f5a242c3aa87e90af6007c014889f10a2046c436411f885610941ea82510e0a091404d824f086a011c17089bf140a187408e811f0c2a185c3a1807f0e3d18764cd843508560b8c16d85f08c2f18540148795010221b230ac5e30bba1fbc3f584ab0f890b8630a83c9078627946e083c912f6177c21a842b05c2274416b817d0af2238a30ac5e30bbe17744828909121612ac2bd886d0246227a308c3c90b72242a306c8eb11d2126442445ff8876354c13b45f182fa178c2ef88df0952211c24c88e28bcb1f0c3a44075815a06f403a45198a32110a2b1c163008d157e25a82cb1ae21b4a270c4090ba1106e42e887910e50afe0d48175043e019215ec2bd085e0afa20cc31905fd0c8619083e908710c4e2ed84e0853b0ca40234261888e17920dbc3ad081a0c6c21c415786ce0d1a07bc1c107521074712807080df36b406c405f85c609a2020c18f1c3500e62f185e108ae0a94716401188c2356a007c011001e1962008c00f008200e400882a504c101260d5806c802300e42ef85dd0bc224f401b804908da20fc007824f0496046402082a70bba177c008875b02ae1e2c00085e10c1a24f2024c039001e177c2ee824f04962844024877b00ee25a408c805f0ac620fa024c5df0bba178449e83a90091017e00781b714de01042ef85dd0bc224f4127824b08ca224c0d58a7101ca157c08c85f100930124000878b00bd012600785df0bba178449e803704a210d4127824b0092046420d405f8bbe17742f0893d038206dc537800f142225041448041006e174c4b4807502ae0a9c30b8a3b0d521bcc32086d90ace138427684a70c2210ec06a86b50d5a03dc34e86f70cd6189c12d849b017d00e602082710bbe17742f0893d006e2364189846b074a00e414e867d0dae185402f894100de1dec0e0807480df17742ef80370bc224f446c846b0072017c03b896880bf17842f1804108ae121c2238285071618fc03b8e1c8073177c2ee88d9001e01040db85e10bc6094421a84310856093c125800100921d6c01a8007107e046422b8285090e0e2c223836f123626144cb8353131d003e02085df0bba178449e803704a210d4127800f00921d6c30e803911b21064235864e8073191c037861d008206dc2ef85dd0bc224f42f1828900be115c22482a5091203a401c89bb135600342ff86550cda0974282818f111100e62f1805f08921784020845709120a94144864700de177c2ee861d086a093c128800f00921d6c05d803501d206dc2ef85dd0bc224f4125823f130a265c00685ff0caa19b412d825d05a2141401c897d1111017e02f85df0bba187421a824f04a2003c024875b0bc224f401b824b022e20fc236864f8e0626da02fc2510082109411f805f04fa029c07f85df0bba187421a824f04a2003c024875b036e178449e80370ffe01b40d8864f006a00a443d80dd107e11b44c8405f81fe010423286470bba177c21a824f04a2003c024875b036e178449e8915050e017c1c987ff0056193e4dd89b70aba26f2323c5df0bba187421a824f04a2003c024875b00821dec002800311b220fc3278e1f04fa191c06e8e208c9f17742ef8435049e094400780490eb602c42f0893d0752070403886170d521b6430e8003107e00dc18b81590ba61094125823f022e))) (q (ReplayFast.packedGroup 6 0x1b444b823f049e052c2128435060a10c41ca812714f220bc32786ea824f191c2158425079e10d444b82fd08620e542ef85dd0c7e19c420d82ef1042242c3e681270875106e52d837314a5049e35786f90c66106c0938821095a0bbc06d880d14b5106e35886e50df61ad434e868903ae20842c685b91a8a296a092c6ad087504860908897024a288c6ca889308351d265288a470bba10ac2128a45079e208c1e1890a82430b8409281210e0a3654519471f8b3a0ee46be4121824a048438f8435112e109417e87050e91193e411864e8e9317842ee8435086228ac5188a250b720bbc01b89130aba11ac51788cb04660ae238fc897024a28b4382c73d023a06ac36bc12301cd19ae6b282ce8c7f10ac2128575079e10c41ca884f144a0bbc3e241218cd618fc21584250aea0f3c2188395112e178c2ef8a6110ba295c36b83c302422474490849910a519ae335863f8c7e01b62188425072a09440d5870500d919c621584250aea0f3c2ee87c505de296c41085b9124518fe2188425072a0494127824b145628c442785b90c7e1d242ae81111afe28ba335c431084a0e5444b85e30bbe10d45308a6d14ee217427b863f0aba29d4416844b057228f421d828f0d6a233c466869d092e19aa31fc5750bc2177c2ee842b084a249c494857907a6247a092c63f024a3654528412585c218fc092843f1b2629fc3ac863f024a10fc6c98a73112e035421a8431084a093c12582fd14ba37ec3bb837104f619c437c86af1aaa29f41198d7f0572044438f4777824a10fc6c9842508560f541a447598c7e049421f8d930f6d1cfe70882768cef383c12d463f8bc204742ee863f1bf2225c2ba841a8c7f17842ee811d1bf210d444b842505fa15d4092842b07aa18fc1a3834910f60dc433b88230c9e26e233bc0d504f619c433b86f90d3a1a0c31c87770e3e03a4441865981b2065c0b8463f912e10ac2ba842507aa208431f88230c8e193e17789b08c8f225c6d1463f886210941ca8435112e0bf42ba85df0bba2144485885d10ae1f342f185e10bba242c483890508da12ac6cd41278c8e198c0934125824a0b8608e85e10bba37e2093c5df0bba1962092cd95024a225c08e85e3086a10ac212844305fa0f541a4885902ea018c0938a0514ba29e45398dfb09ba2284482808d0fd5049e093842b1b2a10941ea8435112e0bf420d82e10eb216e431f873f0cc6193a170ca7714ae26e427982e11b51216608e812908851d662158d95084a0f5421a82fd13fa26f452d8823027a0f244364125912e20b424a81250837292c5278a4914a221e42dc8036824b10ac212882d092a0f3c2188395112e1edc41081250dae200c42e84dd10ad04964168897092a1edc4108435084a0bf421583cf08620e542f085df03ae04943ac841b02da148c42c83730fc6298a42cc85910e212b4435441b9ab2106a416c11d0885106e212842b07a610c41ca88970bc210d417e87b710421d6420d885b1bd612b44168a750aba247a452c28f11470d4c12e488f886a223a303c60701b5182634e8608912f047421a85dd0bc6124c447c4cf084a0bfa246c11d0bc6178421a8431049e092c08782bb0919222614785fe910f13cc3214883849e092c064811090f710d4218826505711ca60cb872890f3137452548778aba150238fc5e30e3e21dc238846d118921de2f185e1121a11bc463487581e60362439c27b0a8219d4373c6d10dcd1bf636886fc90d717842ef8a7714da29d42ae89270b5221866ca8a7890bb20b453b485b884a10ac1e98431072a178c2f085dd027621644178821120e24144858533095629da42cc6eb10a229e238fc5e30bc21c7a417ca51105e29fa427c84f1461215e5248a7106e6297a423ca2305ee28b2411c8471046292a428c42b084a0f4c3e2484f94460dcc514484785ea0bdc522483f831e05ca41dc18f02e120d616a8d82905f0dcc535482d94960dcc530482385e2295a313c0c309af10ec26b86269043208470689e490430f1c1e189dc901f17842ee8037126a11b441a480d8bc217742dc85371269200e2f185df006e24bc2bd88ae90031ee433947fb8a0220923f1c4ef0b5210ec2c58dbf0d611f362c0857712111f162ef85dd1202240c2bc88fc8f77369c06d46d78bbe177436b8663115a15e445547b98dca1b3a3acc5e30bba29dc52d8a6905de0f0c3ac47b794d6013450247a389e616e42f447959a9219923c5c4f30b7216323bdcdfd04bd1de6215842507aa178c2ef8a5705c2185c306477793d229543adc3c9059d1d666a6886c8daf177c2ee86d7115117a62c685e90df518ee31d86550d8211da3abc05100d11d562f185e111a224b4238882e8dd7178c2ee86eb10d51d4e173813b09a919f62f185e10bbe19f23a6cdb904f51d262f085dd006e24a4236882c8cd719ac12d4743835e05d239fc4ad0bc6177445084ab11491cf60d581748e7700dc0078737892e05f2399c175032e1b52359c6b308751ca60eb81748e3f2084411846b101d1c0e2dc84b6883717842ee841a8dd7240c25588fe8837106c37585350a66216a375c5dd0bc2106c447853710e91b3637c86cc807b16e401e46db9b5e036a36cca7b14d208cc52046d7924215ec49146d59b3a036a35bc6af087519f649b883908e2234a331c5830afe003a32cc647121615ec484464f895a) (q (ReplayFast.packedGroup 6 0x124c221466389ee13bc3314d5f86da09b26adcd9514f920f607880d68cfb0a242f085df0cfa11bc235883c9ab313b42788a710022297a6aac4ef0875354e52d8a59133313b421d48bb80da0044215842507a122de6fe8258906717b4360480f832e202e0bb817090070f442ce466394a608cc52c409990060264331880e9007178c2f085df1006198c2bc88b7117611b440548038bbe200c4cc846d106615ec40449998bc2177c499857b116122360d5888c8a7b157429e4995932a16e44cc487789da21da6a6c43108560d041b74d4b827a035a6a2c4f106a60cfa535ca7d14d313b42788a7f002229aa531ca6914fe004453584f114c529a62768a639afe29f2528cd710599293e1818df28cbb1bfc32e4a4b9bfa097229fc53f0dce1aca524c393050d291e53985b914e129166da80be946b1adc3528476945b36c4165460b807e07041d4860b0c2601ca514c2cd077216722c0c6850aee353a2bec57d0b02003a508c11d1421288e2ef85dd04b6199c701868508760b3427783b90b3a29e2508c0f101d2038c5164677851e19da4fece0f04ed19de33b827693db05f42bc82cc93cb07242b84045808e01140b3801a93ab026c100805893a30fcc4e4c1fb013526f61f383d4844f089c05349b989ba233425149ab935226ac21c40338066009a070c1ab01c126c61b9886a935f0bbc16549a78b5e1bfc431498d9232246c112898d0b69267e1b8898f86960d124c6c41f0ba1240e16a89029313117414149198b4a167c1f58918930b263c4c6825292fb27944f0825292ef157423b496986a6143a4afc55d0a15255e19184ea927b353c21d86851b721ac249dc07700b124e617882ca926f0dcc13c493585321232498c19102e1164e2c98528925b10f4141492b859e24a61dc834906e221aa492c34b1aad248e15a8dd892430b5447b491f871637cc142831b050a0d2415588c6923b0be443c491b8b46167c11284e09233080c2da4915839215ba358c2f10d6209da489c2d51213353c21d86851c06240e16683b91205241e1b28dd892070d1c480c34b04bd23fe1c5834891fb111c152826a91ef215c21d82e70dd7380c37548f386c20d1a46ec44b06c609ba46cc8b504f523564388a9491a70b3c45ac3711169234624888cf88a6110a466c6c30249232e448869e918f0f2c1e68438918b136c25048bd86ca0d1245cc363068922d61dc83488f9b353c21d86851c061f32456c2890505041622c8104834b10ec178874c820b04140d280e491570bbc6c048a9809a2f3218ec31d09d122866dc8278912f137423a4883888a110a43dc287050a0b9c14486de90f30a84141487181de02fa437c31904d521ae177827a84eb0bbc13a485d87720b3a42dc28906963762329c6250ca521660f7827890af0b546c048538922213a428cdfd0919213e2298847888e110a417c077003520b66af82ca904703bc6cd480d851e09e23e6c25f06660b32109c5410a7a175410986b98d72170a3e2c29704f11ede16a877785960b9c1418289091914362ae850c8eb30bc46b382ca8e930a2413c41e183c205ca383c44f01a51c161db80588df700d401346f9852209e237bc0f5017d1bbe0268c028dd70a0c144825a8dcb075c39e46df9ae60b2a36ec6670d561292368c55d0d6e1b8c2a046cf892211746de46c5832e20ea35dc04d17bd1ae635387088d6b01345e446b185961abe14482d104d51aa615380168d3b0b6c165469982ee030a07bc2f104f502be05780f680eb0e8c03a456983963752242c5e10909159e2ec8568815b17642b34097815a025a04ac0ad0129170e2ea85c28acb17642b24071815e01c22d7c5d70b5d19fe35486988cab1aa433f46258d521892302c6550c09180e34e86028bfb1a742fe46978dde1a5a027c707009d1ab636886de8d571b9436246a58df21aea2fdc6f90bf51a8e37b86dc8d431bdc35c443b8d6a10ea20ec6ab08391a7e352841c8d131a8c20e465d8d421072307c69f083908d632e8234809f183c02740ab8bc604742ee84ce814302ac05040a38156028a01fc0b1007d029605580a48833101c20c44e18bba13821dac5e10769158e05c8562853b02e414e4671823a3862330c0b51be1197e0598dee8caf072c6f6404581720112023c0b9008d026e05a809a89d3178c27445b58bbe16d22b9c5e10ae517462ee85d08ae317842b8456f8bc215ba2b6c5e10ad9029e05980a68b9f17742e745cd8bba17322e5c5dd0b9516ce2ef85b28b63177c2d8464f9bca01b2323c20507e9179e22f85e68c7b1bbc31e4645846a10746f0865e8c7f195c11a4633846a198432f461f89221692308c0f101b10c1e1b983c31ad10c0626e84b104a310ec6a586ce82430c1c211830080db04840368251071a187a246c2d504b509466ca8705112e177421a8425049e08fc1288a4b14a2293c51185b905fa26bc0a58823027a21ba128c42b084a0f54128806d023a178409085e3087e12240748487051210d444b842505fa17741a48371091a065c0378a31146628b451289c9134e211c308448d84a204a40ba4251824204742218449088e123444b823f049e052c128842b084a0914053807712be019404d812b02da014a2c6c7070c89106e2dc8a5c80db365403641279aa218a2036c2e100da225c5288a4b149e16e4212843505fa1d244d7406d85c2) (ReplayFast.packedGroup 6 0x236c08d85010b3e13ec53e441b8932125c21a842b05be05f42388d9514fa290c53588bf14350bce21a842b05d60b7c237844505e6137424b817d08363654523441b88de0bcc26e8445092e10d421582eb05be05f427c843f023a17842ef85dd0aa622ec0cb859d14e615dc44986d485e7365401b844505c210d421582eb05be0994036815108de178c2f0841b148e0bcc238c5b90aee15e45268802883700dc222843508560b7c2f1842500220f3c20d8a3b14e60b542bc88e8883710ac2128011079e04742ee85e10aa200dc21a82df0bc6106c2bc82f39486188450d88ef10320bcc238825a8837178c254890485c30b8420d44a984fa1d5220dc46f14b612a42228a5509ba00dc6ca841a8953054450682eb146e01b42f185e108a229646a9848f11ae380c14488bf093a096a175c2eb006e112c23784a91ab613ee2dc82e114f512a6237806d04ca111c2258e170b5236545348d4f0f721f7c09d811d01c628cc09e89be87c317742ef843f0e3d0bae225844704ca01b4237843f0bbe177426e849714aa29bc2d48d5914e616741dc880284cb11bc41b82f505d6111c13284dd136d09961f082eb0896111c237883705ea0b9c03681510bc617844d189b71376369413282a70ff625421f0c2eb088e11bc41b82f505ce01b40a8811d0bc6177c00784a910720a0c13182a711e20b6c4db897f01ea2522175c46f0bc6177c21a842b05be0f840be82eb095223c21f0c435085611bc41b82f50862109445642eb88de10d421582df0e6e00dc0a882eb08a220dc17a82e700da10fc08e85e30bbe1774127824b048a08fc40c828305120f846ed825b0cce380c342843b0aee28a450d43e1886a10ac16f85e30bc223bc01b8431084a0bcc12d89aa85e706fc27c86671c061aac21d84a30aee14b40f980bd10fe147c47283e1074216bc380856485d710d421582df106e01b40a8846f0bc617842348445091e0a244d38737086a10ac16f82f505d60bcc127824b048a08fc33e8ddb142a0b5427d467d886a10ac16f85e310c219f440c882505aa26e2430c037086a10ac16f85e30bc2230c16a88ef09f62182461c435086210ac21289aa8cfb178c21a84310856109433e88ad11c919f62f185e10ba60f844dc82d511de19f40df83a11286230a376c6ed0d1126e651f867d09fa141c24e8626934f0bd42f185df086a10c42158425001e12a447888ad85aa26aa41bc46f05ce01b40a8811d0bc6177c21a842b141a20dc00784a910720a0c45682df146e22044784963946e01b4218842b06960dbc12e80111c06354a456c447054e295407a8962906f054450682e700da11bc2f185e1115a111c2258a5514b213746d28265054e258c3fdc0f50ff620da456c46f086a10ac16f88ad0e6f12a439b48ad82a2283451b843508560b7c03685e30bc222b452c8451091e0a2427d849d117e235e27884ed14a6004452d48bf8c8604943178d5d0186141c12e44fb8bc61784477825b09f637f2456c151141a0b9c4568133131522b601b8a3702a2283403688ad0aee365452e48ad823a17842ef81250c4e35740bb852506960bf6456825c84a31c0c279825082a311bc0a8844f146e10d42158dd3089a29642248a5509ba0bf4440c2dd13150bf62f185e10c2e23bc40c84fb0a0211c445b4151886a10ac6e98449089a113c237843f0bc617842ef85dd02a229bc51d82d502fa0bf46ac867114e216e4539859d109623c4477867d0a663534473484b8bba177c21f859d077212a4401c5eb058d0bf621a842b1ba611242268a6f0bc2177c21282fd1bd6238c1658d6d11c105460a8824b049e08fc16a844f048a0b6c4c145bf887e0044401415189ba00dc21a842b1ba61124226844f023a178c2f085dd0ba610c430b88ef103206fc23888bf0572212c4a1886111ca0e841f0815114f615942a886f31a86237c1ff82eb0d4d05460df85b90b7e14b44dc81f302a2269a430ca3f086210ac1a5836f04b200447018a7b0a5a10ea425c5e30bc223bc218842b0aba19f427d850106de04940088d5d04b2290233ec5e30bc223bc28088e48c2f178c2f085df11e2207423688f488df378452b8617144629b4430846f1a9e1a142258a750aba17842ef884b04c6220453c85a90cfa235a440ca57087e177c2ee8a289097288c536846f089629d42ae844f142610fc2f185e10bbe177447a881b11de16a45178a1088df288c536886114ae178c2f085df086a10ac51e82df05aa29dc2268a750aba23d440d88ef024a12642378d5d109609640658507110129de52b8a3d05aa10d421582df1446218453685e30bc2177c5098451024a361c6ae8d5704b60d2c33e852502ee189c060849908e223ba430c06d14ee13cc4304a77887e29dc6f2801109ee200c53c4a2394ae10fc2f185e1088e11142478a3d14ea0a2416a8a22945f126453c884b0236167a466c8cd094928ae23780be8dab1b545158445145d1b5625586d48d3304b434c4df99b3a365a6f8c0ef00dd37be2bc87dc9bdb0d9c1a24de594ee00445304a2d85e228b26f1c2d1145937861708a769007177c2ee842b084a200a6eac61514b936ee09e8d9a9b6310d421285e7060536b607e801a9b4b0474141462194ba0b5452140a18c3618840504da3823a110c14484931b2701b408e8283086a10941814d918d4604926c4c11d1ae7)))) (q (q (ReplayFast.packedGroup 6 0x474009803d0912093c243806d055a092c007810f00720bca055c5e10bc60474009803d0912093c243806d055a092c007810f007209142f38a3c801f01b401e80390026178c08e85e1090e0a2401d80ff1afe08cc055800f048b00f401d84f30026178c08e85e1090e0a24428400f89e617842f1811d002600f424480e9090e01b401c85df0bba28fc50f85a9001e1adc6cd8d490276036426a853b0a6a09f2055cd7f007a03fc21a842b00da00e416f80130bc604742f08487055a12242ba803b0bbe10c421280ab148228fc00885a9079e0dbc51c83c311d624bc49989170936141442a8657110902ae01d803d08d201b401c80130bc604742f08487091203a4144843508560b7c6bf82d5015610d4215806d007a00e416f80130bc604742f08487055a15d401d85df084a25c44b680110b520f3c4b383c311d502ae16a848d0cca199c2fd8685001a002c4f685e30bc2177c47880ab11e908ce53a8a3d09de2142055c1c107520c5c0ac80ad062617cc378403d80da02ac00882450026368c196803b023a178c2f085df086a10ac1d2803d0db229ec12a82d50a42110c16f817d0696124c12c8de51c0613744788577087500f6122803d095213cc1d280ab0026368c01d85e10bbe29d41198521147a0d2c16a88b689a303cc06b43a58b52003c277806d01560044122803b09520e9426e8d4f0d56127c16d8994874b13bc03680ab048a0cb42ba842b084a37942ae86b30d5a14241a583a48953004c6c4427d84fa249a122c06d01560044009811d14e2091453785a9001e16e46b98a6c848b01b4055801114e200ec009811d086a10ac11982df1476110c16a849302fa16e453640ab885615d421283cf007610d417180ab048a13dc01d843508560b8c0368013023a360c2548037069609ba122c5df049e092c122823f130a0b6c26840ab886a10ac171803b0bc6177c127824b048a08fc1e1857d14be261416d817d0af223c426e8d8114c20b9c05544d1859a05f42c088ea8953367c19f8371050e0b9c6be4471879219aa055c493015511be279843a807701b4009811d086a109401d84430926293a20dc8b300fe1ed201dca53009a2772009c03b0836296c338843f0bc6177408e888f0025106e00985e70076289400985dd087e04742f184d10bbe106c2cf8a5d09e604ec399441b9b2a00ec0098a5d0836113c22386630bce00ec21f85e30bba047400984d1027628946b78d9a883700ec51b88810076004c21f85e30bba0474268811b086a133c21282ff08560b7c52e83d5053623fc41043a587aa0d1a0dfc5df02fa23ac2bd86408077365401d4099879213bc6c1403b807610ac21283d5086a0b8c04c83a5037e0a6a1d2c3a50076106a0dfc03b0bba10fc08e85e30026133c173857d1b0102661d28449089a113c01d842b084a0f5421a82e3087e178c2ee811d00261344063811b083602640df441b802601b42ee843f023a178c26782e714c636021d2c03b085610941ea8245013610d4171824f049608fc09c829b074a2864502899b02661e3c05380810f7d0e96122824f027205f42ef83c90af2270c426813312f50a6e2f185df0c1900ee2ee843f023a178c00984cf05ce185401d8037059e112c16d899702a313bc2f540c98d861a0201bc24f0496091411f82db05aa260a009cd951b260a6c01b8013018e1de406483a5131503266ca8d93053600dc00980c708fe113c3bc842b084a0f54064844d083605440dfc5df14de28ec4f485a905aa0f2447541518bc6054451f89f509ba0b541e488e882a306fc26e82d502a1106e53e8615037e29ca009cd93049600dc127847f0232004c0888425047e029c1f0c1ab00c90e96227844d0892032451b8a5914aa0b740dfc4dd037d0bae26b80c085c320b46ab426585ae36020dfc5e30bc2177c47888ef0a0621fa0a8c5e30bbe093c1258245047e290c4c185a905b623c201bc5e30bc211bc17084dd037e00dc2478a5505b6264201bc2e1037e126c2378037001e1374132806d02a20bac16d899105aa111c22282ad141228fc4ad83a509de29a427685bf14810e9616a864307c218bc52188710b72287c179c89314810bae14482e1037e126c237803709ba099403681510bc2177c5068a55088e111451b8a5911ae258c21d86431c0618bc12e80c306a61414529891104fa0d120dfc46f05c2137403685e30bc206fc52a8447088a123c51b8a590512096c46b8dfc837f00dc13285df086a10940df82eb053710d4215826305bd06fe01b82650bc2177c21a8425037e0c0c48841bf8bc61784247803704ca177c21a8425037e0c0c46441bf88de0b8426e8151128200dc00784df04ca01b413885d3074a0a6c32a88910de606fc2258a6f1ab2353c425868514e60b1c2de83bb0d3d06fe2ef843508560b7c228881d09f206fc2b3429b8bbe10d421584250536095416f82eb8606238a170c03704ca178c2ef8435084a0c0c487403784ca01b40a8846f0bc6178421a842b05d60b7c17082f308a2123c156841b006e11c425488ef1032237c13e88e70a66285c4b880ef1b6228c2254c2d5149a28fc2dc84ed07c21882238c11d0bc617842ee843108561544008827d06de243446f88fb05aa140451f441b851210d421582df087e04742f085df0bba10c424b817d0956106c2a8801104fa0dbc43285f111c2) (q (ReplayFast.packedGroup 6 0x2e4059872b0626053c3f884c10f8d1f7e25380b901661f7c03f872b06260c3c3f884bf0fd11f7e25380b9016a1c84189830f0f6212fc3d645ad885a090c2ba85b3016602d43ef85ad0f691f7e03f83e50fe91da605980b5016e1da403f87628ddb17640e083a90dda02b23d0c4a7017202cc05480b5016e1f543a288b30f361dc445885d707ca07041d480ad0de21bcc2f98313115e12fc44f8401061e1a9a241c437049a120c275406d816602d4048842d048615d42d9806d0f4202cc3ea80b500fa1e6a036c0b3016a160c2bd806c8f4302cc05a8579007b00f43ed478f884e10dc181478d8486093409c477993b20b6c4bc42298452132c0a584630ba115de39985768eab0a3c42c473b8b9a0b7c2e84737839e145c2b94733850a0c6c14347318d4a18a238fc44f06ca09ba380c2a705091b660c88528884710fc29081cf0a5110860b981c302e906ee2108423050e06ec14044318436034c2188d4688e30bbc238886a8dab115442346539a9e1ee43ef40a38416077432980a28d7b04cc05f469f8b8e37da33ec28901d2122a338c9d30522254a1cdc0b3016e0e6a331c56b0a45197e2d484ef1199028605080948cbb01c4309865a8cab0d2c0bb80568b2f165c2e7464f838e0392320c1cb03860392310c2990aba09742e984768c2f063c6f3403787ce101401b4615855a0a0a2b1c01500360ca42b1460d82e207dc0ba45f1803600541d6832901fd17ae17b8d8e8627056418b83128bcf0eb41ca431186220f7c34440dd838a056c06e811680c7018c0ba85e3843e029c2f0c3870bc1018e1118063014e178620583488bbf110407380e502e205d410e815b0396063405545dd87620eac142437f8ab2154c1bf85728ba7380c35f45c1875e15b22dfc5f9001516f622780d08b03005414e8dac8afb16c42da841f07d617442d2457785860a122b4c22b082e029a29bc3eb0b65033e071843d019d14ce22484551b41133e20485990b99057e26784d902be13aa0dbc405036d141626e84a2844f104411345038cba16ba170c2d705c1140614c825a89f7104405344df87de03fa26ac39300d512b62a98559075e15ca254c4130b9d1236148825a891311940734485874a11da23fc407081a0d2223dc6e70d7906de1d681b688730bd41674435843610c60e281f982c207e405543e1816602dc1f0442b816a02dc6e7442583ce0f4a1f4c46114910f3e05a80b700a90ede147847504ee0e966dc86be864335246a882790a6e0362179c3af0ae10b7e248845311050a8e1c6834483a7074c2424025881e08942a785cc8047008c01080250e61008e3c680230e350a6e07984771066036213ec47f1c01096644185b484a7104432f424f876e15ca125c203088612442d9424587d20fbc1a3400f801e247a11fc00f118d06de00783208363003c0db417d801e0a8a08ec00f0ad1046e0078de881ff003c21c40ab801e094a036c41b0fe900f604087a080770d2c0bb850e807311ec12e401385ce09da007c43508560b8c6ca800f1baa365400785e3049e092c01c8a43047e02ac519801314e600f450d811101e223b430b84991031004e0078d95007601b4009811d0bc61784127824b0912096424340ab81fe08fc6ca800f0072290c39d811d0236096c6ae80ab024a039429681b114fd02ae0078d95143608fc01c8a4301d202ac476411b9b2a003c0368a63047e00e46ff8a4281ff365400780391486178c2f085df11ea23bc0be84990512091407f811b14e503fe6ca800f002604742f185e1091203fc07488ed143509166ca817d0512177c2f088f50bc623bc24c800f0072290c036803b00260474127824b048a29cc2448259855a043c5318850848b003c6ca8a330512290c01e8a1b01e223b201ec00f1b2a01b45318dfe80733654007806d00261784127824b00720c545398975007a0914519811701e6206a122cd95001e01b401c8a730bc6178401e88ef0237137412c403d9b2a003c036811b14c6004c1358289007229cc18a824f0496091409680cf01d2045c01e82598bce29e2122cd95001e01b408d8a63007229cc09286c3094613742368a790c8617b46ca800f0c9e179c09d80d71465046e6ca800f00da00e45398013062a04742f1824f0496046408d881909ba35cc53c423f8026368a119c403043217020dfc2190b8505f600985e11b46230208dca7312ea03d450d40ab801e266c0998a1a807b1adc3528896806f0d041e840118786360a007c06d007a00e401d80370156003c21a842b00da00f401c82df0e7616e400985e3023a17842438289091203a401d8575084a05f408d83cf00222904518825b0cca199c6a4868501ae12b4163417d8156003c21a842b00da00f401c82df0e76129c2f185df049e08fc2bc88f10956052c43440ab801e10d4215806d007a00e416f873b0b7208cc01e800f086a10ac036803905be02ac08d88931499046e2f1817d053606fc474811b0956219a119c06d007a00e400985e3023a1784243828900760f0c2be82330022214451c42338afa01b401e80390026178c08e85e1090e0a245268dff148102ae2158575084a0f52007c435085601b401e803905be004c2f1811d0bc2121c144848901d20ab42ba803b084a093c125800f021e02ac11982d50bce284c6f288ed065a0f0c09683cf053508ce05585e10bc6) (ReplayFast.packedGroup 6 0x1b424b80b9086e10b403a857f0af61cac3f287f7012601cc3f44075816600f450080210b5227c40368497017210dc21687d50e4a1f442bc80930fba1f4c039c4c9098a0602010c0b3007a280421682430b6601b403a893f084e0924126823d0fea1f6c1ee858303d216143ff85cd00e6008410487cf0a9e0d244be809787862762010c0b301721cbc0ac80a9046a08bc04b801f00422332039c0b701661dac0da81c10f9e08b43fe406d807a02cc05c8243086e10b4126806d0b66280403984e9013a1fd43ed872f0b061ffc056809f01261f2a04ec24d086e02cc216824300da16cc01e8a0100e613ac2748427047a16a44f880c50faa15e404e87dc818b109c059823d0afe15ec3fb809d8b9a12e42f740738fae1fc42bf87f880db024404e80b3016a090c21680b7018a1244039809f0fd61fe4264806d0b69027e0598437049a13ac25f809f0fd90316048809d00ea00f406289eb016602e421b824d09d21cb42db84b10d961b0c24f802112f1027603a803d018a024405c80b3086e093406e84e909d602b44ce809d0e5e00b43e5409d848610b404e40dd817202cc39687f90b1e037404987c881bb10b412180b30ff216d405c872d0fe202dc2db80b5027603744f584cb00d9037625986cb0d86127c01082c5162503162d381d880e7169c0394075807a02cc05a80b9086e09343bf87850e2a01d43c384e909d6027c3c4857f1402168405684bf018901d605980b50f0a1dfc01e80750f1215fc0ec8a0080eb00f403a89eb09ba279c121842d0b6616d40468091892a169203ac0b5017202cc38a803d048610b403a87890b66187c04884cb099203163be8783012700b44ce4091885a090c2d984910b6a02d405b806d80da146402b4075816602d43c2877f007a169c2bf8a0100e712442d1406d8a36092a01ec06d011e00f2036c03d016602d403680850efd01b6045803d816602d403687d5012622bc01e8219042a0244056885e807b02d4036879b01661f5421b824d012622bc27484eb013e106c0fa83e5094e02dc3b8807311620ea40e0807501721d1401e80a9018a024420185c30e121c2c3538633061e053c44f84c310bd031621b824d09d202e43a280b30faa02a405684bf10be227c0a78401061e1912057c403037d027e121842d0b66027616f85b4812702dc036877100e622c41d481c100ea02d43cd80b90e8a02cc3ea82490152090c216824d02b20c5c04f841b0b6616d404e80af03da07c4049887d10861a4428d8001000620240628657023211646d0409d816e1dc405c874501661f5405a8219013a085410880910c16217c445808d0002000c06e8808815f056432e409f82b20ea40e081f5015e027c32e40af87ca0c5c057407380ea01b405b8771016a1e6c05c874501661f5401e8433049202a4121842d046201cc0de81b503722024445887d090608b44578091062e100c07c85b50ade074c20d852b112a0f941d3823281f302dc3b880b50f3602cc3ea80a909f2145c28988a708360f8c1d1850280eb01b405987d5007a02d41218437085a09342ed85d50bae251445780910836163c27484eb097a0962039c06d07fa08c40aa80b70ee202d43cd80b90e8a02cc3ea803d086609240548243085a093411a88630cb6389c03986ff0c7a22541e08809000601d445383bd0b6a15cc20d8469090203e445780bb093204e442143c180da0ff41188155007a0f021fec0b30faa02d410c8211012208b44454231816a01b43cd80b30faa090c21681ed03ea21f4118841a878302dc3b880b50f3602e43a280b30faa10cc054823510c6389c37f8073112a074c1de88a7074601c2039ce27074e01ca1dec4f90a22106c1f285ae82ab02e43a2815502b2202424188ae8463144c2da422d8866109c124823d0a8e15c439d891483b312542d140ad886e093426084e880e70014039406d810601b2046c427047a163c2f7873a80db02cc05a80890f0901a631f864d033900f621380b3047a02dc2ba806d0b9a00f42a3854500d1021e344869706ed00f6036842d048615d42d980b3016a02b401e808d010e15fc3c4403d8aea109c11e85cd0a56173c05c80b50b5a076401e823101021c6418b830f0f3a12fc3cc403d845a0ea40e0842d048615d42d9803d0bae0f041de80b9015202d421b824d0dda1a9c23486f309d615942d5864507fa020438c81590f390ff605c80b30e4a05643eb41d9885a090c2ba85b3007a08b4213823d0b9e173429583fd03b116b605980b50fb202043cf403d816602d401e43fd817202d41188081042a1c643c9831709821e72118c0b901661c9418b830f0fae12fc3e9422d816602d405b875f01021d9a0ecc22d04620f041de80a907521a9c37983fc815b15d4213823d00da1734295842d048616cc21b824d016e02b427586e903b222cc3b888b103820ea42d681db8c3201c20ecc0b9016602a40ec81db0ed201fc3f987f50e5617cc3f846e9817202a405a80b70f361ed43d987210ec61ec40ec81db0be7175c0e083a902b218cc2d6c6f507fb16a42b240ad8aea109c11e806d0b9a14ac2e7842d048616cc05980b508d21e840ec81db0b5a02b43d9807f0fe502b63b4852b017202a405a85d903820ea405686e90de21bd432685f30c661f7c37687fb00fe10041fe87210f5a1ebc0ce814f099a153c3c847fb894e))) (q (q (ReplayFast.packedGroup 6 0x9a315c0f11489041e22c810701c90f8e0bb83e28c3f0a3c078806e89d3156c2454323864605a427445218ad6148230dc3c719dd18662dc85868c2b103c2e5422b84561742305c167022117ce07480d8871f11841c7449982ee126429345ef878a32822edc9e50a4d175e61a84f50ac9170e16e825a87b30f6405f45b38c7203622d7c40f0b9d16b6336868b0f6d12a62548550893b05dc24e45ab8d661b9c01545a18b4e14a22c7c56b0a4d163633f864a8b0b15ac2a8458387920b322c0cd1309e634422bfc2210ba115f62948521039e0bca2bdc2d510f515e614482808ae7169c0bb85288acb307c2798c208a8f10f41c9855688d70b74099846a8a8b0b5428cce031ae21dda289c3eb07a1144617a8d7c871f0e3c17d82868a1f146c2cf450d85ea157a254c557044a12a2281c1c90ae513ae178866b01ed025626e8094899f13ac22484ce89d72f4c2228bd6899f113461244cd8c0618b2264c44d08962f2a263c4c718d2113c66944c7889a112c62344c3898631a42248d24898711342228c64898304cc70344bf897e334c2238d24897f11142258cce897b171c2d244b997ae113c5fc44a5894a049225bc167015912d600a829d003512ce16e861c894b357430e44838522120a24ec5a707b912662ad8476892f05dc060448393fa1232240c29104ed11fe14c80f511d911ae21d8d4f024a380c3558d8708d6096a1ecc3d90945004e6a8801288fb199c34282c8812b12d404a883c88db03c407a8ac288d728ac25144318afa246a20dc28f1b0e357435080bf0c3a126c23a4147828e039a200c407137904d6144837102690ff607880ef152d0fe621f843d1ba10f960e7857287c703a406043dd818612941ecc6ab0c550f5e0bb822887830a4401c43bd8b4e074a1d4c31b091d0e9e10d83a6870310f41c043a7843a12221c0c3790bba0d121bfc3c91b050d7605b80b500a50bfe23f82fe864316dc2c4431f88fa155a188c1ad02e10c3e148825c85570aac1c08284858f0b54163430386fa0d741a2413f8b1a04fa171c25d1c1e24da162c2911c2509660f3817284a70ecc1a2424f87ce03fa125c6430bda196211ac643032e17b406c4233809a2d82118c2ad050908be1c98284845b1e5412e42298d66190c3bd86ad0c5e143c24e80c2842b0d2c1a383b91b05084616a877a841701345ae4209851e292a0fac0f1051e00e20f8c04d16ad03f607e858083db027c09541e988c20dfa007c457001d02c6058831083bb113421841d589e225a20e9c4ed12bd0706276850c837f12446e3408d88aa023208ac44b1abd044e08a8247022506f6248869e80e70884039418187661cda0aac465050d053e22b8614826b1194142411f83aa093a07cc221099d0376227826a818f0c8423b40c585320972056c31f008d02a6320817081470bdc09e86da805713cc01540a187b2107c1eb409f80ee207c1298064813b04f46cb84b7012b1ee431a4093835e05c203acb9b17720bbc5d240738b3210242e7406d824a1a8c287403d87120d22015c5b90a8500861b183468007000c03680b5007a1de4121842d12f201cc00f87a90f2e00842ba857f0b661eaa010c02100da02d401e8779025a25e4039801f0f520fe43cb81351402028c24a85a5005604ac3d384cd0f1d01ce01e806d017225e409989c10ef2109c1218437085a1d043a78075140201cc0ec82ff0b6a1b3c18140758172090c21685750afe16cc3a84073804202cc01e877900da02e43a783f90e8225e409989c1026a109c121842d049a280405184950b4a076408f80950b69000e01e89d90ef200844bc8003140207642d384a50d8e180c6b882cb004e00ac4ce4003807a01cc4e0800300da1de42138243085a08f42ba85b3013a024c2e7849300e9024e04988eb0b0623e203ac03d0ef201b403989c1000610b412185750b66027403a857500da00f43bc8427047a16a404989f10b9e17342268dc6813b15d4213823d113621044038093018e173c6e485cc812b08a46de4003807a02d405c806d0ef2008404a80030e3a1d043a783dd03d2082c1fc80a0812b01b405a803d0ef2008405b876f0ee61d8410583dd013a07a404a81dd0ca2186a04ec243085a02dc2ba857f0b661dd2001c0e9017202dc001801512a501ce036803d0ef2090c21680bb00e616d44f881d9140216a43c6884c80e702ec036803d0ef201cc0ec8a010f1a2124426857f1081024e44e85790af62262046c4450ad6121a03ac8eb0b0a2332039c0bb016a00f44ec8779048610b405b85a70b66129424a85a50d8e1b24701862f00e627346ab8655018501ce24a8427049a1e340258229025501b621b842d05c50086216824300ea16d4039802100da00f404989eb09ba02344f34093807a008403980750ef2163c21682430b6a024c096812b099636f44bc81331381024e01e802100e601b403a85c713f2163c21682430b6a169c2198249016610dc12682e30f7e023409c89e70ae21b3c6de87e713a6117c466846b08da14bc298806f138d01d60ec802080e70244010c03d0166109c11e8a01004201cc2e780750afe15ec3fb40759bde1f52039c0b3007a280401085a913e201b424b8437085a01cc04987d50fa21f042bc80750fb9024e0598437085a15fc2bd87e50f8e1fdc03ac4cb098e0602039c0b3007a280401085a913e2) (ReplayFast.packedGroup 6 0x2dc033896107a200dc4a3894d06e20e6c02f895d12b20b5c3964007800e02dc0598066800f0dc4002801f0512001c011896e800f02cc05b8065003a00242498197000e090c126802b01b604ec215813906ba04aa015c0050c7236e40148953009a25941cd895d04f6253417889608053007c1448022803b02cc05b8065032e001400f8289003a18dc373802b004625ca00ec0b3016e01940cb8007000a007c14480b901b2365c074801d12990026002801f0512008c4b54007800a007c14483e100462552002c3e1000a271c0148009000d00a61f08005138e000400f8249049a10ac13e4009803e0f841cd872f14420a4450e4005801200143958028800b000400f83e1084e02e421b824d047a02dc1cd89d30ce20a5c4e689e7133a0b944f5830502960bdc09e876d000a1ce2014c009016602dc03f89d3005e01944f08197035e03644fc863906e613d43478028805f00bc4f0407f93c2007c14480b3016e08bc033806513f20dc40cb84f501b218e43478029005f0ee400181e7012e2802014c9e1067e0d2c1e740098002007c014839b000e00bc05980b700ca0e6c1f08427049210b4126810f022e115c2248da107a6000c0b68d8a800f007c21380b9016602d421680b7000e0024386870f010201fc38984250e2100a600f8427017202cc05a842d016e0aec17f800700121c34387808100fe1c4c38881e707a600a42158a0a8053007c148802885ff09341f0824900020bfc215810e81bb0b4406e42ff805e007a15dc01f01de09341f08249000202ec13ec10f005f02cc05a80b7005e00143ae807d0ec900be05c80b3016a10ca00fc24d07c2092401780010856043c00f80b9016602d413e82bb05fe261c5108a0b006a03bc219c71700fa1c8a17fc2bb0492090c126823d07360bfc026898485ff09f40178035016602dc032819707360aec21583e108661bc407782fe88670e6c37642ff9bea036215dc02f04fa10ac1f080b3016e271c4bc89c1006a03bc032800b032e17f42d9427d933a007c4d6839b0e7500be00f8433084e02cc05b802f12ba1c5403383950e5e02dc059806506ba109c216800307aa125413e402f816e02cc032839b084e10b41e8835d0005007e05b80b30ea2007a014c42b0e5e281a00fc3e1005226941f0801f000200a4138843708661d3c513872f05761d1405c80b3016a170c4c04029816602dc3ab801f00021d3c1388433086e09e4037867901de17b406d802f05fe00a415d872f0e6900a605c80b30e9600a43f042ff8e6e26ca017c01f0e2a09c42198427072a1cdc2198271084e1c541ca82790cf217b406d813b003e000421b872f05760bfc01745c3806a1c6c03e872685cb124c427401f8e2a09c400f8433084e02cc05b8746803f02cc05b875704f219bc6ae801e84fb10cc05c8437016e008c00a827d0571007e1388433048610dc216824d0b86251c215872f02720aec172801e8b870f84397875f0b861c844c0475f8e4228723a2c3e1016602dc4e3874512a60194033819706e21c823a2c0b3016e1d143abc37100cd1d1605980b70e8a1d460cb80648e8b0f843a289c68e9f1c541388433084e02cc05b832d0e8f0e5403347458e5601ba3a0c0ef01811cae215872a8e7701344d946758cea1b9c43b473788561cbc4d0865513510d760b6835c8e6b10ac5074023817202dc00b401f817202d401187a50e8e007c422472f816a02dc1b280548e5b0bc407b8d6505910f061a983c08e5703bc4e0472581de035a2cdc59b11051c8605c80b7002a005c38ec0e9051201ba38cc4ed1b051c5605980b70e091c2e2768d7c8e0b06bc03246ff852e1bd62ae829a8de3013451346ed809a283a2f2c2f704f500be05c80b30f86179439a802f0e4d179605c80b30bc90dae1b4836b01fd1ba60c181708d9f0ecc382452786da112c29345d1851e384a2d8c2d71ac115c6204834887e3118c0d684e085e716c42da83cb07e20d1a129c57105e6094a270c0e502b6039a1f2c5d109c2103c1a443af875e0f9218ec4910639088e111806a8c37107c5ff861b19cd107e20f8cf90792300220fc3c50786302a195c0a7083e026a023c32b008d07760c881dc82c70814055816102c60052365c07700a50d7e1af8346876f03c41db449b866a1ada1dbc67709360eda364c1a3030a05c2363c34b00b1158e03b85628d3f014c02c83f3013510d622b844281a305c40b980d1086a034a34bc3e7081203fa326c0ef1b6d010e021810b056e00720a4c1490c990f1e34b869f078a0f1c666469f99ae0f24661469797fa2fcc1e18bf08d231a445ed8bd107862f3a348cddd07920f1c62c468998ee2f541e48c5c8cff0e1c1a445ef8bde32ac5f183c9192d17be2f783c707862f822f7c5ef17d919ae0d785588ccf0a8c1c681af0eae024a0c4c19f031205c2331c6830d9a1c0a32ec5a917ad0fde5ec85b917a906260d081cd00c903ee0c48172819f03ec067416b87ee026a023c16b008d033e09b8141019d07760ee8172836f06dc136465b85ae0b3232cc3c30b0d06de13781b7068d137e0cb881e875709b413583ab09bd195e09980c28213042430b4655852237c225cc4c9097114f6276853c8ca311143314521888a14820a3c45f028d0aae22b82aa8463115c118422f88c208ba326c1430155144e289859e8c7b1e540624635800e)) (q (ReplayFast.packedGroup 6 0xdbe21e836e89ab16dc11e40a780ee005c00d8167022208e4053436f80b2014c2ee836e823f135408f85468e6b0a24117472f832624ea36ec82f002e182e0d0860a83930d1c2228173082e072214ec28f0d260972142c0f10a7e1a4c0aec6790509005600d801502ba0a72179cd5705aa1b720f0c2f304060782396c2f1060d1cae1b883b909d50ae618182b88e4f063c02c854b8a9605ca391c38900bd152e4e880528a7f17b431785d48a4b06ac1cc425382ee386a0e4c34502e214940e4854b04a5145621e8093035e1452270c66d12050ef60bb83bd02d90e6621e80e686eb0fec139839906e9072e0e281cb02e108f62ae84ed0a7d02a627080a90479194e23282c28a2b171c6e181bf0a2a154a327c6ed012e06140d081708a47042c04b41d183a2193a289c13d0ca50e3e21f838f0b8e144c157432389160c8c24343b38a4614a41d989e4882b0e4c1f4810300ee10540ac450d827a1432390c29701e61a94063471b81de12f20aac3e70bba055207fc449031e20fc30b817101fe034a368c0f50181145628a83ae8cb313b436841db851e076a0dcc3a3037106f622d81bc85870a9c161421989ee1962052c219014901c61ce80708be313c42f8459588ba2472293c1930a4d03ee0ef80fa8b1f11142c740ff838a03fa20bc1fd0b2908ae20b822a8b5713cc2d5471789da049213ec45704f9100e0998870814b100c05245d186a6174238ac127017d15fe6ce8610881f103c2bf47138b4610242cf427f88c20e2413f4711914211ba387c1af0e860e34039870d82e20d241a2810f0ab211540c04413835e1d0c230841308851c166f6819302e2018402bc19302e60d9c0ab805707da272230cc4f30c3106560ca805a8d2719b431786651a92175606c849b901e0302071c46501c50fc61f8870284fb0a9413e40dd851203720edc2770e7e354424d401780ee005a0dcc1b906b2076c34945c58baa17122cac5950a6d1bee0d580e68c83359c16445778d0635444354557871615da2aac0f1097905a61d9818113ca05c2087c1750aae155422d8072811b15ac21f8441011a122c0b4810e8b5f13dc09240b587d20e4c23082a307c223fc05a857681cf05c4073817483ef155c2a982210b5d039e27080e70c8207da378c44706351bb60c581e08dd313b46c881c08dbf113c0c78d8a8d9f112c18d435d8b2a0d72244c43b05ee1d32206c43d0aae14540b84285851e1224406427d888e0a14141827d088e10322bbc5dd060a15da136c44b06c609b234bc07700c91a560c780028ce30eb41a2466386e222f217dc0c102ee024a111c2fb04450b0e38082c305050fbe1f780aa8c6b0bc412443f38326024a1b7c3f306dd189e0c981708c47063c049460f880a0f52300c6cf0ad917fe14789368be717c469984f31a6117c627b84f51a81177e2cb8ce309ee334a2cbc4ef09e2335a2c2c1e70e790fc6400827a833f067c37443118d920c4423181ad07e205d40fb80e6880f0d241a282870e66101c1f385dd0155104e23082870ab2104c11084c50b2d01c60da807086eb183c34a8374881b10340fc454988aa161223cc2f104ed0b0e20682c2876b07242a484790769175e276855d1469173e17a82d7059505b60b6891a8b8706a40f1816e81cb119407241bd8b8e12440de815f09ce255a2d9c2d70dbd0b0e135826d063206c203cc2850206019c03c82c28acb065c2f942b980ee0ae2194c2dd0ef50ae600d801506520ae21eec2dd02660f7228bc3490a1f0d141dc834b1ac5133624b843a87a7380c1e944bd9b6a0302252c3b91ac1125e6dc8e0304f212261b8898f04b910de1788676886710f447b442d85aa1292215c2d51459109e17785fe884b0a3c14c8ad4880310ec6dc88d91af90f861c5805e87b304cc31343d39ae2240a02ac9d500a9035e3008634805b035c016800a80bf017c1a443d1887e05b428743cf80c6199a1d5c1ab09110c5e6a88d4904f61d4c06d4313862a0a9c49640ff843603fa01fc3130c4600fa10ec6291aa203da0eec1dd126100fe18b803e83ef07dc10e8096874f11640d58445023a110a1cdc2d70ced004627b8010849313dc124439582660b6c26e83d886d713d40f7893686bb0d04294432788220e5217cc41100c9088e17c80aa82b3088c053403f82b200fa18dc365036d06ee20381ba82ab11940aa8733080e02aa102c07700a6081434f40b5880e0f9c1ad80ab016a21ba182c4571be60e2c007824e85ff125424985ce85770bd433182ce820701dc03341018202040c04b42af892212f213ec319055e09aa127c34508020d22126c5d709ee1592124c3c31af9069627881a4836f06dc1a242439b5e035a11fc31b064e06f211ec17502e20e9c0fb809681a303cc3104003800603420eec00303b906de00181b68293000c0a441f980060eaa0d8c00306d505f6001869682c7000c0b14139800617c208ec0030bbd03fe00181f8801f000c00740b9800608fa05bc003036102d6001817c8167000c08e40ab800603fa04bc003015502061a98d6080ff24640b9405f800610f414384070e660d141c0824e805f0dcc3ac402b899a1bea014c51702e1008e177875a803f0d9c0c98528803b18bc24b400982ee382c340400783ae1e8a002c1e702e9000e05980b70e0a001c0f3800300520ee4002801f0512109c0598437085a) (ReplayFast.packedGroup 6 0x66e60885ab182d049e4bb8731018100de6068025006e2fc41cc831a806f00941b8842b17fe00dc6098127181e0c4460a84ed0ea9049e012811d88b21bea01bc17102ea0094093811d07321b5c22f831108562ffc607828f181a3054207819b069600dc28e825d0b3a380c2378c1683370d1c2be840507d6377a093cc0d02ea00941b8842b17fe1164083844515520a440938c15070a15ac0cd4127981a10ac5ff8e130e220d2c60b859b068d00960938025181e2f841b88c0d03e630342158bff05fe2f3c0ee8c130cea21dc5f886e1089e1a8c0db8003069605dc0e042ff981a10ac5ff861f0c222fc431b86e710ee1b3c6094127981a049c0f9419b8336110a093c025181e30345f0819705fe24c4609842b17fe0dc40b8812717e2113c0db834b02ee1ba217fcc0d03e60dc40128c0f032e30345f0842b17fe05c40938bf1179e0bfc609855d090a2aa430683651b8219846d942ff8d9e3032093c177101a19bc6c38d99031e2f3a012c02517e21bc4606402581fe0092014cd511a9209e433e80d8804b30340f98bcf17c200a460984ed08562ffc1b88c0d024e195455482ff18220f6c1a58361045205dc0b881730436010c60b80250b521adc09285d5062e1b0c05e88c487b730341a3840507b60f541f68db287b730341a388d107960794021c37d094a193c03b804285ff10ac1ed8bfe824f0dc42158bff032e05c40bb81271552027c0ba41278df2049c3a040298052114c22a8c1506e230341b38c1108562ffc60682ff032e0f6e0518b5885ff0d1c1dc8c1102ea075c3d18005182d00a6014822183ba2f3a014cc0d005207ce1c68c14833705d42a9822105fd00a6606802901731bc45f8402988562ffc1b8844501720d2c7098289005213cc6d08c16805311142ea81f301d2065c014848a817330341c3842b17fe0dc42678aa9088a0d1c0cd80b9182e13cc388828903e502e61a3837d088a110c2cd8591017205d40b98423035201840c68043012d07ce35985d50dce03a4274854083370ee42158bff13ae276c0cb8199033605c40ba817703ae166c60b83d509e61c442f483db024a1acc2ea828b051a16ec20e8d870dfa03ac31980c303e6162a267c6550993065c313442b88563034258c40708eb10f434a44338c7a21d2215cc0d085610cc2308c1509e613b460b8c130716147c1a240c5818a1e54268442b979e10ac607843308ca2f84239c0f10ba911ae2358b1288673034203c38b080d10ae1828c0c884f112c1b18021117214a4202835d07d60f521c1c44508690e061b18c1286bf081406942b389e21adc6a882b301ee2d42159c371035e0acc40f8aa0856713c435b8d51052e09dc154c2f116a10a6e1b9865882cf2f441118289052e2a8403b882f002e0afc0b3864e844713c4234842706d62f545ec81bf8a2a06fa087c43b1c06229202fcbcf00be2f3427c84cf0992038e1598b5080bf0a6c0718bd500be2f4427a8bd909920b540088bdb03ce0e3a02fc4f9099e0a6c0878aa10e46017c1c0838317b213cc5ed822307960d7a111c0ab04460aa44c442b3851e10aa071c2b309f2133c26482d501c619dc5e640e3856613e426784dd09920b5414d8b510a1a0b2c2af8bc90d0604ec18880e30d4a1b345ec80e9096214b423942b385ea2d42158c2f510ad0a6e5e78b0b09920b74219418185660ac20b4c70f0691043e0878bd109e22f5c1f98168821f05a41c6816908d20d241a28093035e060408741698e122f6427a8bd102d22f3414d8bcb05321d9c000847517aa11742ab44758e122f6427a8bd102d22f3414d8bcb05321d9c1a580c50cca1a9426e889708ea03a42908bc88a3f09640f38005092a147428f8dcb12351d9e1a383b91aee2f3a14dc38b117105a627a8bd10a561c2414b81690cde357414d86cf17950a6e12d82d5179d05a614b8271000213d45e8852b0e1211a43e283710a7214bc1a288b9053605a415e888d179114c633c85ed0cde1a8407988750a6211da384cbd909da2f5a312c1e70e8508b606c828f04590fbe18c83ee80eb01d43128d1505e233ea312c2f705ea33a2052c7090c4a02921bacdaf01b10b4e16983748ab30a5c6d384d08aa3014403545038bc226f2103c5510a0615620b5c20702d51d965618aeb01e22aea05bc8bd06ca02dc1344671871622f21d8c3b10ce10d0e1b283428ec7112c2be83eb0041139e04b814909ce134a158c2b1015513560f3817502e624640cb84d48ec30b44008475f889e0c6a33fc1970009129605580b90cfd015e03b805685470a8c1c6834b094a0d222bbc577135d138634584e082ab11941a28155069114860d580e4894711b4060447581e611d201fc03f094504d62eb81350cb112762c7849d0a411d7621f875d02e9079621f81e502ea05cc112875d87a224623abc37301ed1d4e27684f519a5148e27685f283ff077c0ff812a8397072c291441b883618c23a8c14103be025a3a7c28f06d50ebe1d7855283ab10fc0f381730b4605dc2d381d48ceb19d4406474d8c5e17b43a3474b8cca19b46a4862f0e8f03c424dc49b0c211d16144882e8d830a6c23b81970d82007600e81708e7720bc21e8283096e005a2eac1250c86361c2f685d48c4303d4310411f835e047a39cc6d10e6f049c3e242e386a60b8a242c0f5052e12143e245dd80ee1a7a2a3c0e90571))))) (q (q (q (ReplayFast.packedGroup 6 0x2fec27a84950d6e1b8c18e81e702e624642db8b0f0a860b6c19c8d82810300940ea82d5063a020461841d5832e15d401282d5063a085c5f4808186a602046ab83b90cd21ab40ea8da0842f0b5427a82110d6e049421d8353069a0d446a88d490dc635744f789f304b61514603837301b60a2c13d886b0a860bb410b86b8870b0a2417c4323804a0c8c5ec8bfb183e0c7461882d503ce09640f081d902ee0ee458e88351ac213f41ee4323800a065c1918bcb17ba12544418bf909da1adc3248d4901d203bc06d8aa50276079c1b7c56302550c8e012832317c60c740cd8be8864700140cb802506460c741b78c1d05aa13b44cc86491c0603a4077825b0e8a2aaa1b7c02506460c7401281e103ce09640ec817707720b5427087190c5e195c58d436985aa26bc2bb835f8d020dc46ae892506890c8e5e8831d0e12244a18ec4451b410be6074882e844f13d45e58bd3179a0dcc3aa4221980e0d4c108420185aa07e607886930c39066e1e9899880bf017c6d0411b823605c209acda100be1142082c35309e2084206ec0ef0c9100e6032822700d500960128041007100961b7819b179e00e40128c1501ba304c0828c0f0aba04d45ff829b0442065c5548399004a0cb403b881f0d2e0be419385e7085e07e209acc15179e03746098105181e066c01c84650402065c09a865901ea0dc43808aa8840300e4054c4650151041606e8025182a066c01c8459088e09f45ff836b051209ac6ec8369020a06ac2b7835f064503760128c1509ea066c18e8bff06e60374607843b1b721f141008aa8863b066c2258025182a13d45e780390ca62aa406e8c0f01ea0c720cdcbf103360dbe18880388667190c0928a4b0c5e1a841a584990181066e5e78c150336304c1b780e906650dbe1c2836f17fd0e16012835309ea00e412582091552303c1c0c1ab020d0dbe29080388337009460a84f503360c721afc14700710cce01284f5063b04946c386bd1625066e01284f5087636e40cd8bff01ba17fc607419b863a2aa4074802509ea00e40728197033611ac607419b888a066a18ec0f5181e03761d3803980720374102c6df107d037606e81af040a027e04f87428403112c03b836d04de36cc02c820107e90c5e07786430c9218bc0cb880b0da108165e780dd012605dc5548be101de00e4012805b182613c417541fb8726047c20940dd807207ec06e818f040a1c1a0fdcbe1179e07ec60780f10072037460a802500ee08c45ff831718260c740bb811705121b740b84117822e24da18ec0c11b0e1c5a18bc36d03260162118c2a7056d07ee06e8039056a30541188be081bb305406e81fa838b0dcc14b87c5022f0e944bb40dd83ba304c06e8039031e16f43838161022e071441d40dd862e2ffc01283730072113c27a818f0e0e04b418e8c1111a2305c38880dd0cbd0c762448b58862f09f401c401d832e0072121c2f7027a090a17fc4d7080508861b98484836317041c8883103620ccc41341fb979e2f8455480ef004a305427a8235182a2aa45e7880b004a2f8407784f505d5016e225819302a60db402d81fb07ea09ba01cc0390c462fc45e781af004a0fcc609835309e20f5c0b8411b82ee366201ccc1500722fc4012811b182608840848c0f05fe2ffc1b985d085ff0094196818f00ee0dbc1af42218236304c60a8bf117c200945e78221181e03c412982ff051e2ffa17fc02517e22f3c6078be101e2094c1448039056f005c417860b103e1a5c1c880a684a7228c2e9897684432fc4012811b182630545f0803904422ffc1718289046304340cb802509ea20bc10fc0e90c91043641781710d2e0434085818b012e087c0ba4221807202b60a782ad105e005c08580ac8237088460a8be10236303c07884c9004a13d4324411b982a00e45f8811b06961cba08dc4450c4e065c0cd8bff004a0dcc70982890342064c03b882f02a6014c085811a8337009427a8231029e0ab422b843506e21acc37385410ab6122c243810b09760c740cd41c182ee0d2c2c7403983822fc45f08253182606bc554803910762f3a01cc1af01de00941a9817102ee0f0401c873517fd094e1f981c195522f8460a8bf103822f3c3628253182600941a980d1181e07045e784f50d6e352406c80e90c2d094e0e0822084970a4417141f382ee092a0e0c025032313d407fc0ef0d6e04946a48d870173036401bc80f0e81009605c802500ee1c9a012cc0d004a07040128c0d069202e460a80ff181e0644609803700822f8201bc42b17fe2aa414b80370de906462268191126205cc20b83b281ff03fc05ccc0d004a070405c407386920d140ba870d081201cc2e389bc83830d241a2870f035e199c6e18502817302e40128c0d068a0adc60a81f3182630340128345069610ac5ff811d181e0a3c12e86690d5a094c0e042b786ca2fc205ccbcf182a2f8405c802508562ffc606834506960adc60780f106ca2fc417f822c856f2f3c60a8be101720bfc15b80e9021a042c25e817702e205cc08d86ca856f305405c8025181a20bc1a2834907ce0adc1d880ab0816040a17fc02509bd07ce60680251bd902e62158bff004a303455480ef006e036431c8e03068a02e41a58c0f08660a5c5f886f5070102e6012842b17fe30341a2834b061e02e201bc025181a065c1a2855102e1009601281ab006d) (q (ReplayFast.packedGroup 6 0xbe27786430c5e1adc6a484d10da20374438820f005d01a63388198807700943788c1f007606c4559403b89de27ec4fb80ef0c860374411862f041e030405f802f82f605e40a680688043017c010832d014213d401d8029004a00bc02d8267048a0b0444383c30d6e17b437182c7060e13d41968649064f065c189c697103e029c1d68326860f03a40788c0306e61d1438842c782262a9c55883a5155a0dcc07883b10a790b0655a8c33181630a4078811704d70a24053c6dd014d091627a800101de044c1228c33181607146144267807600bc012802900be008419680a104ce016c1358887078618bc1608283854e0a0a160c11315622ab42ae80f101820ade41881770c0109ae1188ab484cf00ec0c88020848b221c1e180dd0c5e065c1e080c0805f008427a803b00be00a4012827d032200bc1e186b30d1a06c40278aa683631d84130404f89ea0dcc388885b067d00be55a826105a2302c012802f16c9008601d802900be008402781350362308460c8c1d110e03c42eb85ed0512091460080d9052e065c55580a78d2e207c20880a6848b0adc07f8aaa8363101c0ccc3651b820d141be838707aa10a412283ed04d236cc160404f8052017c01d802106a209342398c188043111c0d884f300421bc460e88870d66049431786ad0d8616a40278aab056a248c130834b05a2142424f855b09b6121a027c9e313be03bc41180dd10e203041078199029a07ac027863e804309f40d884f3004a111c0108c010d6e10ec6a88d710d622d6a010c4f3088e0d8c01088b9124610141b883d5048a099c14480ff0e222a9a0d8c4470636308201dc05f005200945ed803b065a028413581b1179a1cb45a841b180b613cc5e98bd70786353c342855d059e0b3417382d1050e0c4c550811310f203cc0d8426b804a016c5eb844717b60f0c38c82d104d623f4144836b1799074e17783068077017c0148bd100762f4c5ed84f306a22f5c2ae86b30d5a19740e9850902ee0d2c0b88345032e0b1a1a8c363117200843b1860e80772f4402f802917b613cc42386cf17ae197435986ad0dfa124c5ea83f70c3216241dc81d7068e00ec0b9405f80be0c741a881c3184d0d4618e805f06a213d400281e7032e05cc0bb857f07b22c5a1a8c31d00be00a4012835106d20e7c1e88c19010230720e1c1c300090f460f08495000a079c2d187130796060436e439f873e306460e8aab180203c414b85d6873f0e7c2768c25180e2ac407882970a621b0429787c4873f368421f81e103ce168c1dc839f09aa03fc556439f980e36a45b04369863a0d446d0843f080e306426a8c1c86a300a41a6c44b1b410c7601b802885c70d1c1a2810d87720dc46b5405f80522f6401b805f17a5020624a84d480bf125402f84d517ad00de2238da080530094040802917f62ff45e58bdd021a00dc5fa80f10b5e221c6c385ed093500de5fe83c317f613cc4e589cf08d216bc3598d870d1a00dc552836917de0c1c1b9836b05da0ba419f839f00220a7c16c88ca806f13cc01b410d805202040128bf3080e04345f7428d81e20076443801d0c9104365f98bfb17fa13cc35b8d51021a0ee41a4837101ee2d52086c4f31b522d52014c081004a0434014828b865a09341cc8c34844b03fc5594029810204341968025005217bc196824d106900a61128081021a0cb41268025063a00a411082131806095e07885af1b0e07ce0f98d98844330a460580f1051e0dcc171806f099230ca014c025005208461e1832d049a1acc10986fd044211140a981930422075c1a585a10b15084e359868d07860dcc1b5833f04ae0042014c02518160cb41268373140627fc23486b706d63544371828d051609ec43582ed04220d4c1a88c3304261a9c222855b0de600a40cc8566863b020418e810c85070d3414143c182ee05bc0eb85e9076314d429d88310b8220a218ec32d049a0c721ccc3c310690da60a7834d85ce092201bc03701b90c76490802485fb01dc0228016844b0204086832d049a0094348883483ab0d4c2d782491aba0b9c17e410d810200940868c3517b22fac60f8407181207541428c2683ab307c0ea84ef1862220c24983691859075616a843b1ae224e45b1410d821a2f8c040822517d904360408025021a0754126843b1ae2248460082d5042f24e45ad41d5832e0204012831d03aa101c10b822589e60d3210bcc29044a302c078841a83ab00940408398821b020408681d517a2306410b8c2083ab00940ea8407076213cc605820118510ece16a89388763190c317817102ee06346cc8b16874b184455641d5804a2f4c5ed84f303aa10b45e641d597a613cc01281251aba24d40ea410d810200941d2824d024a35744908c0105aa096c2468289021a2aaa1d3c2d70ef50e960128399880e0d3427981351816220c2498369185d0d364898024864704b409541ed825a07b218ecbdb09e6244a163c3710cb108963088c28842f221c317811a83ab2a841c5881e826b13b42798c32810304d45e58081000a2f745fa80f1032e18443188d870d7a2c3a0e1c19703ce05cc0bb855482cb0b5c21b4135800a020409a816508a236820c6c2d7121105960128da1092a079c0b981770386146c0b683d1031a07641128149012e0ee40958165025a134c06182e70c5a35c41634081800a065c01283230102) (ReplayFast.packedGroup 6 0xbe41ba42a1854213b427a8c1d03ce114c22a8441000a05cc0cb891b02ee147438d892315550a860f382a0834b1154229845704de00940d28c2d183e2fec1778005032e2d8c58e80a3067609920d2c45508a6115c13781e7004a0b8460d837302e6064c5af81a518550b8622a845308ae09bc0f38025054213d45f981e7088200140b9891b02ee169c1ee8b14854310ec35b8db91a9221ac1b98175032e365c5ad426f9812300460284f50d6e352400281971b2e2d5a10ccbc917b22f445e68bd504de0dcc43586790bda0a920fcc02108ae114c22a8459087a009415081f917d62f9c5ef8bed05de13cc10c82d986362f7210cc265161907e601082a1087a0c6c229802508aa10f416c81f9186a30b400f8c3109de04a20fec2ef043107e6012845303f22fdc61784f3031a2c620fcc02505b20b845fe846f1ae207e200fc01f02ae054c0fe853685c30bbc171834b025213cc1708b1e85b3114c22b84551812302c60284f31a9e2d5c3dc82f5056f04f438142a18042115c229845508b210f401282a117be0c6c5f38beb05e604a2150c021087a0a8418d845708aa30240128453185a2fec17782e3163a0d2c17042a1804210f418d802500421154229845705420adc22082ed05b20bce27682f2821b055c0868dec85e70bbc22081e7000a096448d82e3069614745fc82e116350bb6012802108aa114c1508457056e110409482d983ce001412c819702ee018c5af871b155e08741b88102843b0bc436d821d02760b1e19180c2856f10f415b831b17dd0ade22081e7000a096448d817716220ace2d383dc8543114c22c8bc908ae2f345ea82a10c720a9600281971b2e2d42150c2ef1b7235c4495428383620644553426f97b62f645e88bcd03a62f52133cbe309ea08be0f789b084330b841a582e283a30bc410c411983a204620e7c56f122a073c0b8421988960db408a826f0512378a0fac365068a04346e041c98e6e1bda0d6c1ad000904161e588f2813b064c1b381c8805312540f0825902da0012010c6fb004a0084014809d17da0754082822f03ea2fa45f28bed09ee0f0c4e2852b0b5207ec5ef814d0d661f8c00882490d5a1bf418582d905da086410685c50ac20d3c28441f5889603740fa8bde845f06645ef8bed088e07d60a68dc917cd07a627b83c317ce14445a941d58052009404e810517ba08bc5f6414d85de0922094c2ef087635f46dc8928821f13c40874105805200841e78be2807b0a3c01bc2770e7e19cc1a5868510ba0d1a014c03703aa00a412a8021004a00f4082862502f604a435b81251a92361c0f48747029907a66018c2916ba0f0c6d4414d979a0acc25c411f88960db40c9859302a500f6014803d00420754161844b023d00f6010803703aa00a401280f5007a053402d81c302f61adc6a481e9156a0e941e181970d9205d413384ac83d305ec18b414d955a016c61284f101fd00f65e98bcd00770acc02d8bd6806f07540148021004a07d401e81e90076306460e8c0101e200dc610814d0d66192437e81970b521b240ba84ad03ae0c8213fc4ef01fd07a6012844b0d9e30640f480f1040f0e5458a41e99b92306a01ec021005207540fa80dd007a306460e80f1009e30840a68d4f0c9236fc0cb86c902ea07a40eb85b70b5216220fbc49102fb171c039c1e700fd00f60128389007a1c0403983450772065c1ad8207081205f44de82a10b3209fc0b982e702ee0b3c38d86831a920e920fac3cf17a107560148447004204a622181290e8505ee27b84f11865041602d802880bf07dc0ba4029820a0274014802100be2f2c5fe8bf501e216bc6c382fa80bf00840828029013a00940bd81d503ea0f0c27b874300be099e0eb85b70bd107d66148c3306a6024c0fd817703ea302a0eac02517b62f4c5eb82b303aa2f320bdc3f30041041604e8029065a008408283c702f509162b58267048905ee5fe817b17f21d0c139c1d70fc5041604e8029020a008210bc3c3042d099e1c183e9072613142a4424587d20e4c2544105804a04140bdc4450ad637240bd4105820a08be27b8398820b041461942178876380c34788a31afa09cc6a24029805200841e78bf283f30bbc34e8b0e80530094014803b17a2306416a821703f2300210bc2d50e9a1d2c34587768053009404e802100762f440cc8c01042e053401481331629085e16a843b1ae2085a0ccc1af072608bc18f841282f303c40bc417b8e8606bc0fb4179851e0bbc13b83b70e29053661084ef183903d60fd80dd872606bc2068412813b1894010405f812606bc1d7866a809f070c60c403b879e008201bc495000a079c0cb817312322d6c2db85c705e2027460d402f85aa0a8a014c2d5093a0d2c1798e090b4e05dc3284021804a00a40108beb005e2f9401b8be300762fb405085ef110e18bc02d8be9009e0a0c5ef83270535013e5f28beb17d215745e48aa3022603d415b86d0807700840148beb069a2fa4017808117c900de010802f005201a45f58be50d9e02045f4402f80422fac014802f17c600dc5f685ef04fa2f7c237868f009d00be010802917d6009418e8bed005e2f7c2798447120e0d94137828905a21c446c1837107720d0a017c029054a241a010c02500be008461a8bd913f627dc014805b186213bc01d8c270d6e35240348c1f005e2acc14183270c21))) (q (ReplayFast.packedGroup 6 0xaea09acc29049a03fc5568b1700220b4416b831517e9001e071804f01460084348820717b62f4c2dc800702ea054c0cb823d17ad0406012804f01c6028c0108bd1183230840f682ef02022f8c2318c1f049a16e4180410184e2306461084a701aa119c078852b05de278c4ef809302ee0304314862d1aa235c44358277059e0a4c14a83bb077e021a027c0e301460084080813503b6013c27a8231045a06960d28c2d08be2faa116c4f1045a116c0b28c2a845b13c427a8c27186203c402d862717f6065c30f832f045908c65ea845b17b1013e5e8804f0361076e0fc84f503b6118422d8c0483b730b422e8c08826b040407180a300420094118826504de0bbc27a84f1026a2fa42318c30826b13d413a805b03b604d213acbe508c6309a137c101004a008405180e304620994253827101aa119c22081e7000a15342d283b9067635aa132cbd1009e16145f14231820200840f684f509e208c2108c211181211945f54231846211841f98c06846305946184207979a11845ec41ed81c600840f680e317a2028c60c80f1040e0092111cbef08ba2fda10ccbd508ba2f320fccc1b08ba30020f6cbe308ca30020d8cbe308be306a0c8c1f917ce1194602416783da02fa09acbdd08c62fea080c167026a038c0518021004a079c00281970202064439e8be317be2f9c5a9845b05e22fac1b988730aba054c5f4419197ca117c6114101804200140f3817302ee04040b380a30882129c321862f0322037c16341a588c6116c5f34101804a008409a8bc902ce2f34071846317b2028c5e981a51bae2f445eb822305360a2414b819715421834080882e834b009401081351792028c5e98167179a117c5ea81b100b62f2a0b3c1350042119422e843b1ae22f9c0128b0d16a60bd434e4135826a038c0518021004a059c0d284730431087635b81251a92361c24d4219888230646118c0308b6309c1b981e7000a065c5ae875705e219e41ba86db0bda03a4077813b06de0e920b3c135179a028c0718bd1004200940d28bd508b62f641138bd300b6059c5eb41a5826a028c06a8021094e06463128466826b04d423980a3004a04d40718c1903222fd406a80ff04622ab20c8c165184a0d4c3bd82d7162d05960f38152826b008422e8bd50d6e352415240e3879e009401080e3043205940518191034a119422f8135186a302461684ef05de30c41a8803d17f504d601080e3043206440d2845f08ca00940b280a309e604d46058c2f06a20bbc01e8bfc834b2fac2798bec832300940108219043a06446048beb08be04a46164191843a08640b2819101c6008421e8025024a361c0d2831b17fa2f745f7845f17ee0bbc128825f8276038670d83e301c106960d2818d1621087610c80e3014600840128465043a01a45ee421d88ca099210cc021087a0c6c071821d04322ff42798bfa843308640b28191004a097c1008c0884bf08640b2819101c600942798201181508760b2847303210866010843d0636038c0b2819101e208645fe8bfb003b13cc00e421981c600840b2819101e210f42ea8219186a13bc00f8c3084330084071819102ca03c42ea84f308ba30bc47f838b068a093c140834b137a0a2412e85e10cca36ac6a481971b2e2d920d8c2ef111106460d88bcd01c62f6c5ec802502ca008421e819109e60aa444441b1804211745ea84651792038c5ed8bd9004a05945a884f305ea144a0b2c0a3004210f40d880a301c630a401283cf184e13cc0c68b1681c7028c010843d004a038c10e822502ca086422f82d88433009401082250146038c10e8165087a0864002825903ce110421e891b05b2119401486cf0a3a2fdc1718bee82cb097c22f81f916a60594586425f84be118c2308bdf17ce0a3c17785b31619097e12f84670882079c002825901be05dc095812d0186099e31784e084bf119412f4265831a2c3212fc44103ce001412c891b02ee0acc5864225843a009401080a304b205dc00281970aaa038a10ec0250042028c21e81b1044a300c12a821d17ca118c22f8c2718460bcc1778265162d087611280e3180611040f3800504b2065c0bb8b5d162e0bc416b821d06e20d141a4834b077211f412f422581c6110421e846108ba06c40f3800504b2246c0bb85a707ba2c5a071cbd3087a08945e680e3032108965858b5104b20014220846108ca11745ec8bc917aa0a9417a86390c6235c435182cb0b9e0ef41688bcb11ba2f5a10cc46305b10846231846117bd07e622f845d17bd074e1738579149506c618d8bf4834b0a3c21d818d041236e41a58479068a0dc413a8b1908be2d4a0c8c31b1795028e010845908aa114c22b81f901462fac5f38bdf04ce0092051c02108aa07e4012845908a6115c10c80a3049a064461a8c1f05162fec0d882248323116422a845308ae08640d2821103a609bc6178c1b032206c4557426f88a6116422a84570432069410881d3049a08bc6108b5b05de10f409e87030f721b4c3398d710d6108460d28455049a114c22b826f185e084460d426f887636e417789b104ca2c520e9cbfd17e6074c5fb41a588ae11546048c0b180208441418bee8147115c229845504de06946168c1f000a065c5b18d970146352419d86b6834b069422a845308ae09bc01284530542306c1b981e7000a05cc0cb81770e362d7c55782f1056a) (q (ReplayFast.packedGroup 6 0xf3c1178baa829f08fc13484190379010e0098063020a0214018804302c20ff40a74043879e047c03186f100862a4c54e8a9b03362a3a042c03100260214118811f079e2e741178b9e816b13b45ca40858062004c06a808515262a44182811307fa2a5c082894b129e0cb418180b507c223fc1c584a5153a0c6c1dc83451bda0c24547834b153615b4276855d0ef628d441582d31af9021600981590109047e0ab8ded013a054c0c9835c810b047c0098063006203545cd80f1014e0f3c34b810300ae0a245cf819706e22e744bb847b10ed00c6009815b006208a404240b78522125a042c185039e0bc408280630dda12540f381c3150e026c18184a5010a020c5678319016d073e0e18ae2830b073c178810500c61bb411e82df11a2079412c81e7000a053c0c280b301d2026c04b8303094a020c2728915075108f6031827102420f3c11e41cf820a1bb418183cf094a090c572849105be234422984e3039e07943278247029e139c07483a884870f3c0318271094e0bdc090823d892a09640f38005046b05b40b580828063056c0188012844315744094031845200c20a7c259029e0012018c221006208640e18ad6806308d4110823115b22b5c0788030846b2b4c118c06307160d14033805104b108863788221045303bc114867f01b100c609e82f50062352a117c4ed01fd08a63188d870e8205dc12c4221844208bc11482df060a0f3c56e8ac903362b6a117c221044f04f417a8227006318e43048d710062022c21c4229860a2b62113c67f1b2d08861828ad28433117420342118a2e0b54103c3710eb1021616b82070772022c042808f06920d1c2f189d106fa0e1c3c083ef0f0501f603e8606840f0b5c32082c906e21a041a28d5d1201020e03e878301061f4a0c0c37109d5058606a810302c2029c1c3818082c309c406a81030d2e0ae41b880a7032e1c72088c1110969056e009849500c6079c00281a9020a040c03b864f070e04e40ad8161025507ee6e6843882b323fc1c5807703b60f340ac41db8716040a0bcc75d02e5047e00980630087041403b82bf0086040a08ac527023e189c08a83b50095052607885d68167171c24882af0033167c1f585b4802718940268013174600645da86ed02f22ec424881e7000a05cc2108197035205dc0a4812b0e3602cc2b18a9482f30bbc24a81e702a6023c3858bb28027189400c804d002605e424a81e7000a05cc0cb808f02ee155469381531a4a05ee2768da882f30064026801305e212540f3800502e6065c047817702f20b7c38d84bd01d205ec09d812b0ac62bbc6d484ed15e105ee06d8d7b0c7105e60b9891b040606a40a9843080fb022403e87988027004c0e18d0a802705e4686845303ce00146d08173032e2d0c0bb81330e36004c570417985ee04f40f3800502e6065c0bb87bb097a1c6c14480e9105e2b8200cc04d00322e8c582813303f50066026801902f2076c0bd81c3168905ee099817b03f70b6c24a81e702e605dc061862d011e29420bdc17b1a15076e22384571b4105e659b813302f233c40bdc67f0c5505e6673844711a233cc17a869d0d0600146a481971b2d050e09e8822821703540778764803300640268b3319862e3c16d802b159a005466a81790ea612540f3808f1b0500ce0a4812a8033042c0268019160a2d0c0b28b49006611440fd8dcb16962d1c27682b08067115c0cc817b16950066026803317460b5c0998165003211445d78dcb01e20e545d8401988ae0aac0cc8519039e18b400c88d4806701340a186ed02ca00cc2288dcb092a079c0028da102e611844c6403382ca115c16b82ab0332073c019801902f600ac578417b89da24820a7c19702ee12f200cc2ad029e005c25b80188067115c16b8133005616b45778605055a00cc00b416389da215a0a1c2dd0dda00ac570841500ee05e468882bf0d3e12540f380051a1e13b4327843102ee06141148143069604ac0b18db282170134673849503ce054c3a18cf519ee023c2768834811f0ee4047808b010a16942d1856902d61dfa015c1330056100a043ca67010d02e62df866e813f18b431c80b8808f05dc326402d81de1204148802c802b06bc04f40138dda01dc15f869f0c9e05dc08580c3105e0054314828900260fe200cc019008e123a0bcc6ed032617720a6c0f10d7904060128021000e08c40718bd10146013c0a6810104e2089c21e836b0d5e00420a6c10104e22f6c6108c2f08b630d41108bfd17b609c461a83731852035409a805b058104d607882970e72203c037410183f208640ed803b04ae308c22e8c028077302c22e8c2e800f013c0718021004a0404003803b029a2fb4231824d045e30d201dc0070202009402780a3007604d40a680f102f205ec19b824316c905ee6cd813d16c905e60bc8bfd03d2016c0bd41e985de35f209ac14d185100ee05184a70042001c13880d508ce0094080804f17b60bbc5e984f7111200ec5e54007804a129c02780e30146008400382110a5604d4605841f08ce1b943d14135804a04040108007094e013c2328bed08ca07a2003c101004a038c02780a30042001c09a84611816107c27b851116ad04d61268135186a0f0c2888b62826b129c06a8467087a04d412680f10d6e35246a5820703ae2d941e187a2845b1e8c0eb820781e208d40ba41ed827a) (ReplayFast.packedGroup 6 0x6940d48b5f0e5a30ba121c2f10eb5009e09982dd004d08de26084e0846b090434f4229803a080e22f86fa8193141406489ae820f2bcc0838d2883ff13d467241b1800e30ba0d4c007036200820ccc04d004106060838d0a82db0134126416989ea13dc68441519a4e13cc69440f595e613cc578409b830a17cc2778d3480fb066407a401d84e201f400e8151000a079c12c8bd500c62dc462e812101220bc4041c1050136020a0a8c01d16e205a41788c7700fa1a2438282cf02a231d20b4c01d18b9052e6e08365077206041a24091892a08dc12081ff0406052c0d6816c81131bc4034406783ce00140b481a900ce0f941a08090803b01f400e826904e2048400280e300c609640f3849502d208d200ec27104860484177824500fa05a400e806301c609bc01186831aa21b34044848104ea11c41b8810315162adc1148abe84eb01241b884708113008c34386fd07920bbc62685b90f1602243f7426f98fa1c1408a8128848709bc631826916d630e409e807d02d2090a137c24500fa3114631826904de05a4630426f89e6222408e8c5a848b01f40fa824500f9090e1288c60845f0f240f4407d80fa08bc633407d84e209bc1218005024209a45b68007032e079c24a81ab035e30ec48d813d02d601f2137c24318b20bbc636827102422db41378c3b027a09d463587430d220284091886c84eb1a440f6426f98b20bbc636831118d616e40038691014211c448583710ad20122134c2ef05ee2daa132c2910999095e08f8c4a83df07bc240424785e21002122c1c504e21bc41134243809a001a11fc4f109ee31ea116c2f7027a0fc2114c2f7056d0716292831a8203013408040f381e60712113cc4f044e08c462c422798b6089c622828f045208b427984ed18c6047c62f4227845a30e411f843b1b72316c1138ab906ca0d141b8826b04f108fe11684ed0d9e317a11ec28f045308a43aa4231809a0092117c04d17a908b61e78c608453267c52542278e421ada0d1c2f7027a15620c3c1a3030d05a61c68168844b01340e9422185ea1d6a10cc2d70f9907e6153873b0585076e00782710042001c0fc41d38042001c0c841cf800e306a008c2db0021069e01080070445067e025817b18c9033e0cf81a7019d061e0c38170833713cc671411589e604520acc4f302ab0b5c1bf400f8962003a062c4f303a5003e338800e803b18542b885ca801f0864007838b079e23fc0aa83b9003a31745b58c4518c230e40628c6309e61e8c3948df8818b003c1c5815518720c1462d834506962dac09e80c502b22ae200ec38b02aa003c1e783050336346c64d8d1502f603c400e8d1c833723fc1dc838b02aa0c141e7800f03362eac0098b7d175a2e94279822c83370e2c0aa83cf001e018c0e78c9f02f6066a0e7c0631b56065c1c583450696055400781cf03b6093c140828904ba19947018d4908de365c65041db801e0c141c5815500c636ac0cb81cf068a0d2c0bd8c9902b205ec1c5800f158237b43108c9c839f32040bd81cf1999074e2768d2082f336840f3817880272df40098b6a8387070c5e384ef1785003e258800e808b0a9c18a86a9064a011204ecce109de3392007c09d03a605ec0ed80630716003c3388dab068a2dbc5b38197069610cc0ac8a8a83b7086404e81d302f6018c11281db044108960e9809d044e08920edc17b0716101c6d5834518de065c1a5843303b62af2110c6711891070e27681c2842711746b941d3860a01a4031819b871623fc1a289bd03b6066a0e7c4f31bf102760a9809c819f033c07d8096838713cc5e2409d879e02740e184070ce223fc22e8b79191232141dc84390d0a35e408f8c8683870e2c28788fe813b0f3c182809d039e0c141c5840711fe0d1422e83b9069601a40e1409d860a074c04e81fa83a70e2c1a2834b11fe0ee40e9409d86ce37b41bc809d0c4e064c2ed41d383a635f20e7c1fb06a2073a0fdc1fb196613cc65a41fb89de13b465b41e5988213cc61f41cf991613cc64441c3824a35f46ae82e705020a2412e8b790a2232120dfc2d70b0506f627a821280f31ccc03c410b8176042a00fc09d003d06ee22b8244828b05143a8419b880a06ea0ccc45703310616295852282f702ec0094161879213cc288415388ca1bea08ac4ed18f5012e009804b18ce2db424a800503ce065c0278d97011e07ea025c013022a11742488dcb03ce013c1c78c6b1646079c0258c4705ae023c6c1815309da31a208ac013022a311c6288b6d05e20e6c5914115802611a406a81150c4a31ac233804b84aa12546d0804b0102131a08ac01318a20584635849103ce2db4027808f022a05ec634416188d206fa0adc6b71afa354419c827a816f1f3419a833d1ac102d605b80af81de027a052c68305120dc46a4804281170134027408586e20a24021c82f0aca207a01bc75709ea07ba009c013009d00c617a82ca802703540098031010a010c00080b50226056c01b811f01de0f3c181856d01160d941a28371026a2eec1178bbc811700041388b91057a2e4c5ca8297044100de077800104e2095414882bd006e022c03187bc811715d4044808b100a20442cc8815014a02ba0adcba5050a2e343318134816b010c018801302b61bc408f8161172603fc1e780b482c303bc29f84e0806f0bbc01b415b808600c4009811f1752)))) (q (q (ReplayFast.packedGroup 6 0x2e617f8b42806b00d405c847880570b6c0154017856a098400b82fc82831b7418941399a5613bc697411981e213dc10e40fd809a30a2072c4f709e2341a00bc325002d037e00a804281bb344c2778d0e818b34942778d28808b0a9c03b873b008902ce5d984ef176d026e1028012811701345b2408185b60dfa039c49500e501fe06280de809f013c0d8405581fa00e2021c5f10135007e01c8c3a803b13e404040138072010c00f801301162db40078b69003a015416f8b6f0d9e055c6f68b6707720dc416a82cd1aca203202ac0430072007c009805516ce0b540458b6d16e6003c5b4801d03ce078437681d901660ee438c8b7480ab010c0458b6d003e003c5b4801d05ca2dbc5b981e701021bb40598b74803f010c02a808b003e2db202ac04316d6010c5bb804316e6010c2778b510792363457e404b89ee085a021c0550086022c62880391876037462c819f0096115c24a81e71b4200140b2884703b601fc2618c4705aa15ec2a7808f0e3231aa06ec0550116316404580550232311c636804318a2039406e813909e631aa09ccc5118da076c0aa8b22823301540458c5900b6039602a808b18d231b434884ef1b1a2c8a045c03902021ad2021c0550072007404580e51876010c62c82df033d010e61d8c5903a2311c63682f117a21a4412184eb0d060dc46a88d4908f212041448043157503960458039020203941f98c3f06e613ac1e28bc881cf06bc40f40e58072039400e82710272089a072c039003a09c417282268117015407280e70116311c6348c5905e204640b18c6a823307dc00e40e781ca022c02a8039187631640cf88530039022e04580e581ca015401c8141023231a463684ef01cd050607280550072050411f801d092609c40ad86d5044d050600e827118d231b46aa82e51ae2089c1218bd08233007422d811881cf039c62c413988a6046602681d481cb015401c80e5188230ec61f872d187104560cb816e81cb0154072810118b1039607280e78d2236a202ac0e7022a00141b28105068a018402a41158112039e1e7800f01ce315408a8bcd092a313c62181e7001e2c8416b808f0e321c146294115879e039c0078c55001e039c62b84f3189e310c16a837f1799039e1e780e6820f040c03b81cb0271039e08380e7189a311412384ed04ad039e083803901ce091c61c80630231039e00e8211001e039c16f8226820f0f3c0838039001e04541138063188a007422984931106039408cc26515721a5c0cb84cd070a192208ac247049a0392083c03903ca091c61c40e798c213b462f4039820e071401c40e5822a31f42778c788073046401c81410356051462880e508ba039a0a2c039028206ac188800f188631543138c5309da313c0c68b20828300e411441078406039601c801d02a622a462840a989de2e7201cc0a9079e00e2070cb9f09e62e8201cc0a90072161403181ab031205d40a280e11b0e049438281c28073080c01c40df9a3e13bc691404989da091a01cc0a900c600e4122858501ca01241b8816101be01241b8811d020e18a43178d5102ba03dc68a40df998e037c66f40e5815200e4031804906e217940a0866e81bf0f242754039840600e406f80e50152003c0a382f502f1051e054814700c6038c3ad86810283361c083c1ab031209d4070403981be02a400781070072340a083c0e501be041c054800f00c606ac0c48175028a0384316862f1ae2221c2e78b4081bf041c05480e5035a375c1f2826701bd041e0548107028105e61e78d00828f003c1e78d08820f02a40078147020d058608e8068828f03942c280a9001e038c0a381611981051e0e280a882830f3c00781c5197d041e0e28cbc81cb02a4007858504be33bc01cc4f30071037e002825902f2079c24a80df030102a608c80e5174606ac0548107028e2ec2083c311176a0bbc2c28bb7110e073412840a981ca04640d580a917310396101831102321614083814101ca03546888d2d1a6a06a401183c90d0607a46a8811d0bd605420c0c6990255041e101814101ca04642c2818105e206ac12281851afa041c1e48d2e830b189c0c2410785e207bc28888890792041a0c0c52b1a1a16040d582f703de22240c08ae0828304640a0822b0df5050608c858503e2054c0d58141028e33ca0a0ccf909e605020f8c15319cd04660f8811884bf0c4467640398c8618bc0d581751c3600e4070422b88ca118c67b41cd8c5e097a072c20301ca07341418b8f04e20484188858519860bc46688cd519ae16e46618bf3078e028411541ff89ee07fa149caf309de2bba0e6c203039908ae238890b06e208ac02441cd850603940e68bb1174616141888bb7176a11bc6b880230489073618885850356149470d817500720384314862d1b0e35446b881250d62160201cc1ab028a073401c428b89ee13d45e3428381ca07c6026824481cb03940a981f117310396101811d062203942c2811919f233cc6788ce719ee13cc2dc82f50601050630d851081cb0c44072858504fa0504112c04d01450396188858501ca04640a0ccd719a2330c66a84f3078e144208cc0d50449039623283ab035614940a0803901ca194c08c4281809a2fea13ac14502e909be0268cba82bb19b40ae42698d8e09720adc2f102b509366f6872b02ad091606a804f00420094071800708be) (q (ReplayFast.packedGroup 6 0x12c037804d17f101be019845b08be114c22e804b00de114c0268bf480df0184009803308b6117c229845d009605ec0378ce5199618d45ca406f81e205ec22f845308b61174019804b00c203cc08b828900de029c568406f8066116c22f845308ba012c144806108a6117c0538acb0c6a2a3a025c0611976333c66a8cd300960a2414b80a71599012e0308c470292333a019c45300c2117422d8033009633d46988d2518d20a3c0bd80f10be6049435b86a1018d012e019845300c2117422f804b19fa01bc1448299014e2b6a037c03308ba012c675806118a605ec68383c31aea2cf2025c06108ba116c229845f009601bc147808706d631e2043c06f00c205ec6a083730c3e04d40cb831315f501be0308c7102f634ea025c04b1a7206f468b404b80c2012c0de806f01e2089a037c5ff0cde361c1b9828f00c201bc11381970235012e68f8635178500ce025803306a6042c078829d08ba116c229845f046205ec1a980871a12022459f408786a603c40bd806101a2094c144811902822b7a019c45300c2012c22e845b08be021c0898123044e03c41478d110066203c0934123851e01846888c590aba03c423b81270d7e01dc0bb8e0304d1044e22e8ce6810f01840cf8043010e314467b80f10bae0a240a08424810f0184104835706aa10ec6dc8013051e09dc174880d07f603c42eb8a65010d012e025845300c231940bd8d2908b6349c27680f9968a342c0aa8c188097117422986ef00c2114c22d80f918e605ec69e804b1a3103e6229845b08ba117c125810b02f6044c07c8ae282270d4c1b98e13051201840a0410b80c2004a072c6bb191d032609980c8807f001c611402785ba00fc01340cd89e60fcc67b401781ca005a059c0b309ee0332080cbb709e62ed207dc3cf00fd03e657b81bd15f103de14984f709e22bea06fc1ff19aa13cc66b40dd81e207ca065c3cf0385027603081008137027404d819a8117022c68384f31a09025e00781bb19a901d617886790d16234c07b40339a22343c68586ff15c1006624a80fb03ce00646d081730306032c0194019892a079c07d8019099609640958183026e01d404b40d380e615340024075892201d2064c2db019103362788bc4818b336c2798cd8813713e404d406d89de16a403640b9879235d2014c449015214cc01440a98926233a04dc4ed0139024e5e386e9177d022e27684ef1a1102165cb84ef172501e60548ba080c301e441f818f02e2086c0cb8695087e10f40238085001e00440ef869f038e018404b8349026e06bc1dc80f9019a093c09180e909b2036431c86491ae2070c03f82cf08720b34178808b05ae2cea042c44d010a05ac1b386d881170bc417a8cbc80f3063c0ee804702e605c40f181df032e1a7c0e38097026e06bc0668043043d01760c78695087a11240b9817103be1a7c030805d00f102261e185b0810b0d9c0ca40758b920062023c1e7107d01160428478803300642d24011802205ec04d4035852e00d201dc71f089e034c3238d84802302241028010802f33e42778cf48023016c0084015808a0372008c0110136005401d8d0d01ba2e8c09e8dbb104603c457080171a15011627b84f11a4100ee00a823080570d2c1b88db30656040a00ac02b0022026c01d8043027202cc00a8093027a011c149403b802200ac04d80d50076005c00a80450d6e10ec321831308ce00846a48d710c5e065c0a3875b0c2201d201dc03b01e203fc5768dbb152900ee07f8aeb152a111c13e893d15a900ae01d80110136022c02184f709e201f400a802b1a7e2f140d18afa811700ec04d846901aa022c00a804502ad02860cb857e8117026c00880ff009a02060038aae8077004404d80d5044a0204138803b002a119c0cc403b807613dc2788d3a807709c403a82490075020611280110136022c040804500ea092467f408b808613dc03e8cfe810300ec1e1808100fa1d0c1398cfc810303fc57a8a9703da2bda01dcd37177e050c57c402b9a062e846838adf09e2050a008c05b05ca00440158d0b013603c406e8d0f01aa00ec0458ae1002a0c4c0408d108117037405c403b82a602e4570402b8462004602d80a10076004401582e50136037c24986431a9e18bc2f68685011603c42bf883d032e04ec0b340a181360b94008810b01aa044c01d802b028a010c06284ef0526372460e8b49052e02841e4881105b6098c40b4145821603543218d4f0c9218bc34281970116202c251408b9832090c5d7403b81360b940088d291a6600ac01d8af3013634a4078827101aa00541898d350103065c36e855d0c220a2431d403b81e20a5c5a68035176d004601582e5013600ec008814509ee09c406a815704920bc4105401189ee03fc12482f100222a0201dc02b028a022c0268037186900ae02d802b0076054c67a8cf909de30040408b36828f34a40a68b4c8057026c01d802b19ea33e413f8ad48057026c172814702ba02cc14984ef00562d220aec10b0876190c6b8862f018205dc0ed875b05ce1174249807d050e170c2ca83910b9a057a0a3caf3176e00ac5a6403b828e0b9404d803b028a054c27b83c302ba03540ab415d9b1a2ce20abc3270afd054e22e81f88077129c01d4147828e13dc278804d1865051e0a3804d154e1174010414781fe026a01dc04d007600820a2c45b0331) (ReplayFast.packedGroup 6 0x13465383cf031a07ec12c8177046d011e5978025003a0b6c0268ca7001e0d946488207068900ee0c78be9008e00ec0444047965e011c65a8be9004a321c0df82d70d0235740258ac70d2a14042248cac80972fa45978047196a009464381bf0d0235740848cad096632440078088804b00946408231192e003c0258c8c80af1114054404b8e0a327402b8231192e08f464c80251902003c6468265158201dc15f804b051220bc0e5818b0a9601aa025c06d004b0094034804a80db320400784cd191901a6593806902661d7c61c4069801e32341b2875f0de20d1461c8c9906e207240358ac080af13c42768c9f079e325a017c2d5192d009e6418c8f051e328a011c28b02010076017806f16fd000e1e78003003a003c02b81c30876009c0118ba102522f0417283d3172d008e013800300460e04017806101c6015c063809907920b443f1826103ae02ac0b9402780d2015c063800300460e040178061002600740e1800108d22eac5d38b0313320b940928603171a1b0c013406980061bc40018023070200bc00e805703861adc6a480c701aa0184055801302e2065c32480db175a015c06380ab02e6075c00e81c31a9e36fc09286c300d216a405e85890956128202bc057004701b4011802e80db04740014023803a003c01181c300da018400980ff152101b600e802303860184009800301fe04946a78d5d0d0a2a4c0368a9905ca240c547406d82522a4a011c0610026000c222806d01fe353c342800301522a6400e8a9f001e2a44549802301c501b6007806100260074070806d01de02d403c8b9509e62e5a03cc8b906e201e40bb80c10c5235443a4826c80f3109c0b9406d953e13cc54e4003800600bc008807880070c4401c8079089e000c0db834b02ee0214063801d00da024a03cc079005e00e441d8079035600ba042c039019e24c203cc7050196065c03c86b71a92036407480e680f3007404280c700c2004c00e800f09de01e41428bbe81cf0184009800f0d6e03fc6a4861105722a5a065c0d5018e02ac0b840c7818e032c01c80111709031e03080c71709032e07380eb003a032a075cb931752063458340e784662eca055c177003a01a45cb801d005e0184009817701ce02ac0758133161103ae0618e091b0e13f409240e785aa2eb2055c01d02ee018400983dd161101a6007802f00c2004c27785a91aaa01b409286431a9e03fc6dc834b0d4617b46df8347068a142c1dc837107421f8c2c381d7041a05d40cb8069171609e406c80db0c2209ec186829f01d612bc09f867a80d301b41a58345068e0ee43f181d702ea065c2d484ef1a9e36fc2c3820d024a1a8c28583a10bb20dc432185ed1b0e35546dc800f00c2004c1ee8357018603040968131025e03b4580827901b609ec186813b095e0ffc09586450926264a017cb530e0a00745c48b7d07922e1401783cf170e00745c484f30de220d45bc402f801e2dec1e78b87003a2e242798b8100d22de414782650bae151c546401d818e007400780bb16f604140178b790de20d946e08b7d068a0f340fa837b0156053c5c1402f81762df4017801d81762df405d801d01ce2e1416f8b83001e04345bd40e7803a02ec5c3800f16f613b4079885301cd03ce05d8b8709da0074234800f16f62de413289991a9e180c35580f3002603e42538aff004f04cc01340f981762e1c276800f01ce2dea079c0bb170e13b40078b7b003a112446880e7970604a45be401d81762e1c5c0811f003a2e12063c041007102ee03080c6810f018c03d807702060afc035838706c2041a03dc1df031605ca035c077068e021c6d940658472068403d806b09f60192050c011159500860718033004102760998b2481130134653401983ba0062025c04d192d00de1b880e6806b03a40bb8235096900ce0198011006a08c4253845f006a012c01b804d011100de01b806f809a2d4a01ac06f006600d4102801e806b01bc22f8c970176114c651845d191e2dfc594803505b609ac5164035958611b401a406f802200ce22d806f00c200cc050809d188e33540bd8cd701be0a3204ec03308b6027414040a780c2310c0bd8cc0813b0284037809d09ea11ca050c03308a62fd40268cce806701bc22d84530142029c0bd80331a52054407c40d182aa2d12019c45b08ba028403780a702f600cc06882010b01034667b84f319f100ce053806f08ba028401980d1087a03c40bd833308760a3c6b88ce7083e196a068cb3701e210f41478332814f042c03740a180de0184009806f014e028422d823102f601345b186351869029e050806f08ba116c676806118aa05ec0b48219167d02860378061014e00cc009845d08a61bbc27a80a10c4d031e0bd8012814f0dcc27a806f00c2114c3aa801302f608c40de80fc8113129c0d2406f80de00cc22d845f094e01340c88bdd17d600940b281bd17d901be22f8c83192e114c22f8ca308ba323c59482d70cee0bc45bf403388be00cc0378c83194e325c22f845319461174647845b195213b4216408787da2752037c03300de021c22f845b1912320401b8b78810f116c229845f010e32b43a78cb2810f116c229845f06a6043c65783731c260a241488ac508ea029a037c033094e012e02681908067117422d845308be129c019804b00de0134111406f8066116c22f845308ba))) (q (q (ReplayFast.packedGroup 6 0x1bac057400d800a009c077809f05ce35c4165400b800a0184009803d00720a4400280ef001612040f784830cde19e41ef85f91b0e17b40068741017e03641d181b509fe07ac007400b800a00f401c800b052200fc12d83df0d6e18a43a084ff01de06e400685fd0bf218e4337872501b209e410781b30a720e5c1fd803a80170a440028039007a00fc12d80ef1aa217ec6a48279005a003400580d9072e0fec02080b10c2601c2020c003136900fe07782910cca19b47018d510bf63524317843b04f2003406c8741017e13fc1cb83fb036a14e40f583770b1a05fa01ec0390522001401382c501de292c187873f0cca0fec2fd8d49001a1c9406c839d036a083c29c803b86ee06742fb869a80730a4401c8a4b00720a4419d8e1280730cd4148833110b1007616e8133003a195a01ac473000900ce0bb80bd00b2014c06c89d1022900be0618035017d00a603e8016804b0b5c05b4017800a004401280170052001405d8b4109ee0e6459a402980060014030802902f6186c017803189ee011a017cd4f0d0a196c1184029800a01844544017802e000c673401780062cdc01280290006001406a808902f633e406680168053000c00280d5011205ec67c806102aa0212012cbef000609ba00dc00301e90066010803e801f05fc1ac85f50c95000e0018029004a003c002802702f6006c017803100221c1467183cf00323382017c00f004e006c0028075048e18bc2f6802f0066203c3084033800a009c6cc802f879e00a4002802702f6004401740318052009400280110e0a3372014c003001e084400d40258036003c0128247000500960148005004e13e40bd83cf004900a601884ed09de0f3c013800f000a05ec00d8b4f00060b5c014400f800a0f3c0088005004e05ec0078033065a0014030801b010a009c0bd800f0072029c0c68b408073006c007837f00620b6c5984031806210ea019c705011500c66b88e031206006a017c09b00ae0312013c10b00090096008809a803b15cc466401b800a0184009801d003600140bd8025003e33342778472804b00740128005014200740028011010e331200ec025000a007401385d501d21334144802f105e2a0a017c0270012006a013c0050e0a05ec07d40258e0a00140bd802480371c14002801d0036345c142801f1991009607d80fe803f0044002401b8e0a001400e8011199202d4573807b000a05ec1e7807700fe006a00ec00f000a0184627817b19de1c1467584ef0c8618bc0088cb901fe2b4c06e8ce900f601dc00dc01b0d3d006609e82bb116a08b2004c1251b0e04cc16e83290186141c46640058012010400240098072001600c81dd000a013401e40058032016c00280190012059401380a8803300740258005003200bc64140198012001400c8025009610f401d893d00f213b40f387431951006601d804b000a006400f8009004a00bc6418b2917c600c403c84ed092a211c0398ca91946171c0648ca4806300740048005004a36a449e85ef087e079c047402f84aa012c00280190012009c05480490061006601d800500a200bc6a7801900f100be02580050066320c0178009004a1a1449c801c80670014028803309263712028c00900960014652803b004a01a44d786811ae235740288c830c3a22ac4cc8ca300f214cc6544051804a012c0028ca5001201a44d78d710076113c455899900f232a40698da080970074004803b09e2056c0124047809a013a01ec00700422f9a004c03d03a6013400280250096011c0128009000a014424a81e717c6023c166805b0d0a00ec03e8d79195101460548047004a00145f1805b013200ea024c005005d011e01e80050012024c012804716520b5c5f18031015210540ac8ca8808f00f4002801f001200145618093004a2f8c594804705ae11fc65184570a3218b406180bf02ee096405485830172035c340403d8012081402e400981ca00160078005164a00f41028025007a0014007832d00de027416d8dc100f60ee433082cd0012361201ec00f000a31fc382803b164a009416b83cf192613b410a83a700490016012806b003a00f40028493004a093401d8051015201240be8c8880a30074012803d049a00ec2778da907922f7201ec01d04220092014c3b306be1d62002c0c1001e0094014803d05de038c02880a904b2079c0908063000a020a028c4ef045d00f6012801d0092018c3338cb0805300a401e875f190900f603684ef01520094171825900c60144033402989f200940518b2d05de04a401e84ef165600a405440a3804a0b5c151802503fa00940518cb0806300e405d801d004a02ac3168e031ae2096c49c803105960a246478ca505ce2622055c0390176004c12c8177008e030a054c0a9079e02ac060c705007502ae054800f192a32dc01280a38092007201fc0a3007d02460078cc2800b0244002408581c60212027c021009d015602a8110815332ac0268bec8127003c641804d17b902266288061191d021601081ce80f313c42778caa80df007c0078c3680db04a4012406b82960072034c02500970b6c594404782662ca2013cc83008e00ec5f181930aea09c401285ef1652055405c85b109e6009c1a5858f1951011e2778025165205545f1401b80ee0afc0c581cb00360a24525834b00d500ee5f48b2f008e321c012803b187a) (ReplayFast.packedGroup 4 0x4002806100260024005800f009a0034002400f8006005c03e8005017601840428065015a01dc02a82410d3e05dc0c9804305d603c468580d11a51002e0058008801b018402781190031002e00180050176002c006800f1a262edc00182f1000a2d3416b85b3127202943ac400f800a02ec005800d00c2021400780150006160412182f107921a0c6b48d511a92011200ac003001600340028061010a003c05d83f3002a0bc41e480371ad1003e00180050176008c1f980b2801b001403080308017190c2f681251b0e10ec701800500ee00bc01982eb01d220bc25a82890476090412e802b10b1002600280bb0012002c27b8ae90012001405d800b09ee0094544400b8006002400280bb00360fcc07b4009800600340028061157600242398aea8013000c006800500c22aec0928d87150a0024577844500150036026800500c20084040400b86520d2c00e4001800a01840098003001a001405d800102da03fc00240018016005c03e800100060014013817b008603fa000c003000a009c0bd8001001a03fc057858102a2380c49a400d801600a2000c003004e00140bd800b002e000403080d508ae015c1c1800d01fe02bc0078580801b0b54006400f9c06061c2b5808d00be0a240cb825d03821c6a006c00d0016005c22b8027000a)) (q (ReplayFast.packedGroup 3 0x12fc2cb8d8c8017000c002801f0002018400980bb001600d2004c003000e007c00a800500c2000466880bb19ae09c45c780090bbe10ec6b88cc30442069a004c003000a007c000801519a204f400380bb19ae002466182f504a2025a004c003003e000400a800519a204f40308c47199e025417a8cc2800f001400880090006000466180030002001405d800d01be0fcc003400d800600045c780050176003c00b40078006001400b80bb0002007c2ef800d087635c400a8cd7171e090c0034015803e0022007c3c71b5100360018001003e0024661400b81be0fcc2ef4009809a001e000800500c200840038bf68003) (ReplayFast.packedGroup 0 0x2a000c00f8005000e00240008b33012202ec10983c70016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25123 : (runProg 6 (evenMask 217) (s25123,get4 s25123 0) p25123).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1.H4 := by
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [63] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6337 := (m.poolC false [12, 57] [15] 0 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6339 := (m.poolC false [12, 57] [63] 0 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h53 h54 h69 h74 h75 h85 h89 h118 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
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
  have u70 := (R u85 (R u69 (R u65 Z226 65) 69) 85)
  have u71 := (R u85 (R u69 (R u65 Z232 65) 69) 85)
  have u77 := (R u85 (R u69 (R u65 Z237 65) 69) 85)
  have u101 := (R u85 (R u69 (R u65 Z239 65) 69) 85)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s25123 := ⟨⟨⟨⟨⟨⟨Z141,Z5316,Z141,Z141⟩,⟨(R u96 Z1557 96),(R Z6346 u77 77),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2410 48),(R Z7454 u77 77),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3372⟩,⟨⟨Z622,Z5622,Z622,Z622⟩,⟨(R (R Z1813 u67 67) u97 97),(R (R Z6713 u70 70) u71 71),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨Z2671,(R Z7589 u101 101),Z2671,Z2671⟩,Z3661⟩,⟨⟨Z1021,Z5826,Z1021,Z1021⟩,⟨(R (R Z2026 u71 71) u101 101),(R (R Z6892 u70 70) u71 71),(R (R Z2026 u71 71) u101 101),(R (R Z2026 u71 71) u101 101)⟩,⟨Z2958,Z7792,Z2958,Z2958⟩,Z3875⟩,⟨⟨(R Z1333 u10 10),(R Z6050 u70 70),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u75 Z2224 75),(R Z7101 u71 71),(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3117,Z5064⟩⟩,⟨⟨⟨Z262,Z5393,Z262,Z262⟩,⟨(R u96 Z1602 96),Z6414,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2473 112),(R Z7473 u77 77),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3460⟩,⟨⟨(R Z747 u11 11),Z5728,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1845,(R Z6779 u77 77),Z1845,Z1845⟩,⟨(R u54 (R (R Z2756 u50 50) u53 53) 54),(R Z7611 u101 101),(R u54 (R (R Z2756 u50 50) u53 53) 54),(R u54 (R (R Z2756 u50 50) u53 53) 54)⟩,Z3759⟩,⟨⟨(R u85 Z1077 85),Z5855,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u112 Z2067 112),(R Z6950 u70 70),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2993 u121 121),(R Z7816 u101 101),(R Z2993 u121 121),(R Z2993 u121 121)⟩,Z4763⟩,⟨⟨(R u89 (R u75 Z1389 75) 89),(R Z6114 u71 71),(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨(R u48 Z2254 48),(R Z7144 u71 71),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R Z3154 u121 121),Z5146⟩⟩,⟨⟨⟨Z379,Z5455,Z379,Z379⟩,⟨(R u96 Z1649 96),Z6564,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2511 113),Z7500,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3514⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5758,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1869,(R Z6810 u101 101),Z1869,Z1869⟩,⟨Z2822,Z7740,Z2822,Z2822⟩,Z3800⟩,⟨⟨(R u85 Z1175 85),Z5930,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2110,(R Z7008 u70 70),Z2110,Z2110⟩,⟨(R Z3023 u51 51),Z7852,(R Z3023 u51 51),(R Z3023 u51 51)⟩,Z4850⟩,⟨⟨(R u32 Z1432 32),(R Z6294 u77 77),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2311,(R Z7169 u71 71),Z2311,Z2311⟩,Z3234,Z5224⟩⟩,⟨⟨⟨(R u75 Z548 75),Z5541,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨Z1749,Z6640,Z1749,Z1749⟩,⟨(R u113 Z2615 113),(R Z7544 u101 101),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3620⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5793,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R (R Z1972 u70 70) u101 101),(R Z6856 u101 101),(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨Z2865,Z7766,Z2865,Z2865⟩,Z3850⟩,⟨⟨(R u96 Z1238 96),(R Z5998 u101 101),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u74 Z2169 74),(R (R Z7079 u71 71) u77 77),(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3066,Z4912⟩,⟨⟨(R u89 Z1499 89),(R Z6322 u77 77),(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2360 48),(R (R Z7415 u77 77) u101 101),(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R u112 (R u96 Z3309 96) 112),Z5271⟩⟩⟩,⟨⟨⟨⟨Z161,Z5368,Z161,Z161⟩,⟨(R u32 Z1573 32),Z6364,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2430 112),(R Z7459 u77 77),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3388⟩,⟨⟨(R u9 Z630 9),Z5652,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨Z1818,(R Z6730 u70 70),Z1818,Z1818⟩,⟨Z2676,Z7595,Z2676,Z2676⟩,Z3668⟩,⟨⟨Z1031,Z5830,Z1031,Z1031⟩,⟨Z2030,(R (R Z6900 u70 70) u71 71),Z2030,Z2030⟩,⟨(R Z2967 u50 50),Z7796,(R Z2967 u50 50),(R Z2967 u50 50)⟩,Z3885⟩,⟨⟨(R u89 Z1338 89),(R Z6068 u70 70),(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2229,(R Z7106 u71 71),Z2229,Z2229⟩,(R Z3127 u53 53),Z5071⟩⟩,⟨⟨⟨Z308,Z5403,Z308,Z308⟩,⟨(R u96 Z1607 96),Z6424,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2478 112),(R Z7478 u77 77),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3489⟩,⟨⟨Z777,Z5738,Z777,Z777⟩,⟨Z1851,(R (R Z6785 u77 77) u101 101),Z1851,Z1851⟩,⟨Z2795,Z7616,Z2795,Z2795⟩,Z3763⟩,⟨⟨(R u85 (R u69 Z1088 69) 85),Z5861,(R u85 (R u69 Z1088 69) 85),(R u85 (R u69 Z1088 69) 85)⟩,⟨(R u112 Z2074 112),(R Z6964 u70 70),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2997 u121 121),Z7822,(R Z2997 u121 121),(R Z2997 u121 121)⟩,Z4775⟩,⟨⟨(R u89 (R u75 Z1398 75) 89),(R Z6130 u71 71),(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨(R u48 Z2261 48),(R (R Z7149 u71 71) u101 101),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u54 Z3163 54),Z5160⟩⟩,⟨⟨⟨(R Z404 u71 71),Z5476,(R Z404 u71 71),(R Z404 u71 71)⟩,⟨(R u96 Z1653 96),Z6580,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2552 113),Z7527,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3566⟩,⟨⟨Z924,Z5766,Z924,Z924⟩,⟨(R (R Z1893 u5 5) u33 33),Z6839,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2830,(R Z7745 u101 101),Z2830,Z2830⟩,Z3817⟩,⟨⟨(R u85 Z1189 85),(R Z5956 u70 70),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R Z7019 u70 70),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,Z3034,Z4860⟩,⟨⟨(R u96 Z1446 96),(R Z6300 u77 77),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2315,(R Z7398 u77 77),Z2315,Z2315⟩,Z3252,Z5231⟩⟩,⟨⟨⟨(R u75 (R Z561 u73 73) 75),Z5557,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R (R Z1760 u66 66) u97 97),Z6648,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨Z2628,Z7549,Z2628,Z2628⟩,Z3637⟩,⟨⟨Z989,Z5807,Z989,Z989⟩,⟨Z1978,(R Z6862 u101 101),Z1978,Z1978⟩,⟨(R Z2890 u118 118),(R Z7770 u101 101),(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z3858⟩,⟨⟨(R u96 Z1245 96),Z6008,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u74 Z2177 74),(R Z7086 u71 71),(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3078,Z4932⟩,⟨⟨(R u32 Z1522 32),(R Z6328 u77 77),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2376 112),(R Z7420 u77 77),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3322,Z5287⟩⟩⟩,⟨⟨⟨⟨Z186,Z5377,Z186,Z186⟩,⟨(R u32 Z1578 32),Z6380,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2434 112),(R (R Z7464 u77 77) u101 101),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3433⟩,⟨⟨Z671,Z5704,Z671,Z671⟩,⟨Z1822,(R Z6739 u71 71),Z1822,Z1822⟩,⟨(R u113 Z2718 113),Z7602,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3713⟩,⟨⟨Z1037,Z5835,Z1037,Z1037⟩,⟨(R u48 Z2045 48),(R (R Z6937 u70 70) u77 77),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2984,(R Z7801 u101 101),Z2984,Z2984⟩,Z4740⟩,⟨⟨(R u89 Z1342 89),(R Z6080 u70 70),(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u75 Z2233 75),(R Z7131 u71 71),(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3139,Z5103⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5409,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1631 32),Z6444,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2482 112),(R Z7486 u77 77),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3498⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5744,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1857,(R Z6790 u77 77),Z1857,Z1857⟩,⟨(R (R Z2808 u51 51) u53 53),Z7628,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,Z3769⟩,⟨⟨(R u54 Z1113 54),Z5865,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R u9 Z2087 9),(R Z6992 u70 70),(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨Z3003,Z7830,Z3003,Z3003⟩,Z4803⟩,⟨⟨(R u75 Z1406 75),(R (R Z6140 u71 71) u101 101),(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u112 Z2279 112),(R Z7154 u71 71),(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R Z3206 u118 118),Z5183⟩⟩,⟨⟨⟨(R u74 Z501 74),Z5483,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1657 96),Z6600,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R Z2574 u118 118),Z7532,(R Z2574 u118 118),(R Z2574 u118 118)⟩,Z3589⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5779,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1924,Z6847,Z1924,Z1924⟩,⟨Z2835,Z7750,Z2835,Z2835⟩,Z3823⟩,⟨⟨(R u32 Z1212 32),(R Z5960 u71 71),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2141,(R (R Z7068 u71 71) u77 77),Z2141,Z2141⟩,(R Z3046 u121 121),Z4874⟩,⟨⟨(R u96 Z1456 96),(R Z6312 u77 77),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R (R Z2343 u77 77) u101 101),(R Z7404 u77 77),(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,Z3262,Z5259⟩⟩,⟨⟨⟨(R (R Z588 u10 10) u11 11),Z5572,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨Z1765,Z6668,Z1765,Z1765⟩,⟨Z2648,Z7554,Z2648,Z2648⟩,Z3644⟩,⟨⟨Z993,Z5812,Z993,Z993⟩,⟨Z1990,Z6867,Z1990,Z1990⟩,⟨(R u49 Z2901 49),Z7776,(R u49 Z2901 49),(R u49 Z2901 49)⟩,Z3862⟩,⟨⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z6024,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2189,(R Z7091 u71 71),Z2189,Z2189⟩,Z3103,Z5007⟩,⟨⟨(R u32 Z1533 32),(R Z6338 u77 77),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2386 112),(R (R Z7445 u77 77) u101 101),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3333,Z5303⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5386,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1582 32),Z6398,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2457 48),(R Z7468 u77 77),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3439⟩,⟨⟨(R Z697 u10 10),Z5720,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1834,(R Z6744 u71 71),Z1834,Z1834⟩,⟨(R u54 Z2749 54),(R Z7606 u101 101),(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z3722⟩,⟨⟨Z1041,Z5849,Z1041,Z1041⟩,⟨(R u112 Z2058 112),(R (R Z6942 u70 70) u77 77),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2989,(R Z7806 u101 101),Z2989,Z2989⟩,Z4757⟩,⟨⟨Z1369,(R Z6096 u70 70),Z1369,Z1369⟩,⟨(R u48 Z2247 48),(R Z7138 u71 71),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3147,Z5140⟩⟩,⟨⟨⟨Z357,Z5413,Z357,Z357⟩,⟨(R u96 Z1644 96),Z6544,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2487 112),(R Z7493 u101 101),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3505⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5749,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1865,(R Z6798 u101 101),Z1865,Z1865⟩,⟨Z2815,(R Z7733 u101 101),Z2815,Z2815⟩,Z3793⟩,⟨⟨(R (R Z1147 u70 70) u118 118),Z5870,(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨(R u9 Z2096 9),(R Z7003 u70 70),(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z3015,Z7840,Z3015,Z3015⟩,Z4818⟩,⟨⟨(R u32 Z1425 32),(R Z6156 u71 71),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2295,(R Z7159 u71 71),Z2295,Z2295⟩,Z3222,Z5189⟩⟩,⟨⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5508,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6620 u101 101),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u113 Z2605 113),(R Z7539 u101 101),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3615⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5788,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u54 Z1932 54),Z6852,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨Z2839,Z7757,Z2839,Z2839⟩,Z3831⟩,⟨⟨(R u32 Z1221 32),Z5990,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2159 u10 10),(R (R (R Z7074 u71 71) u77 77) u101 101),(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R Z3051 u121 121),Z4900⟩,⟨⟨Z1476,(R (R Z6318 u77 77) u101 101),Z1476,Z1476⟩,⟨(R (R Z2347 u77 77) u101 101),(R Z7409 u77 77),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,(R u48 (R u32 Z3283 32) 48),Z5265⟩⟩,⟨⟨⟨(R u75 (R u74 Z595 74) 75),Z5585,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6700,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2662,Z7564,Z2662,Z2662⟩,Z3651⟩,⟨⟨Z1015,Z5816,Z1015,Z1015⟩,⟨Z2009,Z6873,Z2009,Z2009⟩,⟨Z2946,Z7781,Z2946,Z2946⟩,Z3868⟩,⟨⟨Z1322,(R (R Z6042 u70 70) u77 77),Z1322,Z1322⟩,⟨Z2217,(R Z7097 u71 71),Z2217,Z2217⟩,Z3108,Z5053⟩,⟨⟨(R u96 Z1547 96),(R Z6342 u77 77),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2405 48),(R Z7450 u77 77),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3351,Z5308⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z5325,Z158,Z158⟩,⟨(R u96 Z1558 96),(R Z6347 u77 77),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2411 48),(R Z7455 u77 77),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3378⟩,⟨⟨(R u9 Z624 9),Z5624,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R (R Z1814 u67 67) u97 97),(R (R Z6723 u70 70) u101 101),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨Z2672,Z7590,Z2672,Z2672⟩,Z3663⟩,⟨⟨Z1023,Z5827,Z1023,Z1023⟩,⟨(R (R Z2027 u71 71) u101 101),(R (R (R Z6893 u70 70) u71 71) u101 101),(R (R Z2027 u71 71) u101 101),(R (R Z2027 u71 71) u101 101)⟩,⟨Z2959,Z7793,Z2959,Z2959⟩,Z3876⟩,⟨⟨(R u89 Z1335 89),(R Z6062 u70 70),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2226,(R Z7103 u71 71),Z2226,Z2226⟩,Z3121,Z5065⟩⟩,⟨⟨⟨Z263,Z5394,Z263,Z263⟩,⟨(R u96 Z1604 96),Z6416,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2474 112),(R Z7475 u77 77),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3462⟩,⟨⟨Z748,Z5730,Z748,Z748⟩,⟨Z1846,(R Z6780 u77 77),Z1846,Z1846⟩,⟨(R u54 (R (R Z2757 u50 50) u53 53) 54),Z7612,(R u54 (R (R Z2757 u50 50) u53 53) 54),(R u54 (R (R Z2757 u50 50) u53 53) 54)⟩,Z3760⟩,⟨⟨(R u85 (R u69 Z1082 69) 85),Z5856,(R u85 (R u69 Z1082 69) 85),(R u85 (R u69 Z1082 69) 85)⟩,⟨(R u112 Z2070 112),(R Z6952 u70 70),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2994 u121 121),(R Z7817 u101 101),(R Z2994 u121 121),(R Z2994 u121 121)⟩,Z4768⟩,⟨⟨(R u89 Z1390 89),(R Z6116 u71 71),(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u48 Z2255 48),(R (R Z7145 u71 71) u101 101),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R Z3156 u121 121),Z5147⟩⟩,⟨⟨⟨Z398,Z5459,Z398,Z398⟩,⟨(R u96 Z1650 96),Z6568,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z7522,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,Z3515⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5760,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1870,Z6811,Z1870,Z1870⟩,⟨Z2823,(R Z7741 u101 101),Z2823,Z2823⟩,Z3810⟩,⟨⟨(R u85 Z1178 85),Z5942,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z7009 u70 70) u101 101),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,(R Z3025 u51 51),Z4851⟩,⟨⟨(R u96 Z1440 96),(R Z6296 u77 77),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2312,(R Z7170 u71 71),Z2312,Z2312⟩,Z3235,Z5225⟩⟩,⟨⟨⟨(R u75 Z557 75),Z5543,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨Z1750,Z6644,Z1750,Z1750⟩,⟨(R u113 Z2616 113),(R Z7545 u101 101),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3632⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5794,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R (R (R Z1974 u70 70) u101 101) u118 118),(R Z6857 u101 101),(R (R (R Z1974 u70 70) u101 101) u118 118),(R (R (R Z1974 u70 70) u101 101) u118 118)⟩,⟨Z2872,Z7767,Z2872,Z2872⟩,Z3852⟩,⟨⟨(R u96 Z1241 96),(R Z6000 u101 101),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2170,(R (R Z7080 u71 71) u77 77),Z2170,Z2170⟩,Z3074,Z4916⟩,⟨⟨(R u89 (R u85 Z1503 85) 89),(R Z6323 u77 77),(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R u48 Z2361 48),(R Z7416 u77 77),(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R u112 (R u96 Z3310 96) 112),Z5277⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5371,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1575 32),Z6366,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2431 112),(R Z7460 u77 77),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3394⟩,⟨⟨(R u9 Z631 9),Z5658,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨Z1819,(R Z6734 u71 71),Z1819,Z1819⟩,⟨Z2678,Z7596,Z2678,Z2678⟩,Z3670⟩,⟨⟨Z1034,Z5831,Z1034,Z1034⟩,⟨(R u48 Z2032 48),(R (R Z6932 u70 70) u77 77),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2968 u50 50),(R Z7797 u101 101),(R Z2968 u50 50),(R Z2968 u50 50)⟩,Z3886⟩,⟨⟨(R u89 (R u74 Z1339 74) 89),(R (R Z6072 u70 70) u101 101),(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R u75 Z2230 75),(R Z7128 u71 71),(R u75 Z2230 75),(R u75 Z2230 75)⟩,(R Z3130 u53 53),Z5072⟩⟩,⟨⟨⟨Z309,Z5405,Z309,Z309⟩,⟨(R u96 Z1608 96),Z6428,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2479 112),(R Z7483 u77 77),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3491⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5741,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1852,(R Z6786 u77 77),Z1852,Z1852⟩,⟨Z2796,Z7617,Z2796,Z2796⟩,Z3764⟩,⟨⟨(R u85 (R Z1090 u81 81) 85),Z5862,(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨(R u112 Z2076 112),(R Z6965 u70 70),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2999,Z7827,Z2999,Z2999⟩,Z4779⟩,⟨⟨(R u89 (R u75 Z1400 75) 89),(R Z6132 u71 71),(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨(R u112 Z2269 112),(R (R Z7150 u71 71) u101 101),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3165,Z5163⟩⟩,⟨⟨⟨(R Z405 u70 70),Z5478,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u96 Z1654 96),Z6588,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2556 113),Z7528,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3569⟩,⟨⟨Z927,Z5767,Z927,Z927⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6840 u101 101),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2831,(R Z7746 u101 101),Z2831,Z2831⟩,Z3818⟩,⟨⟨(R Z1199 u71 71),(R Z5957 u71 71),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨Z2136,(R Z7020 u70 70),Z2136,Z2136⟩,Z3035,Z4862⟩,⟨⟨(R u96 Z1450 96),(R Z6309 u77 77),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2327,(R Z7401 u77 77),Z2327,Z2327⟩,Z3258,Z5233⟩⟩,⟨⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z5560,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R (R Z1761 u66 66) u97 97),Z6652,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨Z2645,Z7550,Z2645,Z2645⟩,Z3639⟩,⟨⟨Z990,Z5809,Z990,Z990⟩,⟨Z1980,Z6863,Z1980,Z1980⟩,⟨(R Z2892 u118 118),(R Z7773 u101 101),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3859⟩,⟨⟨(R u96 Z1247 96),Z6014,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u74 Z2180 74),(R (R Z7087 u71 71) u101 101),(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3080,Z4935⟩,⟨⟨(R u32 Z1530 32),(R Z6334 u77 77),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2377 112),(R Z7421 u77 77),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3326,Z5288⟩⟩⟩,⟨⟨⟨⟨Z187,Z5379,Z187,Z187⟩,⟨(R u32 Z1579 32),Z6388,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2435 112),(R (R Z7465 u77 77) u101 101),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3434⟩,⟨⟨Z679,Z5707,Z679,Z679⟩,⟨Z1824,(R (R Z6740 u71 71) u101 101),Z1824,Z1824⟩,⟨(R u113 (R u85 Z2720 85) 113),Z7603,(R u113 (R u85 Z2720 85) 113),(R u113 (R u85 Z2720 85) 113)⟩,Z3715⟩,⟨⟨Z1038,Z5836,Z1038,Z1038⟩,⟨(R u48 Z2047 48),(R (R (R Z6938 u70 70) u77 77) u101 101),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2985,(R Z7802 u101 101),Z2985,Z2985⟩,Z4746⟩,⟨⟨(R u89 (R u74 Z1343 74) 89),(R Z6085 u70 70),(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R u75 Z2235 75),(R Z7134 u71 71),(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3140,Z5104⟩⟩,⟨⟨⟨Z353,Z5410,Z353,Z353⟩,⟨(R u32 Z1636 32),Z6448,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2483 112),(R Z7487 u77 77),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3500⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5745,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1859,(R Z6791 u77 77),Z1859,Z1859⟩,⟨(R (R Z2809 u51 51) u53 53),Z7630,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,Z3771⟩,⟨⟨(R u54 Z1114 54),Z5866,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u9 Z2090 9),(R Z6994 u70 70),(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z3005,Z7831,Z3005,Z3005⟩,Z4808⟩,⟨⟨(R u32 Z1414 32),(R Z6142 u71 71),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2280 112),(R Z7155 u71 71),(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R Z3208 u118 118),Z5184⟩⟩,⟨⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5494,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1658 96),(R Z6604 u101 101),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2602 113),Z7536,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3595⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5784,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1929,(R Z6848 u101 101),Z1929,Z1929⟩,⟨Z2836,Z7751,Z2836,Z2836⟩,Z3824⟩,⟨⟨(R u32 Z1215 32),(R Z5970 u77 77),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2144,(R (R Z7069 u71 71) u77 77),Z2144,Z2144⟩,(R Z3047 u121 121),Z4875⟩,⟨⟨(R u96 Z1457 96),(R Z6314 u77 77),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2344 u77 77),(R Z7405 u77 77),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3264,Z5260⟩⟩,⟨⟨⟨(R Z590 u11 11),Z5574,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨Z1770,Z6672,Z1770,Z1770⟩,⟨(R (R Z2650 u50 50) u51 51),Z7555,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3645⟩,⟨⟨Z999,Z5813,Z999,Z999⟩,⟨Z1991,Z6868,Z1991,Z1991⟩,⟨(R u49 Z2904 49),Z7778,(R u49 Z2904 49),(R u49 Z2904 49)⟩,Z3863⟩,⟨⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z6026,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2203,(R Z7092 u71 71),Z2203,Z2203⟩,Z3104,Z5024⟩,⟨⟨(R u32 Z1534 32),(R Z6339 u77 77),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2387 112),(R Z7446 u77 77),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3335,Z5304⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5387,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1599 96),Z6400,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2461 48),(R Z7470 u77 77),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3451⟩,⟨⟨(R (R Z721 u70 70) u77 77),Z5723,(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,⟨Z1839,(R Z6745 u71 71),Z1839,Z1839⟩,⟨(R u54 Z2750 54),(R Z7608 u101 101),(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z3724⟩,⟨⟨(R u85 Z1070 85),Z5852,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u112 Z2061 112),(R (R Z6943 u70 70) u77 77),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2990,(R Z7813 u101 101),Z2990,Z2990⟩,Z4758⟩,⟨⟨Z1378,(R Z6100 u70 70),Z1378,Z1378⟩,⟨(R u48 Z2248 48),(R Z7139 u71 71),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3151,Z5143⟩⟩,⟨⟨⟨Z359,Z5414,Z359,Z359⟩,⟨(R u96 Z1645 96),Z6548,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),Z7494,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53)⟩,Z3506⟩,⟨⟨Z883,Z5750,Z883,Z883⟩,⟨Z1866,Z6799,Z1866,Z1866⟩,⟨Z2816,Z7734,Z2816,Z2816⟩,Z3794⟩,⟨⟨Z1148,Z5871,Z1148,Z1148⟩,⟨(R u9 Z2099 9),(R Z7005 u70 70),(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨Z3018,Z7841,Z3018,Z3018⟩,Z4821⟩,⟨⟨(R u32 Z1426 32),(R Z6160 u71 71),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2303,(R Z7160 u71 71),Z2303,Z2303⟩,Z3223,Z5192⟩⟩,⟨⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5526,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6624 u101 101),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2612 113),(R Z7540 u101 101),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3616⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5789,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u54 Z1934 54),Z6853,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2840,Z7758,Z2840,Z2840⟩,Z3832⟩,⟨⟨(R u96 Z1232 96),Z5992,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2164,(R (R Z7075 u71 71) u77 77),Z2164,Z2164⟩,Z3052,Z4903⟩,⟨⟨Z1482,(R (R Z6319 u77 77) u101 101),Z1482,Z1482⟩,⟨Z2348,(R Z7410 u77 77),Z2348,Z2348⟩,(R u48 (R u32 Z3284 32) 48),Z5266⟩⟩,⟨⟨⟨(R u75 Z599 75),Z5586,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6704,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2664,Z7565,Z2664,Z2664⟩,Z3652⟩,⟨⟨Z1016,Z5819,Z1016,Z1016⟩,⟨Z2020,Z6882,Z2020,Z2020⟩,⟨Z2947,Z7783,Z2947,Z2947⟩,Z3869⟩,⟨⟨Z1325,(R (R Z6044 u70 70) u77 77),Z1325,Z1325⟩,⟨Z2218,(R Z7098 u71 71),Z2218,Z2218⟩,Z3109,Z5056⟩,⟨⟨(R u96 Z1548 96),(R Z6343 u77 77),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2406 48),(R Z7451 u77 77),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3352,Z5309⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z5363,Z159,Z159⟩,⟨(R u96 Z1559 96),(R Z6348 u77 77),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2428 112),(R Z7457 u77 77),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3380⟩,⟨⟨(R u9 Z625 9),Z5645,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z6724 u70 70),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨Z2674,Z7593,Z2674,Z2674⟩,Z3665⟩,⟨⟨Z1024,Z5828,Z1024,Z1024⟩,⟨(R Z2028 u71 71),(R (R Z6894 u70 70) u71 71),(R Z2028 u71 71),(R Z2028 u71 71)⟩,⟨Z2962,Z7794,Z2962,Z2962⟩,Z3880⟩,⟨⟨(R u89 (R u74 Z1336 74) 89),(R Z6064 u70 70),(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨Z2227,(R Z7104 u71 71),Z2227,Z2227⟩,Z3124,Z5068⟩⟩,⟨⟨⟨Z267,Z5399,Z267,Z267⟩,⟨(R u96 Z1605 96),(R Z6420 u101 101),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2475 112),(R Z7476 u77 77),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3465⟩,⟨⟨(R Z749 u11 11),Z5731,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1847,(R Z6783 u77 77),Z1847,Z1847⟩,⟨(R u54 (R (R Z2759 u50 50) u53 53) 54),Z7614,(R u54 (R (R Z2759 u50 50) u53 53) 54),(R u54 (R (R Z2759 u50 50) u53 53) 54)⟩,Z3761⟩,⟨⟨(R u85 Z1083 85),Z5859,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u112 Z2071 112),(R Z6962 u70 70),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2995 u121 121),Z7820,(R Z2995 u121 121),(R Z2995 u121 121)⟩,Z4773⟩,⟨⟨(R u75 Z1394 75),(R Z6118 u71 71),(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u48 Z2259 48),(R (R Z7146 u71 71) u101 101),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R Z3157 u121 121),Z5148⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u71 71),Z5464,(R (R Z401 u70 70) u71 71),(R (R Z401 u70 70) u71 71)⟩,⟨(R u96 Z1651 96),(R Z6572 u101 101),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2550 113),(R Z7523 u101 101),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3536⟩,⟨⟨Z920,Z5764,Z920,Z920⟩,⟨Z1873,Z6812,Z1873,Z1873⟩,⟨Z2827,(R Z7742 u101 101),Z2827,Z2827⟩,Z3813⟩,⟨⟨(R u85 Z1185 85),Z5951,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R Z7016 u70 70),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,Z3031,Z4854⟩,⟨⟨(R u96 Z1444 96),(R Z6297 u77 77),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2313,(R Z7171 u71 71),Z2313,Z2313⟩,Z3236,Z5227⟩⟩,⟨⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z5551,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨Z1752,Z6645,Z1752,Z1752⟩,⟨(R u113 Z2617 113),Z7546,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3633⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5798,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R (R Z1976 u70 70) u118 118),(R Z6859 u101 101),(R (R Z1976 u70 70) u118 118),(R (R Z1976 u70 70) u118 118)⟩,⟨Z2873,Z7768,Z2873,Z2873⟩,Z3854⟩,⟨⟨(R u96 Z1242 96),Z6002,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u74 Z2171 74),(R (R Z7081 u71 71) u77 77),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3075,Z4921⟩,⟨⟨(R u89 Z1505 89),(R Z6324 u77 77),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2364 48),(R Z7417 u77 77),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3318,Z5280⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5372,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1576 32),(R Z6372 u101 101),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2432 112),(R (R Z7461 u77 77) u101 101),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3397⟩,⟨⟨Z634,Z5669,Z634,Z634⟩,⟨Z1820,(R Z6735 u71 71),Z1820,Z1820⟩,⟨Z2679,(R Z7597 u101 101),Z2679,Z2679⟩,Z3703⟩,⟨⟨Z1035,Z5832,Z1035,Z1035⟩,⟨(R u48 Z2035 48),(R (R Z6933 u70 70) u77 77),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2970 u50 50),(R Z7799 u101 101),(R Z2970 u50 50),(R Z2970 u50 50)⟩,Z4733⟩,⟨⟨(R u89 Z1340 89),(R Z6074 u70 70),(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u75 Z2231 75),(R (R Z7129 u71 71) u101 101),(R u75 Z2231 75),(R u75 Z2231 75)⟩,(R Z3131 u53 53),Z5092⟩⟩,⟨⟨⟨Z310,Z5407,Z310,Z310⟩,⟨(R u32 Z1628 32),Z6436,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2480 112),(R Z7484 u77 77),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3495⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5742,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1854,(R Z6787 u77 77),Z1854,Z1854⟩,⟨Z2797,Z7620,Z2797,Z2797⟩,Z3765⟩,⟨⟨Z1095,Z5863,Z1095,Z1095⟩,⟨Z2083,(R Z6967 u70 70),Z2083,Z2083⟩,⟨Z3000,Z7828,Z3000,Z3000⟩,Z4780⟩,⟨⟨(R u89 Z1401 89),(R Z6134 u71 71),(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u112 Z2273 112),(R (R Z7151 u71 71) u101 101),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u54 Z3166 54),Z5167⟩⟩,⟨⟨⟨(R u9 (R u1 Z424 1) 9),Z5479,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1655 96),Z6592,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2557 113),Z7529,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3572⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5775,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6841,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2833,(R Z7747 u101 101),Z2833,Z2833⟩,Z3820⟩,⟨⟨(R u32 Z1203 32),(R Z5958 u71 71),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2138,(R Z7021 u70 70),Z2138,Z2138⟩,Z3043,Z4868⟩,⟨⟨(R u96 Z1451 96),(R Z6310 u77 77),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2333,(R Z7402 u77 77),Z2333,Z2333⟩,Z3260,Z5234⟩⟩,⟨⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z5561,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R (R Z1762 u66 66) u97 97),Z6660,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨Z2646,Z7551,Z2646,Z2646⟩,Z3641⟩,⟨⟨Z991,Z5810,Z991,Z991⟩,⟨Z1988,Z6865,Z1988,Z1988⟩,⟨(R u49 Z2895 49),(R Z7774 u101 101),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3860⟩,⟨⟨(R u89 Z1281 89),Z6020,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u74 Z2182 74),(R Z7088 u71 71),(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3099,Z4971⟩,⟨⟨(R u32 Z1531 32),(R Z6336 u77 77),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2378 112),(R Z7422 u77 77),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3328,Z5290⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5381,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1580 32),Z6392,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2436 112),(R (R Z7466 u77 77) u101 101),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3436⟩,⟨⟨(R Z694 u10 10),Z5712,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1826,(R Z6741 u71 71),Z1826,Z1826⟩,⟨(R u113 (R u85 Z2725 85) 113),Z7604,(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩,Z3716⟩,⟨⟨Z1039,Z5837,Z1039,Z1039⟩,⟨(R u48 Z2048 48),(R (R Z6939 u70 70) u77 77),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2987,(R Z7804 u101 101),Z2987,Z2987⟩,Z4751⟩,⟨⟨(R u74 Z1353 74),(R Z6088 u70 70),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2236,(R Z7135 u71 71),Z2236,Z2236⟩,Z3141,Z5107⟩⟩,⟨⟨⟨Z354,Z5411,Z354,Z354⟩,⟨(R u32 Z1642 32),Z6536,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2484 112),(R Z7488 u77 77),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3501⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5746,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1860,(R Z6792 u77 77),Z1860,Z1860⟩,⟨(R (R Z2810 u51 51) u53 53),Z7631,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3773⟩,⟨⟨(R u54 Z1115 54),Z5867,(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨(R u9 Z2093 9),(R (R Z7001 u70 70) u101 101),(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨Z3006,Z7832,Z3006,Z3006⟩,Z4816⟩,⟨⟨(R u32 Z1419 32),(R Z6143 u71 71),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2285 112),(R Z7156 u71 71),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R Z3210 u118 118),Z5185⟩⟩,⟨⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5501,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1712,(R Z6608 u101 101),Z1712,Z1712⟩,⟨(R u113 Z2603 113),Z7537,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3613⟩,⟨⟨Z936,Z5785,Z936,Z936⟩,⟨(R u54 Z1930 54),Z6849,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2837,Z7752,Z2837,Z2837⟩,Z3829⟩,⟨⟨(R u32 Z1218 32),Z5978,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2150,(R (R Z7072 u71 71) u77 77),Z2150,Z2150⟩,(R Z3048 u121 121),Z4878⟩,⟨⟨(R u96 Z1458 96),(R Z6316 u77 77),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R (R Z2345 u77 77) u101 101),(R Z7407 u77 77),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,(R u48 (R u32 Z3274 32) 48),Z5263⟩⟩,⟨⟨⟨(R Z591 u10 10),Z5576,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6692,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7561,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3647⟩,⟨⟨Z1005,Z5814,Z1005,Z1005⟩,⟨Z1993,Z6870,Z1993,Z1993⟩,⟨(R u49 Z2907 49),Z7779,(R u49 Z2907 49),(R u49 Z2907 49)⟩,Z3864⟩,⟨⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z6028,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R Z2211 u11 11),(R Z7093 u71 71),(R Z2211 u11 11),(R Z2211 u11 11)⟩,Z3105,Z5027⟩,⟨⟨(R u32 Z1535 32),(R Z6340 u77 77),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2389 112),(R Z7447 u77 77),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3337,Z5305⟩⟩⟩,⟨⟨⟨⟨(R Z193 u66 66),Z5388,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u96 Z1600 96),Z6410,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2471 48),(R Z7471 u77 77),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3454⟩,⟨⟨Z738,Z5724,Z738,Z738⟩,⟨Z1843,(R Z6746 u71 71),Z1843,Z1843⟩,⟨(R u54 Z2754 54),(R Z7609 u101 101),(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z3756⟩,⟨⟨(R u85 (R u69 Z1071 69) 85),Z5853,(R u85 (R u69 Z1071 69) 85),(R u85 (R u69 Z1071 69) 85)⟩,⟨(R u112 Z2064 112),(R (R Z6944 u70 70) u77 77),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2991,(R Z7814 u101 101),Z2991,Z2991⟩,Z4759⟩,⟨⟨(R (R Z1383 u11 11) u25 25),(R (R Z6110 u71 71) u77 77),(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨(R u48 Z2249 48),(R Z7142 u71 71),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R Z3152 u121 121),Z5144⟩⟩,⟨⟨⟨Z360,Z5415,Z360,Z360⟩,⟨(R u96 Z1646 96),Z6556,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2506 113),Z7498,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3510⟩,⟨⟨Z894,Z5751,Z894,Z894⟩,⟨Z1867,Z6802,Z1867,Z1867⟩,⟨Z2818,Z7737,Z2818,Z2818⟩,Z3797⟩,⟨⟨Z1167,Z5872,Z1167,Z1167⟩,⟨(R u9 Z2102 9),(R Z7006 u70 70),(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨(R Z3020 u51 51),Z7842,(R Z3020 u51 51),(R Z3020 u51 51)⟩,Z4822⟩,⟨⟨(R u32 Z1430 32),(R Z6164 u71 71),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2305,(R Z7161 u71 71),Z2305,Z2305⟩,Z3225,Z5198⟩⟩,⟨⟨⟨(R u75 Z544 75),Z5529,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6628 u101 101),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2613 113),(R Z7542 u101 101),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3618⟩,⟨⟨Z967,Z5791,Z967,Z967⟩,⟨(R u54 Z1943 54),Z6854,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u54 Z2841 54),Z7763,(R u54 Z2841 54),(R u54 Z2841 54)⟩,Z3842⟩,⟨⟨(R u96 Z1235 96),Z5994,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u74 Z2166 74),(R (R Z7076 u71 71) u77 77),(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3054,Z4905⟩,⟨⟨(R Z1490 u21 21),(R (R Z6320 u77 77) u101 101),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2352 48),(R Z7413 u77 77),(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u112 (R u96 Z3300 96) 112),Z5267⟩⟩,⟨⟨⟨(R u9 Z619 9),Z5603,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨Z1796,Z6708,Z1796,Z1796⟩,⟨Z2668,Z7566,Z2668,Z2668⟩,Z3656⟩,⟨⟨Z1018,Z5823,Z1018,Z1018⟩,⟨(R Z2024 u101 101),(R (R Z6887 u70 70) u71 71),(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨Z2952,Z7784,Z2952,Z2952⟩,Z3870⟩,⟨⟨(R Z1329 u25 25),(R Z6046 u70 70),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u75 Z2219 75),(R (R Z7099 u71 71) u101 101),(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3111,Z5059⟩,⟨⟨(R u96 Z1549 96),(R Z6344 u77 77),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2408 48),(R Z7452 u77 77),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3357,Z5310⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z5364,Z160,Z160⟩,⟨(R u96 Z1561 96),Z6362,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2429 112),(R Z7458 u77 77),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3385⟩,⟨⟨Z628,Z5649,Z628,Z628⟩,⟨(R (R Z1817 u67 67) u97 97),(R Z6725 u70 70),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨Z2675,Z7594,Z2675,Z2675⟩,Z3666⟩,⟨⟨Z1025,Z5829,Z1025,Z1025⟩,⟨(R (R Z2029 u71 71) u101 101),(R (R Z6898 u70 70) u71 71),(R (R Z2029 u71 71) u101 101),(R (R Z2029 u71 71) u101 101)⟩,⟨Z2965,Z7795,Z2965,Z2965⟩,Z3881⟩,⟨⟨(R u89 Z1337 89),(R Z6066 u70 70),(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u75 Z2228 75),(R Z7105 u71 71),(R u75 Z2228 75),(R u75 Z2228 75)⟩,(R Z3126 u53 53),Z5069⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5400,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1606 96),Z6422,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2476 112),(R Z7477 u77 77),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3488⟩,⟨⟨(R (R Z774 u71 71) u77 77),Z5733,(R (R Z774 u71 71) u77 77),(R (R Z774 u71 71) u77 77)⟩,⟨Z1848,(R Z6784 u77 77),Z1848,Z1848⟩,⟨Z2787,Z7615,Z2787,Z2787⟩,Z3762⟩,⟨⟨(R u85 (R u69 Z1084 69) 85),Z5860,(R u85 (R u69 Z1084 69) 85),(R u85 (R u69 Z1084 69) 85)⟩,⟨(R u112 Z2073 112),(R (R Z6963 u70 70) u101 101),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2996 u121 121),Z7821,(R Z2996 u121 121),(R Z2996 u121 121)⟩,Z4774⟩,⟨⟨(R u89 Z1397 89),(R Z6120 u71 71),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u48 Z2260 48),(R (R Z7148 u71 71) u101 101),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3158,Z5157⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),Z5473,(R (R Z403 u70 70) u71 71),(R (R Z403 u70 70) u71 71)⟩,⟨(R u96 Z1652 96),Z6576,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2551 113),Z7524,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3564⟩,⟨⟨Z922,Z5765,Z922,Z922⟩,⟨(R (R Z1892 u33 33) u53 53),Z6815,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2828,(R Z7744 u101 101),Z2828,Z2828⟩,Z3816⟩,⟨⟨(R u85 Z1187 85),(R Z5954 u70 70),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R Z7018 u70 70),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,Z3032,Z4859⟩,⟨⟨(R u96 Z1445 96),(R Z6298 u77 77),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2314,(R Z7172 u71 71),Z2314,Z2314⟩,Z3248,Z5230⟩⟩,⟨⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z5554,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R Z1759 u97 97),Z6647,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2626,Z7548,Z2626,Z2626⟩,Z3635⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5803,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1977,(R Z6860 u101 101),Z1977,Z1977⟩,⟨Z2876,(R Z7769 u101 101),Z2876,Z2876⟩,Z3855⟩,⟨⟨(R u96 Z1244 96),Z6004,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u74 Z2172 74),(R Z7085 u71 71),(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3077,Z4926⟩,⟨⟨(R u89 (R u85 Z1510 85) 89),(R Z6326 u77 77),(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨(R u112 Z2375 112),(R Z7419 u77 77),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3320,Z5282⟩⟩⟩,⟨⟨⟨⟨Z185,Z5374,Z185,Z185⟩,⟨(R u32 Z1577 32),Z6374,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2433 112),(R (R Z7462 u77 77) u101 101),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3401⟩,⟨⟨(R u9 Z637 9),Z5679,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨Z1821,(R Z6738 u71 71),Z1821,Z1821⟩,⟨Z2680,Z7598,Z2680,Z2680⟩,Z3704⟩,⟨⟨Z1036,Z5833,Z1036,Z1036⟩,⟨(R u48 Z2039 48),(R (R Z6936 u70 70) u77 77),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2971 u50 50),(R Z7800 u101 101),(R Z2971 u50 50),(R Z2971 u50 50)⟩,Z4734⟩,⟨⟨(R u89 (R u74 Z1341 74) 89),(R Z6076 u70 70),(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨Z2232,(R Z7130 u71 71),Z2232,Z2232⟩,Z3133,Z5093⟩⟩,⟨⟨⟨Z320,Z5408,Z320,Z320⟩,⟨(R u32 Z1629 32),Z6440,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2481 112),(R Z7485 u77 77),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3496⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5743,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1856,(R Z6789 u77 77),Z1856,Z1856⟩,⟨Z2807,Z7621,Z2807,Z2807⟩,Z3767⟩,⟨⟨(R u54 Z1108 54),Z5864,(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨Z2086,(R Z6968 u70 70),Z2086,Z2086⟩,⟨Z3002,Z7829,Z3002,Z3002⟩,Z4782⟩,⟨⟨(R u89 (R u75 Z1402 75) 89),(R Z6136 u71 71),(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨(R u112 Z2274 112),(R Z7152 u71 71),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3181,Z5178⟩⟩,⟨⟨⟨(R (R (R (R u9 Z429 9) u10 10) u11 11) u25 25),Z5480,(R (R (R (R u9 Z429 9) u10 10) u11 11) u25 25),(R (R (R (R u9 Z429 9) u10 10) u11 11) u25 25)⟩,⟨(R u96 Z1656 96),Z6596,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2558 113),(R Z7531 u101 101),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3579⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5777,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6842,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2834,Z7748,Z2834,Z2834⟩,Z3821⟩,⟨⟨(R u32 Z1209 32),(R Z5959 u71 71),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2139,(R Z7036 u70 70),Z2139,Z2139⟩,Z3044,Z4871⟩,⟨⟨(R u96 Z1452 96),(R Z6311 u77 77),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2342 u101 101),(R (R Z7403 u77 77) u101 101),(R Z2342 u101 101),(R Z2342 u101 101)⟩,Z3261,Z5256⟩⟩,⟨⟨⟨Z565,Z5565,Z565,Z565⟩,⟨(R (R Z1763 u66 66) u97 97),Z6664,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨Z2647,Z7553,Z2647,Z2647⟩,Z3642⟩,⟨⟨Z992,Z5811,Z992,Z992⟩,⟨Z1989,Z6866,Z1989,Z1989⟩,⟨(R u49 Z2898 49),(R Z7775 u101 101),(R u49 Z2898 49),(R u49 Z2898 49)⟩,Z3861⟩,⟨⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z6022,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2183,(R Z7089 u71 71),Z2183,Z2183⟩,Z3101,Z5003⟩,⟨⟨(R u32 Z1532 32),(R Z6337 u77 77),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2385 112),(R Z7444 u77 77),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3331,Z5291⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5385,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1581 32),Z6396,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2437 112),(R (R Z7467 u77 77) u101 101),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3437⟩,⟨⟨Z695,Z5717,Z695,Z695⟩,⟨Z1828,(R Z6742 u71 71),Z1828,Z1828⟩,⟨(R u54 Z2748 54),(R Z7605 u101 101),(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z3719⟩,⟨⟨Z1040,Z5845,Z1040,Z1040⟩,⟨(R u48 Z2050 48),(R (R Z6940 u70 70) u77 77),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2988,(R Z7805 u101 101),Z2988,Z2988⟩,Z4752⟩,⟨⟨Z1360,(R Z6092 u70 70),Z1360,Z1360⟩,⟨(R u48 Z2243 48),(R Z7136 u71 71),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3146,Z5139⟩⟩,⟨⟨⟨Z356,Z5412,Z356,Z356⟩,⟨(R u96 Z1643 96),(R Z6540 u101 101),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2485 112),Z7492,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3503⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5748,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1863,Z6793,Z1863,Z1863⟩,⟨(R (R Z2813 u51 51) u53 53),Z7632,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3774⟩,⟨⟨(R u85 Z1122 85),Z5869,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2095,(R Z7002 u70 70),Z2095,Z2095⟩,⟨Z3009,Z7839,Z3009,Z3009⟩,Z4817⟩,⟨⟨(R u32 Z1420 32),(R Z6148 u71 71),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2287 112),(R Z7157 u71 71),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3211,Z5186⟩⟩,⟨⟨⟨(R u74 (R Z508 u73 73) 74),Z5505,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨Z1723,(R Z6616 u101 101),Z1723,Z1723⟩,⟨(R u113 Z2604 113),Z7538,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3614⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5786,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1931,Z6850,Z1931,Z1931⟩,⟨Z2838,Z7753,Z2838,Z2838⟩,Z3830⟩,⟨⟨(R u32 Z1219 32),Z5980,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2153,(R (R Z7073 u71 71) u77 77),Z2153,Z2153⟩,(R Z3049 u121 121),Z4882⟩,⟨⟨Z1466,(R (R Z6317 u77 77) u101 101),Z1466,Z1466⟩,⟨(R (R Z2346 u77 77) u101 101),(R Z7408 u77 77),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,(R u48 (R u32 Z3280 32) 48),Z5264⟩⟩,⟨⟨⟨(R u75 (R u74 Z593 74) 75),Z5580,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6696,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7563,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3649⟩,⟨⟨Z1014,Z5815,Z1014,Z1014⟩,⟨Z1996,Z6872,Z1996,Z1996⟩,⟨(R u49 Z2910 49),Z7780,(R u49 Z2910 49),(R u49 Z2910 49)⟩,Z3866⟩,⟨⟨Z1307,(R (R Z6032 u70 70) u71 71),Z1307,Z1307⟩,⟨(R Z2212 u11 11),(R Z7094 u71 71),(R Z2212 u11 11),(R Z2212 u11 11)⟩,Z3106,Z5028⟩,⟨⟨(R u96 Z1546 96),(R Z6341 u77 77),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2390 112),(R Z7449 u77 77),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3339,Z5306⟩⟩⟩,⟨⟨⟨⟨Z261,Z5389,Z261,Z261⟩,⟨(R u96 Z1601 96),Z6412,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2472 112),(R Z7472 u77 77),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3456⟩,⟨⟨Z740,Z5727,Z740,Z740⟩,⟨Z1844,(R Z6747 u71 71),Z1844,Z1844⟩,⟨(R u54 (R (R Z2755 u50 50) u53 53) 54),(R Z7610 u101 101),(R u54 (R (R Z2755 u50 50) u53 53) 54),(R u54 (R (R Z2755 u50 50) u53 53) 54)⟩,Z3758⟩,⟨⟨(R u85 (R u69 Z1076 69) 85),Z5854,(R u85 (R u69 Z1076 69) 85),(R u85 (R u69 Z1076 69) 85)⟩,⟨(R u112 Z2065 112),(R (R Z6945 u70 70) u77 77),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2992,(R Z7815 u101 101),Z2992,Z2992⟩,Z4760⟩,⟨⟨(R u89 Z1388 89),(R (R Z6112 u71 71) u77 77),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u48 Z2253 48),(R Z7143 u71 71),(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R Z3153 u121 121),Z5145⟩⟩,⟨⟨⟨Z378,Z5417,Z378,Z378⟩,⟨(R u96 Z1647 96),Z6560,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2507 113),Z7499,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3512⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5757,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1868,Z6804,Z1868,Z1868⟩,⟨Z2821,Z7739,Z2821,Z2821⟩,Z3799⟩,⟨⟨(R Z1172 u21 21),(R Z5895 u77 77),(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R Z2104 u33 33),(R Z7007 u70 70),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R Z3021 u51 51),Z7850,(R Z3021 u51 51),(R Z3021 u51 51)⟩,Z4825⟩,⟨⟨(R u32 Z1431 32),(R Z6168 u71 71),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2309,(R Z7162 u71 71),Z2309,Z2309⟩,Z3229,Z5213⟩⟩,⟨⟨⟨(R u75 Z545 75),Z5537,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6632,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2614 113),(R Z7543 u101 101),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3619⟩,⟨⟨Z980,Z5792,Z980,Z980⟩,⟨(R (R Z1971 u101 101) u118 118),Z6855,(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,⟨(R u54 Z2843 54),Z7765,(R u54 Z2843 54),(R u54 Z2843 54)⟩,Z3847⟩,⟨⟨(R u96 Z1236 96),Z5996,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2168,(R (R Z7078 u71 71) u77 77),Z2168,Z2168⟩,Z3055,Z4910⟩,⟨⟨(R u89 (R u85 Z1497 85) 89),(R Z6321 u77 77),(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨(R u48 Z2359 48),(R Z7414 u77 77),(R u48 Z2359 48),(R u48 Z2359 48)⟩,(R u112 (R u96 Z3306 96) 112),Z5269⟩⟩,⟨⟨⟨Z621,Z5621,Z621,Z621⟩,⟨(R Z1812 u97 97),Z6712,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2670,Z7588,Z2670,Z2670⟩,Z3658⟩,⟨⟨Z1019,Z5824,Z1019,Z1019⟩,⟨(R (R Z2025 u71 71) u101 101),(R (R Z6888 u70 70) u71 71),(R (R Z2025 u71 71) u101 101),(R (R Z2025 u71 71) u101 101)⟩,⟨Z2956,Z7786,Z2956,Z2956⟩,Z3874⟩,⟨⟨(R (R Z1330 u10 10) u25 25),(R Z6048 u70 70),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2223,(R Z7100 u71 71),Z2223,Z2223⟩,Z3115,Z5062⟩,⟨⟨(R u96 Z1556 96),(R Z6345 u77 77),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2409 48),(R (R Z7453 u77 77) u101 101),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3359,Z5312⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25123 ok25123)
