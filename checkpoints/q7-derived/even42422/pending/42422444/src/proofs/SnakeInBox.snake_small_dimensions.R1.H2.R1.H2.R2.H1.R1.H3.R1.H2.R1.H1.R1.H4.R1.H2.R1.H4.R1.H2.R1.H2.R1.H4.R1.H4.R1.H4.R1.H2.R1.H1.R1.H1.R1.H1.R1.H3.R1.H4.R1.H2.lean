import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s26078 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 8855274910680699322396) (lf 1138823) (lf 1138823)) (node (lf 1342130966160048171) (lf 141296773791758) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 52232104534087) (lf 84664140333068) (lf 52232104534087) (lf 52232104534087)) (node (lf 68727732019261) (lf 7231862351899992031258) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 25840603766799) (lf 7600959370658021179432) (lf 25840603766799) (lf 25840603766799)) (node (lf 1499317) (lf 1157516374705487908) (lf 1499317) (lf 1499317)) (node (lf 8120901719) (lf 1044942872669356044) (lf 8120901719) (lf 8120901719)) (node (lf 3260711) (lf 909817290185850916) (lf 3260711) (lf 3260711))) (node (node (lf 7895918115861830975622) (lf 8043744288718243676218) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16980091061) (lf 17247977554) (lf 16980091061) (lf 16980091061)) (node (lf 14967038159) (lf 8707754993589701623822) (lf 14967038159) (lf 14967038159)) (node (lf 3228003) (lf 1062957272387125316) (lf 3228003) (lf 3228003))) (node (node (lf 105014032031887) (lf 88520216551438) (lf 105014032031887) (lf 105014032031887)) (node (lf 117661570236615) (lf 8707556831907562078216) (lf 117661570236615) (lf 117661570236615)) (node (lf 138554573168844) (lf 93466675986452) (lf 138554573168844) (lf 138554573168844)) (lf 7896026197850478526480))) (node (node (node (lf 11208302727) (lf 6346436652957855711262) (lf 11208302727) (lf 11208302727)) (node (lf 90673421238059478307651596) (lf 88520216461326) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436448841) (lf 882787994900283404) (lf 5436448841) (lf 5436448841)) (node (lf 17114587327) (lf 882790197145141274) (lf 17114587327) (lf 17114587327))) (node (node (lf 7600842271574514024582) (lf 9372062974519473537064) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 65425170161703) (lf 141298384912422) (lf 65425170161703) (lf 65425170161703)) (node (lf 1794139) (lf 7785299980) (lf 1794139) (lf 1794139)) (node (lf 3522861) (lf 765703201621360678) (lf 3522861) (lf 3522861))) (node (node (lf 1269787) (lf 9371864833728054919240) (lf 1269787) (lf 1269787)) (node (lf 17114325179) (lf 747672307484426248) (lf 17114325179) (lf 17114325179)) (node (lf 1826977) (lf 765694402843820052) (lf 1826977) (lf 1826977)) (node (lf 3277173) (lf 1062960570653573194) (lf 3277173) (lf 3277173))) (node (node (lf 1319057) (lf 747686057956655112) (lf 1319057) (lf 1319057)) (node (lf 110514274869385) (lf 8560036922513145774088) (lf 110514274869385) (lf 110514274869385)) (node (lf 13577380161131920359472) (lf 1062960569982205972) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 8043492068447412797464))) (node (node (node (lf 40134926082057) (lf 7896044219945569435678) (lf 40134926082057) (lf 40134926082057)) (node (lf 11142112670088899641358) (lf 141300532297748) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1522266157846528083) (lf 84670582833164) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 3449251) (lf 1062934182642941978) (lf 3449251) (lf 3449251))) (node (node (lf 7674638256168252850312) (lf 9371783754641110941742) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416639157) (lf 93469293854762) (lf 12416639157) (lf 12416639157)) (node (lf 6241869909) (lf 1044913185855012878) (lf 6241869909) (lf 6241869909)) (node (lf 3293511) (lf 1062940779712708646) (lf 3293511) (lf 3293511))) (node (node (lf 8043618172539944263826) (lf 9372081006510169096264) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 1564857) (lf 639585919380340744) (lf 1564857) (lf 1564857)) (node (lf 66527500509225) (lf 1062934181702746132) (lf 66527500509225) (lf 66527500509225)) (lf 3391869)) (node (node (lf 95668787273862) (lf 88519813840904) (lf 95668787273862) (lf 95668787273862)) (node (lf 1486246157188956235) (lf 8560181037701221892104) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 69826975031351) (lf 7231817313704694988822) (lf 69826975031351) (lf 69826975031351)) (lf 6862900449926877265948))) (node (node (node (lf 11476787339) (lf 9298140884738121613342) (lf 11476787339) (lf 11476787339)) (node (lf 7583703085) (lf 1157552657650221078) (lf 7583703085) (lf 7583703085)) (node (lf 120960776315076) (lf 1044926379994693644) (lf 120960776315076) (lf 120960776315076)) (node (lf 3424537) (lf 8707628904894762926116) (lf 3424537) (lf 3424537))) (node (node (lf 47832447049751) (lf 8855401025763917086774) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685107355) (lf 141300532674630) (lf 12685107355) (lf 12685107355)) (node (lf 16980353229) (lf 7453223274187839537166) (lf 16980353229) (lf 16980353229)) (node (lf 3195219) (lf 93466273660970) (lf 3195219) (lf 3195219))) (node (node (lf 120958896832669) (lf 9298239994716249522262) (lf 120958896832669) (lf 120958896832669)) (node (lf 5704884293) (lf 1062924286098046984) (lf 5704884293) (lf 5704884293)) (node (lf 7315742763) (lf 882796790993436692) (lf 7315742763) (lf 7315742763)) (lf 7600761199080276983824)) (node (node (lf 128104447402121) (lf 141298653020172) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928551661581) (lf 1062924286769856520) (lf 59928551661581) (lf 59928551661581)) (node (lf 69827377979483) (lf 7231889371298733047830) (lf 69827377979483) (lf 69827377979483)) (lf 9371720694350722990108)))) (node (node (node (node (lf 106505) (lf 8043681221830785957916) (lf 106505) (lf 106505)) (node (lf 96218878664843) (lf 1157515273717448718) (lf 96218878664843) (lf 96218878664843)) (node (lf 100948774286038799349235726) (lf 107756703088652) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 114852675792889672121417788) (lf 738675009203240986) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1216014783430770703) (lf 9371846801737359360040) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1499283) (lf 1157533966891794468) (lf 1499283) (lf 1499283)) (node (lf 5973286937) (lf 107760327360524) (lf 5973286937) (lf 5973286937)) (node (lf 3457321) (lf 909817292870205476) (lf 3457321) (lf 3457321))) (node (node (lf 7896026205551422750854) (lf 9150566947541339553850) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228341807) (lf 141302814425192) (lf 4228341807) (lf 4228341807)) (node (lf 14966972575) (lf 8707773007988211138574) (lf 14966972575) (lf 14966972575)) (node (lf 3178857) (lf 909835981883523142) (lf 3178857) (lf 3178857))) (node (node (lf 8191075032088930599054) (lf 141303082745889) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 117661570228358) (lf 6125057697579801018376) (lf 117661570228358) (lf 117661570228358)) (node (lf 1135039063399170220) (lf 1044942872669356052) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 7600977371862391160848))) (node (node (node (lf 13355835527) (lf 6862963501421172195358) (lf 13355835527) (lf 13355835527)) (node (lf 103915460059301) (lf 88520752545812) (lf 103915460059301) (lf 103915460059301)) (node (lf 7583965201) (lf 82471291109388) (lf 7583965201) (lf 7583965201)) (node (lf 1056893) (lf 891797394118197274) (lf 1056893) (lf 1056893))) (node (node (lf 44531361898509) (lf 8043618180232095678508) (lf 44531361898509) (lf 44531361898509)) (node (lf 101717107859607) (lf 91270270599206) (lf 101717107859607) (lf 101717107859607)) (node (lf 67626072694859) (lf 129750560243724) (lf 67626072694859) (lf 67626072694859)) (node (lf 3359035) (lf 882796791933206566) (lf 3359035) (lf 3359035))) (node (node (lf 50031738740763) (lf 8855392028460266979400) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819226783) (lf 909801896485683208) (lf 12819226783) (lf 12819226783)) (node (lf 1810593) (lf 82468875190292) (lf 1810593) (lf 1810593)) (node (lf 3277175) (lf 129750157590610) (lf 3277175) (lf 3277175))) (node (node (lf 99517413531813) (lf 882794046778015752) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107668906181) (lf 7305676339897124077576) (lf 128107668906181) (lf 128107668906181)) (node (lf 16175145137) (lf 127550328815636) (lf 16175145137) (lf 16175145137)) (lf 7896026202248525037592))) (node (node (node (lf 110511187370119) (lf 9297996769550045495326) (lf 110511187370119) (lf 110511187370119)) (node (lf 105015105904807) (lf 141302814277652) (lf 105015105904807) (lf 105015105904807)) (node (lf 1744981) (lf 891802890870751244) (lf 1744981) (lf 1744981)) (node (lf 3211535) (lf 6272640672762163413028) (lf 3211535) (lf 3211535))) (node (node (lf 1269907) (lf 9371864822732938641460) (lf 1269907) (lf 1269907)) (node (lf 12416622761) (lf 1157536168062566468) (lf 12416622761) (lf 12416622761)) (node (lf 8389369941) (lf 78073513017358) (lf 8389369941) (lf 8389369941)) (node (lf 3490121) (lf 882798993372381226) (lf 3490121) (lf 3490121))) (node (node (lf 1286173) (lf 9372062994310682837068) (lf 1286173) (lf 1286173)) (node (lf 1548449) (lf 639585921796259848) (lf 1548449) (lf 1548449)) (node (lf 1621361843598065704) (lf 747687700647411732) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3506557)) (node (node (lf 22542605918217) (lf 10804690956) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410282221707) (lf 909801897023062024) (lf 120410282221707) (lf 120410282221707)) (node (lf 1684415537855774774) (lf 8559982887014198624278) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 7822131141761518780444))) (node (node (node (lf 13624500363) (lf 9372080983420424912926) (lf 13624500363) (lf 13624500363)) (node (lf 11879702701) (lf 141297311498262) (lf 11879702701) (lf 11879702701)) (node (lf 47834326425623) (lf 91267652698124) (lf 47834326425623) (lf 47834326425623)) (node (lf 3244315) (lf 7305793448880598712356) (lf 3244315) (lf 3244315))) (node (node (lf 87421443301523) (lf 9298239977124063477814) (lf 87421443301523) (lf 87421443301523)) (node (lf 4094124077) (lf 1044946175029739594) (lf 4094124077) (lf 4094124077)) (node (lf 6376087631) (lf 738668412401909774) (lf 6376087631) (lf 6376087631)) (node (lf 3342675) (lf 93466676592682) (lf 3342675) (lf 3342675))) (node (node (lf 52228882915351) (lf 9150666044325327929434) (lf 52228882915351) (lf 52228882915351)) (node (lf 14228717765) (lf 5682272789415183171592) (lf 14228717765) (lf 14228717765)) (node (lf 1941613) (lf 1044926379994693652) (lf 1941613) (lf 1941613)) (lf 6346391609265000529936)) (node (node (lf 128105521160357) (lf 141300532297740) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912724082885) (lf 675618010907656204) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727731871803) (lf 765694407944257558) (lf 68727731871803) (lf 68727731871803)) (lf 7895990175650529263644)))) (node (node (node (node (lf 172045) (lf 8043735265026314502172) (lf 172045) (lf 172045)) (node (lf 95669055742090) (lf 891801246435426318) (lf 95669055742090) (lf 95669055742090)) (node (lf 13893198023) (lf 127550328307724) (lf 13893198023) (lf 13893198023)) (node (lf 1153060608667254972) (lf 747682206042079258) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 113811198697611) (lf 8855401018067335692328) (lf 113811198697611) (lf 113811198697611)) (node (lf 33538661720085) (lf 141298250989604) (lf 33538661720085) (lf 33538661720085)) (node (lf 16711885015) (lf 108859570569228) (lf 16711885015) (lf 16711885015)) (node (lf 3195179) (lf 90167872995364) (lf 3195179) (lf 3195179))) (node (node (lf 84628054252200188107210772) (lf 9298239979323086733370) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4228309023) (lf 17247944820) (lf 4228309023) (lf 4228309023)) (node (lf 778321) (lf 78073110872078) (lf 778321) (lf 778321)) (node (lf 3244397) (lf 1062958370959016006) (lf 3244397) (lf 3244397))) (node (node (lf 1318945) (lf 141296371073032) (lf 1318945) (lf 1318945)) (node (lf 57729259986953) (lf 738665111182671880) (lf 57729259986953) (lf 57729259986953)) (node (lf 17114456239) (lf 107760327360532) (lf 17114456239) (lf 17114456239)) (lf 9372026932528314974224))) (node (node (node (lf 7305658333200028598407) (lf 8043564129339985739806) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304812884133) (lf 91270269943828) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027448465) (lf 765696601867108364) (lf 14027448465) (lf 14027448465)) (node (lf 2105597) (lf 891797396802551834) (lf 2105597) (lf 2105597))) (node (node (lf 82209907356971112272592904) (lf 9298077842039919706156) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 105015642742935) (lf 891806195512819754) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510733373595) (lf 693632409685622798) (lf 121510733373595) (lf 121510733373595)) (node (lf 3440961) (lf 8560181054193896308774) (lf 3440961) (lf 3440961))) (node (node (lf 102815008792731) (lf 9150548940839411433544) (lf 102815008792731) (lf 102815008792731)) (node (lf 516157) (lf 74774575415304) (lf 516157) (lf 516157)) (node (lf 2105553) (lf 738675003700232212) (lf 2105553) (lf 2105553)) (lf 3449251)) (node (node (lf 1368103) (lf 88519813513224) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443769540) (lf 765686711228645384) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528305913909) (lf 8187953172) (lf 66528305913909) (lf 66528305913909)) (lf 9150548914451132366872))) (node (node (node (lf 110512261177481) (lf 7600977379558972555294) (lf 110512261177481) (lf 110512261177481)) (node (lf 11745452175) (lf 17247944724) (lf 11745452175) (lf 11745452175)) (node (lf 64327672045637) (lf 1062939679260966924) (lf 64327672045637) (lf 64327672045637)) (node (lf 3457297) (lf 747687705881919524) (lf 3457297) (lf 3457297))) (node (node (lf 3556974613) (lf 8043618185729653817398) (lf 3556974613) (lf 3556974613)) (node (lf 16711622825) (lf 141300398456900) (lf 16711622825) (lf 16711622825)) (node (lf 8389369885) (lf 7305604285601620901902) (lf 8389369885) (lf 8389369885)) (node (lf 3260747) (lf 8560181056392919564330) (lf 3260747) (lf 3260747))) (node (node (lf 33537051025421) (lf 9372081009808703979598) (lf 33537051025421) (lf 33537051025421)) (node (lf 2105529) (lf 738665108095533064) (lf 2105529) (lf 2105529)) (node (lf 136904835670185) (lf 909817289648668692) (lf 136904835670185) (lf 136904835670185)) (lf 3441023)) (node (node (lf 89464347826477860678565896) (lf 88521021014028) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 113263389532298) (lf 909801899707416584) (lf 113263389532298) (lf 113263389532298)) (node (lf 113643749955258445950812216) (lf 6125057705276382412822) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 9150296715071022415900))) (node (node (node (lf 24740957921293) (lf 8855256902879259574312) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879686313) (lf 1157533966220705818) (lf 11879686313) (lf 11879686313)) (node (lf 119311441649815) (lf 93463991631884) (lf 119311441649815) (lf 119311441649815)) (node (lf 3473693) (lf 882795694703280164) (lf 3473693) (lf 3473693))) (node (node (lf 118208171548823) (lf 8043681238323460374586) (lf 118208171548823) (lf 118208171548823)) (node (lf 8389107765) (lf 141300801126474) (lf 8389107765) (lf 8389107765)) (node (lf 6376054815) (lf 765690010166181902) (lf 6376054815) (lf 6376054815)) (node (lf 3408225) (lf 8707773037675025088580) (lf 3408225) (lf 3408225))) (node (node (lf 34636696838159) (lf 9372063002007264231514) (lf 34636696838159) (lf 34636696838159)) (node (lf 1468220762757857351) (lf 675614716399370248) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 68726792233005) (lf 91267652698132) (lf 68726792233005) (lf 68726792233005)) (lf 8043492064049366286352)) (node (node (lf 8560118009301034123428) (lf 141302814277644) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 130306960629963) (lf 882783596853706764) (lf 130306960629963) (lf 130306960629963)) (node (lf 67627146502203) (lf 882787998524538902) (lf 67627146502203) (lf 67627146502203)) (lf 7896026204447548293148)))) (node (node (node (node (lf 565269) (lf 9298140883638609985564) (lf 565269) (lf 565269)) (node (lf 24741897609229) (lf 78073983287310) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893165199) (lf 8187445260) (lf 13893165199) (lf 13893165199)) (node (lf 14093889002893577470046) (lf 765696607235948570) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 7600770206283894702214) (lf 9298140890235679752232) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12685058213) (lf 1157532867514368038) (lf 12685058213) (lf 12685058213)) (node (lf 14564368537) (lf 111058593857548) (lf 14564368537) (lf 14564368537)) (node (lf 3326251) (lf 1062939680201080868) (lf 3326251) (lf 3326251))) (node (node (lf 828750302635278472) (lf 9372080998813587701818) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8523341855) (lf 74768132964360) (lf 8523341855) (lf 8523341855)) (node (lf 1827037) (lf 1062927585573175310) (lf 1827037) (lf 1827037)) (node (lf 3482023) (lf 108859570946118) (lf 3482023) (lf 3482023))) (node (node (lf 270353) (lf 141296371138568) (lf 270353) (lf 270353)) (node (lf 99135754527527676485861384) (lf 6272640657369000624136) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 139654084542638) (lf 108859570569236) (lf 139654084542638) (lf 139654084542638)) (lf 7895909108658213191704))) (node (node (node (lf 4899282953) (lf 8043600158137004769310) (lf 4899282953) (lf 4899282953)) (node (lf 1062952877965025444) (lf 141298653020180) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 16174948553) (lf 84667898478604) (lf 16174948553) (lf 16174948553)) (node (lf 3252619) (lf 84670583291930) (lf 3252619) (lf 3252619))) (node (node (lf 114908697059465) (lf 9372026947921477763116) (lf 114908697059465) (lf 114908697059465)) (node (lf 8120639541) (lf 141298653347882) (lf 8120639541) (lf 8120639541)) (node (lf 122060556427418) (lf 882783596853755918) (lf 122060556427418) (lf 122060556427418)) (node (lf 3547567) (lf 909818392381833254) (lf 3547567) (lf 3547567))) (node (node (lf 120407194820747) (lf 9298239987019668127816) (lf 120407194820747) (lf 120407194820747)) (node (lf 499761) (lf 5682236760618164142088) (lf 499761) (lf 499761)) (node (lf 1908841) (lf 891797393312530452) (lf 1908841) (lf 1908841)) (lf 3187075)) (node (node (lf 100617059377319) (lf 88519813791752) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663051) (lf 882780301540491272) (lf 1663051) (lf 1663051)) (node (lf 1675407238955171892) (lf 129750560243732) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 6198817663272125448220))) (node (node (node (lf 900812294115631238) (lf 8043735266125826129950) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 7010555477762724118670) (lf 1157518572789252118) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 120960776315076) (lf 882796790993436684) (lf 120960776315076) (lf 120960776315076)) (node (lf 3277079) (lf 7305676355290286866468) (lf 3277079) (lf 3277079))) (node (node (lf 1237015) (lf 9150485880549023481910) (lf 1237015) (lf 1237015)) (node (lf 67624193450011) (lf 141300532396102) (lf 67624193450011) (lf 67624193450011)) (node (lf 14832853149) (lf 693632416128122894) (lf 14832853149) (lf 14832853149)) (node (lf 3457357) (lf 909820588720734250) (lf 3457357) (lf 3457357))) (node (node (lf 85837127663781805736230924) (lf 8855419057754612645974) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 9445588753034933305504) (lf 891787497707831304) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 136355079848104) (lf 90167738400788) (lf 136355079848104) (lf 136355079848104)) (lf 7895891089861657165840)) (node (node (lf 128104447402149) (lf 91270269943820) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535388921869) (lf 74774710206472) (lf 44535388921869) (lf 44535388921869)) (node (lf 140754200232120) (lf 738672807764066326) (lf 140754200232120) (lf 140754200232120)) (lf 8043537106642709839900))) (node (node (node (lf 5167620109) (lf 8855274917277769089064) (lf 5167620109) (lf 5167620109)) (node (lf 16174686377) (lf 1157554856941944858) (lf 16174686377) (lf 16174686377)) (node (lf 122060287959190) (lf 93466407550988) (lf 122060287959190) (lf 122060287959190)) (node (lf 3522847) (lf 891802891676336164) (lf 3522847) (lf 3522847))) (node (node (lf 118208171532435) (lf 9371846811632964010042) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685107381) (lf 17247928402) (lf 12685107381) (lf 12685107381)) (node (lf 14967070935) (lf 882783600478027790) (lf 14967070935) (lf 14967070935)) (node (lf 3514795) (lf 107760059039812) (lf 3514795) (lf 3514795))) (node (node (lf 86441664369572614550798358) (lf 9372081028500401651824) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 118211393167559) (lf 6125012661583527231496) (lf 118211393167559) (lf 118211393167559)) (node (lf 139104396091597) (lf 93463991631892) (lf 139104396091597) (lf 139104396091597)) (lf 7895981161854204739600)) (node (node (lf 8560118009301034107016) (lf 10805493772) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1062970472298815690) (lf 78073110315020) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 68727732084845) (lf 82471157383190) (lf 68727732084845) (lf 68727732084845)) (lf 7600896313666168111132))))) (node (node (node (node (node (lf 1204359) (lf 9150422815860589019164) (lf 1204359) (lf 1204359)) (node (lf 1342130966965354539) (lf 1157507577135939598) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 43435743043599) (lf 90162369560588) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727329366109) (lf 7305649328194964455450) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 43432789811215) (lf 7822320299542938452008) (lf 43432789811215) (lf 43432789811215)) (node (lf 1532085) (lf 1157518573728776228) (lf 1532085) (lf 1532085)) (node (lf 5973385289) (lf 1062957271447273484) (lf 5973385289) (lf 5973385289)) (node (lf 3309863) (lf 8707773020082839044132) (lf 3309863) (lf 3309863))) (node (node (lf 7896026205551489900690) (lf 9298122885732774887482) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12684992669) (lf 1157554862176436328) (lf 12684992669) (lf 12684992669)) (node (lf 17114587351) (lf 891790799464349710) (lf 17114587351) (lf 17114587351)) (node (lf 3260771) (lf 107760059318340) (lf 3260771) (lf 3260771))) (node (node (lf 122606218043535) (lf 141300398063649) (lf 122606218043535) (lf 122606218043535)) (node (lf 963883583378350214) (lf 693629117190586376) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 138554573168812) (lf 891820483057057812) (lf 138554573168812) (lf 138554573168812)) (lf 7896044212248988041232))) (node (node (node (lf 13355786375) (lf 6862945487022662680606) (lf 13355786375) (lf 13355786375)) (node (lf 90673421238059478307602444) (lf 141296774594574) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5436448785) (lf 891795194289242124) (lf 5436448785) (lf 5436448785)) (node (lf 140754602934462) (lf 882790197279359002) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 1187857) (lf 9372080988917983051816) (lf 1187857) (lf 1187857)) (node (lf 65424633159703) (lf 1157552658723962918) (lf 65424633159703) (lf 65424633159703)) (node (lf 67626341195851) (lf 7919517708) (lf 67626341195851) (lf 67626341195851)) (node (lf 3457327) (lf 8560054953404329705510) (lf 3457327) (lf 3457327))) (node (node (lf 32437673631771) (lf 8855365006862502707272) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819292335) (lf 765686706262343688) (lf 12819292335) (lf 12819292335)) (node (lf 1810649) (lf 882787994900283412) (lf 1810649) (lf 1810649)) (node (lf 3309941) (lf 1062960570922008650) (lf 3309941) (lf 3309941))) (node (node (lf 1351717) (lf 1157516372826439688) (lf 1351717) (lf 1351717)) (node (lf 128106595147913) (lf 8707610875103090622472) (lf 128106595147913) (lf 128106595147913)) (node (lf 111225898279994892218925104) (lf 111058459639828) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 6346436649659320827928))) (node (node (node (lf 84122371432583) (lf 8043618172535514284062) (lf 84122371432583) (lf 84122371432583)) (node (lf 97318524510375) (lf 141300800765972) (lf 97318524510375) (lf 97318524510375)) (node (lf 185823237144659) (lf 747687700647411724) (lf 185823237144659) (lf 185823237144659)) (node (lf 3482023) (lf 84670315135002) (lf 3482023) (lf 3482023))) (node (node (lf 936845490254913672) (lf 9372026949020989390894) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 12416639145) (lf 141298653642794) (lf 12416639145) (lf 12416639145)) (node (lf 6241869901) (lf 1062927584632930318) (lf 6241869901) (lf 6241869901)) (node (lf 3342663) (lf 882798990956462122) (lf 3342663) (lf 3342663))) (node (node (lf 8043618172539944263818) (lf 9150566957436944203852) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564849) (lf 8559928836122088685576) (lf 1564849) (lf 1564849)) (node (lf 1621361844068098120) (lf 84670180179988) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3416479)) (node (node (lf 100066833784966) (lf 141296371974152) (lf 100066833784966) (lf 100066833784966)) (node (lf 1486246157188972619) (lf 891787500795248648) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1684415537923154006) (lf 7305604289999667413014) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 7379409283991684235292))) (node (node (node (lf 13624270987) (lf 9371927861033094037534) (lf 13624270987) (lf 13624270987)) (node (lf 3288670225) (lf 1157554856673509398) (lf 3288670225) (lf 3288670225)) (node (lf 1761367) (lf 1062940778772611084) (lf 1761367) (lf 1761367)) (node (lf 3473689) (lf 765702104391434276) (lf 3473689) (lf 3473689))) (node (node (lf 1252047977422454807) (lf 9150548930943806783542) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12819325099) (lf 141300532691014) (lf 12819325099) (lf 12819325099)) (node (lf 14832738461) (lf 738668409717555214) (lf 14832738461) (lf 14832738461)) (node (lf 3227987) (lf 93466676314154) (lf 3227987) (lf 3227987))) (node (node (lf 1302559) (lf 9372026971011221946454) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 74774575480840) (lf 117111747322053) (lf 117111747322053)) (node (lf 8255266891) (lf 891803990382395412) (lf 8255266891) (lf 8255266891)) (lf 7895909104260166680592)) (node (node (lf 97318121808009) (lf 107762944606220) (lf 97318121808009) (lf 97318121808009)) (node (lf 100344237589254090412032012) (lf 74774978920456) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69827377979451) (lf 7305676347593705472022) (lf 69827377979451) (lf 69827377979451)) (lf 6862972507520915324956)))) (node (node (node (node (lf 172041) (lf 8043699236229295472668) (lf 172041) (lf 172041)) (node (lf 102815948431499) (lf 747686058359308302) (lf 102815948431499) (lf 102815948431499)) (node (lf 12322848423588720590862) (lf 108856348934156) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 114852675792886373586534460) (lf 738675009471676442) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 96216999387275) (lf 9371864816135868874792) (lf 96216999387275) (lf 96216999387275)) (node (lf 1532051) (lf 1157536165915082788) (lf 1532051) (lf 1532051)) (node (lf 8120901657) (lf 909835981346619404) (lf 8120901657) (lf 8120901657)) (node (lf 3506473) (lf 1044925280483426340) (lf 3506473) (lf 3506473))) (node (node (lf 1253401) (lf 9298140900131284402234) (lf 1253401) (lf 1253401)) (node (lf 4228341791) (lf 141303082827884) (lf 4228341791) (lf 4228341791)) (node (lf 17114587295) (lf 909805198242299918) (lf 17114587295) (lf 17114587295)) (node (lf 3211625) (lf 8707773038774536716358) (lf 3211625) (lf 3211625))) (node (node (lf 8191210140627843104918) (lf 10805583988) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1646665) (lf 6272631650169745866760) (lf 1646665) (lf 1646665)) (node (lf 17114734799) (lf 1062957271447273492) (lf 17114734799) (lf 17114734799)) (lf 7896125277042280857616))) (node (node (node (lf 11208417415) (lf 8043555122140730982430) (lf 11208417415) (lf 11208417415)) (node (lf 130303739125925) (lf 141297310679060) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027448525) (lf 82471559544844) (lf 14027448525) (lf 14027448525)) (node (lf 1056889) (lf 8560181047596826542106) (lf 1056889) (lf 1056889))) (node (node (lf 26939175854089) (lf 9297996777246626889772) (lf 26939175854089) (lf 26939175854089)) (node (lf 12819292327) (lf 141298385207334) (lf 12819292327) (lf 12819292327)) (node (lf 50033349713947) (lf 7919796236) (lf 50033349713947) (lf 50033349713947)) (node (lf 3350935) (lf 8707745999584586399782) (lf 3350935) (lf 3350935))) (node (node (lf 1270046982769180699) (lf 9150539933640156676168) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 17114325167) (lf 74772293713928) (lf 17114325167) (lf 17114325167)) (node (lf 1777873) (lf 82471156891668) (lf 1777873) (lf 1777873)) (node (lf 3342711) (lf 129750560243794) (lf 3342711) (lf 3342711))) (node (node (lf 11544101029) (lf 1157532865501102088) (lf 11544101029) (lf 11544101029)) (node (lf 119310502109321) (lf 7453250292487068925960) (lf 119310502109321) (lf 119310502109321)) (node (lf 9445818463007429755056) (lf 129749620506644) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 8043618169236979400728))) (node (node (node (lf 110512261111943) (lf 9371783745845017919518) (lf 110512261111943) (lf 110512261111943)) (node (lf 96218744414351) (lf 141303082745876) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135158341) (lf 909817289648668684) (lf 64327135158341) (lf 64327135158341)) (node (lf 3293455) (lf 7231871364596804927524) (lf 3293455) (lf 3293455))) (node (node (lf 1946361877) (lf 9298122882434240004148) (lf 1946361877) (lf 1946361877)) (node (lf 12416622745) (lf 141300398178372) (lf 12416622745) (lf 12416622745)) (node (lf 6241820701) (lf 675618014934253582) (lf 6241820701) (lf 6241820701)) (node (lf 3539273) (lf 882798993640816682) (lf 3539273) (lf 3539273))) (node (node (lf 15944730714125) (lf 9372081008709192351820) (lf 15944730714125) (lf 15944730714125)) (node (lf 2105533) (lf 639585922064695304) (lf 2105533) (lf 2105533)) (node (lf 136905372803273) (lf 765702099425329172) (lf 136905372803273) (lf 136905372803273)) (lf 3539325)) (node (node (lf 57727112241189) (lf 17247141900) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410416439435) (lf 8560199052099731406856) (lf 120410416439435) (lf 120410416439435)) (node (lf 2039929) (lf 693636813771980822) (lf 2039929) (lf 2039929)) (lf 7895918118056491204636))) (node (node (node (lf 909820593553129611) (lf 6420241649148895789096) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 11879702697) (lf 1157516374034399258) (lf 11879702697) (lf 11879702697)) (node (lf 65426781003799) (lf 882798990016725004) (lf 65426781003799) (lf 65426781003799)) (node (lf 3277083) (lf 7453367401470543560740) (lf 3277083) (lf 3277083))) (node (node (lf 100615582834835) (lf 9298276005921082507318) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094124061) (lf 1157552661139882058) (lf 4094124061) (lf 4094124061)) (node (lf 8523604059) (lf 747675611254013966) (lf 8523604059) (lf 8523604059)) (node (lf 3391829) (lf 891820483862380612) (lf 3391829) (lf 3391829))) (node (node (lf 34636696870927) (lf 9298239996915272777818) (lf 34636696870927) (lf 34636696870927)) (node (lf 14228750533) (lf 6051207670890045292552) (lf 14228750533) (lf 14228750533)) (node (lf 68727060930637) (lf 1062940778772611092) (lf 68727060930637) (lf 68727060930637)) (lf 6862900443329807499280)) (node (node (lf 128104447385737) (lf 141300800765964) (lf 128104447385737) (lf 128104447385737)) (node (lf 130306155323595) (lf 738668406630367244) (lf 130306155323595) (lf 130306155323595)) (node (lf 69827243630683) (lf 882787995840184342) (lf 69827243630683) (lf 69827243630683)) (lf 8043564128240474112028)))) (node (node (node (node (lf 303117) (lf 8043744272225569259548) (lf 303117) (lf 303117)) (node (lf 102266125508746) (lf 1157533965415399438) (lf 102266125508746) (lf 102266125508746)) (node (lf 113813078204559) (lf 129749619998732) (lf 113813078204559) (lf 113813078204559)) (node (lf 2089087) (lf 8560036932408750424090) (lf 2089087) (lf 2089087))) (node (node (lf 96217938911367) (lf 9150548923247225389096) (lf 96217938911367) (lf 96217938911367)) (node (lf 64324987297813) (lf 141298251022372) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564384921) (lf 108859839004684) (lf 14564384921) (lf 14564384921)) (node (lf 3244331) (lf 90168141430820) (lf 3244331) (lf 3244331))) (node (node (lf 84628054252200188107210760) (lf 9372026955618059157562) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8523341879) (lf 17247977588) (lf 8523341879) (lf 8523341879)) (node (lf 761937) (lf 78073245089806) (lf 761937) (lf 761937)) (node (lf 3285391) (lf 108859436449862) (lf 3285391) (lf 3285391))) (node (node (lf 270367) (lf 725157614459142152) (lf 270367) (lf 270367)) (node (lf 57730333745221) (lf 8560027915313891016712) (lf 57730333745221) (lf 57730333745221)) (node (lf 17047617742) (lf 909835981346619412) (lf 17047617742) (lf 17047617742)) (lf 9372080975723843518480))) (node (node (node (lf 1122313) (lf 8043591150937750011934) (lf 1122313) (lf 1122313)) (node (lf 846773498580123812) (lf 141298384551956) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14027432137) (lf 882790193923571724) (lf 14027432137) (lf 14027432137)) (node (lf 2105593) (lf 1062934181703204890) (lf 2105593) (lf 2105593))) (node (node (lf 82209907429036952849072140) (lf 9371864818334892130348) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 855785096552431766) (lf 1157533967294447658) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 122610245001371) (lf 738668406630416398) (lf 122610245001371) (lf 122610245001371)) (node (lf 3473729) (lf 8707755006783841157158) (lf 3473729) (lf 3473729))) (node (node (lf 102815008776339) (lf 9371909869724328706120) (lf 102815008776339) (lf 102815008776339)) (node (lf 516153) (lf 74774709633032) (lf 516153) (lf 516153)) (node (lf 1712289) (lf 747682203089190932) (lf 1712289) (lf 1712289)) (lf 3473785)) (node (node (lf 161631296618535) (lf 141296371646472) (lf 161631296618535) (lf 161631296618535)) (node (lf 7969930299079227113608) (lf 765686711362863112) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1675407239156768852) (lf 127551268519956) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 9298239960631389061144))) (node (node (node (lf 110512261243017) (lf 8043699237328807100446) (lf 110512261243017) (lf 110512261243017)) (node (lf 12819226791) (lf 17247977492) (lf 12819226791) (lf 12819226791)) (node (lf 64327135043605) (lf 90167872618508) (lf 64327135043605) (lf 64327135043605)) (node (lf 3490065) (lf 747687706016137252) (lf 3490065) (lf 3490065))) (node (node (lf 46732801155093) (lf 7822320307239519846454) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622809) (lf 141300398473284) (lf 16711622809) (lf 16711622809)) (node (lf 14832853205) (lf 693632413443768334) (lf 14832853205) (lf 14832853205)) (node (lf 3293515) (lf 891806192492920874) (lf 3293515) (lf 3293515))) (node (node (lf 51131384569877) (lf 9150548947436481200212) (lf 51131384569877) (lf 51131384569877)) (node (lf 1450145) (lf 747672307484491784) (lf 1450145) (lf 1450145)) (node (lf 136355549880520) (lf 90165456699412) (lf 136355549880520) (lf 136355549880520)) (lf 3473791)) (node (node (lf 97318121824421) (lf 141297579147276) (lf 97318121824421) (lf 97318121824421)) (node (lf 119860459298954) (lf 1044909887320637448) (lf 119860459298954) (lf 119860459298954)) (node (lf 113643749955258445145505848) (lf 6272631657866327261206) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 9297870667660967264284))) (node (node (node (lf 42333143965709) (lf 9150404808059149271080) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879686289) (lf 1157536165243994138) (lf 11879686289) (lf 11879686289)) (node (lf 122609976533143) (lf 1044928579017981964) (lf 122609976533143) (lf 122609976533143)) (node (lf 3359007) (lf 882795694837497892) (lf 3359007) (lf 3359007))) (node (node (lf 118207768879239) (lf 8855337977568157040698) (lf 118207768879239) (lf 118207768879239)) (node (lf 4094009373) (lf 141300801159242) (lf 4094009373) (lf 4094009373)) (node (lf 8523604047) (lf 7305793436785970806798) (lf 8523604047) (lf 8523604047)) (node (lf 3440993) (lf 909834884653596740) (lf 3440993) (lf 3440993))) (node (node (lf 52228882882575) (lf 9372081016405773746266) (lf 52228882882575) (lf 52228882882575)) (node (lf 179225630408775) (lf 8559964864919107715080) (lf 179225630408775) (lf 179225630408775)) (node (lf 13429788193594314408012) (lf 882798990016725012) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 6346436645261274316816)) (node (node (lf 8560081976655523119240) (lf 141303082745868) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8707854109071898132676) (lf 891790796242665484) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13946297033705294348346) (lf 8707773012386257649686) (lf 13946297033705294348346) (lf 13946297033705294348346)) (lf 8043600157037493141532)))) (node (node (node (node (lf 565285) (lf 9371927859933582409756) (lf 565285) (lf 565285)) (node (lf 59926403964965) (lf 141296774299662) (lf 59926403964965) (lf 59926403964965)) (node (lf 8191291231262545068174) (lf 738672804676943884) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 115457138711704186634616894) (lf 7453367395972985421850) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 7600842263877932630150) (lf 9298239969427482083368) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103366442524836) (lf 891803996489564198) (lf 103366442524836) (lf 103366442524836)) (node (lf 16711885001) (lf 111058862293004) (lf 16711885001) (lf 16711885001)) (node (lf 3391789) (lf 90168141709348) (lf 3391789) (lf 3391789))) (node (node (lf 972878685320454294) (lf 8855355999663247949896) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12819325111) (lf 675614712372756488) (lf 12819325111) (lf 12819325111)) (node (lf 1827033) (lf 693636807732150292) (lf 1827033) (lf 1827033)) (node (lf 3506545) (lf 108859839381574) (lf 3506545) (lf 3506545))) (node (node (lf 1319071) (lf 725164211529007112) (lf 1319071) (lf 1319071)) (node (lf 114912455614661) (lf 7231871349203642138632) (lf 114912455614661) (lf 114912455614661)) (node (lf 17047339182) (lf 108859839004692) (lf 17047339182) (lf 17047339182)) (lf 8043483061248158040088))) (node (node (node (lf 22541666230281) (lf 7379535385880762466334) (lf 22541666230281) (lf 22541666230281)) (node (lf 1433647) (lf 107762944606228) (lf 1433647) (lf 1433647)) (node (lf 14027399313) (lf 1062934181702746124) (lf 14027399313) (lf 14027399313)) (node (lf 3318163) (lf 1044919783730774042) (lf 3318163) (lf 3318163))) (node (node (lf 792721505079378056) (lf 9372080991117006307372) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 3825541145) (lf 1157552658992398378) (lf 3825541145) (lf 3825541145)) (node (lf 999920078253801626) (lf 891790796242714638) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211591) (lf 1044926379995054118) (lf 3211591) (lf 3211591))) (node (node (lf 120409073901723) (lf 9372026963314640552008) (lf 120409073901723) (lf 120409073901723)) (node (lf 466993) (lf 6051171642093026263048) (lf 466993) (lf 466993)) (node (lf 66528037642313) (lf 909811792090447892) (lf 66528037642313) (lf 66528037642313)) (lf 3219847)) (node (node (lf 96218610196615) (lf 141296371925000) (lf 96218610196615) (lf 96218610196615)) (node (lf 50033081294923) (lf 882780301674709000) (lf 50033081294923) (lf 50033081294923)) (node (lf 69827109511255) (lf 8188231700) (lf 69827109511255) (lf 69827109511255)) (lf 6346391615862070296604))) (node (node (node (lf 900812294652502150) (lf 8043744273325080887326) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 3288719405) (lf 1157533965952270358) (lf 3288719405) (lf 3288719405)) (node (lf 14765719765) (lf 891803990382395404) (lf 14765719765) (lf 14765719765)) (node (lf 3293463) (lf 7453250307880231714852) (lf 3293463) (lf 3293463))) (node (node (lf 30238650343447) (lf 9150503894947532996662) (lf 30238650343447) (lf 30238650343447)) (node (lf 67623924883483) (lf 1157552660871446598) (lf 67623924883483) (lf 67623924883483)) (node (lf 14832804045) (lf 6272631653468280750094) (lf 14832804045) (lf 14832804045)) (node (lf 3490125) (lf 8707773023381373927466) (lf 3490125) (lf 3490125))) (node (node (lf 103364831715482) (lf 9298140915524447191126) (lf 103364831715482) (lf 103364831715482)) (node (lf 1613893) (lf 909801896485748744) (lf 1613893) (lf 1613893)) (node (lf 1117024664621220008) (lf 90167872618516) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 5829873768000938803216)) (node (node (lf 97318121824393) (lf 141298384551948) (lf 97318121824393) (lf 97318121824393)) (node (lf 59928551710789) (lf 74774978641928) (lf 59928551710789) (lf 59928551710789)) (node (lf 1153058409375531192) (lf 738672810179985430) (lf 1153058409375531192) (lf 1153058409375531192)) (lf 6862963500321660567580))) (node (node (node (lf 5167751181) (lf 9150422822457658785832) (lf 5167751181) (lf 5167751181)) (node (lf 16174686353) (lf 141297579884570) (lf 16174686353) (lf 16174686353)) (node (lf 118761685827734) (lf 93466675986444) (lf 118761685827734) (lf 118761685827734)) (node (lf 3195173) (lf 891802893958037540) (lf 3195173) (lf 3195173))) (node (node (lf 118209782210711) (lf 8043699252721969889338) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685107373) (lf 10805493842) (lf 12685107373) (lf 12685107373)) (node (lf 14967070927) (lf 7453376396575170412558) (lf 14967070927) (lf 14967070927)) (node (lf 3539297) (lf 107760327475268) (lf 3539297) (lf 3539297))) (node (node (lf 86441664369572614550765582) (lf 9372081032898448162936) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 113812943986823) (lf 7305604282303086018568) (lf 113812943986823) (lf 113812943986823)) (node (lf 139104396091565) (lf 1062942977795899412) (lf 139104396091565) (lf 139104396091565)) (lf 9371720687753653223440)) (node (node (lf 1400875) (lf 10805526540) (lf 1400875) (lf 1400875)) (node (lf 1062970472097464516) (lf 78073244532748) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68727732084829) (lf 1062931983619686422) (lf 68727732084829) (lf 68727732084829)) (lf 7822257242551085383708))))) (node (node (node (node (node (lf 1204363) (lf 9297996768450533867548) (lf 1204363) (lf 1204363)) (node (lf 1342130966965370923) (lf 1157509776159227918) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 52232104534031) (lf 91262015406092) (lf 52232104534031) (lf 52232104534031)) (node (lf 68727329366077) (lf 7453223280784909303834) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 43433863553039) (lf 7896107275837910876200) (lf 43433863553039) (lf 43433863553039)) (node (lf 1482899) (lf 1157532867380150308) (lf 1482899) (lf 1482899)) (node (lf 8120901717) (lf 107759924707340) (lf 8120901717) (lf 8120901717)) (node (lf 3326247) (lf 909817292467552292) (lf 3326247) (lf 3326247))) (node (node (lf 7896026202252887867526) (lf 9371909862027747311674) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16980091053) (lf 141302814376040) (lf 16980091053) (lf 16980091053)) (node (lf 14967038111) (lf 891790799732785166) (lf 14967038111) (lf 14967038111)) (node (lf 3309923) (lf 107760327753796) (lf 3309923) (lf 3309923))) (node (node (lf 122608365592727) (lf 141300800765985) (lf 122608365592727) (lf 122608365592727)) (node (lf 113263121064070) (lf 693629117324804104) (lf 113263121064070) (lf 113263121064070)) (node (lf 131957301805228) (lf 909834881834975252) (lf 131957301805228) (lf 131957301805228)) (lf 8043618164838932889616))) (node (node (node (lf 10134610055) (lf 7379454321087469649950) (lf 10134610055) (lf 10134610055)) (node (lf 97318390292645) (lf 88520216494094) (lf 97318390292645) (lf 97318390292645)) (node (lf 7583965257) (lf 909809593067159564) (lf 7583965257) (lf 7583965257)) (node (lf 2105473) (lf 882790197547794458) (lf 2105473) (lf 2105473))) (node (node (lf 9346855575561) (lf 7527055302971760164908) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104730989123407757334) (lf 1157554857747251238) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 52232909840411) (lf 8187953164) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391797) (lf 765703204037279782) (lf 3391797) (lf 3391797))) (node (node (lf 50029859676187) (lf 9150512912042392404040) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819292319) (lf 882780298318807048) (lf 12819292319) (lf 12819292319)) (node (lf 1810641) (lf 891795194289242132) (lf 1810641) (lf 1810641)) (node (lf 3211639) (lf 111058862653514) (lf 3211639) (lf 3211639))) (node (node (lf 3020234789) (lf 765700456466169864) (lf 3020234789) (lf 3020234789)) (node (lf 128107132035269) (lf 747672312853348360) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175177961) (lf 111058593857556) (lf 16175177961) (lf 16175177961)) (lf 7895963151853741735960))) (node (node (node (lf 110510650499207) (lf 8855274911780210950174) (lf 110510650499207) (lf 110510650499207)) (node (lf 11879702699) (lf 10805198868) (lf 11879702699) (lf 11879702699)) (node (lf 185823505580115) (lf 765702099425329164) (lf 185823505580115) (lf 185823505580115)) (node (lf 3514795) (lf 84670583570458) (lf 3514795) (lf 3514795))) (node (node (lf 10403111059) (lf 8043618184630142189620) (lf 10403111059) (lf 10403111059)) (node (lf 12416639129) (lf 141298653675562) (lf 12416639129) (lf 12416639129)) (node (lf 8389369947) (lf 78073110364174) (lf 8389369947) (lf 8389369947)) (node (lf 3424585) (lf 8560172049193664806954) (lf 3424585) (lf 3424585))) (node (node (lf 8043618171440365453450) (lf 9372026965513663807564) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564833) (lf 8707502788712033533960) (lf 1564833) (lf 1564833)) (node (lf 1621361844068098088) (lf 84670314397716) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3441021)) (node (node (lf 100067236438150) (lf 88520215609356) (lf 100067236438150) (lf 100067236438150)) (node (lf 120410416455883) (lf 891787500929466376) (lf 120410416455883) (lf 120410416455883)) (node (lf 1684415537923153974) (lf 7453178242589612261398) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 7526983236581629083676))) (node (node (node (lf 11476885643) (lf 9298239963929923944478) (lf 11476885643) (lf 11476885643)) (node (lf 7583703081) (lf 141297311465494) (lf 7583703081) (lf 7583703081)) (node (lf 65426915254343) (lf 91267250044940) (lf 65426915254343) (lf 65426915254343)) (node (lf 3490073) (lf 765702104525652004) (lf 3490073) (lf 3490073))) (node (node (lf 1252047979033067543) (lf 9298122883533751631926) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12550758555) (lf 141300532723782) (lf 12550758555) (lf 12550758555)) (node (lf 9298154428528259072156) (lf 738668411999256590) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3277139) (lf 1062942978735964202) (lf 3277139) (lf 3277139))) (node (node (lf 17044242358287) (lf 9298276023513268551766) (lf 17044242358287) (lf 17044242358287)) (node (lf 116561924391109) (lf 74774709698568) (lf 116561924391109) (lf 116561924391109)) (node (lf 8255266859) (lf 909818389160312852) (lf 8255266859) (lf 8255266859)) (lf 8043483056850111528976)) (node (node (lf 128104984289445) (lf 141300398063628) (lf 128104984289445) (lf 128104984289445)) (node (lf 100344827939109294114947084) (lf 74774978936840) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727732002907) (lf 7453250300183650320406) (lf 68727732002907) (lf 68727732002907)) (lf 7527055294175667142684)))) (node (node (node (node (lf 303113) (lf 9371864809538799108124) (lf 303113) (lf 303113)) (node (lf 837765199746654346) (lf 1157516373229092878) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14027448523) (lf 111055640625164) (lf 14027448523) (lf 14027448523)) (node (lf 140754468831420) (lf 7231871359099246788634) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 96217938911371) (lf 8855364989270316662824) (lf 96217938911371) (lf 96217938911371)) (node (lf 102266796671122) (lf 1157552658589745188) (lf 102266796671122) (lf 102266796671122)) (node (lf 14564384981) (lf 108857154650124) (lf 14564384981) (lf 14564384981)) (node (lf 3522857) (lf 1062939679261343780) (lf 3522857) (lf 3522857))) (node (node (lf 13745439023113) (lf 9371927876426256826426) (lf 13745439023113) (lf 13745439023113)) (node (lf 8523341883) (lf 129753177604204) (lf 8523341883) (lf 8523341883)) (node (lf 778333) (lf 1044913185855520782) (lf 778333) (lf 778333)) (node (lf 3309929) (lf 909835984165224518) (lf 3309929) (lf 3309929))) (node (node (lf 8191210140627843104910) (lf 10805583994) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 57729259987013) (lf 7231862342004387381256) (lf 57729259987013) (lf 57729259987013)) (node (lf 17114734767) (lf 107759924707348) (lf 17114734767) (lf 17114734767)) (lf 9371864802941729341456))) (node (node (node (lf 13355901063) (lf 6862972508620426952734) (lf 13355901063) (lf 13355901063)) (node (lf 130304812884139) (lf 88521021014036) (lf 130304812884139) (lf 130304812884139)) (node (lf 14027448521) (lf 738675003700232204) (lf 14027448521) (lf 14027448521)) (node (lf 1056881) (lf 891797396399898650) (lf 1056881) (lf 1056881))) (node (node (lf 26939175837705) (lf 7527172396562072010796) (lf 26939175837705) (lf 26939175837705)) (node (lf 12819292311) (lf 141298385240102) (lf 12819292311) (lf 12819292311)) (node (lf 67626072694811) (lf 8188248076) (lf 67626072694811) (lf 67626072694811)) (node (lf 3375425) (lf 882796794349125670) (lf 3375425) (lf 3375425))) (node (node (lf 1270064576834273307) (lf 9371900862525073948744) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 17114325151) (lf 1044909887320064008) (lf 17114325151) (lf 17114325151)) (node (lf 2105561) (lf 82471291109396) (lf 2105561) (lf 2105561)) (node (lf 3408249) (lf 129750560325740) (lf 3408249) (lf 3408249))) (node (node (lf 12080971941) (lf 891801246032773128) (lf 12080971941) (lf 12080971941)) (node (lf 128106595131529) (lf 765686708946944008) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727597867093) (lf 7785299988) (lf 68727597867093) (lf 68727597867093)) (lf 9371864807339775852568))) (node (node (node (lf 92919001391241) (lf 8043681222930297585694) (lf 92919001391241) (lf 92919001391241)) (node (lf 11745452199) (lf 17247928340) (lf 11745452199) (lf 11745452199)) (node (lf 46734814781461) (lf 90165456699404) (lf 46734814781461) (lf 46734814781461)) (node (lf 3408145) (lf 7305658340891777351716) (lf 3408145) (lf 3408145))) (node (node (lf 29139004497941) (lf 9372026952319524274228) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622837) (lf 1157552660737228868) (lf 16711622837) (lf 16711622837)) (node (lf 8389369933) (lf 675618017350172686) (lf 8389369933) (lf 8389369933)) (node (lf 3195211) (lf 7453376411968333201450) (lf 3195211) (lf 3195211))) (node (node (lf 33537051025429) (lf 9150666037728258162766) (lf 33537051025429) (lf 33537051025429)) (node (lf 1515697) (lf 675614712372822024) (lf 1515697) (lf 1515697)) (node (lf 136905372803241) (lf 882795691481792532) (lf 136905372803241) (lf 136905372803241)) (lf 3359103)) (node (node (lf 57727112241161) (lf 88520752545804) (lf 57727112241161) (lf 57727112241161)) (node (lf 119860593524939) (lf 909801899304763400) (lf 119860593524939) (lf 119860593524939)) (node (lf 66528440393833) (lf 693636813906198550) (lf 66528440393833) (lf 66528440393833)) (lf 8043492070646436053020))) (node (node (node (lf 1946296333) (lf 7379517376979811090472) (lf 1946296333) (lf 1946296333)) (node (lf 11879702673) (lf 1157518573057687578) (lf 11879702673) (lf 11879702673)) (node (lf 65427317907527) (lf 891806189405683724) (lf 65427317907527) (lf 65427317907527)) (node (lf 3293467) (lf 882795692421578788) (lf 3293467) (lf 3293467))) (node (node (lf 118207768879251) (lf 9372062982216054931510) (lf 118207768879251) (lf 118207768879251)) (node (lf 8389107771) (lf 1157554860163170378) (lf 8389107771) (lf 8389107771)) (node (lf 6376087583) (lf 7453250295785603809294) (lf 6376087583) (lf 6376087583)) (node (lf 3318163) (lf 891820486278299716) (lf 3318163) (lf 3318163))) (node (node (lf 52228882915343) (lf 9372026973210245202010) (lf 52228882915343) (lf 52228882915343)) (node (lf 1630279) (lf 6124994647185017716744) (lf 1630279) (lf 1630279)) (node (lf 68727060930605) (lf 91267250044948) (lf 68727060930605) (lf 68727060930605)) (lf 7526983229984559317008)) (node (node (lf 128105521160329) (lf 10805198860) (lf 128105521160329) (lf 128105521160329)) (node (lf 121509793849541) (lf 747675606019325964) (lf 121509793849541) (lf 121509793849541)) (node (lf 69827243630651) (lf 882787998121885718) (lf 69827243630651) (lf 69827243630651)) (lf 6862999529118679597084)))) (node (node (node (node (lf 565261) (lf 8855419025868775440412) (lf 565261) (lf 565261)) (node (lf 102266259726474) (lf 78070828769294) (lf 102266259726474) (lf 102266259726474)) (node (lf 14966972619) (lf 7784792076) (lf 14966972619) (lf 14966972619)) (node (lf 69827243728991) (lf 747682208457998362) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 113811198697607) (lf 8855419032465845207080) (lf 113811198697607) (lf 113811198697607)) (node (lf 93091568025198314593222676) (lf 765703206922960934) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14564368585) (lf 111056177938444) (lf 14564368585) (lf 14564368585)) (node (lf 3260715) (lf 1062939679798427684) (lf 3260715) (lf 3260715))) (node (node (lf 84628054252200188107194376) (lf 9298276008120105762874) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4228243487) (lf 17247977590) (lf 4228243487) (lf 4228243487)) (node (lf 1056849) (lf 78073513525262) (lf 1056849) (lf 1056849)) (node (lf 3408241) (lf 108859839103046) (lf 3408241) (lf 3408241))) (node (node (lf 270365) (lf 1157503178686709768) (lf 270365) (lf 270365)) (node (lf 57729259970569) (lf 738665113598590984) (lf 57729259970569) (lf 57729259970569)) (node (lf 17047617710) (lf 108857154650132) (lf 17047617710) (lf 17047617710)) (lf 5829873772398985314328))) (node (node (node (lf 1677860873) (lf 6863008537417445982238) (lf 1677860873) (lf 1677860873)) (node (lf 8707709976289488486564) (lf 93461307203604) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16174948557) (lf 891797393312530444) (lf 16174948557) (lf 16174948557)) (node (lf 2105585) (lf 84670180638746) (lf 2105585) (lf 2105585))) (node (node (lf 82209907429036952849072136) (lf 8855419034664868462636) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825655833) (lf 1157536166317735978) (lf 3825655833) (lf 3825655833)) (node (lf 122060556427466) (lf 747675606019375118) (lf 122060556427466) (lf 122060556427466)) (node (lf 3506497) (lf 891803993872318502) (lf 3506497) (lf 3506497))) (node (node (lf 120407194820755) (lf 8855419050058031251528) (lf 120407194820755) (lf 120407194820755)) (node (lf 516145) (lf 74774978068488) (lf 516145) (lf 516145)) (node (lf 9445732885817342951584) (lf 765696601867108372) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3506553)) (node (node (lf 161631833489447) (lf 1157552656710696968) (lf 161631833489447) (lf 161631833489447)) (node (lf 8560262142083443769480) (lf 765686711631298568) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1675407239156768820) (lf 129750157590548) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 9372026936926361485336))) (node (node (node (lf 756688309946753158) (lf 8043708244528061857822) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 11745419407) (lf 1157509776696098838) (lf 11745419407) (lf 11745419407)) (node (lf 102762974726248130400518164) (lf 90168141053964) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3522833) (lf 747687706284572708) (lf 3522833) (lf 3522833))) (node (node (lf 46732801187861) (lf 7896107283534492270646) (lf 46732801187861) (lf 46732801187861)) (node (lf 1531963) (lf 141300398506052) (lf 1531963) (lf 1531963)) (node (lf 14832853197) (lf 693632415725469710) (lf 14832853197) (lf 14832853197)) (node (lf 3342667) (lf 891806192627138602) (lf 3342667) (lf 3342667))) (node (node (lf 85837127663781805736280084) (lf 9372026969911710318676) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 2105521) (lf 765686706262409224) (lf 2105521) (lf 2105521)) (node (lf 136355549880488) (lf 1044925280483049492) (lf 136355549880488) (lf 136355549880488)) (lf 3506559)) (node (node (lf 101716168335525) (lf 90170758299660) (lf 101716168335525) (lf 101716168335525)) (node (lf 119860593516682) (lf 1062924286098554888) (lf 119860593516682) (lf 119860593516682)) (node (lf 113643749955257345633878072) (lf 7305649325995941199894) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 9371657643955939688476))) (node (node (node (lf 42334217707533) (lf 7379535391378320605224) (lf 42334217707533) (lf 42334217707533)) (node (lf 16174686381) (lf 141297579606042) (lf 16174686381) (lf 16174686381)) (node (lf 122060287959238) (lf 1062942977795899404) (lf 122060287959238) (lf 122060287959238)) (node (lf 3408159) (lf 882795695105933348) (lf 3408159) (lf 3408159))) (node (node (lf 118209782161559) (lf 9150485882748046737466) (lf 118209782161559) (lf 118209782161559)) (node (lf 8389107757) (lf 141302814277714) (lf 8389107757) (lf 8389107757)) (node (lf 6375989279) (lf 882783597793673230) (lf 6375989279) (lf 6375989279)) (node (lf 3473761) (lf 909834885056249924) (lf 3473761) (lf 3473761))) (node (node (lf 86440483642843358226989070) (lf 9298276037806919712880) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 179226167279687) (lf 675614718815289352) (lf 179226167279687) (lf 179226167279687)) (node (lf 13429734148749316948012) (lf 891806189405683732) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 6420241635954756255760)) (node (node (lf 8560118005452542083208) (lf 10805477388) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 990906280989769924) (lf 909805195020582924) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 13946306040904549089338) (lf 909809596288811030) (lf 13946306040904549089338) (lf 13946306040904549089338)) (lf 7379535384781250838556)))) (node (node (node (node (lf 9597689991) (lf 9372026939125384740892) (lf 9597689991) (lf 9597689991)) (node (lf 59926403964941) (lf 1157552657113350158) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436465225) (lf 747680004065902604) (lf 5436465225) (lf 5436465225)) (node (lf 14093889002893577273406) (lf 882790194863439898) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 7600842271574581174410) (lf 9372026945722454507560) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1499191) (lf 1157533967026012198) (lf 1499191) (lf 1499191)) (node (lf 14564270233) (lf 127550328815628) (lf 14564270233) (lf 14564270233)) (node (lf 3457325) (lf 90168141725732) (lf 3457325) (lf 3457325))) (node (node (lf 7969822190145161576584) (lf 9150503904843137646664) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819325103) (lf 693629111150673928) (lf 12819325103) (lf 12819325103)) (node (lf 1827025) (lf 738672804676943892) (lf 1827025) (lf 1827025)) (node (lf 3539313) (lf 108859839397958) (lf 3539313) (lf 3539313))) (node (node (lf 1319069) (lf 738678858701897736) (lf 1319069) (lf 1319069)) (node (lf 119310502125765) (lf 7305658325498614562824) (lf 119310502125765) (lf 119310502125765)) (node (lf 1974385) (lf 111056177938452) (lf 1974385) (lf 1974385)) (lf 6862900447727854010392))) (node (node (node (lf 40133852274697) (lf 7527109338470707314718) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941189349415) (lf 141300398063636) (lf 26941189349415) (lf 26941189349415)) (node (lf 16174948497) (lf 84670180179980) (lf 16174948497) (lf 16174948497)) (node (lf 3350935) (lf 1044919783864991770) (lf 3350935) (lf 3350935))) (node (node (lf 936836693155233928) (lf 8043618181331607306286) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 8120639529) (lf 1157554858015686698) (lf 8120639529) (lf 8120639529)) (node (lf 120960977551514) (lf 909805195020632078) (lf 120960977551514) (lf 120960977551514)) (node (lf 3227975) (lf 1062940778772971558) (lf 3227975) (lf 3227975))) (node (node (lf 6862900449933387776138) (lf 9298276015816687157320) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 96718788214909369626001440) (lf 7231763262812585050120) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 66528037642281) (lf 84667898478612) (lf 66528037642281) (lf 66528037642281)) (lf 3244411)) (node (node (lf 819750800968704134) (lf 88519813808136) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 12175328519692063703115) (lf 7453376393276635529224) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 69827109511223) (lf 8188248084) (lf 69827109511223) (lf 69827109511223)) (lf 6420178592157042720796))) (node (node (node (lf 900812294652559497) (lf 8855419026968287068190) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 3288719377) (lf 141297311170582) (lf 3288719377) (lf 3288719377)) (node (lf 14497259716) (lf 909818389160312844) (lf 14497259716) (lf 14497259716)) (node (lf 3326231) (lf 765702102109732900) (lf 3326231) (lf 3326231))) (node (node (lf 47830836387863) (lf 7896161326730020814902) (lf 47830836387863) (lf 47830836387863)) (node (lf 11585104751533025091626) (lf 1062958374515998790) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 16980353237) (lf 7231862345302922264590) (lf 16980353237) (lf 16980353237)) (node (lf 3359055) (lf 909820591405088810) (lf 3359055) (lf 3359055))) (node (node (lf 990895282853224602) (lf 9371927891819419615318) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 46734412161093) (lf 74772293779464) (lf 46734412161093) (lf 46734412161093)) (node (lf 8255283307) (lf 90168141053972) (lf 8255283307) (lf 8255283307)) (lf 6420169578360718196752)) (node (node (lf 101716168335497) (lf 93461307203596) (lf 101716168335497) (lf 101716168335497)) (node (lf 42336231399437) (lf 1044909888126124040) (lf 42336231399437) (lf 42336231399437)) (node (lf 1153058409375531192) (lf 738672810448420886) (lf 1153058409375531192) (lf 1153058409375531192)) (lf 8043555121041219354652))) (node (node (node (lf 42334217805837) (lf 9297996775047603634216) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550856885) (lf 141297579900954) (lf 12550856885) (lf 12550856885)) (node (lf 999917878962077846) (lf 909834881834975244) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3211559) (lf 891802894092255268) (lf 3211559) (lf 3211559))) (node (node (lf 118209782145159) (lf 8043708259921224646714) (lf 118209782145159) (lf 118209782145159)) (node (lf 12685058221) (lf 17247944786) (lf 12685058221) (lf 12685058221)) (node (lf 17114587355) (lf 891790797048430606) (lf 17114587355) (lf 17114587355)) (node (lf 3162467) (lf 1044942873877610564) (lf 3162467) (lf 3162467))) (node (node (lf 87421577519247) (lf 88519813898248) (lf 87421577519247) (lf 87421577519247)) (node (lf 118210990497927) (lf 693629114908885000) (lf 118210990497927) (lf 118210990497927)) (node (lf 132507057627309) (lf 93466273333268) (lf 132507057627309) (lf 132507057627309)) (lf 7527055287578597376016)) (node (node (lf 32438747504683) (lf 17247977484) (lf 32438747504683) (lf 32438747504683)) (node (lf 1062970472298815684) (lf 78073512968204) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 68727732084797) (lf 6125057707475405668378) (lf 68727732084797) (lf 68727732084797)) (lf 7896044218846057807900))))) (node (node (node (node (node (lf 9799024774) (lf 9371783744745506291740) (lf 9799024774) (lf 9799024774)) (node (lf 102816082665643) (lf 738678859104550926) (lf 102816082665643) (lf 102816082665643)) (node (lf 52232104501263) (lf 93461307097100) (lf 52232104501263) (lf 52232104501263)) (node (lf 114852675792889672658288700) (lf 738675006787321882) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 43433863667727) (lf 8043681228427855724584) (lf 43433863667727) (lf 43433863667727)) (node (lf 1532087) (lf 891802896977936420) (lf 1532087) (lf 1532087)) (node (lf 8120901705) (lf 107760058925068) (lf 8120901705) (lf 8120901705)) (node (lf 3424553) (lf 909817292601770020) (lf 3424553) (lf 3424553))) (node (node (lf 7896026205551489900678) (lf 8855419042361449857082) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4228341815) (lf 141302814392424) (lf 4228341815) (lf 4228341815)) (node (lf 17114587343) (lf 909805195557945358) (lf 17114587343) (lf 17114587343)) (node (lf 3342691) (lf 107760327770180) (lf 3342691) (lf 3342691))) (node (node (lf 7010483411371519295630) (lf 141302814277665) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 117661167575174) (lf 693629117593239560) (lf 117661167575174) (lf 117661167575174)) (node (lf 138554371571884) (lf 107757643005972) (lf 138554371571884) (lf 138554371571884)) (lf 9150485859658302554128))) (node (node (node (lf 11208351879) (lf 8043537107742221467678) (lf 11208351879) (lf 11208351879)) (node (lf 130304007577771) (lf 141296774627342) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436416017) (lf 82468875190284) (lf 5436416017) (lf 5436416017)) (node (lf 1056895) (lf 7453376403172240179226) (lf 1056895) (lf 1056895))) (node (node (lf 26939175854093) (lf 7895990184446622285868) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416639127) (lf 141298385190950) (lf 12416639127) (lf 12416639127)) (node (lf 67626341195803) (lf 129750291808268) (lf 67626341195803) (lf 67626341195803)) (node (lf 3424567) (lf 7305793449980110340134) (lf 3424567) (lf 3424567))) (node (node (lf 50031738724379) (lf 7896161336625625464904) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325175) (lf 891787497707765768) (lf 17114325175) (lf 17114325175)) (node (lf 2105565) (lf 909809593067159572) (lf 2105565) (lf 2105565)) (node (lf 3252619) (lf 1062977062656868434) (lf 3252619) (lf 3252619))) (node (node (lf 1315079681447624741) (lf 765686712101060616) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 114912455598217) (lf 7231889363602151653384) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175177905) (lf 111058862293012) (lf 16175177905) (lf 16175177905)) (lf 7895981166252251250712))) (node (node (node (lf 92919001325703) (lf 9150422816960100646942) (lf 92919001325703) (lf 92919001325703)) (node (lf 11879702695) (lf 17247649812) (lf 11879702695) (lf 11879702695)) (node (lf 185823505596499) (lf 882795691481792524) (lf 185823505596499) (lf 185823505596499)) (node (lf 3547567) (lf 84670583586842) (lf 3547567) (lf 3547567))) (node (node (lf 1237139) (lf 7527172400960118521908) (lf 1237139) (lf 1237139)) (node (lf 16711622839) (lf 1157533969039278148) (lf 16711622839) (lf 16711622839)) (node (lf 6241869853) (lf 78073244581902) (lf 6241869853) (lf 6241869853)) (node (lf 3457353) (lf 882798993238163498) (lf 3457353) (lf 3457353))) (node (node (lf 8043618172539877081226) (lf 9298276018015710412876) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 2105535) (lf 639585921662042120) (lf 2105535) (lf 2105535)) (node (lf 1621357445551554600) (lf 84670582833172) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3473789)) (node (node (lf 1384489) (lf 141296773742604) (lf 1384489) (lf 1384489)) (node (lf 113813212455051) (lf 891787501197901832) (lf 113813212455051) (lf 113813212455051)) (node (lf 1684412239320891446) (lf 693636811490279446) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 7600770212876601507868))) (node (node (node (lf 13624369291) (lf 9372026940224896368670) (lf 13624369291) (lf 13624369291)) (node (lf 7583703057) (lf 88520753365014) (lf 7583703057) (lf 7583703057)) (node (lf 65426781003847) (lf 91267384262668) (lf 65426781003847) (lf 65426781003847)) (node (lf 3522841) (lf 765702104794087460) (lf 3522841) (lf 3522841))) (node (node (lf 1252047979033116695) (lf 9150666024534118629430) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 855787295844155546) (lf 141300800831562) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6376087639) (lf 738668412133474318) (lf 6376087639) (lf 6376087639)) (node (lf 3293523) (lf 93466408157226) (lf 3293523) (lf 3293523))) (node (node (lf 34636696870935) (lf 9372081014206750490710) (lf 34636696870935) (lf 34636696870935)) (node (lf 13691846853) (lf 74774978134024) (lf 13691846853) (lf 13691846853)) (node (lf 7181262891) (lf 91264968343572) (lf 7181262891) (lf 7181262891)) (lf 9371648630159615164432)) (node (node (lf 101716168319113) (lf 108862456250380) (lf 101716168319113) (lf 101716168319113)) (node (lf 100344827939109294114897932) (lf 78066667864076) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727732002875) (lf 765694407810039830) (lf 68727732002875) (lf 68727732002875)) (lf 7600842270470639566876)))) (node (node (node (node (lf 565257) (lf 8043708243428550230044) (lf 565257) (lf 565257)) (node (lf 102266259734699) (lf 765700456868823054) (lf 102266259734699) (lf 102266259734699)) (node (lf 14027448519) (lf 5503090700) (lf 14027448519) (lf 14027448519)) (node (lf 140754468700348) (lf 7305658335394219212826) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 113810124955787) (lf 9150512894450206359592) (lf 113810124955787) (lf 113810124955787)) (node (lf 1482805) (lf 1157554857613033508) (lf 1482805) (lf 1482805)) (node (lf 14564384969) (lf 108859436351500) (lf 14564384969) (lf 14564384969)) (node (lf 3162411) (lf 90167738777636) (lf 3162411) (lf 3162411))) (node (node (lf 84626873552489231146975240) (lf 9150666026733141884986) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 4228309039) (lf 141303082860652) (lf 4228309039) (lf 4228309039)) (node (lf 778329) (lf 1062927584633438222) (lf 778329) (lf 778329)) (node (lf 3178861) (lf 909835984567877702) (lf 3178861) (lf 3178861))) (node (node (lf 8191210140627843072142) (lf 88519812939784) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 40136939708425) (lf 7453223270889304653832) (lf 40136939708425) (lf 40136939708425)) (node (lf 16174932143) (lf 107760058925076) (lf 16174932143) (lf 16174932143)) (lf 7896134284241535614992))) (node (node (node (lf 13356032135) (lf 7895990176750040891422) (lf 13356032135) (lf 13356032135)) (node (lf 130304007577765) (lf 90170758299668) (lf 130304007577765) (lf 130304007577765)) (node (lf 16174948559) (lf 747682203089190924) (lf 16174948559) (lf 16174948559)) (node (lf 2105599) (lf 891797396534116378) (lf 2105599) (lf 2105599))) (node (node (lf 44531361882121) (lf 9150503889449974857772) (lf 44531361882121) (lf 44531361882121)) (node (lf 12282290327) (lf 1157532867782803498) (lf 12282290327) (lf 12282290327)) (node (lf 67626072629275) (lf 675618010907705358) (lf 67626072629275) (lf 67626072629275)) (node (lf 3408193) (lf 882796794617561126) (lf 3408193) (lf 3408193))) (node (node (lf 1270064576834289691) (lf 8855401035659521736776) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 9371806279240076607646) (lf 1062924286097981448) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1777825) (lf 82471559544852) (lf 1777825) (lf 1777825)) (lf 3424633)) (node (node (lf 12081004709) (lf 1157533965012746248) (lf 12081004709) (lf 12081004709)) (node (lf 128107668906121) (lf 8560054936911655288840) (lf 128107668906121) (lf 128107668906121)) (node (lf 68727597867061) (lf 7919517716) (lf 68727597867061) (lf 68727597867061)) (lf 7896161310237346398232))) (node (node (node (lf 110511187435657) (lf 9150485867354883948574) (lf 110511187435657) (lf 110511187435657)) (node (lf 12819226795) (lf 10805493780) (lf 12819226795) (lf 12819226795)) (node (lf 64327135158293) (lf 1044925280483049484) (lf 64327135158293) (lf 64327135158293)) (node (lf 3440913) (lf 747687703600218148) (lf 3440913) (lf 3440913))) (node (node (lf 46731190542357) (lf 9372080995515052818484) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416524441) (lf 1157554859760517188) (lf 12416524441) (lf 12416524441)) (node (lf 6241755165) (lf 6051225688587089690638) (lf 6241755165) (lf 6241755165)) (node (lf 3244363) (lf 891806190211219498) (lf 3244363) (lf 3244363))) (node (node (lf 51129237069845) (lf 9372026966613175435342) (lf 51129237069845) (lf 51129237069845)) (node (lf 1515681) (lf 693629111150739464) (lf 1515681) (lf 1515681)) (node (lf 132506789159081) (lf 891802890870751252) (lf 132506789159081) (lf 132506789159081)) (lf 3383707)) (node (node (lf 57727112224777) (lf 141297310679052) (lf 57727112224777) (lf 57727112224777)) (node (lf 981897982156300426) (lf 909801899438981128) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 66528306077753) (lf 693636814174634006) (lf 66528306077753) (lf 66528306077753)) (lf 8855148809891132719132))) (node (node (node (lf 3020038157) (lf 7896026211044618059816) (lf 3020038157) (lf 3020038157)) (node (lf 16174686383) (lf 1157532866709061658) (lf 16174686383) (lf 16174686383)) (node (lf 65426780905495) (lf 909820588183601164) (lf 65426780905495) (lf 65426780905495)) (node (lf 3391773) (lf 8707745998485074772004) (lf 3391773) (lf 3391773))) (node (node (lf 100615985504407) (lf 9372080996614564446262) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094074909) (lf 141300801110090) (lf 4094074909) (lf 4094074909)) (node (lf 8523604055) (lf 765690007481827342) (lf 8523604055) (lf 8523604055)) (node (lf 3375457) (lf 909834882371895364) (lf 3375457) (lf 3375457))) (node (node (lf 52231030431771) (lf 9298276025712291807322) (lf 52231030431771) (lf 52231030431771)) (node (lf 1468220762757857351) (lf 7305586267904576503816) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 62129722466349) (lf 91267384262676) (lf 62129722466349) (lf 62129722466349)) (lf 7895918111459421437968)) (node (node (lf 6789194545579406164104) (lf 17247649804) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 130305886871749) (lf 765690004797243404) (lf 130305886871749) (lf 130305886871749)) (node (lf 69827243499579) (lf 882787998256103446) (lf 69827243499579) (lf 69827243499579)) (lf 6863008536317934354460)))) (node (node (node (node (lf 303125) (lf 9150566931048665137180) (lf 303125) (lf 303125)) (node (lf 1417261) (lf 88520216166414) (lf 1417261) (lf 1417261)) (node (lf 13893197967) (lf 7919009804) (lf 13893197967) (lf 13893197967)) (node (lf 69827243728959) (lf 765696606833295386) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 6420178585566483398790) (lf 9150566937645734903848) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12416622757) (lf 1157518573862993958) (lf 12416622757) (lf 12416622757)) (node (lf 16711885013) (lf 111058459639820) (lf 16711885013) (lf 16711885013)) (node (lf 3309867) (lf 1062939679932645412) (lf 3309867) (lf 3309867))) (node (node (lf 119307280507017) (lf 9372062984415078187066) (lf 119307280507017) (lf 119307280507017)) (node (lf 8523341871) (lf 639585914816921608) (lf 8523341871) (lf 8523341871)) (node (lf 106390194915959185433296928) (lf 1044913186795225102) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3457393) (lf 1062958371898753094) (lf 3457393) (lf 3457393))) (node (node (lf 270361) (lf 88519813005320) (lf 270361) (lf 270361)) (node (lf 99135754527527676485877768) (lf 738665113867026440) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16107815086) (lf 1062958370958917652) (lf 16107815086) (lf 16107815086)) (lf 6862891440528599253016))) (node (node (node (lf 4899151881) (lf 7896026205547059920926) (lf 4899151881) (lf 4899151881)) (node (lf 1062952877965025450) (lf 93469293232148) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 14027432081) (lf 909811792090447884) (lf 14027432081) (lf 14027432081)) (node (lf 3219847) (lf 84670314856474) (lf 3219847) (lf 3219847))) (node (node (lf 82209907429036952849055752) (lf 9298140892434703007788) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8120639543) (lf 93469293559850) (lf 8120639543) (lf 8120639543)) (node (lf 999920078253801626) (lf 765690004797292558) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3522881) (lf 8707773021182350671910) (lf 3522881) (lf 3522881))) (node (node (lf 102815008776331) (lf 9150566955237920948296) (lf 102815008776331) (lf 102815008776331)) (node (lf 499769) (lf 639585915219591176) (lf 499769) (lf 499769)) (node (lf 2900074) (lf 882790193923571732) (lf 2900074) (lf 2900074)) (lf 3539321)) (node (node (lf 161631833538599) (lf 1157554855733985288) (lf 161631833538599) (lf 161631833538599)) (node (lf 8560262142083443753096) (lf 882780299258789896) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1675405039931916340) (lf 129750291808276) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 9372080980121890029592))) (node (node (node (lf 900803498022609030) (lf 7896161313535881281566) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 12819226767) (lf 1157515274254319638) (lf 12819226767) (lf 12819226767)) (node (lf 120960776315076) (lf 765703198936973324) (lf 120960776315076) (lf 120960776315076)) (node (lf 3211543) (lf 7231889378995314442276) (lf 3211543) (lf 3211543))) (node (node (lf 5704687637) (lf 8855337975369133785142) (lf 5704687637) (lf 5704687637)) (node (lf 34638576050203) (lf 1157536168196784198) (lf 34638576050203) (lf 34638576050203)) (node (lf 16980353243) (lf 693632415859687438) (lf 16980353243) (lf 16980353243)) (node (lf 3391821) (lf 891806192895574058) (lf 3391821) (lf 3391821))) (node (node (lf 85837127663781805736280076) (lf 9372081013107238862932) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105505) (lf 882780298318872584) (lf 2105505) (lf 2105505)) (node (lf 131957033337000) (lf 1062939679260966932) (lf 131957033337000) (lf 131957033337000)) (lf 3539327)) (node (node (lf 92919941079177) (lf 141298250317836) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679437) (lf 74774575988744) (lf 1679437) (lf 1679437)) (node (lf 140754200363192) (lf 7453223278585886048278) (lf 140754200363192) (lf 140754200363192)) (lf 6862945485923151052828))) (node (node (node (lf 3020136461) (lf 8043618178033072422952) (lf 3020136461) (lf 3020136461)) (node (lf 11879653521) (lf 1157552657918656538) (lf 11879653521) (lf 11879653521)) (node (lf 999917878962077846) (lf 93466273333260) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3490079) (lf 7453376408669798318116) (lf 3490079) (lf 3490079))) (node (node (lf 100615985488019) (lf 9298059835337991585850) (lf 100615985488019) (lf 100615985488019)) (node (lf 8389107741) (lf 141303082745938) (lf 8389107741) (lf 8389107741)) (node (lf 8523603999) (lf 8560172033800502018062) (lf 8523603999) (lf 8523603999)) (node (lf 3490145) (lf 1062957271447388228) (lf 3490145) (lf 3490145))) (node (node (lf 86441664234464075638292494) (lf 9372063014101892137072) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 179226167328839) (lf 6051225685288554807304) (lf 179226167328839) (lf 179226167328839)) (node (lf 13429788191944845393964) (lf 909820588183601172) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 7600833256674315042832)) (node (node (lf 8560118009301034123400) (lf 17247928332) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1062963875027697860) (lf 78070828613644) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2072701) (lf 1062931982679949334) (lf 2072701) (lf 2072701)) (lf 7527109337371195686940)))) (node (node (node (node (lf 10134560903) (lf 9372080982320913285148) (lf 10134560903) (lf 10134560903)) (node (lf 59926403915789) (lf 141296774578190) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465169) (lf 765694402843820044) (lf 5436465169) (lf 5436465169)) (node (lf 14093889002893308837950) (lf 8560172040397571784730) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 7600842271574581174406) (lf 9298275998224501112872) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 65424767508519) (lf 91270270304294) (lf 65424767508519) (lf 65424767508519)) (node (lf 16711884953) (lf 129749620506636) (lf 16711884953) (lf 16711884953)) (node (lf 3506477) (lf 7231889380094826070054) (lf 3506477) (lf 3506477))) (node (node (lf 972878685320454280) (lf 9298077857433082495048) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819325087) (lf 738665108095467528) (lf 12819325087) (lf 12819325087)) (node (lf 2105567) (lf 747680004065902612) (lf 2105567) (lf 2105567)) (node (lf 3178869) (lf 111058862358602) (lf 3178869) (lf 3178869))) (node (node (lf 1319065) (lf 1157515273314795528) (lf 1319065) (lf 1319065)) (node (lf 128106595147973) (lf 747672310437429256) (lf 128106595147973) (lf 128106595147973)) (node (lf 13577380161132188794928) (lf 1044946171204288532) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 7895918115857467949080))) (node (node (node (lf 40134926016521) (lf 7600896314765679738910) (lf 40134926016521) (lf 40134926016521)) (node (lf 25841409253391) (lf 108862456250388) (lf 25841409253391) (lf 25841409253391)) (node (lf 1522266157846528083) (lf 84670314397708) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 3416479) (lf 1044919784133427226) (lf 3416479) (lf 3416479))) (node (node (lf 936845490254913678) (lf 9297996778346138517550) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 8120639513) (lf 141298653626410) (lf 8120639513) (lf 8120639513)) (node (lf 122060489179290) (lf 78070828662798) (lf 122060489179290) (lf 122060489179290)) (node (lf 3260743) (lf 91267384623142) (lf 3260743) (lf 3260743))) (node (node (lf 8043492070650799079562) (lf 9372062992111659581512) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564861) (lf 7305550239107557474312) (lf 1564861) (lf 1564861)) (node (lf 62129453998121) (lf 1044919782924828692) (lf 62129453998121) (lf 62129453998121)) (lf 3309947)) (node (node (lf 100067236446375) (lf 141296371941384) (lf 100067236446375) (lf 100067236446375)) (node (lf 1486246156383649867) (lf 891787498513547272) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 66528440148023) (lf 6051225692985136201750) (lf 66528440148023) (lf 66528440148023)) (lf 6641539521041959993372))) (node (node (node (lf 10403045515) (lf 9150566932148176764958) (lf 10403045515) (lf 10403045515)) (node (lf 3288702993) (lf 1044923634303172630) (lf 3288702993) (lf 3288702993)) (node (lf 14765695172) (lf 91264968343564) (lf 14765695172) (lf 14765695172)) (node (lf 3408153) (lf 8560054952304818077732) (lf 3408153) (lf 3408153))) (node (node (lf 47832447000599) (lf 9371900852629469298742) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685107371) (lf 1157554859894734918) (lf 12685107371) (lf 12685107371)) (node (lf 14832803997) (lf 7305649321597894688782) (lf 14832803997) (lf 14832803997)) (node (lf 3457359) (lf 1062942977796227114) (lf 3457359) (lf 3457359))) (node (node (lf 990895282853224602) (lf 9150666042126304673878) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 5704851525) (lf 1044909887320129544) (lf 5704851525) (lf 5704851525)) (node (lf 7315742795) (lf 765703198936973332) (lf 7315742795) (lf 7315742795)) (lf 6862891436130552741904)) (node (node (lf 128105521160359) (lf 93469293232140) (lf 128105521160359) (lf 128105521160359)) (node (lf 59928551710733) (lf 1044909888528777224) (lf 59928551710733) (lf 59928551710733)) (node (lf 69827377979499) (lf 747680009703178262) (lf 69827377979499) (lf 69827377979499)) (lf 9297933718055750565916))) (node (node (node (lf 1171471) (lf 7527172394363048755240) (lf 1171471) (lf 1171471)) (node (lf 12282405011) (lf 141297579933722) (lf 12282405011) (lf 12282405011)) (node (lf 122060220711062) (lf 107757643005964) (lf 122060220711062) (lf 122060220711062)) (node (lf 3227943) (lf 891802894360690724) (lf 3227943) (lf 3227943))) (node (node (lf 6715326495144419672198) (lf 8043735281518988918842) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12685058205) (lf 10805526610) (lf 12685058205) (lf 12685058205)) (node (lf 14967070879) (lf 8560181040999756775438) (lf 14967070879) (lf 14967070879)) (node (lf 3195235) (lf 1062957271984472132) (lf 3195235) (lf 3195235))) (node (node (lf 105014032031895) (lf 10805583884) (lf 105014032031895) (lf 105014032031895)) (node (lf 118211393151111) (lf 8559982879317617229832) (lf 118211393151111) (lf 118211393151111)) (node (lf 139104127393965) (lf 93466407550996) (lf 139104127393965) (lf 139104127393965)) (lf 7895990169053459496976)) (node (node (lf 10994736881380318609451) (lf 88520215658510) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 1695823) (lf 82464848642060) (lf 1695823) (lf 1695823)) (node (lf 68727732019293) (lf 6272631660065350516762) (lf 68727732019293) (lf 68727732019293)) (lf 8043618171436002656284))))))
set_option maxRecDepth 524288 in
private def p26078 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1044da480d8ad615c445c46a5875a0d9a14ac2950fbe18d431789450c62252c1a58355047222cc35282950fbe18d431789450c62252c1a58355047222cc2b68a8f0a620d5c06180bf00c20074003862f1ffa20343ef8635128a18c44a5834b06aa0a5411c88b30ada27cc525814b019229e2445c6470ca91eb601d89b48f1b03240ae46a58f1a40a47fe880c86df0dbc178cf3f0a6d0a560d187df0c6618bc4a48631129618d44a2852706ae0d541a8834b205e14e429d853d1242222c81b878d2072066481a8237035223241788161101a0a5479881f6852b0ae401980530f5a122c0668115052a1a9432f4fc18a6214b41aa835100963f0281dc02f03ed40d63178633129218d44a2902f0a76248429e888b206e1e343ef86311296149c1ab834b206940e63178633129218d44a2902f0a76248429e888b206e1e343ef86311296149c1ab834b0b5e23240d49035916640a481a50378a620d5c1aa8051018540d60b0880ca06318d43198554a05f40bc31786330c6a149c1ab834b02c220342aa862f2062232481787df0c62252c31a89450a620d5c1aa81a903d622cc06190290f1940ce31a863303b21552818c6330c5e2524318894b0b5e27dc81786350aaa07ac00489baa05f27c40088a488dfb1bf429b4f358a6e3cd41df47438cde1d0c32f502d8c861c5a815c35106960a6a814c56d00e227ca4d5c9af13560e344da50278baa0e6439986c78e321b1a812c027000d3e5e1aa83511f2d408e0d1829aa003191c34648df91be4002810c1eb0355407e296835706a2046c7ff80c7000d40760638f70a03703147b85019818e046a80bc067000d4056296852708c1404e296835706a2047a22cc36308b12b9e2578ae6a023099c21485a291db0bc430548df8c5e18cc476863111de14b429385ad11bd403e3a18740a01b2a3400b8a48a01706a414d50098c8e199a803c44d149940160d481f0a00729442e68a48951f2af44f98219151d4006526801113ed3ffe296835706a2046c00f811e9ffb149c1ab834b02c13fee34986e29ff303240034f8d8d0a3e341ba4ff786aa0d1c017802904b13fd601683889fe7017c0034ff1842e3cda3efc6350c62160209bc31f026e06322eec54d0bb90bd617a82ed05d21f7a17ac7db05ea20127f7c62b0902139c28b41438866050a7f6c62f0b293fae1a3851f03193fa60ce81609fcf03240a344df833a137c0b04fb78c663eda7f2c1b905653f8e134823682870d8c1d94141828600140a04fcf885a13ec7ec8fcf0a6a0f147f0c49506d516ae31a84390b553f7e4f189e506b13f761b184db07e93f6e31a85aa9fb3134c26a836a9faf0f1420d4fd58d5e0cf279bc5371e6e08027e9c23f03653f3e2168fcf0a693f167e2833c9fa306a40fc4fcf873a106a7e6c37b000d1cbe06481448def191c37d46418c821cba34dc7430d35191632286f70a2d3f2e17a8fc69f93146c20d4fc7899a15c411183e70d3e1b6e37c86da9f8b1ab43a6c74f0e99195e39d86569f873a4c2558e888d4b1d0c3524fc183ee00bc1da4fbf853206ba7dec12f1f771b8c334c7270cd13ee612482149f6f15442ee4fb584e20bf40d489d593ae27541ac4fb384e20bf40d48232952f067c7d6852d06b104660cf8118830f066c0c34a33946228cc1ac4a95952a2a5c1ac4fb18ac204bc101866b0e261a5251cc00b1aa128de51b8a3906b13d467a882029f5f15841014fad833e0472775c4031dd53eae0cd831f030d3ea636786e29f4f002c0048c169eff11a47bf83748d531d3c354461f8c4e187a7d2c7430cdd3e8e31685a11f430cf438b87190d653e7e37189738e4e1cf2391c39f07011b763a786dc8c77111437385b90c761c8a387c7390e1d2466005800918311a4611f8691040121ee7b181b290f31bfc29b46598d021c4c32c48758a4e147c06484b88be312b47c145e58c6218bc2f285e70bda17c44b945eb8c6a18cc43d88750a7621e22f2c6310c5e17ac48685e5123117ae2f585df12153e267c483729f3b1bb4360463d8d0a111c31e86e89f3708fc1024f998c6614b4293846108a624aa7cbc007003a07da7caca43002227aa7c2c6350c663e1234cc63d0d313e4e7a583729f2318f43424f8f8d0a0ddc7c6c63d0d85192639d86489f1718d431985530aaa0e2c0e3837303663e2636086ed0d053e1e31a86330a7e15044734f858a7e15044af4f8388ce3e061bb8f7f888e3df635d873b0dc11b3e39386ce91bf116c46f4f7b88963db27bccf3903fd3dde31a86311ec13dae31a86311ed53dd60a5812c9ee7118c2234f71803e001a7b7c6ed0dcd1c0e38185369edb14dc22287038e061b9638986e49ed708ac2c14f6988b60da27b3c39f0aa53d96568801513ed3d8e29b867d0e761bfa7b0c3ef0b013d7e1ef8f4e9eb30f7c7ac4f5d800e082c0d74f5b8e0614da7acc55f1e9d3cd679a86ce808b01140604f579e72080a7aac3d71e9d3d4e7a683c29ea31a5c369c6ed0da52a1654281cb15993d3e7a683c08d231a4431b867d03652a4600d8a909e9b18e43674f4b9e7a1b327a4c2a303693d1e0638f45804a001a7a1c01d000d3d0629b83771e7f1bfc79ec73b0d753cee29b8f3704091a4e39386928c7318e4380c7010a6d3ce629b8f378d263cd639387009e671cec33e4f318c6a18bc12685949e5f1094132853f0b41) (q (ReplayFast.packedGroup 6 0x18942988527127603b44aa85ad0c1615a41b483fd052a0d7456840f18ad214c4293835506960194033823707f2203414a40ef86ae0d44296901881db14b4293845a814f024431f86310c5e18d44bc863312ee03bc2d788cd01e203b43178635012218fc05480a712a903c631a862f01522554298835506ae030c3c886d70c6225e4268852d0a4e0d44078811f08c21ed41ad8363052a01cc21180f307cd03be31a862f012218fc05489550e8219bc318897905ee1344312860b0ad203bc05380f081e720344c881a900762272078c62f0c6a0d5c1a8852d023e1ed406688cd0a620d5406187911276010407481a900e222e2077c62f0c6a14c41aa835701861e44318897909a2065429389ab00e60a541fe836301db24ec31786350a620d541ab80c30f2214b41a8811f133200f43da40a98c5e18d4298835506ae030c3c887410dd619bc318897905ee13440ca863312ee189429385ad090a182c2b480a913561154039835b07fa0a52054c6350c5e14b41ab8351019e02a2074c62f0c6a14c41aa835701861e442968351132200f4054c11f0f69029e31786350a620d541ab80c30f22024431f86d70cde18c44bc82f709a20654293851f202a0d6c1b1829500e6108c0ab83e302420ee44fe84bb208d0246318862f0c6a25e417b81950c6625dc298852d0a4e0d5c1aa865f014e233404887b509160afc08981110066033c06189550f2200ec01e889d127640ac0d181a9117201c4230825f06b60d8c14a84231f8d0246296835706a2046c396862f0c6618d44bb86250a620d5c1aa80ed12c61204048879101864174026804f113a156c15e89f11492174c0a580a8812318bc319863512ee03b44b180a7119a03c404882bd01d22272048c62f0c6a029c46680ed12c61abc0ca86310c5e18d44bc82f70c4a03c419e86f101d23ffc1ab83510a5a047c0518059203e18bc319863512ee1204318897909a2065431285310a3e03bc43384f1062a145c4618423083e0a544a7904101220f1c1d0841a81df18d4317851f06ae03bc46f8307061e244c461808d026d03a61ab83510a5a047c0198fff0c5e18cc31a897709021bc4326863112f213440ca862500a624ec21385171fde02d4278896d00fe219c0748feb0272001a078c6350c5e098c12f825d113a22e44618fb30412407a076c62f0c6a1abc318897905ee065431989770c4a03c407680f501e6219c46f82b706220cf43178635014e233433a81950c6625dc298852d06ae0d541a8811f02ee0ae43c8804d017e41742ad807f149227c40a58174857318d4317826304be097444e88b911863ecc104800682ef18d4317804f00a61e44131889c814f1abc33a865f0c6218bc31a897905ee065431989770c4a14c41ab83550572415c3da81770a1e120424389631276410c07880f510ce237c188833d02f601fc05f87910ba218d4317852d06a20cd413180a7113a05ec029886701e23eb22e8c62f0c6a18cc4bb8177090e24ec24089630a1e197c82b87b505721abc33a863112f20bdc0ca8625139e03c407a886711be0c4419e817b04c602ac44e8053132105de31786350c6625dc32f90570f6a0ae431889790b5e0a3c396864d032a1894296835706a217442ea905b01aa047c7ff811b12aa00cc82c800702ee41743c8906120be02da830c6350c5e108c213829512760d8c820505f806618d4317835506960d1c131825f04ba227445c88c300a6082449d8233084e2c2c058807f04b14176026804f111105de1ab83510c5e18d431989770cbe415c3da852d20b6046c15c863112f216bc312872d0ba21abc33a82f7032a14c41aa814b0152258c07880f510ce237c1888175067a01fc053905c81531bc433a86310c5e18d44bc84d1032a18cc4bb86250a620d5c1aa85bf11be03bc43384f10a2e05dc03f80a920bb02fc3c850598c5e18cc31a905912ed416e31786330c6a25dc31889790b5e293282cc0ed01d6258c2df88dea0af0ae40ca848b019a044282aca770b9a29f2801d00314991a2638c86888cc31cc433050538a3e0d5c1a380c70192062a358c6b1067926ee4dd810d1499414631a8feca09f18d43198552a08b18d431785929407000c00086350c5e18cc28f835706aa0d441a3802d005200bc0c781f710ce41142a989631f9a03744a78083140541360cb8115016e412e33087310c9d41264b180df11bd411e257896ca08b18d4317853106ae0d541bf802306fa253c060893b0f2200f40418994a0870d5c1a8852d0235410631a862f0a62149c1ab835506960fd41e4806300ce0f1c4b680bf02be3fac4a78791103a219c0418125140940fe2348962a07b1be43325039871a2b4c2338acaa06f018c81249458a7e2512525c6350c5e09542ca49ab85ee0562476c5af11d922ce45989ab158e0e4456648898c6a18bc444853b1495222631a862f111224ea7e8c35506a23f423d6c53d0f5940d628b874f8cc21cc437946438c861942339c74f0ce518de31b86bb06e51c9639d87249617075c0d648b393560e5445948c995be2bdc2338b0a901b18d4318862f101a23244bc502f80d208da814c0c30f21292e2a0889c92932b4c1ed8af0911314f44444945807e26d2490c6330c6218bc4bd85bf12cd23262b788ba901b18d4317880c91670e3c56d40418c6a18cc2ad862f12ee1ed444e893b0a82) (ReplayFast.packedGroup 6 0x12646785b112ad011e318862f0c6625ec31282bf1282121c019804501b2065c08986650df21cd42e98041084a199c35c86cb072e1bec1ab85310a3e0d1c50e80470a2e0124203846d10d225444b380f9031a106c0338f70809318c4317852d0a3e13c423a8966808f0104318862f12821094019863312f6121c06c8197057e044c33386b90d960e641ad86250cca1be439a85d50a5a149c22886ae808b18c431783570a3e0d1c0c7886920861edc022864714c10116317863120861edc4a080330c6a18cc2ad81eb008e18c4317863312f60afc02086250a5a149c1a8834b0536233c0228455149a0d6c06986ae808f18bc31890430f6e147c1a38357031e21a43238a56808b18c4317851f068e0d5c0c788690526191c51540438c6218bc319897b008218941ab852d0a3e0d1c0228941084a14ec24380490046007c0c788690cea2b6c53086470f6e010c02387931146099c15e85a10e2e1c6439986790ba5191e318862f0a5a147c32346af88c2255a33cc46f0c7d01260248675808a413a024c62f0c6214c41aa835701821e4c020863312f601144a0853b143a26d405289f0808b18d4318862f008a1e4c82283ff06f6012433a8fec809341141bd80410c5e18c402287930852099c0cc863312f618941ab852d0a3e0d1c019801f009601240c788a30f6e21a429e82bd0916168438b87190cc6191c0894675847618d431985310a5a0ed42aa81bb0cea19e47c589a3014a276a33cc9af014a27a233aca131f162832337c6f90ca501161ab853106aa0112326c267085202ca323c0dd0c7f11f44b345d192ae033c0b0881e8903030c3c94459857a0afc45180530f6d1156212853b090e409a209c6350c6614c428f841b06f6154a1f1c94512810f1e10d8a8c814f18d431880a705290c3e02086310c5e15b4038881e85730e841b340df8c6218bc490896701be2992057c0af1036201c09487d4815f02bc4258125121905de4f88a77029629220aac23b0b3105263238678827318d43188582812318d431882950b12203404840e99f42168a057c1270246218a054c2db040502463178355069627cc11b80910ece01f43bd409180e601d43f040418c6a18bc2938357069601040b0881c808318bc31a853106ae0d541a8834b068e024406c80a901862a5c3c887b500820a540398991021a272a053c589101a27ca020c62f0c6618d44bb8355068e0d2c1a8809101b202a454b87b50a620d5c0618791014e18c44bc80af0b5a16bc4aa88cd1fba24ec020803d132201c480588b8815f18bc31a8355068e0d2c1a8809101b202a454b89bb0f6902a63178635006603a43da863112f2134417b80af0c6625dc24582bf019602a2079ca7307be274a054c195015102be053809101b218d431785270a3e0d5c1a381210316219c09284bb12d902a608a874302a9029e07980a70c6a18bc057896d00ce024443a80d90c6a18bc296851f06ae0d441a38007003a008c0c7847710ce258c06e80a881e718d431780af12da21d4053809100ce04e40798006827318d4317853106aa0d5c0618791027201b44c841398c6a18bc05381210c6625dc1aa834706960d4404880d9152e1ed415f848b0a620d5c061879100ce18c44bc82f709a20654312852d0a3e043401d8155113a19bc31f872d027214e42ea85af119a11e4140904882733f0400340f38c5e18d41aa834706960d4406c8a970f6a14c41ab80c30f2214b428f893b008200f450189b308ee40fc4d740af8122036431786350a5a147c1ab8347015e13a427684e7129e219c4b1818f082611da057c4a1014e019c0a4872f014e048404880d90c6a18bc296835706a2046c05787b5019a0a0c46640af8122036431a862f0a5a0d5c1a8811b13961ed431786330c6a25dc15f848b0c6225e417b84d1032a1894298835706aa0554337863f0cbe1bc408a8517006602bc81440e98122036482140a78c5e18d404880d906ae14b41a880a70153046c3da40a78c5e18d41a3851f012203641ab818b10ce14b406e847912c50246318862f0c6a25e4268863312ee18941a8834b012218fc3a080a7015215a4476829b119902a607980a7012218fc31a862f0a62149c1aa835106960d1c11c83fd07f222e409c8177139e275410d89e100d20ae47b880a901d225541b1893a8573031c4e74177827218bc31a834b06aa029c11c88b90a4e14c407983f906ae01c410e821f0f222a0c52b80c300d2407209cc62f0c6a029c048863f0e8218c44bc84d10c6625dc31288ed20562332079c0a70c6a18bc1aa834b052a1f7c11c88b9101a01f44f940ef803a05da053c0a70fbe18d4317863112f218cc4bb82f7012218fc3a084d10c4a029c2b4860b0b5a2554079852d0a4e1162053c0f3014e024431f86eb0c6218bc31a897909a218cc4bb85310a5a149c1ab835506a20d2c09c83fd07f20d6c1b189550b5a121422a80cf0f6a046c07780531ee240bc0d542b780d2001a09cc0910c7e029c07980ed027105de030800682eb105c1e84139852a1d04318862f0c6a25e417b84d10c6625dc3128355069625542d684850c16203411b817506d604e20bac6eb0cde13440ca89ab07c2115209cc6350c5e0d541a8834b068e033c3da8fff01de013c003879100d201cc4f583db1fbd03ce048863f0e8218c4317863512f20bdc268863312ee))) (q (ReplayFast.packedGroup 6 0x14c4024804b07ea010c03186310c5e01367fe881f009218c4317852d0a4e11844ab804d019e407c3db404d8c6218bc29680490a4e11844ab8a4d147a112c523404b8c6218bc1aa834b12961f7c11b88bb014e01f47fe881e8093010c03f86310c5e010431a86330c4a0d5c298852d0a4e0d541a8834b009614e4022804d00be0184031815f103e065404680c30f26099c21480910ad2404438d86f90ca602d432680731296012408f87b7007a033c4a0814312ad0246298852706aa0d2c11b83f9012102361d685528093010c02689cb149a18c4317852700be0d2c1ab815f103e018402580450c6625ec298852d06aa0d44061811f13321e4c3db803b007a01cc03888a31282252c45d81431f660122026c04d000e0d440218025004e0d1c159808c81bf3e340da408d8c5e18c41ab835100860094296801d023a1edc025804511de037c296851f08ed0136026804b0c6218bc319897b06ae14b41a880d3149a0eb408f87b701da255c2d888cf04fe031c82988ef1456036c434404d809618c431783570a5a149c1a8834b01a60eb408f87b701da1742025c04300fe18c4317863312f601041ab85310a5a149c1a5808d01e203b44ab848502a614ec29e894111460ed4025805100a600cc02680070f261edc0cc8429016a0afc32887190cc60454067878d103d054e524862f0c6203b44ab8b05089e2bd2078c08d008601fc318862f0c6625ec02083570a6214b4293834b00be01840af881f032a03c429d853d1282228c1da80510066013402987930f6e10a415f848b016a194438c8663022a033c066826512ae233c1b181a9012103c6318862f0a4e010c1a5835700be057c0bb881e811b0234069c52d0a4e3da2051c24b04290236317863106ae14b4293834b011a0014064901f08b611540ae87b712ae033c40f408d87420d441aa862f0c6218cc4bd8041011a14f4451804300520d5c298852d0a4e0d2c00380c300be01840af881f023e11543db80cf019a255c05188ce811b010c01483a10c6218bc1aa835101a6228c0fb89b5008618c431783570a5a0d44524811f0f6e043453080c7055e001c07f808d0389034e318862f0c6625ec02083570a620d5480987b70f5a1202022c6350c663d9a021c043008a054c07883a3073e18c431783570a5a149c1a8834b0536047c2038461119e1edc0698a4c81e3054c02180450c6218bc319897b008214b4293835506a20d2c14d80f1119e14f445181f90742014c22a84610f6e034e069895682a7010c318862f0c6625ec02089410a76413c078cb05151a18c4317835106960a4a06aca1f143a173451140a386c63f440484047857a0742021c6310c5e0d5c298835508a20114318862f0c6625ec02083570a5a149c1a5815302c2207c02183a1074611840238957160a29344fb80d50a7a01c446788a3035222ea021c6310c5e0d2c293835702a6058440f8033008210a4051804506da010c319897b0c4a14b41a8894100ae016429d8487023607ac0bb8397018a1b2400386f901e21c6c80840478c6218bc319897b0a5a149c23089572006113c0238aca82a718bc318835706a214b408f87b703460104293834b02c205c440f80cf019a255c467846102a601c403988bb129606a41b188a320620f8a0a9c35b0c6218bc319897b00820d441a3899102a600ec4a088a306c63ed405340458c6218bc1ab85310a5a149c1aa8351069601140608793023e05843db881f02e2033c22d895682e3272c4cc80a51401054e245842904ce066429d803d016e0e6432a86b90d950116318862f0c6625ec0208033008a14ec29e89411146013402980510f6e1e4c0cb82bf091610a418780b7209a194c32a86510df21ae438c86b50df6198c08986310c5e147c1a3835701b2063c43486250a4e0d2c4e3816102e205cc40f833d02a6145a187c62f0c620104319897b008a14ec4a0853d114601443c980530f6e14c429685390762013401983570a4e0d2c22c830f02c2207c03880cd117606a4467430f808210a4318862f0c6625ec3db848b057e065c31281150cca1be438d859f1ffa207c18780731176252c0d48363119e255c2d88a4c88b3010431786310c6625ec022853b128214f445180530f6e14e413284558c6218bc319900312f50996318862f06ae149c1a8834b02c20a6c40f80cd119d0116318862f0c6625ec0228459008a013413283ad08aa18bc31884f10e2e1c64399863312f6189423688a300a607ac3db848b080e1752278c0410c4a1682236c1c720611156318862f00820d5c298835508a90996022804d008218c4317862506ae14c41aa82650b4211562148451817e1e4a132c045160a013401986310c5e18cc4bd835106961c5c38e87190d721a3413287b700a6228c15e81d103460a4e524829b0526233a132c6630e66261c56d86310c5e18cc4bd86250a5a147c15f848b0ba6044c23780d90c7d013602086310c5e099413388a300a21e4a022c0330c6218bc319897b008218944a08425090e01143db904f160a292402383990d921be438d85a11e5e099c451804d0f25011e318862f0a5a149c1ad84530d5d011602280d90c6218bc319897b1282121c0208425006618d43128197057e044c33286670df21ae439a86cb0baa0e641ad80470ab607ac203c6310c5e18cc4bd852d0a4e0d441a5829b08c2) (q (ReplayFast.packedGroup 6 0x2a221abc5310c5e18d42c9851f0b2a094420d80690b420b9410980c904763cc4319863106ae2b8c56d8ae515c217342e9829d036e1a1435587070e5614dc2e285e70bbe24522e9cadb15c614b428f847506aa0d4414685d30c7e40142e045d395c614b428f84750c661cd443488e286af18bc31a859307fe165411d85310a3e094420d8357053a12040db87931102215c34290390d563ddc38387ad11910d5e296851f0c5e18d42c985950a62094420d806908ea0d5c31f80d30ba62b5458a8b0910ae0e3440e45d38c5e18d42c9859504a214c428f841b00d2168417283ff04760d5c31f80d30ba6220481c83730d761b0439d86ed0dfe1a0c0d981c70e5a1ebc3a045d38a5a147c31786350b260ffc2ca823b08ea0ddc35d86c10e761bb437f86830ba617960e381b28ba714c431786350b26147c2ca8251083601a42d082e50a5a11640a987df111a174c23643578b420b940648f310c5e18d42c983ff0b2a08ec298851f04a2106c0348357068e063c39a814706ee054c35d87df0e761bfc2f2888d1611179639a83770d821bb434181b30a5a147c23a8f850bca1d0a325c6ed0c951d3e23783768bcb0dcc3c986bb0dae0a8c39d8a630dfe1eb22d0c62f0c6a164c2ca823b07fe3cc42d085e515563e2c57145e58f1a3e2c520801113d11686798862f0c6a164c1ff859504760d5c1288feb106e1d3c298851f083601a429384b90b42179457e8b1514fa12b480e8b07155614c4296835506a207dc1da89bf039a1db22f2c23b0e9e14b428f8475103e17943c6c78d1539179614e851f0a4e12e411d81b70d061a1437686ab0d821b9c38388a110ae0a1c2f28536903f14c4296835506a2042400f81f7076a207c2e0c5c109e11d3e296851f08ea149c25c87350e9e2bf458a8a6514fa059444448379426281450d8a270be2288a3a7c73506a20d1c159852d0a3e11dc41b874f0f1b1e34556483794e2296c4348165106d1d3e240886d0dad168606387351e620d441a382b30c5e18d42c983ff0b2a08ec128852d0a3e11dc1ab8feb0b42071c3a1874f03661a0c37686c10dce22861bb8ad915ca29c444ec4ad088d168606387350a5a147c23b8f3105160d441a382b30a4e147c25c8459162a2c2436b85a091372acc55d838d155d225e0118006912b18cc318893d0bc224da449c021000d213e2e685c68f0f213c04187868ab718d42ad88930a8214f449148938c6a18cc4a6853f124917062e0846c91230ddc2e386bf0e531c4c394488f80362a62446c7ad160517062e08646911312b442d4887810a021c3b7455b8c6a18cc2ad481b90362b0a2d0c6350c6616823a0c6330e8217aa442c1c710f5215e5728857162921c64388aaa91032b6c583846715e91db6319876c90eb15947cd487386960d1c173476d8eda225c29d888690e32a742338aa090372ae42338ab288db18cc236881a8e9f14b4293845b0c660d541a8834b068e2a8c5508aa70e9e28ca437c27d035d21b61518a5d0be22952434ca9d0546296a433c781010220da40ec6330c5e235440e893290af119c58046d7955a0a8c534446d8c661b5c7c2846c903f2b6c5848a770be22bd240ec5bd0b8224c240dc6d7126214f4442480d901a2b9c53a480d895a12a45394807962a173458947e18a4e147c25a47d58c6a18c4020896b0bc6241a3dbc4a1088d18de29b8ad10dfe0e3431b47b5840e160a3d7c5e70a6d1eb62ae85368f273e240db44598c6218bc22c843d120a1784481479188ce3d023c6caa10be229aa3c4c4ab1f051df617284ba8e7b158c25783c288b318c43178459120118e631c873c8ef712b432a476d8c6a18cc49a89690a8222523a0c53d11e919e601286788e6b1c5c3a08ae28e2f1cd438b47678c6a18cc4af85bd11c11d3e22785cd12a51d0e296852708b60d5c1a8811b0a3e11d45718afd14a22994588844f08d2215c46e80db0f5d1d0656c846b14b51cd6233846f14b91b5e31a86d68e670abc084472f84763cea0aac3ff02a91cb627886350c6611442f185eb121e150447944518c6a18cc31884508e2f2bf42348a648dd73e741bb46d791223e1449744f18c6618bc020888909e214fc49f46cb8bea3e7c22346af8e761b84223468d9346002c5194679818a05f40844675818a3d12333c4ad08d2111a2f3c5e70bda010a332c4670cab1c0c22346478c6a18cc3238f8711ae14f446c46538dda1b9c22346518aca3cea323c6350c6621c4439853b10d918fe298852d0ba740741da45d19ec606d22d0c8e110de14f4471455b911a223c29d888089e318cc317888911411376012817d0141121610b858289033e3c0db446d8a76224a22cc95b0bc6257222ac7070a6d11464ba889b0a8224e221ec5ef0bd2010a203cff10b050f8e1eb83c0872f159c79a430f87b629ba15ec23f1e6d05de16d8f5681e70ee407984af02ed0a4e2c0827b87ae3cd2079c0f314f1099645485e3116d05de4fe83df161d05ce3be8789010e1db20b8c083010a20c20b0c4af0ac63d3a0afc5371e7e0dca0aec273017d056621e827b0181054e2158fd6823b10cc26a853481e318b42d040ed89ba183a053c273046d02461ac82970465023617b860880ff146428e83f8809b123c280842d0a69012e0cc8073099e0562024c2bf0916145c3a78110808718bc31880430092018402640498a4e) (ReplayFast.packedGroup 6 0x2b9e01081c095b3069c38086930402005455743b39eee069c31a86330c6214c429683550696154c2c18555076607ac11949a38006009c7cb41c9839226d40e589a2839307240e78aa2858f0b1c2ed426d84da02fa0ccc1990de21bbc3218661016a0cec08a4acb800202fc05e827700b52ace031800686070c0c11b4aa7805e0712550c329031915162e68544953b028404c8a9784da030a544cb9b00163582436c23b10d9298623383768217042c02d4a5f94c2297c1ac4a7d8926047a53cd00f1fa911966d4800b17a50a7e232829e949b08fc5264a7786d611242dc48cf842e233a53ac271046d29be17e826906b129ae0eb81aa94d33aa400c8d6694c72e7c52ec00b1acd27be4f789ed06b1296e2e685488b6b17342da45e58bca06aa526c8851499295e4d9827906ce295621a8fda949b3fc40d54a41889635b251ec3df07b63162519c499023528ae14781ac944f1c0429b86cf1f3a1cea50fc1eb03591a063948680920b119c4824a1d9c1a00646994a1398fe281600c8c0e9407058c0734a01842e080a450c403077d207e40f871907ae1b841b38f3d114127ae063818a928311ac4a049db88ce0dd24e9c4db07f1273e2178384939707640e049c79f8a18724ddc2c903ed215e25587010a6e1b3c7b78856936716ac13c8275035524de75380191ac5057621b815c8dab24dc36a49af967e002c65d49ab802e36523d7c7af0785266611d8204926724cc007800b1a9924ce5c6801916a1103e20789329323078402d4987858e17624bdce6d12f300646a9473b88061cea4b1c01b12c51cee39d837292ef07340da496d802e2d4a4b3c3d706d507b60f685d892c7004c63f46c787321b1c378495f802e2cda4aec0171acd256e1cf836692af1c3c37e49559d5208fc67a481d903a111a375c4030dd5077e0ef82a90385254e1e189519f5211124a7ce21089e34da4a6c44f088520de2558836929700345924945875a0da24a0c2a301cd24ee00b8d60926f1a64100493587420da2499c39b070924c61cf83848e671ccc1df492f8b9a150a492c0191a91248e00d8ea692430a8c0db49138cee0cf2150c23f036d0a7e150829f0d6d241617888a106d211243a148df85e20dd21b2c8df06c9240e1ed8f3491e70da41b3848d09b614d238fc71f1c9923be1c588ed88920da2471c0191a61238611f820091bf112422048dd87220dd246ccf6f0da612ac37b88d7888a23561eb844906d5233610b88cd119f071c0d548cd87ae15bc1b3838b0a8d16de2e685b69197002c6a147438e8614da461c37511773df422148b987fe3cd245bc23b1e6d228e596800b182122861c583749137119c2358dd4911310bc444488d8896113c6a6488984f23f6a438c02f071121b614e81c490af1c641e1846307fe0e2241bc3c31f521c6240fc4ab0e3220767d486f6903709540e047af87fe0e123d6c59d0b2d1e4e2e685c790f21c942e3478d85f608da3b6c44b08851d9e32287548e873dbc22147418e061c6233ac05f0ce91cee1df873987161cce1eb83668e633ea41e047278742008c02b45758b2e16742ba47218c26170a38fc0171ac51c6625584468e27100c1bb47118b3e1c2e81686f081230bf40484049832e012237cc1a711351bb60d3881a8d931d9c020408d8c52023235cc62b11d906560ca89aa8bbb18cc2ee45d58c5617520abc19502ad186e313861a8c3b189c30e46198c4e1862058c199016102de0cc80b68167066405945a38c5a168a08ac197022904460cb8110821f065c0874113832e044a303c6290c0d182e314860a8c1318a4304459f8c5a167a350c6b90d411aae37c86c88cef1be433b465d8d561972336c6ed0cd9196e376865a8dbf1c6436f46d98e321b62351c7190d451a7638c869c8d8b1cc436246a78e621a9a384c7130e4119ae389866a8e0b1c9c38846fb8e761c2a37ac7390e3d1bce39c87088a6f1c1429b45178df6145a378c6f50a2d1bbe37985168d6b1bc428b46b38dde145a19ec6b50679064e359833c82f3064c0bc40b5833202d20bdc19302f5054e27d815281db18c4076415d83420572326c1990c991c1e3169010828712540a14137833604da37fc4331fb9030e0d080c2817b068405e40bb834202ea060c1a1018102fe0d080be82b706740ad418f8336063a0c5c19b03151bde2b383c0823f067c08f411b833e046a2edc6330bb5176631985d88baf18cc2eb4189833606220c6c19b0319188e31786228c2318c4308460f8c62183a306c6310c1905660d081588dcf01a41ea46c1834e2aca343c7310d0d1ade19e85170dee1ada35dc4ab07851ab6356833c8d5f0cf435c86b68d0b106401483888cfb158c2b2855d1db5137602f84dc8cf7119c33d40a380c2028a33dc4a91f0118fe2348f408bd700ac39945d39e960f0a2d8c24b004e07122d0c53f0bd5116603080a0887f268c00489da86af26bc00489e8834f18bc31a8f31034e16842c983ff05ca2ab454e852d0a3e11d4550887106ee116435d84a10d5d069e31786350b2a09442d085310b26147c20d806904760ffc319852d05ca032410983570aaa3e2c0e38ae315ca2b8456c847503661a0c342867d0dda1aac39d86e70e0e1cac33d81a7051a0a7421f87ad11923dac7bb8a8900362b1a21fc63108b2171c250843f0b6216b446541a7838e085c14781a9034e)))) (q (q (ReplayFast.packedGroup 6 0x180425a83d70c6a20541b3815707c20f7c564413184c203d42ff84870c4a1084359867307ae034c02085e1071618d429685270a3e12d43ea83670262252442e86170b7605e44ac80d908f103d6130855d01a60e2c31a86330c6225d424386fd0e1e15cc1eb842106ce18d431885270a3e12d44b584c3101a048402084eb0c6625d4312852d1292185c2de85bb11d2258423c80d901ea03ec3d98865032e05e40a4851686bb106c822426181a6011431a863115da09843f0896b09522bda130c04515da158c06980410bc617841308abd06ba150421f435d8c6a18cc293851f12d21df448742618bc6158c31a862f162611541ff869909dd034e069838b0a7e0d742e780450c322af44c48563084a189429b86d30d4e0f5c26682a504c2167c38d845115be0d9c5678395072626dc322802309461eba228c38b008a0e3422846a78ac614dc36984550d32168230cc56d0bf20a9455f45cf8b9e15ac2b185888b9f158c21fc04520a23cc411d887b15490d7606985630a760e2c02286330c6214c4293851f06ba10fc2b7894707e60da422484b512de12a47ad87090b662be22d0c5630c6a18bc1df86f707fe10f4277c9990b3110fe29d80d3071601143198631087d11461b38ace86bb18cc318804506ba10fe21f894713e60d9c1ee8ace887f0114298852707f10d762b1835d080f255c2bb435d87ae0f6c1ef836713c90a962b184550e021a643678f8702ab18d4317820102aa0f0a0ffc6f50df904e60d4823481a714ec02286330c6214c42938aed0aba07fc56483f301a6251c1ae8f5b0e1204e20ffc0d3008a2bb42ae853b07163d6c3848369089204e62d98aee81a7011457685f915dd011631a863120a20a94022838b01a607fc575840715e6160c103813909e20a4c39685e30b41101e15281ff15e60a940ff8ab50aca18d43188583042e0a940ff8ab5116e41420ffd04507fe101c21f81ff158910fe82283ff0fbe0f5c79a85630b9d0d5e0e581b285270e2c319863108a214fc29d889e81a701141c5904e808b414411d86350c6618c41aa834b0526034c0228553034e0eb42c18233206641141ff83571f1610fa069c2a501a62bac30c81a7090a2aec27786bd06e62b6a30cc0d30c323dac80646198d4e0ffc06986188d4f41447fb8293070a0e8406989b5001227c230ccabb054a186457544ef8ace414411d86350c621a4c36782011e7e0efa203c4850c310a4e15286350c6214c42938afc82733dac1aa835109dd034e20380d320a208ec31a8631208a0ffc09c8581042e0f5c2e78ac50ace0a4a2e7cf6b0b9d1866828823b0c6a18c42b384551e6a1a647d045cf9526004c4fe45899e6a12161ff9044880f0a940698af28767071c51540d381a61594828823b0c6a18c420342938daa0efa069c0d320a20a4c0d383b3027208247e6904487670a4c82886350c621ed415287e105263dac29c835506a23ff482983b3090a13be79881f0890b18d43198631090a10f42f08911122a14f443e44858c621f541f1853d1132178c43b43e38c6618c44b785e312110ece1d9862f028202bc82a8a7a876718cc3178971087a245a149c6350c5e164c1ff82a5156a07fe2b186350c620a4a069c0d3054a07fc1d98ac9156a3dac00d8a8a876707fc06983e30a72158c1d98aaf15a63dac2e688790df615247988a8515310ece0ff80d307c60d541a8834b068e121456185cd076512161f182a50c6618c431785270a3e12142e6893d127e178c44a877d11e912167b58a9083ff07fc82881fb0aca3fdc1c283ff1402034c1f182a515922bc42e68f9914850f8e1528aef0ac613bc55f87010d9e12141f187de890b414431a86310f6a10f4318862f11f2178447b41ff834e0a94319862f0a4e147c2c481ff1586173449f84b5112907fe2c482a520a208ec31a86330c6218bc2b284ef08aa2bc434c85cd127a24fc2f1848503fd1626152858915de13be2b2853708aa1b4c34c84ee8b13069c55f44ef8aca414411d86350c6208041028217087a0f8c2c4445787fe164a1d9cf99146d0a9631986310c5e14c42968f771eca3f040d383b307620a9456c86f90aca2aec56185cd127a177c49f42a59f820ecc1528b0886273cbc2cf42a59fae41447e081a71f8e06c429685311eee0ecc1d88f650c6a18cc31785270a3e115c23a8a47124e24b449589290e6a13bc2e685cf0a7a036430c88830ea206e435388d306260a92523ca471f893f5e7e083b31eee2bd27e8c8bb06ed1be637c856515e93f1e31a862f06aa0d1c12c84170b252b667bb8fc1034e414411d86350c62160c10b8f3715b227827e2cf771f82069c5579051047618d43188583042e279456c856515a9170e2e685c29f8318d431784110b253d967bb8f649f6b112c3a14441889611027d9c023070d03de07b818a921b2434589890a9f43080479fc2171e7d3e7e80786b49f2f03247f94f899f1217227c9c4a9088d3e362548654940314dc36984550d3218d43188f3507860f5c21e8a010b1117162e28f898e523d6a7c3c43d0405291e523900715f1291e2258453148d3e16172821492670d6c00d89329f0700bc0f74f678a5a147c23c4f6390f21bec2a44f4b9f260efa79fc3d70b113cbe81687529db7075c5734ea7816e004408a4b138bc23d4a571c5cd15c52bf61fa858095eb2b9456a838d1611) (q (ReplayFast.packedGroup 6 0x12a457b89ef07be1622020cf95012a010438085370d9e3dbc1e180c187fe3dcc1c4409581ea02547ca81a71576159c79c80f5012a3e540d38abb0ace3d347ca80f5034e025455d8b090182168204ac6350c5e115c04a40d385b6081204ad051047602547c58ae51f2a0d7406986350c66154c1c581ef0a4e147c25d80f30d7a159c0d388730c6218bc1b782db095e24321b7c37314e103ce7ca835d01a618d43198553071607bc2b380450d9e0efc07983c283df069c02286c1157a2b1453683730abe12bc2e940d380be01047fc40958c6618d4069855506aa0d441a58347012a14c428f90451496106a0e4d0330725034e82280f5154603d4298851f0836010412a81c51f2a069c55d856715b60ffc1aa835106960d1c06083bf0d9a3cf41578b070e9e297a060c04516063e541ef89f0812b02540f5868c812b18d431985530aaa0d541a88a8103de0eb444740418c6a18cc1aa835106960d1c04a836f0082069c07a8a950a7e2aea020c36f005e00a4506853106aa008c060851f068e00b40c786350c660d441598aab03920dfc1be855301a62a8c020842109e2191c2de878683930dbc0178351068e00b415986350c66104c2aa83710391104e01783510052008c1aa81f7082641121b7c6350c660dbc2a983710c6a18cc1b78553071615540e38095034e1b041ae802514b22b0c1bdc46f0546037a1b7c09506de069c07a8aba86df0dbc1b8c37b20890dbe016852d0a3e11e41aa83510362008c0fb80290a3e0d1c016818f1f2a01141a5838107fe0dbc5818a5f160e41442af82a3047606dc34189030da61ccc566436f86a20d1c0d882b3008211b42e0864714ca26fc07081cd1049072655185c1155502560fd83550696011411b81c9012a0dc40d54095839200bc07a80950c6a18cc1b7853f8aaa0dc60dd9050839307ec0e48355068e096482841c9812a3e542b380010c6a18cc296851f004e00a4012801d01ea0dc40d589a30392154c1c5847d0a7e237c1a8834705661b24022863115be21a42b688e48a7f26fc0058a5086e318d4319835506a20dbc0f78554839300940148734812b07248288095208907260e481ab03f618d4317835506a20d740178ff7004607dc2098598839307ec31a8633039214fc1ae8a09005e3fdc01183711502267c2aa823f151a0734435453f8c6a18cc1aa8351004e00a400e80f503de155454641c98c6a18cc296835506a20d2c1a3853f004e00a4012801d01ea3eb40f785550392297c4da87a3021a292229fc1fb0c6a18cc298851f06aa0d1c1ae802f005a3fdc0118371031e03042aa81c910421dcc4358081001a26521aec5310a3e0d72277c90b02462062251c5f90c7217ca243c0651fcd12163978594884b0abc07f43f38c6618c44a3856d115d0f1e2558444877700bc0e1437186aa0d440118f8286df01141e38b02854b11ac32a42958bc2212a0a4c069042504e603482148263157c79a40f5826203d42128149034e010402285310a4e0fe482283ff0272157c7a583df13fa0f7c4f0855f008a21e415286fb119a0e4a09cc1a706aa0d2c02282370c621b044f48ae5043a0f7c2fc88b082630524212855f0b12052421283df13ed03d60a48425008214e402286330a6214b429383f307620dc407a8ad107b60a5448e85bb162103d62988527008a0fcc29685390762069c09c83db06de2abc2af870102621a4c101843d01e90dc602084250a62149c02283f30a5a14e41d88149034e121409c83db158e2abc1b8836f8c6a18c41b743718abe21e40988f3d07760dc209cc0450c6a18cc31883550696246c48f891d061e16bc29e88ad0272231a242c52d0a6214e41d881a7008a0d541a58ad107b60c3c11b88ac884b0524020842508a301144644425834e011455e856711be2b7a1f0c5470df621e21b7c56f0ae224e2187c6350c62246c2b6891e84c3119c3a14139827221fa0a4c485008205220aac5bb06dd05260d38ab5008a2bb42b0815f15ad0106187838b008205240228b0f15e6157c13088b90c6a18bc0aa4261871609841ff8381070a00b47b34261871601041f0814908a21b347998261070e008c01789c312ee2ab2130c04104c20e2c0a4842108a21b443728b010a4e147c25a8af308c6109438c8a7e884b0114587851f068e032403282e5028e10640c780fb084911460228b0f15e6157c1df43e1829201145878af30abe114401683e0829301140a48b0e88a32c54296851f08f21b5c21fc02f070d109602286350c6618c4298852711d6239c2b583f911b5108629c80d30ab50f8645c8384872b0c6430e4393951e0e4c541821d13ad0e4e10d821f13c105e60108178861f14e4020838b008a14c42938af507f20d9a130c041100d065e5718ae082f3075c02d4155870a3fdc2cc40d386aa0d44069414987ae0d9c07a413188aa14dc34c86d302a903d657983db15a9034e1c2802320750106069804104c2157407a85e10bf204c47a78aee826303d406980410bc218d431981310fc225a2098c0f504c215c406980410bc218d4293851f06960d1c098812109761f5445a82e7040e4142098c2610716034c1eb8367008204c430a8948826309841c583d701ea0d9c0bc8197090e10842ff86250d6a04c47d28148832f260c1ed898482f30c3c53941498a4e147c1c580d304c2010407a85e10bfe) (ReplayFast.packedGroup 6 0x1cd629983530a9a3f6a399c0b50c86064a397c0db056a244c0bd472d833606742f785e306f91c5e0cd819d0bc20dc61b888488df3119c4a646f79aae006473746ed871a237a36bc2cb0932047a36ac24b03811b36009801b07cd03ee07d86c98a0a062a360c2cd0bb509ce13980c28d6b0fbc1e94233860a09a411946a7913a12b47de468d87a610ac1ea4637843a0f7c31b467387423eca0a4c2e50291142e28586228ca313541b484330a8119261e283cb0a7d191e128821489f7041c27d83d28c7309342cb43e381fe040c0168474874703241f141f1874607c2203c5f9080d18de37b85671ea118d633086b08c6706840cf81c7007601744c742c9858a070a04fc2c90582070a04ec09d0002027a318c13d09b313647f4462f8746008c1c246258aaa155c24d82cd0bb118663b780db0eb1185e16081ac8c2b099c21480f088ff0afc2458113209602d223dc47f0a3611ea300c48f08e917fe161826b037207da2f3c01f0211174e25684448b9f08c4117804486030c0407645c186f201341b384db06d116ae2d589cf1fb516fe013881a856300ac15881c48b7b11a4221415984e606aa05ec1d90b42056405e843b0aad16860eb8021139606b4535858983860c8c16080408b070cb4285818c8adf08942b7457383b200040d58209139515c60ec82cd035915be11481d9040e06fc18d81ad05820112217c42f0b1e0844112822b1fb515ae19583210271125e24d849706d1147e03484e1035e06ac10982f90a3d141e28382648ab7141c19086228a8f01a429f83fa84df164c2cd826f1fb5150627c80d5091e12341b4404d809a14041b4848d01a914fe1b583d306ce125427d84d3085a035229ac3fb0dce04761c2838909f20472298c505154114b625489528a4f0004278c213042206ac0d784e105f213c228fc149042213c618e826b0089138e2718fe889c306bc16481aa83cf079c0d644bb805e0e12242c1d705f911b6013825503890bf60d582fd03590fee03483d087ef0fec29283f688430b3c07f435d8b9a0d742a443c389520f0a051c0610496009c21080a285f7085417d821088af090c13c8275038200041084451849a084208ec48f02390f0e1e1843d9f52111a1cec3ed073a0352210c1c104220c6c1618412826f09342128421063e04dc0c78211005607140e082a908251086126842506b208541928420884b1424285859a884301940c6441384e20bec02243bf8342067c01083be87e7066c0cf842487c7066c0ce82e502790efe0eb8054877b06840cd824b012d0ec62348f808727160c2c2830109c2183a1aecf9d0e190d661268215000207121aac5950b3622240e0413b863e13fc09d818a86973ccc79e83750b7e06d2168c2d11f6d055e268900f1f4a1a6c304815705b60882187c50304c90a4e04f809b0a0a03ec192805f031509961938622844f1584100410787de0f42081c1030006041a0e4c5a503760cac2c941bb8b4a165a0d3c5a50b0901060208a6e832f0104479411d80820472026c04100990246020809082a701047e740d5808214d2022c04106b1010e02082110382071411382c306b101060209045034e010c7e086c106ba054c21e83ff15721bb47c0404381aa069c02280410c6a18bc2ca8fc70392010a06ac6350c5e165411d835d02a6179c79b404380823f041ae81530bce41141ff804315c22be43c88b10808701047e0826506ba054c2f3843d05aa18d431785950476411431986310bf2010c43c87011e7a1a4c18780d5032e25d41f182010ade0f1410b83f281ab01047e0835d02a6179c13288791e7a0c3c32485f90a3e14b423a9045082e18cc31881bb01aa288c50d846712c906ee28f852d00823f0423a81a70c6a18bc2ca8fc7047641141ff808906e60ddc0b182930e2e06ec0dc80c702110c3e020904507fe3f0456d888106ed09961ae81530bce010482283ff1f82011456f84511e81054e0a9835d04ca157431a862f0b2a08ec3808693040a147c29680411f8211d41ae86350c620e4c37685f912c1054e0a981a7061e2a0c00989e0861f09941ae855d0c6a18bc24242658c6a18bc2ca823b034e0d74022826482a7069c31a862f0b2a08ec1ae804502a609963288abc82a701040d386350c5e16547e390331f8214c42968153042e15bc1a583b104ca0c3c53588b2869701040d386350c5e16547e390331f8214c4296852714d60ed47b44153834e011431883550696054c11b83bf1155099629880450a4e0ff20a9c3bd06ba157402081a70c6a18bc2ca8fc7206617842fc815300823f0482283ff15c218dc58241538a5a149c0a9845b06d5054e0209045082e3f040d3835d008a18c41aa834b02a608dc1df8264877b0d742ae80430ada17e41de43bf850606ba1dec6350c5e165411d8f790727069c55f437f89421b9a1bec4ef10c10dc6092880486df22fc46085e111790d760228b0f034e2b142b084550d3218d431789fd043a080411d8594834f01047e081a680830114298852707f201021a8c44f1ed90d1e3e580db0f3102564058853024623ea020c041012a294a0f7c7bb1056049c414409580820254005801913860ae456a40f588d61d0a079c4a901831c043678f5b0dca03041de40419f2a158c07980410ac601141aa835106960d1c57b8f5f13dd03ce0228f950ac60d541a8834b068e))) (q (q (ReplayFast.packedGroup 6 0x1444214841f108a20fc2c5858f0c2202bc4168371062e097417b89c689df03342ef84f30c3e122c15f86350336067408887c1098e06843b580b103221df405784eb0c8a145c3aa888b201213bc30e83350f3211fc41d803b0f3a208a277c0cd0bbe13cc30f848b0322066c0ce81110f82131c31a877d015e13ac28b82bf03421dac396803508ff402444587968623066c1bc8411107614ec574416f8a660d4c2a58fda822306840ce80cd024a1d7c18888010852099c0cd816f015e189c08884ed0bbe02c4297834f03220d24294861d0ea61d5481680f10a7218441b884c50c8a122c2ed861e8623066c0ce816f015e189c08881a1019a04943af84ed0bbe02c42998353033e3f6c29c82350c3a0dc43a887550eae131458686410622187c39a854b0f0e1f5a188c1a1033a1d7c0c882bf091617543228605083e1abc3fc825d0b1e1f8a0b7c1a1033a0334092875f0162066c0b788010b1a162c3f1809d010228920b7c0cd02de11fc0d0819d024a1d7c3f180810852099c31684ed0bbe064424583110a2e222c01a80b482df03340d0819d024a1d7c27685df0b221fe4041831102de11fe279861e82df122c0b74311833a0d2429484c50c2220120b7c1a1033a1d7c21482670c5a14bc0c885330c8a1acc28b871b0dba222c078840b016a14e429d836d00660ed43fa41118342067406681250ebe177c0cd8335063205ac0b38315062202bc3f187ef0b1a0b74400861f085200d423f40cd8336067406688430222241c0b78319062a02bc2c688bc82df067406687ff0336210c0888907046a13bc17b84d1033e1eac279890909160afc31a81a10f0a02c40c8816f015e13dc30e87550eae1914357841f04ba0e5647e858f117905be0d087850336210c0c8858d0b1622f447e825d09ea107c35b416989ee0e52088c19f019a1eac27989090c6a06743ff81a10f0a066c4218191069214a42a8804984ce122c15f82f7009205bc0b68169067a19bc81e811080930bdc268842904ce122c15f86b70a2e05ac0b3888b0c9a052c0244635816226322b6c19b10860c4416e88d08aa31844277453da07a19bc2448798819b066c0aa855102460334245885f09e714bc1a785d88353066c18382dd107103360cd8551024606843b882eb02aa02c41a78191033a0d240d488270076098c15d84f3015e15b442e862d085218d4183883905ba217c29e8689209a02dc066864f10661a1c81180468d130aec131803b033606741a4835300e2052c0f781150472198c0d18689008d18d615d826300760cf431a866f0f2115b60d0819b0ee206442c5858d10aa0274418841f02e20c244c0873289e7055415d81a10336048c3b8826300760bac0c88627061a18d4357833d02961d5c33780b70a2218720d4c19b0aa2048c0aa81a9056a0afc41c885f05bb14bc4c341a9833606740d4830d0efa02ba11ac3490a5218420d4c55102461cdc0d0819b0ee202c40c8819d069214a40d4825d04ce20c442e879d0b1e16344268855015e109c27986110c3a06643b341a98aa2048c39b81a103361dc417581550a5e0644358833d0cc219bc3cc884d03520b4442f41a98aa2048c0cd815503421dc40c8873705d61ac4330833d0cde1e64426879d10ba1ab435486af0e960d2429486110aa20bac09180b1033606741a483530332218404686070b5e15b441981ef035208d40fd82dc8f3b14cc1a9854f1fb51e6601e84270f2f04543c8c14b016d1cde0cd862d0c56217439a885e8aa306741a485290aa2184440c46358076098c31a81148c0700cc1da4551833606743e6830b02aa0bb42a88817057e122c314819d03421d940cd87cd016214840c8853306a60d145868623015e13dc30185391fb6205413389c68c07066c0ce87cd09ee18a40d0876503221e4440a826708521abc35b87370c0617523c8c19b033a1f3427b862903421d940c8861d0ea21d543ab86410d5e175412e86030fd619142c7841f101d15460aa852f069e176c058819d03421d940cd87cd0f22270401e803b101215443ec47918342067c3c887970aa201523cbc1a1033e015a3c8c01d003e28940b28a668f0f017401d89c08efb14841a28622816314841a2862301611dce0cd819d0252049c2f487d28e5b06840cd876b04ce211230fc19b033a211c092880286e3066c0ce83708c2b06840cd876b0852107c422858b107d177e0cd819d033e1e5c092879c822319340a5811086df205c091885e8333048c268886082ab066c0ce819f0f42048c3cd40b18a520d2430881a1033606440ce853306a6067c05786270e5a1c5c421878512161ffc3d584f709a20554133826304ba241c43b836f1fb615342a7858f121223c447e848b007a109c04186f10332190c0a580b082ab06743ff85290692184448584d105ee066c42184f70632067c3d581a10f0a189c0c8853306a61dcc19e86af0eae1cdc30f8615120e3f6c29c81551212152c478842709121ada0aac19d0ffe14a41a48611121613442ef819b108613dc0cf87ab03421e1431381910b76122c48086450baa109c20f85f911e2055447e837915b918560c886af0e3a067c3d581a10f0a14bc1a784290c2a1adc29c848b0bb624223b9c19b108613dc0cf87ab03421e14313852f069e064415d82bf10ee242439a89070852176c29c855101e223c438d84890c89) (ReplayFast.packedGroup 6 0xafc3ec87f306de153416340b182de066c0ce85e30097162c057404982de011c2b4819b0092055409180b1019e012c19982d903520dbc24580b306fa066404687450cc205340658114829b05bc0248123033606843b881550162033c0258333008e15a416c80b303320df404687490a7a21343a3902d061220c41838839006600ec41385ff0a72153c38385d4816705bc0248155024602c4067804b03520dbc245819b033a0c34057830910620c1c41c82d703421dc417580470ad206442c685d5085205340f7857f10a601cc267814f0e3619bc36d864501660f94202859110a9053e0d0819b0ee210a414a414d885201c4110869f0d3619bc38a80b70b4600cc01d85390bfe209a067c1a1033605bc02481230ee2011c31686290baa21842bc885300e625fa058c1a1033605bc02481230ee2097413388310baa16340d0819b02de0124091877104ce1754023819d04be07bc2be885300e615ec1be80b113f5012e0b7804902aa012c24584f306dd012e0cd816f0092048c0aa804b056a0afc41c82dd06dd012e0d0819b02de0124091877105d6055402385690a5e06440ce853303261abc7ea833d0d3a1b64816874b207a14f4426804b019e053435b8199099e053c2658095022a21642bc803306c617541db853901d105360b780490246066c0d0877105d6011c2b4850d0b3e17540a6837d0c1202c42c5858d02e221520a6c1a1033605bc02481230ee20bac0238569033a15ec2bc81ef10a601c43668222819f064402482eb1faa012c0c9902d0c8606840cd816f02461dc40238569033a02cc038807303de02542be82950ba9012e0d0819b02de0124091877105d6011c2b4819d084610a404a85d50af215f41be81ef00e2055a024c19f0f560bbc1b7862b03421e140cd884302de06441a485290096241c02482f68097033c0d08785029a012c454807113e905360cf87ab05de0dbc245862b019e05340d087850336210c0b780470ad206440ce825f04ba22a445e81510afa16341be88fb015e1344305842309ee3e7a177c2ef019e05340d08785033e1eac02385690a5e0d3c0c8856d1316176c29c80e9120e17742a5887700ba00ec4dc42ef833e1eac15f836f057621dc19d852f069e0d2429485dd120e183c177837c819f0d2429480cf05ef183c48540cf866e0dbc2d688ff0b5e23140cf87ab057e0bdc0d08785019e22a4038825f029a05bc02385690a5e0d3c1a48529053611840d18363044623c429e869e866f06843c280cf1152097c17789070c5205340cf87ab02de14bc1a781910bb615b42ee854b10ee23c415d853d06790bde0d08785019e22a412f82ef120e01c40cf87ab0a5e0d3c47d82f706de176c2ee854b0c6621da17bc1a10f0a108c06788a900e2097c297834f069214a42d785ad118a23fc14d846103460d6c7e540cf83421e14297834f069205441be804b04c6099c43b89070bba0dbc2d7900b1189012e0a8837d03421e140cd8843008e0bbc483857d11f6108c039804b0c8602cc04080830729012e0d08785008e05441be82ef120e15f447d814d033e1eac29785290ce2012c067845b11fd0bbe314814d03421e140cf87ab0336210c0b780470ad214bc1a7819100920dbc2ed856d0a721c1c38e86af056a0b742a84151869214a4307414d82de011c19b833905e60544177814d05ee22a4462890b0af6241c30881a10f0a10a40cf87ab008e15a429780b7209a19bc245871b06de168c29c86c08c2306843c2819f006a1eaa074c267085203a2303c19d03421d943ff816f008e097c13387dd0af61752302c4290e161c1a2eac19b033a2054091885c86df05bc1b7890886fb05bc0cd819d06f916e6115820e86df066c0ce836e8aa305bc0cd819d11a220d409287ee8a1f1bf437a85b889eb17340e78f6289df0184323443d8b4a1652203c41707a90a56133859e846b099c214871082df066c0ce8141145a00444e84047808e066c0ce814113a20044023819b033a05045164111887a0f02078c4a91e9d03362ae8406816302c42f485e310c502c614a8842808f14bc1a781a1033606440ce83490a52067c05880cd022204a409387950eb6011c3e7862d04ce10a40b7877d015e0c34308861d0fa61d4c3a684c5205a1acc078848b0a72176c3e8416f833a033408881270252066c1a4852902de0bb430887d282df04440668129024e066c0ce84eb015e13a43e385910f7a0c240cf879509ce1f2c27987d1057e143c0d0875b008e1f3c21482670c5a14bc0c885331f460cf429c853b0cde40f43e18379076a00cc7534047819a044409381290336067402384eb09d202bc2c587c6808f03340888129024e13d4277819b033a14cc1a98fdb046a1f4c17684c50c5214e40d0875b033e1e54058852f069e064432286ef0e921a2c3628607008e1f0c01e839906b605bc2ec87d082df066c0ce852f0a5216b423087c8808f066c0ce853306a63f6c11a87d30a7206843ad819f0f2a0d3c1a4816f0f3a1f443dc85af0076098c02390230f7d13d60cd819f033a1e54244848b0f8605bc3e844ef8222066c0668129024e067411a87d305da18a40d0875b033e1e5405881910a22107c21387c70f86162c2c7816f015e1ef43e8830d04ba0afc4e34111819a02c40d0819b032206741a485290bbe04443e0876b0c6a13cc30f82bf09de)) (q (ReplayFast.packedGroup 6 0xd60ce804902de023409281a10ebe00d42ef406f809205bc04681250bbe02cc023816f009202ac0468125033a130c3fb84c10ff606843af804b100210a413380950bbe0afc2458569015a059408986630c8601bc05b40b3833a068401a875e815b06840ce875f0852099c2978529016a19bc38d87070a7611841b187f4815706840ce804902de0234092875f00962004214826709da02542ef82bf091618ac0c88517111600d405680b4809706840ce804902de0234092875f09da02542ef82bf091618ac02385690336064406e804b0fae02ac28b86f10c8a222c36c874901d21f6c12f80db0fee15e4059837105ea178435b80af062a16343f140e981ba06742b4834f069215ec1b886b920161fb206dc1a1033a1d7c297853304be01d405b83e7006600f41ad87f50a9e0eda059c0dd0ad206742be857905ea18241b840ab809205bc0468125033a06843af80950bbe0afc31580470336108c20f87f70ff215f43ed858b04be02bc18c80b30155012e023816f0092049406e81a1033a1d7c27680950bbe0afc245862b0336064406d8423083e1fdc3fc857906e203a42f0804a81d304940ce81a10ebe06442ef84ed01ba036c21187f70af20dc42be82f50076098c2b480ab0c12059c3a28661022503760ce84c509860dc42bc87f681b700ec13180cf815a145c44580b4815706840ce875f0ad2064428984230fee15f42bc82f506e21abc3a58608811b066c0d0876b02de011c0ce80ab0e5a097c12e81ef105a15f441e84230b1a0232055c049033606743e084c703421dac04a816f0bbe0afc31580470ad2064405580af016602342118429083e20f4422883f0afa15e42c781ef06e220b41798609062e29e2046c16f0092066c0ce80af016613ac3e084c7012a177c245862b008e15a40c883490a5219143a4808c81670d24294860f0e2d02ae024819b033a1f0426381a10ed602540b785df057e122c31580470ad2064405580b30a72169430288448167066c0ce87c103421dac29781910a6602cc422858b0c2a163441f86b30a2e20b436e888b201211fc042840b0f3200cc1b683b5107502ce2b48191046902ae0cd816f0092177c04a80470ad2144425284e909ce20fc42080ab0b1621140cd819d0f8206843b582bf091614bc2998311052a1c6c38e853d08fe180c41d40ab833614442b485390156168c2d288448157066c253819d0f82131c2b483490a521c54807808d811a183c1b8409582de012404a8127033604942798846812b01240b780470ad214bc1a781a1033a02ac2ed80950166177c3af80db019e10a421388010a961fd2067c1a1033a1d7c3eb803b04c6033c05a40db834206743af87d70076098c15d819b0f820d3c29785db0a7215a40c8834902ca05ac2d288010c5a1c1c074871b0e3a40f4800810f03a2068c148829b0fd9033e0d0819d0ebe1f5c01d826303361f04276834f0a5e176c29c81910a52067c327866f11161b1438d85a31002152c02e87f512fa12241cc851706b6130423087fa81670d3c29780490bb614e40b780470336067409487b9016616943e740b38336067c0ce816f009204a43ca81a10eb600ec13182bb008e15a421487070e361c743379001016e004c0e8409582de0124055834f0a5e176c29c80470ad2025416880cf034206742ef875f100202cc3fa40cf869e14bc02485db0a7205bc02385690342066c0ce819f02521d6c3ca87cf0f8602ce13384290e0e122401e871b0cde1aac05b8015073102ae0cd819d0c3e04a43e840958a5e0d3c0ce80950bba200a04ac04902de14bc1a7819b033a04a42ee87d0809305bc297834f0342067402487ff0eca025413182670fb2175405585dd06dd02ae024809502de06743ff81a10eca099c2ea80ab04c61f6412e87eb0676066c3e6819f0f360d3c1a2848b0166044c06c80db1fca1fca059c049012a181c1be819d03421d9412f87dd008e05bc3ff82670baa15f440584cd067215a432f900f022a1822056c16502da40d408940ab833a06843b282630fb209743f5819f0f360d3c1a98033007a02b405588090a9e07dc12a89c4812b054404a40b1806a044a04ac0b1033a01240d08765012a033c05980b4819f067c0ce879b034200d43b240b3833a01243ff837d05da18a40cd87cd0616067c3cd852f069e064433780b306790256024819d03361f340d087650106203c04087eb02de0254057811501621ffc02385690b1e05a418985d4812b06740cd80490f9a06843b28123101e025404085910fd50256024819d0246203c1be80cf099220440cd816f099a025428687ff05da18a405887cd0616067c3cd81a10eca064439787f305ba0dbc15f8193067a190c33b80b502f600cc01e80dd1012204c1bc814282470674024837d019e1324408819b02de133404a850d0ffe0bb431480b10f9a0c2c0cf879b03421d940c880830e5e1fcc16e836f057e064c32186df016a00cc01e88090dfe050c1dc836d0811033e1be80cf022b14841a2819b033a05bc1be80490ffe178c31180ae819f067402487ff05da18a40cd87cd0616067c3cd80470ad214bc1a781910c121d2c35780b3857e17641b740b1833a01243ff819b0f9a0c2c0cf879b03421d940b780470ad214bc0c885150a26108c214841f012a1754407857d0af20df417a80b10c121d2c35782bb056a) (ReplayFast.packedGroup 6 0x9a4191809f008913364e581d9035a16240d544cb813e0102099c41904aa165a07cc0f90265132606380c91a3511660648dc481f3000c20c82510d0a03e422c431f802a301a099c133063d131e2298d78898b00545f344c3819234e225fc0c91a610c36351867085271a1420c825508da16fc25f830d052512fe342841904aa11b42df829300a20e12060c4ab018104ce00184ef04a21064099845881f7000c002868504aa11b420c80fb01410c7e0018005083213bc342825101420c7c36442f58006001420b82f4897b04ec22c4445889e1112253c01908110c560638314894b032469d44a3802e3612245c743089e3542244c403106d121e2558731078f112c1e34431803610c223fc019002a3002230c019002a303222fc55d1b4d117600d8370886300646a84429802a2812213c21d1f5d108e0088d86884300446a9441f802e303a205c509031510261de8c46880b005c60343bd80260ef2184c44d08960c221f9c44b0b790f9e0638bfe87cb0aec7be85bc877b00446a643a3802a0e760088d7287330e6400a80111a450e66610801917fd0e561ca80150022362a1cacc830032304a1bfc37f002a00446c8437f9912006460c437d988a00446a543798aba128a1b8c0150032300a19ec44d06790dbe226844b1b690d3613a8fda8697113c2de433d889635f219dc0c91a790ce670080171a6d0cde14e846c866b363400b8e708667006c4924331803600646ac432d801e00645ae4319803625e218bc5610aca3a62085c1c7021505de2b0821b02ed0c560648dc08627157429b4311838a0b0c0e042f585ea0f52186c27705e50c2e32c89408613031c695430783ae16fa17bc4ad0aba3db217ac4ef04a204ec05042f38382071416181f885df26ac73c42d9801a0b62176c01b1b090bae2278bb885d3005c0068b5a85bb114c79442d9802e2d720afc39102bd0b5e23484ab1f01046e08d805485a311a43a042c789560d4215fc44f0e850aee2348374856b09340e240ad815a337400b8cb88237046408d849d00b10aa62318870852b0f541e884f909aa12e20c9c1931a1615946764291882a188a133c5f90aba143a131c31b0089097e010899084bb0c6c18e8aa6848f00ac1548421038508d618e81c4844f00840e14223858a046a110c24d05f507d625583c083e710441ea811d07a107be26984db07a5077e15181b50d02213a0e8c00f167d06a61bb819987fe1edc1ea419588be148c22e41938ac6159c67841918322158c2ae8d088323342c2af8d1882f712a42b18f6c82e334142ae8d0082df0ffc1bf40ad803602b20b6c51b097105ae2b38a4c82d30e6c1ce41578a7e0f4204ac42b01290556161861682a30fbc27d414f804e1b520a6c1f5069a07ca0a1c22b0a4d028e051846c826f01841de4129818e0fca093c21d044d04960cd8136824709342cd411585ca121a089c0651f09043e268819481f70c9407d40e9865a142a06ec3bf0b41036e03283a2819f00ac0ef40bf8696152205bc9db016b119c45d40b3845606ba058c431017d02b600c8cb2815716942aa4095885a0d9a046c4bf0a3212f2037c02b0097091c0e2404988de0dd2023c4d70c1d00d60cd819d008e15a40b78049006a049c094806f015e0234025850d0a2213a43e381510fa60bb43048747205a06740d0819b0eb6162c14a87ce811b0d24294860f0ee5012e0cd819d02de01bc0578095009200d4093819f02521e5424581a10eb618ac02385690322023419883090f7a02ac02587d30c121d2432284290b1a1f3a025c047012a18ac0b78049006a049c094819b033e06743ca848b011a0cc405580b10d420b5c19a81a10eb615a40c8804b0de240b405987c5016a02b40f740b580ea0882059c04b0ad2066c0ce80b28157066c0ce83490a52131430787d2811b066c0ce816f012a012401a8127033e04a43ca848b03421d6c31580470ad2023438e80ab03de0ba412f80b10a26131426187d30f8a02ce2bc859f0f9d02c63a58569033606440ce85170c12012c3e940ab833a06840cd875b032202ac28b842308521f142be87ce8157066c0ce80b0811b02540b78049006a049c0cd819f033a04a43ca82bf03421d6c3158047032202ac0f7808d0163131426187d30afe1f12046c16f033a066c02480350252064404a862b024e06843ad819f0f2a0afc05581ef0916011c2b4808d0fa602b62bd82350f9d02ae174825f0d5d023604a816f009200d4093819b033e06740948795057e122c0d0875b0c56011c2b4819105da1824357874904ce097c32287cf03de108c2be87c480df02540b78049006a049c0cd819f033a04a43ca82bf091606843ad862b008e15a40c885ef09d60c3403787d3098a0bb430487490e96191435784230852097c3e287cf0afa07ba037c035061a012427585ef012a05bc093819b033e06740948795057e06843ad862b008e064403784c30f8a15e42bf87cf03de099c17489c680df011c0b78049006a049c094804b061a13ac2f780950336067c0ce8795057e122c31581910d66145c3a690090c3616ec3e5819b033e06743ca81a10eb614bc290847901b202c2025c19d0342066c3ad842308521f142bc87ce806b02540b780490bbe0afc245862b008e06840c8819d011a13b4092875f00962004133842900de1f6c01a80cf098a130c1b8857f0fed))))) (q (q (q (ReplayFast.packedGroup 6 0x37a34dc19d03fa08640388a0710de1ff2345c1a1033a1fa43bf8071114d020e0d0819b033a08fc3f4882f0efe229c04180710902279a288c12915f62b045548a210a220a8231ec63d05411a264f389ad047e02943bf468784323d5a33bc3ef06cd18ee0d0819f0c7519c61cf83688c9f007c080407587be087406640738342066c327807300ea01f43b480870ee901d60d0819b033a1d74043875a80e7066c0ce8075010601cc3dd464f8ce201cc3274671834206743bb807d0ec119be4de86638016293a330ca290022273232fca3f001626b2329ca3f0022279a328c9c5002227fa327c19b033a1f9c04087c68c77007c02b42e78c7628ec00589a8827f04fc173464d8a4214a425a45798a4214a410580650af1191e00f82b68c8b00244e446438a4214a425c4641803200544e4463b801e00644cb41f784e207da31ac01d156518ce26d845a8c0f29f4303462d83aa0a5c0d645db892e176a315c04b038a0ca402241e383c6056402e4629835a104c0d7462780c60282111c499044517be19281050311062e2f7818b031a009408242d18c4e389c1688f088c4f187c78a84af1c51187e25584a91c61187616181ac8c37089430bc1e303550c0e138830286f728d400889dc858307341c8837a84c70b0413145a78b4e0e4a158c253056103e603080f9000d091612782448c2b185430b84ab095a3bd230bcefb095e3bba30ace251c3a12a470d461188ae1652307c60f1c16381c2548e048c1f3f0c25784ad1d01182e44d84691cf9182603482e31f71181e01580fe8c0b0aac0de460380d20842123c0c7048d17ae06385ea8bff00b40f9416d89a605b422d45f79fb212e223cc47b08f2123c1c245ef819227aa153c2a7051917761148fbe8817074c2ee4097812e102c04d420d85ca019410645e180ca3fe22efc2e30c45177611281aa8bab07640d645bb805a11c408f80fe8b5f1694076c5850b020c1407645ad89a6123427c80d48b471c647d481f4898f112c263431f80320c7a242c06718590f3e21683ce866b0084242433186620cd229fc65106d502a62b280a8877b158429f4137802a0ef2069c56501a5028e0518027026d04a6015812885af100c16b45a1805e12122cfc0191809163612681c0885f10bc2ca4245848a01122a9c2790b55145e2088388844f0784113450f8bee18ea279c01518a913ae2d2855289a3031c6eb44cf8896230a252c0c91c5d110e2e5855886bf14dc7ce846706ea0d7c3a143b183b2070a184c38b057506d6233844281cb05bc22340c18032039406481b51a8e13ac2b280c10986132423484f30e8506d61d88019061211a425281b5099e1342279c8791e7a0d7c15d44d1889636ea267c5650ef506d625283b10612006407281b51b01129618483b1003216f47b784a50a6e00542b28c18894b0064072831e8613006407280c71a4213cc2b284ad06123db21d8c019018200546054395872a3c3c2b38ed6872b15942b18ecc86c312ac1b08f6c81cb039417bc00305120ad2168c4ad1e1d06d625681b481e7119c44e40e58032030417b82d101ca3664273850f1b7a3694234839481cb031c06080e51a4a132427980f30217119c1ca40e581920304151846b021612946a384c3095203940dac35f1efd042e23582a301820ec426780e58006110c3a183e50dc20e2c1c786571e6614ec072810b03690ec66cd8d93072b22742b1870285a3358c27b850d0a4e0b446b242f78032030406482f7072a3664273850f1b7a11a4256889d07623dfc37283ff071a3d6c37383fb1b66157426a84b91b6e116627e83998b4a164a1cac0c706b60e6406483950896350c0608459099f112c1af8f7f095a36ea22cc46b018e366c44e86e105ea195c2678cba872b11ac00284430dc23ccc490823b0516085217bc0191ae2290427b8a310036352400a82f709e2304a0efc46b03bd0d861b08f4e8183006422c801b002a03041ad8c03072a2724278445988b2145c0648003000a134400c8d7688b3006428b84591b02158c6bf833d01e916260b286a68a2f03241ad8003000a134404685170b120a2c0ca80191b46369c225858c8b13000c2c48517819211fa22cc35b0006001406380c9051613440468309032a145c22c8de51bea1636256858c8a2f0d6c0ca8309000a000c06484d1011a0a2c00c8517099213cc255858d85b623fa2c5c5a50aad0a4e14985a5026516262b388568aff3eec7ba457b87ba318a2bcc4b7006915b611584508aa33a042b18e928a9b152c76c85631dc5152e2b285671e3d135e26b85808a9314fc33e8ee48a7f15942b38f228a7b12ac4a881f48a772d9c2b18b5a89e3001411584f08a67158c2548f7a8a4f35c42b18d648a2f031c6904515819232c2289c0c91a7d144634184a10ca5143e0638d2c8a1b031c68f450b8192031c6e644fb8192385227bc0c91a65139e0648d44879f149428e843309720f3a242c3bf0909030606084f70032000c00284e7018a28b40f944f78242000c00284d089cf000c00284e689e7031c69744e7882207cc1c485210a5e11e2268c41109a11166063845881e7031c69340c188520304273801907b6157c00180f309db03246a344eb819234d2273c01909490306214800301821182268c295071103062af80c0899f05944a040c187b60302242c4851db6075c53581c3035a) (q (ReplayFast.packedGroup 6 0x14ac291836907e9098e17c8262864308940228321065608522d6c49b0bb109b62808128832f0c6c0d781ad0586065a045cf3d0611020e5738021075a2514352808300b210dc449808b04d9143e0d78587051e143a2c1c16508d21a9a2c0c5cd1ec5054e20881528afb031c15682e3051915e602d8a3306d115be0328549845600ec1098211035e1384135831c8a8f0fbc6f54541896e10fe1f780a4885712ec21f842b033914fe55081088a6b00b41c24131880604c2297ceeb19e914a61ef80cc8a430f441e680670995147e19586228467160411985848a230d0c31144f1891e0352266c31b032d0ea61d48368899713fc0c644c7827a050403384b4893f10cc06a4273886e09ca169c49f05a6176214dc1c506520cfc04f81c301fe0424249829b03ae047a18ec2f9063a011211ac1af035a0a3411a8196806b00bc0e083bb035a06ac1918034896f041c35a80fd0ced12060b9822908161824316804488fb0bc44ed42058bea0814309823b0b3511d624d842d01a9104e2818592880f1404281859a87c7005c6bf43cb801a2e121e1c5ef03190f0600b8d4684eb09d42cb43bf898e3b0c2278d72867b0cf4763436f8d2e19b409642dd87820efc1b782dc87833bdc77f844f1b150efe6c5836f1b550ef61658118836f06dc32c80e686c70194030858283bb07f415b41db83b60774022435388560e941b3434f891a11d21a4c4a91ea50d1e1de867d0a92157c76e434588063f42173c40301090b167c781b2806b00d42654245806a0912143c0350b59098e01a826284f300d4314425f806a17fa113c0350c55088e01a84cc83fb00d427841f3806a07ca08ec035023907c601a85ce828700d40a141a1806a19220cfc0350a7d067601a85c0817b00d405e419b806a15ba0cbc035082505d601a8540809b00d40264173806a147a0b4c0350a8d055e01a816882a700d429a413f806a055a021c0350085010601a8040825300d40cb4091806a024207ec03502a5035601a80d4808b00d402240eb806a03841e883d506c616b41c040df806a038449887230002037a070c39b07d20d9a06fc5ad07a9032e1f7836a8107089c12f80eb04450206031840680fb06ac1b3857d0aad01c61178279035501b608082c5023d00f625483c0806b01f4040803d002200244cb83bf033e020c0d08727147e01c401a852f0a420d3c1a28a4508ee11a406582b3034206743f8806d0f01032e03881a1033606740cf80e1068e01b430c403d810606840cf80cb13ce1c9c01e898e8197272403e800b131e0efc4ec836d00e200d42978521069e06741a2819f056627e423e846f05461fc406587a88103020406f808300e206840cf89c90016263c39389e708d227b206fc0110012020c03881a1033e265c522872708d228fa040c083006a14bc29081a1033e0204008800901be03f44cb40818102020c01a852f0a4206840cf89c90016263c07ec72708ed02060cd819d033e1f2c3cf80cb139101f603e8013010101f61a7834906a60d1403e89d481bf06840cd819d0ede01b43e540db838e1a42052c06302e902162b183c28107020c00a80111475020e32089e280e300d4330403b845606aa01ac03b010a00d44c7403b802202144cb8035806a0e2c31d4035806a19140058035810600d4052803b00e102964f38013150d00ee0168129069e06841a9819f0c7607c402a4035818e00ec06d8521033614a40cf8653005a03fc15b8007096e15e44378034810b002401e4083810a020c0058a44810b020c1b680c70a5e14840cd819f08ea193c4d8408386da031c01d80db0a5e14840cd819f08ea040400f8083010a266a041c0a50106119c3314083814a0dd435f86e5010502960cf819b018e14bc1b6852108ea040400f89bd08ce276c35f86e5113a2702042c03b01b600244e84083913a00244fd4081802e272203ec011145d00ee01d8035033606741a48345018e01f4000813e80fb031c01d80350336067c14380fe80e3263c009899c807706840cd864d007600940318417013100ee06381290336067c01d8463020200b40388a9f1552119c54d4071833e066c063803b08c604040008103053a01c40cf819b018e118c080801f005a19bc233865e80e314842948ab7142e0a8433f86930972066c0ce813d15fe0b5443a403b833e14bc290819b018e00ec14e83e2807b002c4e4403b86a60d14094825900761944326834906a608dc063803d00e2405c32140718002007c08382e6807b067c29785210336031c1f1864d025212841ff83cb000e407401680fd007a01c4240823f1f022ada038c1a10d122ac201eca9f1f022a6a01dc19f0a5e14840cd80c707c60d4c1a2812904b219340d0819d0076282c4ec803d078a0f2c003901d01fa268405287630ef201f43c5403d818e04a40d0819b007a0f24003901d01fa268434580a5110e1e3a01dc511033e14bc290819b018e0f8c1a983450252096432684a10076001c1e483cb00e2285c22386e10e4a1724039c6130b3501c601e89ed0c7a277a01ec1a1033606740398173007a229403887e4807b0204042885080770d4c1a2812904b219340d0819b033a00b400f80fd0076283c4ef89a50d16029444387630ef21e3c03e83c50f1500ee0d08083142227144c9868b00761de40fe82190f0621bc503403b833e1a6c3d3803d0076) (ReplayFast.packedGroup 6 0x3b0c70e821d05b63ebc34b866d1eea361a075c0eb082204bc08e851707023fd400084331bd60f5406f815709fa09ba08ec12f01d6104408e8deb01c2037c356826f0a0604a208ec12f07ae1044016853504be11cc0a984330d5a019c7618ef71df631fc70e8565043a0b6c7d7868f0e1e002408e8bb6825f03ac208856907e2151c7fa8471093d03ae075812f07de31fc0ba85750a2d05d62bf80eb025e0fbc2088c7f07d61a2406c84630d2a05d437383d51d86000403383850c9e0edc2d080131cd91a56075812f07de104463f848f070a15d60118009176d04be07584110afe0fec1e883cd0002019c250851709f2186426980cb1c3a33d477d8ec302ca159416d812f040b19ac33686950e7e0812095c3f107d6035208ec62f04de147c2ba40eb882215fc07586ab023a1b9c1ea800100ce0e1428b86ad1c3a33d477d8ec318fe059416d821d1f5e1a5c336812b0296361a356c0df02ae140c304411d8d56104435684b3023a038406f86af84de147c31185970686295208ec4110d560474011849c8d5b1aac26a84b90a3a13f430480df07f91aae07584110afe0fec1e883cd00ce12843558e1d19ea3bec7618c7f02ca0b6c10e8fb08d5710441e683d10002145c27c80670bed03ae77b8c9f01d60ae40048bd481d7104477b80e101be09bc07583850a2e140c0ab40eb9dee037c20880e104de00041ea80eb09fa055c1b44423884631fa2a3c5471bed1aa60058b448d4f002c5ec45c98546172449046819a92004c60245c98d021722351c0230b811a8600a8d728d3f00446c7469d9426004400a8d868a871c9437d85cd0b86150c309859d0b251a6e2538137180d1a46603801918d51a36346801300122e32346c94b188d193e6f58cf51df2387475489550c9d127e29a8ff508e6127a345cc6b00122e9a344c41103760e642d284138a3e104420984fd0a2e00041ea40df873e037c1b442759fc609d411b40df8822037a18dc323063608522ecc1d303aa01122bbc39f024912461ed857685a717641698491020918ce1b4863306cd060e17180448143018c0528081082e135426e80a1030612e20fecc89019230cc63f84ad1812031c61081fd1ede2274222846b195507f61898c83181214dc2b28c6b03fa129a33fc4670e25090e121867d85be0112337c0291f2d198e00b8c0a8cc315942b18c6e8cbf0e3c267465985ca13ba329c4670ef50c3e187850707111946201867a8c9f05940db40e782ca11a407340a1804a028223bc05f014109de247847684e70d0c13b413b80d20204052841709de094409d821104e60272326c4571fb517162e685c487a71a341e983f101a917ce2f98d4e8c93314c0088d5a8c8b35240088c428c8700646ad463d800600140f9463b989e00446aa461185b60de2305c00b171d17ce0088c488b77002c5bb4587882a03522c1c6930152369a13bc277012d0b2616782c88aab3bcc0a98ec68a7b004462c452d8956111228ac00b1679144e00b8d8e8a0336240088c80899b0f5c29e44bf802e3642216c02d0b76042205fc391039a1bec05f44198b521552207c001000a041207bc32501ed0eee0ec83ba875700bc136c6730742103c1368384868b112c1a2432184520c82078c56301e103e601480f8861b036430543018ac614b2071c0e3035d0a4e013829284b7032431d41dd82860772120c2430c21059e16184cc824b106431e410f81460492071c36b0602161a043c00306a500e600180050142026401c83ab152d00e60018005085a2a7201bc00900161b8479e84691e66195c0018005010e043c602837506ee00e401b83ff0366038c11d816302ca02845f3410f810e0024006800b0dc23cf423488dd0dc606c400182f7021e088c608410f88d225cc34986691a9635742b280d305b602a425685830d4e096c09685f302ce0904186810e810f003400584bf0dc23cf423488dd0016021c00182230a25021e3708469001613dc0058f330cae3cf4001800506ea0ddc01c803707fe06cc071823b02c6021c0508514829b07e40a682c3154d129e00b84a68827140420942c59cf60b14728444d80262e4a21bc44d04c10fb65ca800b1ab50eae21b836682eb135427c80d480af0eac1b4849900ad01360b483e907da05d402686e6831713fc0c5464187de3f8433b457f80c600a40f9436f895a15fc2e942cb81520b6c1b7405d80ba0b2c5194333866624ec725409b84a201841088273013518f601483848c131474304463b85ca0a3208cc2cf0231070601781c085370abc025829b008918ae01582228c5307ac1d6807c86a70e7c1a9445388a634ac6f6844d1bf1114e3148d2908a637aa314c44f0896348a30cc3cd07a2019c25c4609882a09ba1dfc2f100910cf61df833d1dc116de28e852b08ed10ee1e6828707110c76591801116a9027e02581c5013e0c720ffc1ff0b6d10b6216843b013116f600b8b5486a70e1c1c2835304d90aee15d838b11da16f21a4c563069117fe21b8aca8beb158c20183488bdf213c073865d0e55173e1298355064e07121cbc3ff072d06de15181b68a47148c2e0c019002a003c58c45238a462d5c0048c088a4700440058b24865b0cb424ecbb70016361a1facb43001633021cec39d18d5010614b804084f7100c13d836a865714ac7e441e19f3a1b4c39d408383c2020a17cc49d0932))) (q (ReplayFast.packedGroup 6 0xce418d849506720d9404181c1080e12c427c80cf048610ec1e5824990f23cf4215840309761c4a121c24d020a06ec21e855b06b1033e041802b019e0abc06381c50492090c07f828d0dae0ea408f44bb8e9e119c6e344b19c1638247018ccf0ca2381a24ac36501460702219ccd3120a3342215c00d1671104e2348f8c84bf21b479d41c184be104c0e0840708560d9421984950962119c29b8f6f1f26134a258c61f054a370a24ac42b00560abc0e284b108ce125429b85311ede100c37c846d19611256722865104aa3352219c40706720d947018dff1c16183c2338651199e11b41578dbf1efe1ce440e43878c3e0a9218fc6eb0a6d097e203833906ca0e1c7238e37063e0e8412f86728783002c5c2438786ca00bc203842b0672104c219831b070e0e8433983c104bf097c25d4433892a0ce2209c4331c0d0e1e20985371ede0f04254838706a20e2c69f84f5169d14c629b83491ede25346a3451988d63e4a24fc8cb17050c6e017835285f7002c6a242e788d20b9a021c027049601842d882fb0636010a099c02f024a04cc24f85be83c70d240f18f9287930ffc1c583c889fb13f47b64517895205ec27ec4491eaa0daa27cc00d16f513c614e85d089a738c46a38dcf0696391202dc3ad00b511361ff834886cb0d946fe80171a650d960e084f9089a0ce420384fd09e20f042b184a91eb61b9428b81cb01e20f5c26983510b0234e41c5846706c9145e69f8e2b0df238ea28ace451c620d7471f44f1889a101c19c84f90a2a0f042b18f5b0dca13c41d08023070d1456006844c8a2303c446a817a89fb13e42268339080e00341e08563095211cc27e8b8288e711cc4a244fd86a22d3a27cc433089913c600b8b4e8887071c22144d3802e350a258c0131869113619c84071c16381c2b18495089a380a24ac26d091f16ec698447987221602136c02304d907b62c581ed09d5104e0068b828673104c19c4473889205ea238c4671f250e1e1c3845b88c63e4a226c4671f190f6e1ed88a08877158c2af8e408867005c69e442b8ac6159c70c44138036238a0e0ce09002e35120a6c24d005e0eac18781c104820532082c43d0a0e06ea07fc0ff0a62041213bc42b06cd04a62db827702510aa6225826083c70ffc1544101819a17e41eb8a7680b7016c058c1170c65023e29583f880af007c1d089350c6611c402b84990392078c080808f01610d76233839106ba2372208c8ef13b51036233865e880f34ec0088c3687e300bc11143c989d60e642e587208787119c3c943b78abe3d6a1cdcd31002230b21c1cb7f001634fa024c38b00910c7e5c2800d1c110c160748592856f13e42784287889a2cb20a3c631028d09c600b8d8084df0f0c080425f88c60ffc042421f879a10342c34205887219da023cf610d6a011c2c241f386ce0dac19a8223092a0ed2023c305008d042628c851b08b501b603681088393008c1c141a78bf234420cfc14b0595016e00f805a82a7087410f8c4c825f09c43c640eb8a4a14ac22d839b06d103860ff88ef0b01037e0d381bb0b4a072412881f10465034e16d84d281971044069802d0a6a3fd42398153025e10e4065849f01c218bc13a80df126618bc34640e18b56144413740cb8822034c7fa847108e614d4097843901aa118c12f8067071600b40a980eb07721a241f883cd0876128406580e1088e1b840cf81f3040a150c2aa83cf1e09081676283cf1df907ce76483cf1e0d067e70f8e210a86388a070c0eb01a6097c2088ff508e211cc29a812f087203541f8802d0876032c231806702a6005400c837f180e0f3c60040d381c218f406981758d460ada069c0d3063e03860f9820501c20f240ba8287033d0e7659182958016301a102c20501a60e72102c1f3082201a4373829502e907ce208806707aa0f4425984b1040a07cc1fe8435025d07ce069841100ce0f540f984b307a20814011868b0822019c1e883d5096607cc102802302861a321c0c00b1b1d06de28a8cb881a703ac208857f0702034c1ea83cd0002019c1c28517091e10cc23183c9082611e4344812b076e101c11d84fd1e0e32247128cf902ca06dc75785a10a8d13f61e784fc88f3104406983d50002145c1e483cd070a10cc1fe851908f1151e0098e7489a7159425686ca882737c41e78dc0879310441ea80010a2e0e141e683ef0d59034e20980d302eb104428b81750002037c08383d104b20812069c41309420e04075841108c60a541e484d3057213f4069837e89fb30cc0088d3689a7104c27c85f70a4511fe008801300122d42209c41100ce12cc0f983d10046148c102c0df07de08121c0c38100ce104a1c0c47f082203ac1ad817508c60e041e7c4ad01a50e061ad837e82eb104428b83810002008c1e783d507a2135425c83fd0d1205d2069c56505b6227436586e30c261a4c2cd823b01a503ae21480ea893f153c2a9427583560bf413a421f843e086c63844138d4607ca1f5c3eb1e56159476f43eb8aba1584771425989fa1822102c411025e10d435741758a3613e41db838082af002c6d4412f8822165c2098592823b188c12c859a81d7104407583fb07a20f3400080670942145c27c861909a604740658efb18fe3b0c70e856505b6361c1028f74823b104407583cd07a2000428b84f90c32134c250806707f60dac77b8efb18fe) (q (ReplayFast.packedGroup 6 0x9342c682b508a2059c10a429380d212da144c5a50465033e0e380ce84e3002c59440d381a640da12ac00b1b59086629b80170da63dbc0cf8d9283eb36540058bbe833f07d425588d6821711a429b87431f3a042a09ac0170026304a039c073051211b2085c44906120da207bc013002e3062069c02704aa11b404084170c4e04d421280f6810b104c6e9407381460a4c08582ef021601cc2048e5880e7042c81b8395033e0954236808500860abc00b8d991b36364c692846b106e034c1ff8072810b11b414e802704aa40dc0858395033e0abc10c80171b32364c692846b1f26021437083ff0cae11da10cc0171b35067e73e8e7f1cee11b4157889b1f19042e08580b905e5042e10c9037033e1b7c021842107c6042c138419fa06e086436f8043033e1334219419f8b7e159425686531b4a067c64c44cd8ace133236fc219206e11b402182af0a62161c36f84130db11b7e6ee86531bb51b761c888de8433017c812419f8432067a10dc21b194d126601184990c651b6e06490168dab251401c46b580d20d62180c1a9062509ee180844904f519e60048b888c7739c444682608c0f018c7a2448988d21222123c2170da905f6157817d0cf2091c303451388d20afa05ac46707de02d21c6c067203507be0028540808f011c29840bf839a0d7205ac67706d60e2c22480b506e9011e05f86d9026e15941be806903de011c08381510b1e044a0f7c55d1aae15740088c5082a30fbc35a8151097207bc1b540bf8be614c405f82f30666241472940bf85e602fc0028537033206a428a40bf817e14dc289847d0c760e3421b8d548c7739d43298e0100ce06a205fc0bf120a18ea31fc4ad06a118ee67382a18c6a073a05fc0bf0c75066629b8f6f08d2066431f40bf88aa3e4438086931eb61ca43848537017e0df47cd82a105aa0a74146828f0db635746ad8d5908ce16d42f185c28db73dbc7ce80110486314a05fc6db1aba02fc69886531ab502fe03484551f22044c6ad823b017e24845a8901b1a391b6e03485370352004462942f585ea18d224ac16509291b666ae801118a91b561eb80cc817f02fc43c41e39ede078a221c46b08851b36000835285270a4c09946cb90f6233c15e46c982d62ff2362c3df01e11ae635c8c7c8d83325c0088da28d7300446c246b7802231a2359c1af045601aa279c01b09e515ee51e857a8d630e2c22146ad964a00445ab4637895e0b6c31b46ab895e0b6c7ba46a38cc231ea2e3c0ed06d5110e22a8f9105463d2422185c68d3f002c6b2451f8376147c1cc4477940611da34bc5871cb51a565cc800b1abd1a3e61480111a591a3662e80111ac91a266fa855d1be519ce2ae8ef08cdb2f440048c9a8cc731bc0088d768c230b6c74445bf802e369a25fc01b097d11fe257861086cb16fc60241cf86ca11fc0e746438d3e321a29ec53d1ac1144e289801b0c850e061c08bba8cbf170434544a78b822a2209bc4a708ba04dc604464f80122cda262c4c517e2004465c44c58032131231ec63d001a257a31ecb3b00122faa318cc1d0022347a317c62f0016004458d462f969a00245ff461996da002460e460992322cd40088b668bff36040058bb48bdf3e9c599801116c917465d2800918cd172e5bc8009185d16fe0048b528b7b3ab400a8c668b3f00542cf45bb89e639d22dbcc5500122e5a289c5131ce507de0d681f7035d008e01183a105721c9c2ff80068b63157c2b18f00860706b418181ae8b27159c2b18eca8b0f159c2b18e668b0b157c2b18e988aff157c2b18dfa8aeb157c2b18f2c892317e424845699766002c6bf455b85321762159c2e500ca04542ee863082ab055415945458726071c2ce85448aab159c5da429b818e0a6a11ac62d0469054e0fd8152808f0fbc02341b78b8206da2a9c9330d190a6e015829a861f00bc15a830f0245151e5a4800b198d14d65c88009189914c66a88011189514560638dda87cf004c00b83e689f312ac27e44f580be3d0a261c0170985134e0088c8a899b119c3a044bb88ce11a46f7413b928a04ec35241a5847e0692178c2f10cfd0c2e1858f4889633e7446e449588de0a8c2f741a5834a21ea219c0170026305a215c01700263032210c0171aed0bb600b82ec883f003400b8b64882300342de4409802e35d21edc55f07b504ee22484cc813704ec0128417013602921b8c37108110ea61d48c1a880b31440088d568797190c73943a980122daa1c3c0cb19bd0d9623f8b1f0016300a1acc53703533dbc7ce846703510ce6622800917150c6e10e82bc85e7108462642e797d6004465942739f3a3dbc121424b8026005c5f342498dd21b0c121c4110369073e00b800d163106960d282bc8383004c202414f9f7604b20a6c0130cc5033e1c58a5a8173004c20f40b180c20944108409780c23d1a025c1f9037d010e0a680cf03820ce41b284070086012c04b8e2f1c8e373471b82e719ad025e0258243012e008405885631b9e38c47228cd91c7e0ad423784030b9a0a7444840b190f21c0479e86cf08661cec6e183871c51025e27c82490ac62e1c71c8e3f039e1452025c02b055e031c0e281c3009603fc16481f900a7014c0584043804e053c02185b10496018415782ab04e6025c179805101720d9c4e983688487028c258414d819e0d9419c81c1005e053415a40cf86ca) (ReplayFast.packedGroup 6 0x54e13681ce8257157448241278ac609ea072cf6f1f3a03941bb410f88063d4a082c04b0326076c082810f02a60f2c025831708ce05bc7da8e51062e115434c8e631d363a54095823f0be2049c242416f862e18ea0a9c31702a6393a087c10500960db40ed83b9008e064c1e5897b05da3e4415b810f02de078c72485651ca9078e23384cf0716162c0e38fd30d3505be73185651d35043e73a85651cad0416025836d03b60ee40238193020a25ec1e58069021e04ac0b785370dee15742dd416f88ce3e747b78a6102de1102095c23306b1043e7388e751cde043c18986531f3a38040f18a60820b01a4082823b03da0ffc09581c707960db4025897b08ce298417686bf1f221b940d982c50eda392a095c4150b4a02ac2c5849b08ea04ac26b83d283db1b9c22c851e83b7064c0f685850a6e1b4c0ed8e731d0e0f6c74b41db8b0a14dc369822d1ede076c23382f10eda39aa116ce6d1d020f6c74641ed8326091c116819300960db40ed846704be39ac02384cf081a0e2c5c781ed0a360cac28f425f88ce19441a28e74848f39b4740855108063cd41ee8c4c8327012c322819300960db412383b9008e06ec18b815304be3a5c732831b18a5097e0dd83171209054e7468e5d02a60af2123c193048e161c0ed825f08ce0bc4245425f944e3a02123ce91045b3a1c2fa8e9c83b7076c742419380960db40c983b900d2011c0dd822d1d223a7474b855d033214546ed8f7107d908b6025836d03260ee4116804684673a6c2ae8e94845b06ec17986b503f310142ae86d883c70ffc0a4824707f5064e0c9853083b73a3c3288e9a81af17342da80d70b6506ee1f784088327289c0a8c5630db1043e73a855d1cdd04160dd843d082a03fe2b5862280a711bc35883be8097012c029406f8a6e11bc258405383260dc2025c1930096338c0298ce119d212a42b1806e8107158c209406f99660d4467240538326012c6718ce702a2064c6748cdb0aca33941c38467057e32ca025c19306aa012c73c80531d02154451340538326012c74883551d26054472e856500a6376401582af038a313411d87011e761a4c16d81271c0e3a341c6810480a7064c0298e070192019c449853480a7064c73c846f1d2639742b28e8f05b6014c01080831d16097c3c94053832614d2025c04b03261922025c3550326012c02981e30b0e01bc73f8e771a9e39ec042c4a906a101be178853080a70d54025819303c6019c25b831700ce064c1ac85f28097014c0258083032608cc1d4405386aa064c06c830d08f6014c021860f011a0594223885b0dc21b8c0878fab1e7a1b3c1a189010cfe184414440538096020c19c404b86aa064c025806f0042021402983b4810b076c010819303f20214029c0c7055e070c0e2805301fd07e60c9831707de19dc116836b071637546e984490c4d01be0c9835500960eac1da80c700560abc03781c3038a07e416780fe876b37546ee86511bad0eae0c98151020a0c5c11980859baa36fc3298ddc80970d540c980d90096076c1d580430b0e0d0c244808504363a221d5c1930686241405a83168687380c72c821b1cfd012e1aa80d908f6064c18683390086183c046816510b6061c1a083430556012a19cc19302a20ce42db821b091d0d561d581ce8097094c025430f8afe1a22110cb41001632fa0c9c01b0325086e16d829083c709340894193826e078c00b821b032632fc0f1821b0326088400b81db0a9a16ba0c9c221002e0c3c0ed81930a6e3dbc65e8cc908e2331a187c2210026076c29f82df8cc21a8c16bc5671935086e00b8013181e078c11080130042086c14983ef0cee0dac1c5844907ca08b46148c1f18561594482421b80421b6c0ed847708aa1a642498905187e086c656422184420b62164c46f16e1088631e800d0592088411c8905083d0886164824d0442044c16b804285930034009836d02a2041423b841f08ce0d6429b80671ede2cd444e8b1c856302a46694105820a09961f7836706d61904102c3b5040a03b2119c2af0056031c164422d855e0ac411981c483b7020c01082b50b1a093415581db05be083c116835504ca141c28e864d0c710bb6361872b07910ade29b83e31eb5086e16d80a90d0e086a12cc3d507a209641f486ae820b12dc000810483c7078c0a6429188d61622120c5171b35078e120896304820a4406584a30b2614dc00b82ed03c63642148c24112c6005c0658d85097e1134187424187560b64065800d002e0ba42888b66847308e42b1855484732f442b28baa82a301a40a8410587de0412119c3ef046608142c783cd0cee14847ec82b70bd5088601582af05690546126821505c61144110811302a208e422b8241052218e2144ce6705de396a082c28902091a5e73985f18be2119c1ff83ce84f7100c13d40858b0e396c73380851cb9195e7ed86388c4f15941f28ddc8b0b1614744855d1d050c5e18b8e670aba39822c3c5870d2e159474445af944e367229fc53703c213364828c98892731c463c8c7b0ca630c223bc43318ea157463d44338aca1584654413187be04c2212c0652035108603384b6881316bc1b543e39f3a1ca41e4416780ca059a1e4c46714c20f244ed430997ca15745f042d7801a004c16c8b2905ae2c6a177c4030e790b260e280ff0592047c28d84930a7d041608281c482cf)))) (q (q (ReplayFast.packedGroup 6 0x2eb2036c06d00eb029c13683b7014e01d410183a1057224d431983d7091a0e5c0e4420581d60e7c338895b0c66136c24b84eb07f1080e102820309463062102c4570407159c28b40a780ea014c1ca80a71b263c341018bbd149a0d4467d80bf05a1080e0058d92814f029c12085171e360d44526861f1a0a02fe06484f4814f090428b800b178d01d6053805300ea152c0938203017e34f46ca8db1095e3d5415c4203819213d417683a1093224d2093c3fb07a901d62a580a7040601d452681270192004427a8bf68407303c6d884d31b5901d61fd8b2b17ae2f5403a8bda824f107c23f406d801635e2029c0530cc6014c101806d0882049c69a83db09f1049e09380110d45049e0088c77058e30c2036c0c909ea0814093806d1b01049e0088c7b024e2fba102c54d0619080e029816b873a004414a406d8bea32da029c05300da029c0b5801d1f2e101c3608203181a369c1f284ad05b61c041b8866900ee04b2101c01105ae18fc64d416b80da05ac60683e509ad05ae036801105ae0de2053c27b192901b6053805300da05ac101856709f2159c28b8d468407080c0088c3d056e32aa101c0110ace24141638c3e82d701b40b58567019213d41018cc909523d3c663873908f9080e0b5856700220c0c204406d8ace05ac0368db1197e00747cb84751a7901b6036801d1f2e02fe0088567194a11d461c406d82d6159c3148d1517ee286450a8d111a1a1c046898f5b0dfa1a4c38487290de6035c2fd85fd00da085c10182010bd2178c11e8f4f1ea6170c2e283d908020a7a036c1af0a8a06aa029c05300da12fc606406d80a600441384053814e0814029825f002205ac1a384b10992350c6a38cb1169e346c0128d45017e19ec69f83ff00d9097e102801107f62d72036c3990a3e03a4281851b00d9014e102816b00a60044258862f0cea193a029c56702d6097c5ae8cbf0cea36bc69482c100a636a212fc011040b0814249834704be30021a3c81f08ce17ba12fc00b163908160b58493040a30645f380830cea2ffa102c489010618bc0058675162d029e1a380a7040a101c12f801106e208746d0405980b6016400e805c86e31c04008858284f700446ce425f992a326c64b863f18190816102841f04be13e40088d4084bf13e412f80111a85097e03a80111a8d081623f84f9187a081461d40a784be0d1c06484f504f60dc426b80a687d7016c02e40a78216029a13dc16b04f60fac0088cc487d70fac0088cc287d701d4266427b814e036424d425f868e097c13d83b7899e2ca40058c0c84f70edc20f827b002200245b0427b890a01d427c827a876f11fc1db820508b10ede597800b182508161db84f90dca30041028c4084bf097c06c83470cea029c1f584d7949a004465e43eb81b2029c242816b07d613360088cc887d705ac1f580750d51029e0538379949a2fd2053c0a702d610245f38303810a2fe2053c16b014d097e1a38303099a097c20384d70cda12b416d80111b460de46d044d780122f2212fc41f0c5e11a440f808304bd107e26b841f0c6e00446d544d79c7238d403a8e32899b133464a810b1849133623f862f08d2020c40f8c4088ff32946508c9f08fe30e2097c1af025e06b2181c2ff00fe12d41a380c905c2051402f8303099e05ac31782210012020c5a54303899a05ac24d42ff86060bfc25b42e185060b840d78a75035913362668c94896b3f6425a44d380ea36aa267c011097f00245ad407f821201fc1b544b789be138c1b544b18106128e0048b6689372fdc5f38be90a262fe2249c3fb165512460088b60891f1164242c0110909116622c8c14891717e406b448980162cd2117c01100162c9a061c22f0b4d027602280c304ae0272242c00916c511d638081610d260f5c0548471842e038a22cc00b1661115e008891916690a5614a8b54889b01140f88616888b0a5c12244419af20044638443d887a321400c8c14887b00540088d8c8857329420fc0111b61103664680111b290e8e6ba801118d905761d1869080b318a402c405d83d6408450f83ad0d4a25140ae805c880b134c6c940a7880a2fda02cc1eb20420eb417e80a700b110263648c9a880b19d461343fb8016002460743ed949a32fa1f5c16b17ce01d46614205895211120ddc3ef0c8206ec33b820506d50a56004829487cb15942b38da687c7032c6ba42d78aca0b5a1edcd810ac635da1eacb2b00222d721e9cd7900162eb202ac1ab05fa029c02a43a983d60ea21e8c5b10ce63bd21e5cca50aba327a1e4c55f0aba3c7a1dfce390aba38ca1dac2e30cf90ce62ba83388757032c6f143a98b1616b4055438781963bba1b8ced9149a341a1aac05b05890d162558f58868709142cd432b8656157c2b18f16834f069c68743399e4a1574790432b9e161574787431b8e72033217ac2f517a90c365138cee85eb2cac5eb8bdb0a522f22176ca4d19f90b9e1f58a4c858b07ac1d6801d0af10ade233881e80b707ac02d42b389e20a32144c3df02c109ee620825f80122e1a123c2f5013504060d681ab051e085c080423f84761792119c23f0ac21b2a06dc1af035a085c06d422d8aba12420f6c35b0af505f62158530818b03140be41e3883e0fb20edc0c90565064e0e0837c829b05342f9416f80e6393a05ec0bd009501ce039804a820b0b9c08285f306e2) (q (ReplayFast.packedGroup 6 0x6ac4dd803104d601e2033c031044a08a404c806d008a0814033807f096a12dc04980950afa04a412280450afa011417180e309de0c9c20d8342812b00c4114809900da091404c806d012a00c41128229008a081403f84b5096e024c05b81290502038a04cc031045201fc25a84b7012606c404c81ad03ee071c52b8341059e0b0c06d80bb019a08ec43d81b3061e1a0c128865b067206444a0800b0012059460040cd80fe033205dc07f01ae02ec18780cd0672094418581650321036e063828d04163d747a3802d031a01d408140bb8176035a066c6230b2902ee27c8b5b179a18fc5e84099806208a414b8245052e0254018822504520114171807f0176031c15680b7013210b205dc28101d200c41148225052e011417180f9013202ec075832f069a184c2cb80cd033a0c3c19c8191054611ac06d40e9806201fc25a8229096e024c1128297008a04a4071c2e309de062405d832f0c260334195830f0672064423482a301b7219c2e440d7880e2e1c5c086c5163903362f7862f054611ac7c440b7844a08a402282e3055a01d42078214816b24145ba40958dae047c17c836a80eb18041a7836880ab042c317405380a6108c018816907ae05cc10b83fb17ae2f540668bda80a7127402a8053006208147848f110656323404a8f59042e0b4422a820d1f2208fa029c05300e902661228215000216ac1b18594812b3c247888f13191a14a478a409385ca024a029c0310362014c0d589bb04d608341fd8bc916562f545ed828916f9024e0648065028901e6141820e80cf14ac1d2863280ab019c036807500620a64141824500a9019e033807580a606ba033c29705320db4018824500fe013c02ac20f00a7085c1fd82f480a332541e58a2717ed013e14b8299048a0b8c2ef8045044a08440d5806114ae166404a841a8063014c018805100ce013c6c08c0707c601546bd8d7f016a1a8202ac3e30aba00541898d731f3a3dbc15d8d211afe0e343298d34809f019c029805100620154027815d019619dc1f7807907160dac386844901da167403a8ed31daa24bc7684075816e01d202ac03102ba014c02880cb006201e402a853680f301d413983a280eb004463c4067806205740288053019600c40dd80671b020f8c6bd812b1afd019e02980cb0376014406b8055802211da028c0310881013e03683a8807315942b08db88063014c065804f007200c403a805300aa01441bf405580c6007431a84171e8e3e5c0608d831a6e364425d83ce809f00e41bf8075007200c4029804f00a3159452684c4809f18d40608078807300e40288d9b00ea00c4029804f1b7a332411980b51b710146018803900ea014c0278565149a32ec663810b0ca632bc1c68cb08073014c03a803100ce013c02880390cee0fbc1c5836b0892004464980b719590146526801117f9013e21f8063003a020420b8f9702da17dc1b484ff01320144027805480cf019c2b28011012629345fc40938022113c2b28a4d0e862fcc2338bfa80cf159404084a100220d4429b8c8f04e632aa018c0310196014a018c0310c1100e60088432806301d4029803101c6148c0d881ad035e07bc53a833f018e04642b2815508f600e403380db0125038e1428030813b2d64042c009181500e60648081082e062c01c40318a4600c402981ad010a19dc1f782650a9e171a042c565035a071c09782b280cf159406b403180a60a5c14c856500ea06c40718283010a030c022803100ce293404e4085810a014c1418299023a0204052841709b213541fe851d086a12e418284c6810b014c0718283036206ec04280e8813b32ec66385f11961021614c84b7052e018c20b8259010a027208ec565149a06da074c565149a024e3278be680cf0204052841704ae13542cd8621097100c603386db028e06040bf8030810b001c0a38145010a03a40d080310126166a04ec081014a105c2fb83e904ea13fc0f2809c81c701d42b2852301af004400585ef120a2c9a03ac42900a60ee403a80d704da0e1a06bc42b00a6159406b8dad1b0e303c08e843f07d9035e06b80750d3a15940298059027a19dc1f7843f07160dac07182ed02da085c1e683ff06e61af434988e1056104f62b28f5b0e1200446508c9f193a122c65140d780a6019c06b8dad1b0e303c2a0811c81af01d434e8053019218d4033854100b215947ad8a4d0e12344468981a701ae343203ac0530196014c03a8dad1b0e303c0dd811d9b6236ac173821d197e03341eb80a4810b0324303806705c204fc0a2813d078a12cc0bf827503ca047203ac3fb00222caa029c07500a6057203cc01103f901d603a846100f101ee256840680f301d402986b880eb01d402980790032072421e407980f201d402980851b2230242b38f5b01e21b9403d8f93057a118c3428cb8810b10f42b3808506fd01e603a805300f2118402980750d7201e603c80190392005460a41c98a66005460c40798392360c6048d910ace1c0429b85f501e20d243498f6f19720ffc254856700f201ec7c982cb040211a469b823b09ba348a0e4c43d089e05ec1bf40a7852e079a03ac0530d3901b614b81e90359014e03a805300da3b346bb826d00162eaa036c0a704da01b403a82950bfe158c254800b06a22ec2053c06d00ea014c1ca8d751dae0214769406d80ea014c767806d04da) (ReplayFast.packedGroup 6 0x3fc05d855d015503fe01c80e980d201cc20580ff08a2093407481390a3a10540cd865681ff01a42b640e980d20334228824d0272066c07f80e88207007c0818039003e038c09b410381360414081855d01ed040e04d8135020903b62b1817c813700e4081809b020603b431a41038206045c29d404d809a36842b18db8822f03b40778038820703b401c80611e8601442b18017171d03b601c80eb851613ba074c069085e166a071c43f0525035e00f868c819b028c0254039807201540664039819a00e400f85870ace15942df403980721594066801f01ae038c73a843f0209038e2b280f681af007c2b284f28073033400f8317002e00e2066c0e3019a0c742b08491165d033606680d7066a012a06bc0d701a60332071c0d7019a038c073c0d30095038e06b80cd01a6032c07183ef0a821904210800103e6149428e84b9043d038e06683350d5a0cd42e040db819606ea06bc0cd0472035619a8072817702ec63140cd815e159405540bb802235aa055c6b71ae101f60ec807d015615c42d640b780e6392205ac01f029902ce62d80111ac502be62b80111abd02b65b6867516f1029e590801116a5028600583648133119c2b186dc812b35bc049c01118cd023e4ae816e810b317c040c0111acd01fe00d8104803b0944277809b082e0204050801d097901ee0048b9e80f3068c00b868080eb007c0be4055803e064a014c029003600a402a80750026014c13681a517e101d602a802900ea004c029826d191214dc7b780cb0d0a116c63e4075817200a602a80cb003e117400f810500aa049403a80291cd635441d0860a8053007c082802910ae19bc1cd4075803e25ec02a801f020a04941c5839f07423a2c5c881cd1d163a3c2c08e9080ab015400f845c80ab007c02a8105034a015a038c01f0159017600f805b802e041202bc01f0496041202ac05b00ae015403881ef00ba130c00b8d9b02ee365a02ec07103de017400f8017002601440bb8c1280bb017400b80c70192042c68d405d80e201740f780171b6205dc6d5407180e226ac10c84c280e302e400f817d09f203242038017018e032427684131a35017600b833a80b7015c00f80c900b639a47368e010d2e39d202dc05b003e03240d883b90102105c02385f702da13fc36a405b803e016c73c8e770a2e39fa02dc0c9003e0e6c02d810b09f2134202bc05500ba015c05c805309ea01c40098c8b09f230d2038c0170026305c60c86531801019e254807a807b1aac16d866b06de1b4422489670079017602984f500b6007c1cd814d003e1924329805080b7007c1794057803e0a8202ac01f026d014e00f81ce80a303dc36c403d8ac600f2027c00916bd008e0f58a1f075a008c1668558809b157c22f4041801e3642011c05b004500c60f284190b5216b42ab4023858a017200fc031003e008c11580a7035e0a6422682e3049e16e2011c01f006208ac0d880b303560e4c03885a51375007e018804d014e008c018804d0082007c027835b06fe158c230404f8852013c29b8f6f06b610f41e38460809f101c00c8d470a66350a026c5c1003f013401880a7003e008e02a85dd0489007e02680a70062186c020808d004606541e883f70c2a014450f81eb20420a64306815b008a1394171804f018e007c15682d30c4a156480e8439075e082406a81850c420cba028c05107ee029c2eb8f6d05ba10f4280864306a217346c28c0907be250a028cc7f1dde3d6477b404f8a6e3dbc34e8f6d088e114c23586428047013c1f58053009e01fc0188041014e186c0118aa100a2031c80e8209035e0a6403a80450646179a028c05300620104027805080a70e8415c89350c66136c0474023806201fc0278041014e01e400080050046015c03a826f022e18cc1d389b30836165a011c051126a28cc011405180a2014c187833903220cac12482a30cba039c21d840680a7014c16884fd0809014e29b8f6f10f23cf4033405180a20f241df830f067206441958f29092a3c9a028c40d0a6e014c02840798062029c30d85dd008a0b8c10a40678486042c3474053802236740f08cbe809f029c1aa803104da01fc2ee861b09de0b8c02780528083186c172806503b61774089821306520104029c1e70089013603c806700a6013429140558bba180c09c82250305013601885dd02e60894026806d008a0b8c1228138809b00c40b981b1009a081c02a80c7010a0a9c0fb40858bba111202ac04d0062093c018805502e6013410380690bba056c02081ad038e091c0c380cb04b2021404981a10b22025405785ed123101560268031049e08ec0188173008222140d6404d806205cc11285dd02720b541718045052e06b40cb81c7059e013402a80cb010b01a4049824700d202542f7808502e2002461182911925025617d8009186a30ec1808c408127024c184808583521a0c7a4862e80ab00c40b982250bba04e41718045052e06b40cb82cf009a032c02a404d82e608942ee8045052e0134063860701b6040c26585090dcd0156018813902e6089403485dd05c6011414b81ad038e025402a8084812b024c0cc80b4810b002c042409397862f045b781df178901e601880670bba076c0a48113044a0ca402280410c3a096a033c0530a4600c403381ab035e138414c807903ca011412282e3041d01e603381af0362))) (q (q (ReplayFast.packedGroup 6 0x31a416d814f0ccd00f60ca809501a206446b18eb5095a00f434681ef03363aca01ec03d18b5066e62d814b03330874165408b81a211a40ca81910d1a12ac088871907ae1b840458366812b02540cac19101a2030429e4193802230ba0bcc1490d190546334866b0dc61b440a840958322031c04a8157983a0044286409581a206440508935089201bc04a4109829203460c880d118be03440c8808081a3000c03980d11b5e04240d6827f0385042603981d70d4d034622080d1065a000c0398b0b14d6075c0ab40f5842e03d2068c0730006088c0688179038e075c084417980e6000c0d581ad02af085c13f80f581ea06f2084c10917a604d45eb410984aa04d40ab40d1800601cc111862d0bb6031c1c5836904ee11245198109069e05e423280c703ea0e445eb8b7116ba17340a1846f01a21ec20c8c02900a906362558050831712ac0aa418988d604f20c3c469030b12b402840f5820208ec34980f4821b0ffc08640a7803e2e7c06180ac81430284053409d845e02720c1c44f00dd03b607686f3019d060619f8325044d026e0f8809a82ff11a408d417d802a35820bbc1650d1905ce1eb847082bf0b6c0af41718d1a0f7462f416d82ca00e2007c00f088500a6007802882d3003c21b40e1801e0382087c00f021d059e007835882cb003c513415f801e1a1a0aec00f063d056e00782a882b3003c0cc4155801e19920a8c00f033d052600784f8828f003c178413b801e04ea0a2c00f0785050e00781fe827f003c450413d801e1e4a09cc00f03c104d600785808223003c088412f801e168a095c00f10ad04a600786ba824b003c152411f801e121a08ec00f06a1046e0078742822f003c7a7410d801e3cd2085c00f1eb50406007870081eb003c10040e3801e01a40cc40db98ca00446b640c3801e042a05ec00f08a90296071894c80df003c07a4051801e1952026c00f10f5012e0078360807f007c44b8b9e8077003c1af4021822e00ec028804b007e013401085d500dd013608b803b00a200fc010846900961754007804d0a6e1d0c7da8f9d08920dd41c58369014900fe007804b0042014406c83bd022e00ec23d80c3168232fc689806f021a14dc23780bd03b21d643d28f9d007e0dd2061c0db009901be5a08d0d1a26003c037402180a20364025862d0042075c58582990236030c0e140db801e3d6c37283f302160d2c65c40c38c5a0aac0ac804480a3012c19a80c3022e00ec025805100560ec40268221001e3d6c3728547001e119c37c8b370dba3302028c1170076332c6668467001e0142061c00f022e00ec1578ccb199a119c028c04d057e32ba01dcd0519fa030c028800f0076012c0268d011eb61c2408081c703b233fc06d81af1a06085c18d858081b70a3c133844f1975030e007803b1a02012c06d81d719fe340c0268f5b0bf21c2451585b48123003c79b403b822e012c19a89af001e0244025803b03b2071c19a811d1a2e2d241c880c2823b003c025804d066a047459b85371ede1be45a0411d801e013401d81c708f2012c01d81d9066a0fd2061c15f07fe1eb408e4091809600ec0ea825303e206bc025803b04a6156a01dc11f009606b40d5803b0186024208fc253055606fa052c0a51679047600783e0822f003c0258117006a071c026827707160fc419a811d0b020fd208bc1170095047602583350a8d033e13b80cf006904660078878822f0cd40db4107801e098207bc00f120903b600786fc81cf003c29b40e3801e1c0a06dc0dd009502961c7839119ed01460e88cf2809b0144026801f066a33aa028cb4700163312026c105002e331201cc0391969010600786ec807300445f6400f8082047c01c8009001e0ee416f404180a2028401c400f8072003c07b8119022e003c0738051009a00e405283ef01d9003e08b804d001e0474083400f81c6045c02680390066036c0208565001d01060208038801f003c6b941178072002c0928051009a35941f2862d07b6045c20583b4824b01440718d6507ca03341ed4123835a06bc11885d881db003c07641198072046408f80510d3d047e02680cd023b08ac0a1840b035e045c13182b48233013408381dd0199041e08380690a820132083c03900a200cc25340518072003401c8033003e0414026805100c6105c083855280a3014400f8150822f09342dc4103803e03de006810481db3a7c2b28eae814300cc05040e3801600e2026c0f701da013401c80e90016038a07bc039001a007c0fc40ed8072002423b40bb801231ca051c2531396173a04dc5d90355014600f8a390071013601c800b009900e605180bb01ee03b42ae8eb9003e026c082803900a103b607b80bb0072028c0768eb681ef00e405d80a30ac6157c76080ed803e026c0828051802e013201cc0f70072158c076854900a103de07b80a3017600e407685490136045c08240f7817601d2076c0bb020603b401c8061020603dc0824117802e149a081c01f0176028c08b8563020631a208bc0bb003e028c62e81038022149a051c0bb007203340818143014609342b682b502ce16e413e86b2820700e4066824d020600042b9858d0b9e0ad418885d90452083c13e8278820700e4066845101fe18b419040ff819a11441268215033610bc09140e39ad615746b840bb817603fc081803901c6077419940bb8206) (ReplayFast.packedGroup 6 0x134225811f002a0f5c045850f03d9013601f868d095600640268eab045602c40878038809b316401f83450d19002604a804d001200fc02d868c809b025401f868d009a016e0a48c2e809b013400c803f0d1a08ac058816c809b025400c803f0d1a016c01c8061010e025c5d1804d0c320f7c234811080b7016c00c4095812a002405c8021018215bc0508121003200fc3468d6b026200e405f80a68183041405f8678817302840be80948143004404ac0db00323014227810718cd008600c803f0d1a003400b802116a6109405f8d1f007211a40ae4021801a068c00c803f0d1a010c25580ab021e061c01c8061010e025c5b640198166025401080191acd025604a80b28033025400c853c812b09b405040918292383a045c03f0d1a310c11581ec8103019c01c805b82ee00fe02d80e918be016c07480808007000c01f408780063d0a03bc003046901be001863480cf000c07740078006001a02dc0e9019602cc07180030c62191c050404d8b9612ac531403d8682060201bc01f0735008629e8003004205d4346402181b600542998c68801f08bc5ac40058a1214144384003800a000c1f34005809a007c001803d018e055a001c021000a003c00f8003003a0412001c0030171003e001803d0109001601e8003000a007c0424005800600840758105000a258c13682d8800b008407581050006258c00b8d9d1b2a059465f40038006001400f83310182000c064800f1a6e364425681251b1d003e06080030192113c08d810b08d61b9471185d31e0d001601e80db000603046b080c91c1a04742568eae800700f40028003006e003c6b1804981ee35ba01bc021002e01240028003001e00f401b8023014100de01e8003000a030c758400f807a021c6b4801118c1000e001801f004203ac02d40038006007c0028037009a05246cf82e91b4a0eb4007404d8042012607581048007007c0248005000630440098d548007007c001835301860532024c01f0042031c123805a800b00dc00280c3007a05e401e80cb0165001600f8021000a03ac1458105042a072c11d804c807b0bdc0104037806e03246a18e4308d6030c08d8e2d089224d40058b82806f00dc06480c3007a38bc0c18d38807b00f422780210192047408d846b009213ec00f80171c110126039848100ce391a01ec0c91a8a062408c82a30df613dc0678072806f032401b8e3d007a00dc001835309ce1294227817e807b00dc0648e42806f032400180371c760d4c07b8e2c806f11ac05280c9000634fc1a980f71a7100860648003007a01cc111802100922c2c1c1803701a201dc235803d00e601240d681c71616008406080c9011601bc2248369071604d424f406f81a200dc03780768117253c08d4077807a01cc02481ad038e2c2c01b80210006088c06880c1018e032418a8dc916d2372c09a835d071609dc6e14049806e008401e80730006088c06880c701920a3c0248d1b1b92022c6e54049807a01cc01b80210c5a000c11180d10182031c064846b00ee387c71d8d3f129a1b8479e800b16fe16840eb8579009238aa03bc28f006e008406880c10192024403b8e21129e050a048ce171a6a022e227814280ef00f4039827f000601dc07a81aa80ef00f4039828f006e008406481c703ae038424f4037804200f403980d101820324711850b09ce030c71785a10781008601e80730c5a01dc010827f053200da010c0210476022c01e8073035e085c0484021804200f403980c7012a09fc585862e812b000c0e24077804200f40398003018e01dc30281d70c5d01de129803c806f000c2ec8045035609a40de4021812a00f403980370b4200d413b81c7071601dc084800b01f604d45f18077007a00dc04580d10192086c01040fb807a01cc01b81090016034403b846b0b42000c111812d17b9008607d8020825b0294068410981a201dc01b8095011600f406480fb0196008410d81491b4d01de01b803d00e616842f7403781a200dc2358077021206140528f1a821306146cd407781a203dc04a4037812a022c01e807301a2042425682db0296199c37180370cd21a4c09680a9042e01dc5358b3282973c646cc844f06de3242084c0c31e39025606880c1018e02546918ded023a12b46f84095807a01cc06880c1018e02546c78f03089e04242d08eed0976046a084c0d101820e0204ac0d108d6042c08d86e5113a0a1401e807301a203045858d9100160baa045c0d10182031c0458ec91bc211ac19e811a8117022c06880c7018634846f48de708ce0292045c003007a01cc111808b1da202362d0816a8117042404580d1011a3b546ba846b014a3b4a046c03d00e6168401a8277038e0e2c04681350ad102360688ee708d6034408586e5113a3ba2045c0c70756379201ec03d032202ba01ec191019200f40c98d32807b03440c8803d095a02aa01ec1950322025404581ef007a35c40a58c68807b00f4068819105b602342868d6b180a199c7fd8426811b03440c880c70296061c60e408b812a0644063808d0296022c60e80d103221a34041803c811700f40c880c70115025601e819501a20644063814f03de1a3404a808b8116377a04ac2db02a204b2046c0c9011a064401e809501a2031c2868d7108d20a2c16d847b1201053e01e80d10322031c0a780111ae206646b5414f983a)) (q (ReplayFast.packedGroup 6 0x1744002c073066a00140398007004e0eec0058126800f001c039862f024e18ac005c011091e17bc03980f701da009a002c073066a0abc0028038800f030c093400580e60014155801302650016039800f006a06e415582af00260014005802f00e6088c01a81d30b5609dc00380310196165c03580fd0045003e0398335055e00e2006c137001e0032009c62d02460a6404d400f866a148a003c02f000d00360068137003e14f2006c051026d002e0fd80098016002400680f9001e005400c8017003e04140738f6f0036004c6448c870a32308200dc00d019601140054019801a00b400b80cb0016002400f85e1008604ac03a4017802a002c004801f001a03e44b18104802b0034136804d0015003600a800b004e003c00e800d0772039c32586d3002e3bec2978cf505de043c00d84a1022a058c044823b0225005e013801d001600240068017002a01c200bc00f0bea051c783400d8016002400f8015020a005c006800f003a3612006c00b0012007400f8015020a258c00580690012009c00f8015020a00340ac8018803b002c004801f002a0414013801d0056008401b80690076036480e801916b900ee0098c0f02b22ffa00cc06902ce00646964037804e039c7b78b5b1b3a369c01b840701e6369201bcd9d00ca406c0618d2680570ee400e800b0012007c00a8105004e008407380bd1f2200ac021811304760d5c09c8b37199232fc2398cc08057039c369802b08060bbc0948db08057002c02b8008803b002c00a81030011006e005806100110056005800900ce014a007c00b0012007c007801b020a196401b8319009610c2007c009003e007403f400b8882002c01f80270076005463c400b80160f4c00581c11cba007c19a8ea08017002c0e08e57003e3a7c19a865f0017002c007803d001e00fc01380c302161b94316804100560abc03b82990535003e01f80270a72070403980b7020a011c7338e650132003a01fc1c106fa023401ec01f015d00c601a81d503a600bc12e803f013e09e2011c2ff028100160178005007a063a005c00b0382397c00f805d01aa02ec5d7400b838200c40058e9f003e395a005c0310382008c05b81050aee352c005800e8047007c01186948063013c018807d00e500c603981d905fa06ac3168031046d013e031868a808337a46f386f91a41009e04e80b501aa02ca012c04f004a01cc38f8027004a01b2013c04f004a01cc02d402580aa013c02080250d1a009c02c808700be2e6a02cc00901ce016475285bd017e236470a405981b6039c7b784670df21c6405f8d32804f010402780250d1a01545ce8937017e0242012c0550082009402c8307004e2f0c0738f6f00de03145bd852d16b101be5e28b6f08d61c647cb8b7a80b301bc5de402580aa0104012806f179e2f34083844f16b500960138055060e009402c8f97170901660a4804b1775009602a8467031a01540128307004e3e5c5c1833702890096012807b060e009403d8055009e0024020868d010202fc02c81491c2502060278055126e16f423380db02b602946b0407b804a0154027804100e61a3403d8e4d1d62248c05f813b008501ee012806d8082013c039868d00aa02fc02184ab02aa01cc729801318cd009602a804f008200940398ba5173a01ec039868d00bf030c0a480ac804b0154027804101022e943468ba1173a01b402f802516da020c055405f88ce001c02f8b2116f212ac3c4812f1eb20ffc1eb80df1745021e5d2815b01b5020602a8041004e02041118bc081030204043846d055e2dcc0418bde810f009c1114081804e088c5e54055809e010402a8b9f177e01cc013808104462f4a040cbd908da0a741578bd7059204f202ac05514d201be183807280ab02fc004805502021a4c183868d1d42317c70880ab0512058405481731d790156004807302de010c7508c5f02be02aa027c02900aa003c00f806705b22e42007c04100ea01040278191001e062c32c8061803e010a007c19100c2021c007404f8052013c043806100a9013e00f81e28083013c020406381ba01ca027c06f0b810106020853900c6013c0408029010e007404a89a7175a0dec07384671f3a3dbc4ed8377036a111c241841d09d21304363408180de02040698b9a8103034c5ce80d3173e018c7a380c316d9013e027806f01a62e92027c02900de023a020c04f01a60104037808b01022e94014808f803a2eca040c3b9008e02040148095011e00745d64095803a2ea2047c0e708ce03942084081973a02045cf408b809e034c1dc80410036011a020c06f003e2e745d28b9f08ce0104040c0f7173501ee5a981691735013e02780d300ba01bc00f828680bb0024751404f8052034c0378ba08023228c008804e80b725b45c44051803e167a026c0530011011603a8008804301740044019a03a2d92004c019001218b4010800100320024228832101fd00fe13181968073027409380c30c5d008600480190816093415a8021035e098c1074021801209341888019081608a411580450032028c0044019819a0026004808f0202036c00480211d5200fc0b880190d1a1b3c382813f007201840588549042e3af411680aa8043002462f807b01020062004c0950042002400c803f0d1a04146fe84ab00a2025c2348dd08013025401080db0012287401f868d0956) (ReplayFast.packedGroup 3 0x100520022000c00300f20002001c07303460006000800d000e054c0134001800e009c065800d000a001c013801f01b600041b3836b12b60e2c2248003003e001475f8ebb02860ecc09a4003800a007c055836b089205ec06b4001801a001c00083d7004e007c00280d700162974001400b81e202aa000c3d7001a001406b810d001a001c0138001070a0e2c1c484630d9a0f5c00f800501b6035c08c8117015612a475f85431d75001e0068007003e0014042801f000a012400f800501ee024a003c36d020a001c0198024800f00340048029000a298c07b80090052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26078 : (runProg 6 (evenMask 217) (s26078,get4 s26078 0) p26078).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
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
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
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
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h50 h51 h57 h70 h74 h89 h114 h119 h121
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u55 := (R u119 Z2787 119)
  have u122 := (R u121 (R u113 (R u89 Z2928 89) 113) 121)
  have u123 := (R u121 (R u113 (R u89 Z2934 89) 113) 121)
  have u125 := (R u121 (R u113 (R u89 Z2937 89) 113) 121)
  have u105 := (R u121 (R u113 (R u89 Z2939 89) 113) 121)
  have good : Claims4 f s26078 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z5144,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1065 u5 5) u17 17),(R Z6104 u74 74),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1988,(R (R Z6902 u70 70) u74 74),Z1988,Z1988⟩,⟨Z3167,Z7401,Z3167,Z3167⟩⟩,⟨⟨Z308,Z5374,Z308,Z308⟩,⟨(R u121 (R u89 Z1284 89) 121),Z6352,(R u121 (R u89 Z1284 89) 121),(R u121 (R u89 Z1284 89) 121)⟩,⟨(R u48 Z2248 48),(R Z6995 u70 70),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3503,(R Z7539 u105 105),Z3503,Z3503⟩⟩,⟨⟨Z560,Z5738,Z560,Z560⟩,⟨(R u96 Z1558 96),(R (R Z6652 u105 105) u125 125),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2432 112),Z7140,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3769,(R Z7762 u125 125),Z3769,Z3769⟩⟩,⟨⟨Z764,Z5883,Z764,Z764⟩,⟨(R (R Z1812 u97 97) u115 115),Z6788,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R (R Z2781 u114 114) u117 117),(R (R Z7237 u74 74) u125 125),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z4843⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5193,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1119,(R Z6162 u123 123),Z1119,Z1119⟩,⟨(R u48 Z2041 48),(R Z6922 u70 70),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u119 Z3257 119),(R Z7450 u122 122),(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨Z352,Z5416,Z352,Z352⟩,⟨Z1378,(R Z6424 u105 105),Z1378,Z1378⟩,⟨Z2295,(R (R (R Z7019 u70 70) u105 105) u122 122),Z2295,Z2295⟩,⟨Z3534,(R Z7571 u105 105),Z3534,Z3534⟩⟩,⟨⟨Z618,Z5760,Z618,Z618⟩,⟨(R u96 Z1602 96),(R Z6718 u70 70),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2476 112),(R Z7176 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3847,(R Z7810 u123 123),Z3847,Z3847⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5978,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1848,Z6812,Z1848,Z1848⟩,⟨(R Z2865 u55 55),(R Z7267 u74 74),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z4932⟩⟩,⟨⟨⟨Z161,Z5262,Z161,Z161⟩,⟨(R Z1173 u55 55),(R Z6200 u74 74),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6945 u70 70) u125 125),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3333,(R Z7482 u125 125),Z3333,Z3333⟩⟩,⟨⟨Z404,Z5541,Z404,Z404⟩,⟨(R u96 Z1440 96),(R Z6486 u123 123),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2349 48),(R Z7047 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3649,(R Z7626 u125 125),Z3649,Z3649⟩⟩,⟨⟨Z667,Z5788,Z667,Z667⟩,⟨(R u96 Z1644 96),(R Z6741 u105 105),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2648,(R Z7197 u74 74),Z2648,Z2648⟩,Z3874⟩,⟨⟨(R (R Z985 u81 81) u115 115),(R Z6026 u125 125),(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨(R (R Z1896 u5 5) u33 33),Z6850,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z3018,Z7297,Z3018,Z3018⟩,Z5062⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5305,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u32 Z1216 32),Z6272,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2188 u74 74) u122 122),(R Z6965 u70 70),(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨Z3434,Z7507,Z3434,Z3434⟩⟩,⟨⟨Z531,Z5694,Z531,Z531⟩,⟨(R u89 Z1498 89),(R Z6592 u122 122),(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2388 112),Z7087,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3699,(R (R Z7670 u105 105) u122 122),Z3699,Z3699⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z5858,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R u2 Z1730 2),(R Z6759 u74 74),(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u49 Z2688 49),(R Z7217 u74 74),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z4760⟩,⟨⟨Z1025,(R Z6056 u70 70),Z1025,Z1025⟩,⟨Z1943,(R Z6876 u123 123),Z1943,Z1943⟩,⟨Z3108,Z7333,Z3108,Z3108⟩,Z5101⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z5152,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨Z1071,Z6116,Z1071,Z1071⟩,⟨Z1999,(R (R Z6907 u70 70) u74 74),Z1999,Z1999⟩,⟨Z3182,(R Z7409 u123 123),Z3182,Z3182⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5381,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u121 (R u89 Z1296 89) 121),Z6368,(R u121 (R u89 Z1296 89) 121),(R u121 (R u89 Z1296 89) 121)⟩,⟨(R u48 Z2260 48),(R (R Z7000 u70 70) u125 125),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3512,(R Z7545 u125 125),Z3512,Z3512⟩⟩,⟨⟨Z564,Z5744,Z564,Z564⟩,⟨(R u32 Z1574 32),(R Z6672 u125 125),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2436 112),Z7147,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3793,(R Z7769 u105 105),Z3793,Z3793⟩⟩,⟨⟨Z772,Z5934,Z772,Z772⟩,⟨(R (R Z1817 u97 97) u115 115),Z6793,(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R Z2786 u114 114),(R Z7251 u74 74),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z4868⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5211,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1126,(R Z6170 u74 74),Z1126,Z1126⟩,⟨(R u48 Z2050 48),(R (R Z6930 u70 70) u123 123),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7454 u105 105),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z357,Z5459,Z357,Z357⟩,⟨Z1394,(R Z6442 u123 123),Z1394,Z1394⟩,⟨Z2312,(R (R Z7030 u70 70) u125 125),Z2312,Z2312⟩,⟨Z3589,(R Z7590 u105 105),Z3589,Z3589⟩⟩,⟨⟨Z634,Z5770,Z634,Z634⟩,⟨(R u96 Z1606 96),(R Z6723 u70 70),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2480 112),(R (R Z7181 u74 74) u105 105),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3855,(R (R Z7824 u105 105) u122 122),Z3855,Z3855⟩⟩,⟨⟨Z920,Z5990,Z920,Z920⟩,⟨Z1858,Z6820,Z1858,Z1858⟩,⟨(R u119 Z2873 119),(R (R Z7272 u74 74) u105 105),(R u119 Z2873 119),(R u119 Z2873 119)⟩,Z4996⟩⟩,⟨⟨⟨Z176,Z5266,Z176,Z176⟩,⟨Z1185,(R Z6212 u74 74),Z1185,Z1185⟩,⟨Z2136,(R Z6950 u70 70),Z2136,Z2136⟩,⟨Z3384,Z7489,Z3384,Z3384⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z5624,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨(R u96 Z1450 96),Z6540,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2360 48),(R (R Z7052 u74 74) u125 125),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3658,(R Z7650 u123 123),Z3658,Z3658⟩⟩,⟨⟨Z671,Z5815,Z671,Z671⟩,⟨(R u96 Z1650 96),(R Z6746 u123 123),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7202 u74 74),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3878⟩,⟨⟨Z992,(R (R Z6034 u70 70) u74 74),Z992,Z992⟩,⟨Z1906,(R Z6856 u105 105),Z1906,Z1906⟩,⟨(R (R Z3025 u51 51) u57 57),Z7301,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z5066⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5312,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u96 Z1229 96),(R Z6292 u125 125),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2204,(R (R Z6970 u70 70) u125 125),Z2204,Z2204⟩,⟨Z3445,Z7522,Z3445,Z3445⟩⟩,⟨⟨Z539,Z5703,Z539,Z539⟩,⟨(R u32 Z1521 32),Z6606,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2403 48),(R Z7094 u125 125),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3706,(R (R Z7686 u122 122) u125 125),Z3706,Z3706⟩⟩,⟨⟨Z737,Z5863,Z737,Z737⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z6764,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨Z2734,(R Z7221 u74 74),Z2734,Z2734⟩,Z4769⟩,⟨⟨Z1030,(R Z6068 u70 70),Z1030,Z1030⟩,⟨Z1951,(R Z6885 u70 70),Z1951,Z1951⟩,⟨Z3115,(R Z7341 u123 123),Z3115,Z3115⟩,Z5109⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z5173,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨(R (R Z1091 u81 81) u117 117),Z6134,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨(R u119 Z2015 119),(R (R Z6911 u70 70) u74 74),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R Z3208 u125 125),(R Z7416 u105 105),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨Z342,Z5404,Z342,Z342⟩,⟨Z1324,(R Z6396 u123 123),Z1324,Z1324⟩,⟨(R u112 Z2274 112),(R (R Z7007 u70 70) u123 123),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3519,(R (R Z7550 u105 105) u123 123),Z3519,Z3519⟩⟩,⟨⟨Z588,Z5748,Z588,Z588⟩,⟨(R u32 Z1578 32),(R (R Z6704 u122 122) u123 123),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2458 48),(R (R Z7155 u105 105) u122 122),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3813,(R Z7777 u105 105),Z3813,Z3813⟩⟩,⟨⟨Z777,(R Z5956 u70 70),Z777,Z777⟩,⟨Z1828,(R Z6799 u105 105),Z1828,Z1828⟩,⟨(R u119 Z2833 119),(R (R Z7256 u74 74) u125 125),(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z4900⟩⟩,⟨⟨⟨Z139,Z5230,Z139,Z139⟩,⟨Z1139,(R Z6182 u74 74),Z1139,Z1139⟩,⟨(R u112 Z2065 112),(R Z6934 u70 70),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7460 u125 125),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z375,Z5479,Z375,Z375⟩,⟨Z1403,Z6458,Z1403,Z1403⟩,⟨Z2330,(R Z7038 u74 74),Z2330,Z2330⟩,⟨Z3616,Z7599,Z3616,Z3616⟩⟩,⟨⟨Z647,Z5776,Z647,Z647⟩,⟨(R u32 Z1627 32),(R (R Z6728 u70 70) u122 122),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2484 112),(R Z7188 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3861⟩,⟨⟨Z936,(R Z6002 u105 105),Z936,Z936⟩,⟨Z1865,(R Z6826 u122 122),Z1865,Z1865⟩,⟨Z2962,(R (R (R Z7277 u74 74) u105 105) u125 125),Z2962,Z2962⟩,Z5044⟩⟩,⟨⟨⟨Z186,Z5277,Z186,Z186⟩,⟨(R u119 Z1190 119),(R (R Z6228 u74 74) u123 123),(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z2153,(R Z6954 u70 70),Z2153,Z2153⟩,⟨Z3395,(R Z7498 u122 122),Z3395,Z3395⟩⟩,⟨⟨(R u2 Z473 2),Z5658,(R u2 Z473 2),(R u2 Z473 2)⟩,⟨(R u96 Z1457 96),(R Z6560 u122 122),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2364 48),Z7073,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3666,Z7654,Z3666,Z3666⟩⟩,⟨⟨Z679,Z5837,Z679,Z679⟩,⟨(R u96 Z1654 96),(R Z6750 u74 74),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2674,(R Z7207 u74 74),Z2674,Z2674⟩,Z3883⟩,⟨⟨Z1015,(R Z6042 u70 70),Z1015,Z1015⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z6862 u125 125),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨Z3075,Z7307,Z3075,Z3075⟩,Z5070⟩⟩,⟨⟨⟨Z261,Z5359,Z261,Z261⟩,⟨(R u96 Z1238 96),Z6316,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2224,(R (R Z6975 u70 70) u105 105),Z2224,Z2224⟩,⟨Z3455,(R Z7528 u122 122),Z3455,Z3455⟩⟩,⟨⟨Z545,Z5712,Z545,Z545⟩,⟨(R u32 Z1532 32),(R Z6624 u123 123),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2408 48),(R Z7117 u125 125),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3759,Z7743,Z3759,Z3759⟩⟩,⟨⟨Z741,Z5867,Z741,Z741⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6772 u105 105),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2754,(R (R Z7226 u74 74) u125 125),Z2754,Z2754⟩,Z4779⟩,⟨⟨Z1037,(R Z6080 u70 70),Z1037,Z1037⟩,⟨Z1958,(R Z6891 u70 70),Z1958,Z1958⟩,⟨Z3125,(R Z7361 u125 125),Z3125,Z3125⟩,Z5132⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z5185,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨Z1101,(R Z6143 u105 105),Z1101,Z1101⟩,⟨(R u119 Z2022 119),(R (R (R Z6916 u70 70) u74 74) u125 125),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R Z3232 u55 55),(R Z7433 u125 125),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨Z348,Z5410,Z348,Z348⟩,⟨(R u89 Z1338 89),Z6412,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u112 Z2281 112),(R (R Z7014 u70 70) u123 123),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3525,(R Z7560 u125 125),Z3525,Z3525⟩⟩,⟨⟨(R Z612 u74 74),Z5752,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1582 32),(R (R Z6714 u70 70) u74 74),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2472 112),(R Z7166 u125 125),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3830,(R (R Z7794 u122 122) u123 123),Z3830,Z3830⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z5964 u74 74),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1844,Z6806,Z1844,Z1844⟩,⟨(R u119 (R Z2838 u115 115) 119),(R (R Z7263 u74 74) u123 123),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩,Z4915⟩⟩,⟨⟨⟨(R u2 Z157 2),Z5253,(R u2 Z157 2),(R u2 Z157 2)⟩,⟨(R Z1147 u70 70),(R Z6188 u74 74),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u112 Z2073 112),(R (R Z6939 u70 70) u105 105),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3322,(R (R Z7473 u105 105) u125 125),Z3322,Z3322⟩⟩,⟨⟨Z386,Z5505,Z386,Z386⟩,⟨(R u32 Z1426 32),(R Z6468 u105 105),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R Z2344 u105 105) u125 125),(R Z7043 u74 74),(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,⟨Z3620,(R Z7611 u125 125),Z3620,Z3620⟩⟩,⟨⟨Z659,Z5784,Z659,Z659⟩,⟨(R u32 Z1633 32),Z6733,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2628,(R Z7193 u74 74),Z2628,Z2628⟩,Z3866⟩,⟨⟨Z967,(R Z6018 u122 122),Z967,Z967⟩,⟨Z1871,(R Z6845 u122 122),Z1871,Z1871⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7286 u74 74) u125 125),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z5057⟩⟩,⟨⟨⟨(R Z190 u66 66),Z5293,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1195,Z6248,Z1195,Z1195⟩,⟨(R (R Z2184 u74 74) u105 105),(R Z6961 u70 70),(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,⟨Z3427,Z7503,Z3427,Z3427⟩⟩,⟨⟨Z512,Z5669,Z512,Z512⟩,⟨Z1482,(R Z6576 u105 105),Z1482,Z1482⟩,⟨(R u112 Z2378 112),(R Z7081 u125 125),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3675,(R Z7660 u105 105),Z3675,Z3675⟩⟩,⟨⟨Z697,Z5853,Z697,Z697⟩,⟨(R u96 Z1658 96),(R Z6755 u74 74),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R Z7212 u74 74) u122 122),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z4745⟩,⟨⟨Z1019,(R Z6050 u70 70),Z1019,Z1019⟩,⟨Z1928,(R (R Z6867 u105 105) u123 123),Z1928,Z1928⟩,⟨(R (R Z3101 u122 122) u123 123),(R Z7313 u105 105),(R (R Z3101 u122 122) u123 123),(R (R Z3101 u122 122) u123 123)⟩,Z5083⟩⟩,⟨⟨⟨(R u2 Z265 2),Z5369,(R u2 Z265 2),(R u2 Z265 2)⟩,⟨(R u96 Z1245 96),Z6332,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2238 u105 105) u123 123),(R (R Z6980 u70 70) u123 123),(R (R Z2238 u105 105) u123 123),(R (R Z2238 u105 105) u123 123)⟩,⟨Z3467,(R Z7532 u105 105),Z3467,Z3467⟩⟩,⟨⟨Z551,Z5716,Z551,Z551⟩,⟨(R u96 Z1546 96),(R (R Z6644 u105 105) u122 122),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2428 112),(R Z7136 u125 125),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3763,(R (R Z7752 u105 105) u123 123),Z3763,Z3763⟩⟩,⟨⟨Z747,Z5871,Z747,Z747⟩,⟨Z1796,Z6780,Z1796,Z1796⟩,⟨Z2774,(R (R Z7231 u74 74) u105 105),Z2774,Z2774⟩,Z4807⟩,⟨⟨Z1041,(R (R Z6094 u70 70) u123 123),Z1041,Z1041⟩,⟨(R Z1974 u70 70),(R (R Z6898 u70 70) u122 122),(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨Z3163,(R (R Z7380 u105 105) u122 122),Z3163,Z3163⟩,Z5140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z5145,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1067 u5 5) u17 17),Z6108,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1990,(R (R Z6903 u70 70) u74 74),Z1990,Z1990⟩,⟨Z3175,Z7402,Z3175,Z3175⟩⟩,⟨⟨Z309,Z5375,Z309,Z309⟩,⟨(R u121 (R u89 Z1287 89) 121),Z6356,(R u121 (R u89 Z1287 89) 121),(R u121 (R u89 Z1287 89) 121)⟩,⟨(R u48 Z2253 48),(R Z6996 u70 70),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3505,Z7541,Z3505,Z3505⟩⟩,⟨⟨Z561,Z5741,Z561,Z561⟩,⟨(R u96 Z1559 96),Z6656,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2433 112),(R Z7143 u123 123),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3771,(R (R Z7766 u122 122) u123 123),Z3771,Z3771⟩⟩,⟨⟨Z768,Z5914,Z768,Z768⟩,⟨(R Z1813 u97 97),(R Z6790 u122 122),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z7248 u74 74),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z4853⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5197,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1121,(R Z6164 u123 123),Z1121,Z1121⟩,⟨(R u48 Z2045 48),(R Z6923 u70 70),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3260 u123 123) u125 125),(R Z7451 u123 123),(R (R Z3260 u123 123) u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨Z353,Z5417,Z353,Z353⟩,⟨Z1380,Z6428,Z1380,Z1380⟩,⟨Z2309,(R (R (R Z7020 u70 70) u105 105) u123 123),Z2309,Z2309⟩,⟨Z3540,Z7572,Z3540,Z3540⟩⟩,⟨⟨Z621,Z5764,Z621,Z621⟩,⟨(R u96 Z1603 96),(R Z6719 u70 70),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2477 112),(R Z7178 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3848,(R Z7811 u125 125),Z3848,Z3848⟩⟩,⟨⟨Z883,Z5980,Z883,Z883⟩,⟨Z1854,Z6813,Z1854,Z1854⟩,⟨Z2866,(R (R Z7269 u74 74) u122 122),Z2866,Z2866⟩,Z4937⟩⟩,⟨⟨⟨Z172,Z5263,Z172,Z172⟩,⟨Z1175,(R Z6204 u74 74),Z1175,Z1175⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6946 u70 70),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3335,(R (R Z7486 u122 122) u123 123),Z3335,Z3335⟩⟩,⟨⟨(R Z405 u70 70),Z5583,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u96 Z1444 96),(R Z6488 u123 123),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2350 48),(R Z7048 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3651,(R Z7645 u105 105),Z3651,Z3651⟩⟩,⟨⟨Z668,Z5808,Z668,Z668⟩,⟨(R u96 Z1645 96),Z6742,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7199 u74 74) u122 122),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3875⟩,⟨⟨(R (R Z986 u81 81) u115 115),(R Z6028 u125 125),(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z6853 u122 122),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7298,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z5063⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5306,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1218 32),Z6276,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2189,(R Z6966 u70 70),Z2189,Z2189⟩,⟨Z3436,(R Z7509 u122 122),Z3436,Z3436⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5695,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u89 Z1503 89),(R Z6596 u123 123),(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2389 112),(R Z7088 u105 105),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3701,(R (R Z7672 u105 105) u125 125),Z3701,Z3701⟩⟩,⟨⟨Z724,Z5859,Z724,Z724⟩,⟨Z1749,(R (R Z6761 u74 74) u122 122),Z1749,Z1749⟩,⟨(R u49 Z2698 49),(R Z7218 u74 74),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z4762⟩,⟨⟨Z1027,(R Z6062 u70 70),Z1027,Z1027⟩,⟨Z1946,(R (R Z6882 u122 122) u125 125),Z1946,Z1946⟩,⟨Z3109,Z7334,Z3109,Z3109⟩,Z5104⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z5160,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨Z1076,Z6118,Z1076,Z1076⟩,⟨(R Z2002 u55 55),(R (R Z6908 u70 70) u74 74),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z3184,(R Z7410 u125 125),Z3184,Z3184⟩⟩,⟨⟨Z329,Z5389,Z329,Z329⟩,⟨(R u121 (R u89 Z1299 89) 121),Z6372,(R u121 (R u89 Z1299 89) 121),(R u121 (R u89 Z1299 89) 121)⟩,⟨(R u48 Z2261 48),(R Z7001 u70 70),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3514,(R Z7546 u105 105),Z3514,Z3514⟩⟩,⟨⟨Z565,Z5745,Z565,Z565⟩,⟨(R u32 Z1575 32),(R Z6684 u123 123),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2437 112),(R Z7151 u125 125),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3794,Z7771,Z3794,Z3794⟩⟩,⟨⟨Z773,(R Z5943 u122 122),Z773,Z773⟩,⟨Z1818,Z6794,Z1818,Z1818⟩,⟨(R u119 Z2821 119),(R Z7252 u74 74),(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z4870⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5217,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1128,(R Z6172 u74 74),Z1128,Z1128⟩,⟨(R u112 Z2058 112),(R (R Z6931 u70 70) u125 125),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7455,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z359,Z5462,Z359,Z359⟩,⟨(R u89 Z1397 89),(R Z6444 u123 123),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2313,(R (R (R Z7034 u70 70) u122 122) u123 123),Z2313,Z2313⟩,⟨Z3613,Z7592,Z3613,Z3613⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5771,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1607 96),(R (R Z6724 u70 70) u105 105),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2481 112),(R (R Z7185 u74 74) u122 122),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3857,(R (R Z7826 u105 105) u125 125),Z3857,Z3857⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5992,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1859,Z6821,Z1859,Z1859⟩,⟨Z2892,(R (R Z7273 u74 74) u105 105),Z2892,Z2892⟩,Z5007⟩⟩,⟨⟨⟨Z177,Z5267,Z177,Z177⟩,⟨Z1186,(R Z6216 u74 74),Z1186,Z1186⟩,⟨Z2144,(R Z6951 u70 70),Z2144,Z2144⟩,⟨Z3388,Z7491,Z3388,Z3388⟩⟩,⟨⟨(R u2 Z470 2),Z5641,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨(R u96 Z1451 96),(R Z6544 u105 105),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2361 48),(R Z7061 u105 105),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3660,(R Z7651 u125 125),Z3660,Z3660⟩⟩,⟨⟨Z676,Z5816,Z676,Z676⟩,⟨(R u96 Z1651 96),(R Z6747 u125 125),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2671,(R Z7203 u74 74),Z2671,Z2671⟩,Z3879⟩,⟨⟨Z993,(R (R Z6036 u70 70) u74 74),Z993,Z993⟩,⟨Z1912,Z6857,Z1912,Z1912⟩,⟨Z3052,(R Z7304 u122 122),Z3052,Z3052⟩,Z5067⟩⟩,⟨⟨⟨(R Z244 u70 70),Z5313,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u96 Z1232 96),Z6300,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2205,(R Z6972 u70 70),Z2205,Z2205⟩,⟨Z3446,Z7523,Z3446,Z3446⟩⟩,⟨⟨Z541,Z5705,Z541,Z541⟩,⟨(R u32 Z1522 32),Z6608,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2404 48),(R Z7104 u122 122),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3708,(R Z7734 u105 105),Z3708,Z3708⟩⟩,⟨⟨Z738,Z5864,Z738,Z738⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z6765,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨Z2748,(R Z7222 u74 74),Z2748,Z2748⟩,Z4773⟩,⟨⟨Z1031,(R Z6072 u70 70),Z1031,Z1031⟩,⟨Z1953,(R Z6887 u70 70),Z1953,Z1953⟩,⟨Z3119,(R Z7355 u105 105),Z3119,Z3119⟩,Z5110⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z5178,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R (R Z1093 u81 81) u117 117),Z6136,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨Z2016,(R (R Z6912 u70 70) u74 74),Z2016,Z2016⟩,⟨Z3211,Z7417,Z3211,Z3211⟩⟩,⟨⟨Z343,Z5405,Z343,Z343⟩,⟨Z1327,(R Z6400 u125 125),Z1327,Z1327⟩,⟨(R u112 Z2275 112),(R (R Z7008 u70 70) u125 125),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3521,(R (R Z7551 u105 105) u125 125),Z3521,Z3521⟩⟩,⟨⟨Z590,Z5749,Z590,Z590⟩,⟨(R u32 Z1579 32),(R (R Z6708 u122 122) u125 125),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2462 48),(R (R Z7156 u105 105) u123 123),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3823,(R (R Z7779 u105 105) u122 122),Z3823,Z3823⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5958,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1832,Z6800,Z1832,Z1832⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),(R Z7257 u74 74),(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩,Z4903⟩⟩,⟨⟨⟨Z141,Z5242,Z141,Z141⟩,⟨(R Z1142 u70 70),(R Z6184 u74 74),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨(R u112 Z2067 112),(R Z6936 u70 70),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7469 u105 105),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z377,Z5480,Z377,Z377⟩,⟨(R Z1411 u123 123),Z6460,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2336,(R Z7039 u74 74),Z2336,Z2336⟩,⟨Z3617,Z7600,Z3617,Z3617⟩⟩,⟨⟨Z656,Z5778,Z656,Z656⟩,⟨(R u32 Z1628 32),(R (R Z6729 u70 70) u123 123),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2485 112),(R Z7189 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3862⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6004 u105 105),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1866,(R Z6827 u123 123),Z1866,Z1866⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7281 u74 74) u123 123),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z5052⟩⟩,⟨⟨⟨Z187,Z5280,Z187,Z187⟩,⟨(R u119 Z1192 119),(R (R Z6232 u74 74) u125 125),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2156,(R (R Z6957 u70 70) u123 123),Z2156,Z2156⟩,⟨Z3397,(R Z7499 u123 123),Z3397,Z3397⟩⟩,⟨⟨Z475,Z5665,Z475,Z475⟩,⟨(R u96 Z1458 96),(R Z6564 u123 123),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2375 112),(R Z7075 u105 105),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3668,(R Z7657 u122 122),Z3668,Z3668⟩⟩,⟨⟨Z690,Z5840,Z690,Z690⟩,⟨(R u96 Z1655 96),(R Z6751 u74 74),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R (R Z2675 u114 114) u115 115),(R (R Z7208 u74 74) u105 105),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3884⟩,⟨⟨Z1016,(R Z6044 u70 70),Z1016,Z1016⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z6863 u105 105),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨Z3077,Z7308,Z3077,Z3077⟩,Z5071⟩⟩,⟨⟨⟨Z262,Z5360,Z262,Z262⟩,⟨(R u96 Z1241 96),Z6320,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2233,(R Z6976 u70 70),Z2233,Z2233⟩,⟨Z3460,(R Z7529 u123 123),Z3460,Z3460⟩⟩,⟨⟨Z547,Z5713,Z547,Z547⟩,⟨(R u32 Z1533 32),(R Z6628 u125 125),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2409 48),Z7128,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3760,(R Z7745 u122 122),Z3760,Z3760⟩⟩,⟨⟨Z742,Z5868,Z742,Z742⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6773,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R Z2755 u50 50),(R Z7228 u74 74),(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z4784⟩,⟨⟨Z1038,(R Z6084 u70 70),Z1038,Z1038⟩,⟨Z1971,(R Z6892 u70 70),Z1971,Z1971⟩,⟨(R Z3130 u57 57),Z7372,(R Z3130 u57 57),(R Z3130 u57 57)⟩,Z5133⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z5186,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨Z1102,(R Z6144 u105 105),Z1102,Z1102⟩,⟨Z2025,(R Z6918 u70 70),Z2025,Z2025⟩,⟨Z3234,Z7445,Z3234,Z3234⟩⟩,⟨⟨Z349,Z5413,Z349,Z349⟩,⟨(R (R Z1359 u74 74) u122 122),Z6414,(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,⟨(R u112 Z2285 112),(R (R Z7015 u70 70) u125 125),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3528,(R (R Z7565 u122 122) u125 125),Z3528,Z3528⟩⟩,⟨⟨(R Z614 u74 74),Z5757,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1599 96),(R Z6715 u70 70),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2473 112),(R Z7173 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3831,(R (R Z7795 u122 122) u125 125),Z3831,Z3831⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5970,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1845,Z6808,Z1845,Z1845⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),(R (R Z7264 u74 74) u125 125),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩,Z4916⟩⟩,⟨⟨⟨Z158,Z5258,Z158,Z158⟩,⟨Z1148,(R Z6194 u74 74),Z1148,Z1148⟩,⟨(R u112 Z2074 112),(R Z6941 u70 70),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3326,(R Z7476 u122 122),Z3326,Z3326⟩⟩,⟨⟨(R Z400 u70 70),Z5508,(R Z400 u70 70),(R Z400 u70 70)⟩,⟨(R u32 Z1430 32),Z6472,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2345 u125 125),(R Z7044 u74 74),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3644,(R Z7612 u105 105),Z3644,Z3644⟩⟩,⟨⟨Z660,Z5785,Z660,Z660⟩,⟨(R u32 Z1636 32),Z6734,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2645,(R Z7194 u74 74),Z2645,Z2645⟩,Z3868⟩,⟨⟨Z968,(R Z6020 u122 122),Z968,Z968⟩,⟨Z1873,(R Z6846 u123 123),Z1873,Z1873⟩,⟨Z3005,(R (R (R Z7291 u74 74) u122 122) u125 125),Z3005,Z3005⟩,Z5058⟩⟩,⟨⟨⟨(R Z191 u66 66),Z5298,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u32 Z1203 32),Z6260,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R (R Z2185 u74 74) u105 105) u122 122),(R Z6962 u70 70),(R (R (R Z2185 u74 74) u105 105) u122 122),(R (R (R Z2185 u74 74) u105 105) u122 122)⟩,⟨Z3428,Z7504,Z3428,Z3428⟩⟩,⟨⟨Z518,Z5677,Z518,Z518⟩,⟨Z1486,Z6580,Z1486,Z1486⟩,⟨(R u112 Z2385 112),Z7083,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3677,Z7662,Z3677,Z3677⟩⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z5855,(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨Z1712,(R Z6756 u74 74),Z1712,Z1712⟩,⟨(R Z2680 u114 114),(R (R Z7213 u74 74) u123 123),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z4751⟩,⟨⟨Z1021,(R Z6052 u70 70),Z1021,Z1021⟩,⟨Z1930,(R (R Z6868 u105 105) u125 125),Z1930,Z1930⟩,⟨(R Z3103 u123 123),(R Z7318 u123 123),(R Z3103 u123 123),(R Z3103 u123 123)⟩,Z5091⟩⟩,⟨⟨⟨(R u2 Z266 2),Z5370,(R u2 Z266 2),(R u2 Z266 2)⟩,⟨(R u96 Z1247 96),(R Z6340 u122 122),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2239 u105 105) u123 123),(R (R Z6981 u70 70) u125 125),(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,⟨Z3489,(R Z7536 u122 122),Z3489,Z3489⟩⟩,⟨⟨Z557,Z5720,Z557,Z557⟩,⟨(R u96 Z1547 96),(R (R Z6646 u105 105) u123 123),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2429 112),Z7137,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3764,(R (R Z7753 u105 105) u125 125),Z3764,Z3764⟩⟩,⟨⟨Z749,Z5872,Z749,Z749⟩,⟨Z1798,Z6784,Z1798,Z1798⟩,⟨Z2775,(R Z7233 u74 74),Z2775,Z2775⟩,Z4812⟩,⟨⟨Z1042,(R (R Z6098 u70 70) u125 125),Z1042,Z1042⟩,⟨(R Z1975 u70 70),(R (R Z6899 u70 70) u123 123),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z3164,(R Z7391 u125 125),Z3164,Z3164⟩,Z5141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5146,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1068 u5 5) u17 17),Z6112,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1992,(R (R Z6904 u70 70) u74 74),Z1992,Z1992⟩,⟨Z3176,Z7403,Z3176,Z3176⟩⟩,⟨⟨Z310,Z5376,Z310,Z310⟩,⟨(R u121 (R u89 Z1290 89) 121),Z6364,(R u121 (R u89 Z1290 89) 121),(R u121 (R u89 Z1290 89) 121)⟩,⟨(R u48 Z2254 48),(R (R Z6998 u70 70) u122 122),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3506,(R Z7543 u122 122),Z3506,Z3506⟩⟩,⟨⟨Z562,Z5742,Z562,Z562⟩,⟨(R u96 Z1560 96),(R Z6664 u122 122),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2434 112),(R Z7144 u125 125),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3773,(R (R Z7767 u122 122) u125 125),Z3773,Z3773⟩⟩,⟨⟨Z769,Z5922,Z769,Z769⟩,⟨(R (R Z1814 u97 97) u115 115),(R Z6791 u123 123),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R (R Z2783 u114 114) u117 117),(R Z7249 u74 74),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,Z4854⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5198,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1122,(R Z6166 u125 125),Z1122,Z1122⟩,⟨(R u48 Z2047 48),(R Z6924 u70 70),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3264,(R Z7452 u125 125),Z3264,Z3264⟩⟩,⟨⟨Z354,Z5422,Z354,Z354⟩,⟨Z1385,Z6432,Z1385,Z1385⟩,⟨Z2310,(R (R (R Z7021 u70 70) u105 105) u125 125),Z2310,Z2310⟩,⟨Z3564,(R Z7576 u123 123),Z3564,Z3564⟩⟩,⟨⟨Z622,Z5765,Z622,Z622⟩,⟨(R u96 Z1604 96),(R Z6721 u70 70),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2478 112),(R Z7179 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3852,(R (R Z7817 u123 123) u125 125),Z3852,Z3852⟩⟩,⟨⟨(R u2 Z895 2),Z5982,(R u2 Z895 2),(R u2 Z895 2)⟩,⟨Z1856,(R Z6816 u123 123),Z1856,Z1856⟩,⟨(R u119 Z2867 119),(R (R Z7270 u74 74) u123 123),(R u119 Z2867 119),(R u119 Z2867 119)⟩,Z4946⟩⟩,⟨⟨⟨Z174,Z5264,Z174,Z174⟩,⟨(R u119 Z1178 119),(R (R Z6206 u74 74) u105 105),(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6947 u70 70),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3337,(R (R Z7487 u122 122) u125 125),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z443 65),Z5603,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1445 96),(R Z6492 u125 125),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2351 48),(R (R Z7050 u74 74) u122 122),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3654,Z7646,Z3654,Z3654⟩⟩,⟨⟨Z669,Z5813,Z669,Z669⟩,⟨(R u96 Z1646 96),Z6743,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7200 u74 74) u123 123),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3876⟩,⟨⟨(R (R Z988 u81 81) u115 115),(R Z6030 u70 70),(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨Z1899,(R Z6854 u123 123),Z1899,Z1899⟩,⟨(R (R Z3021 u51 51) u57 57),Z7299,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z5064⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5308,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u32 Z1219 32),(R Z6288 u123 123),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2197,(R (R Z6968 u70 70) u122 122),Z2197,Z2197⟩,⟨Z3437,(R Z7510 u123 123),Z3437,Z3437⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5696,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u89 Z1509 89),(R Z6600 u125 125),(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2399,(R Z7092 u122 122),Z2399,Z2399⟩,⟨Z3703,(R Z7681 u125 125),Z3703,Z3703⟩⟩,⟨⟨Z735,Z5860,Z735,Z735⟩,⟨(R (R Z1759 u97 97) u114 114),(R (R Z6762 u74 74) u123 123),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u49 Z2699 49),(R Z7219 u74 74),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z4763⟩,⟨⟨Z1028,(R Z6064 u70 70),Z1028,Z1028⟩,⟨Z1948,(R (R Z6883 u123 123) u125 125),Z1948,Z1948⟩,⟨Z3113,Z7335,Z3113,Z3113⟩,Z5106⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z5164,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨(R Z1089 u81 81),Z6120,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u119 Z2006 119),(R (R Z6909 u70 70) u74 74),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R (R Z3206 u122 122) u125 125),Z7413,(R (R Z3206 u122 122) u125 125),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨Z340,Z5393,Z340,Z340⟩,⟨(R u89 (R Z1301 u81 81) 89),Z6380,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨(R u112 Z2269 112),(R (R Z7002 u70 70) u105 105),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3515,(R Z7547 u105 105),Z3515,Z3515⟩⟩,⟨⟨Z567,Z5746,Z567,Z567⟩,⟨(R u32 Z1576 32),(R Z6686 u125 125),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2456 48),(R Z7152 u105 105),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3799,(R Z7773 u122 122),Z3799,Z3799⟩⟩,⟨⟨Z774,(R Z5951 u125 125),Z774,Z774⟩,⟨Z1821,Z6796,Z1821,Z1821⟩,⟨(R u119 Z2822 119),(R (R Z7254 u74 74) u122 122),(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z4875⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5224,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1130,(R Z6174 u74 74),Z1130,Z1130⟩,⟨(R u112 Z2061 112),(R Z6932 u70 70),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7458 u122 122),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z365,Z5464,Z365,Z365⟩,⟨(R u89 Z1398 89),(R Z6448 u125 125),(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2314,(R (R (R Z7036 u70 70) u123 123) u125 125),Z2314,Z2314⟩,⟨Z3614,(R Z7595 u123 123),Z3614,Z3614⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5773,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1608 96),(R Z6725 u70 70),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2482 112),(R (R Z7186 u74 74) u123 123),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3859,(R (R Z7848 u123 123) u125 125),Z3859,Z3859⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5994,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1860,(R Z6822 u105 105),Z1860,Z1860⟩,⟨Z2958,(R (R (R Z7275 u74 74) u105 105) u122 122),Z2958,Z2958⟩,Z5028⟩⟩,⟨⟨⟨Z184,Z5272,Z184,Z184⟩,⟨(R u119 Z1187 119),(R (R Z6224 u74 74) u122 122),(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z2145,(R (R Z6952 u70 70) u105 105),Z2145,Z2145⟩,⟨Z3393,Z7492,Z3393,Z3393⟩⟩,⟨⟨Z471,Z5649,Z471,Z471⟩,⟨(R u96 Z1452 96),Z6548,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2362 48),(R Z7066 u123 123),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3663,Z7652,Z3663,Z3663⟩⟩,⟨⟨Z677,Z5832,Z677,Z677⟩,⟨(R u96 Z1652 96),(R Z6748 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2672,(R Z7205 u74 74),Z2672,Z2672⟩,Z3880⟩,⟨⟨Z999,(R Z6038 u70 70),Z999,Z999⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z6860 u122 122),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z3054,(R Z7305 u123 123),Z3054,Z3054⟩,Z5068⟩⟩,⟨⟨⟨(R u2 Z258 2),Z5353,(R u2 Z258 2),(R u2 Z258 2)⟩,⟨(R u96 Z1235 96),Z6304,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2206,(R Z6973 u70 70),Z2206,Z2206⟩,⟨Z3447,(R Z7524 u105 105),Z3447,Z3447⟩⟩,⟨⟨Z542,Z5706,Z542,Z542⟩,⟨(R u32 Z1523 32),Z6612,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2405 48),Z7110,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3756,(R Z7739 u123 123),Z3756,Z3756⟩⟩,⟨⟨Z739,Z5865,Z739,Z739⟩,⟨Z1765,Z6766,Z1765,Z1765⟩,⟨Z2749,(R (R Z7224 u74 74) u122 122),Z2749,Z2749⟩,Z4775⟩,⟨⟨Z1035,(R (R Z6074 u70 70) u105 105),Z1035,Z1035⟩,⟨Z1955,(R Z6888 u70 70),Z1955,Z1955⟩,⟨Z3120,(R Z7359 u122 122),Z3120,Z3120⟩,Z5116⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z5183,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R (R Z1094 u81 81) u117 117),(R Z6141 u105 105),(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨(R u119 Z2017 119),(R (R (R Z6914 u70 70) u74 74) u122 122),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z3223,(R Z7421 u123 123),Z3223,Z3223⟩⟩,⟨⟨Z345,Z5408,Z345,Z345⟩,⟨Z1333,Z6402,Z1333,Z1333⟩,⟨(R u112 Z2279 112),(R (R Z7009 u70 70) u105 105),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3522,(R Z7558 u122 122),Z3522,Z3522⟩⟩,⟨⟨Z591,Z5750,Z591,Z591⟩,⟨(R u32 Z1580 32),(R (R Z6712 u123 123) u125 125),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2468 48),(R (R Z7157 u105 105) u125 125),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3827,(R (R Z7781 u105 105) u125 125),Z3827,Z3827⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5960,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1834,(R Z6804 u123 123),Z1834,Z1834⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),(R (R Z7258 u74 74) u105 105),(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩,Z4904⟩⟩,⟨⟨⟨(R u2 Z152 2),Z5247,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨Z1143,(R Z6185 u74 74),Z1143,Z1143⟩,⟨(R u112 Z2070 112),(R Z6937 u70 70),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7471 u105 105) u122 122),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z378,Z5499,Z378,Z378⟩,⟨(R u32 Z1419 32),Z6464,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R Z2342 u105 105) u125 125),(R Z7040 u74 74),(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,⟨Z3618,(R Z7604 u125 125),Z3618,Z3618⟩⟩,⟨⟨Z657,Z5779,Z657,Z657⟩,⟨(R u32 Z1629 32),(R (R Z6730 u70 70) u125 125),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2487 112),(R Z7190 u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3863⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6008,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1869,(R Z6828 u125 125),Z1869,Z1869⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7284 u74 74) u122 122),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z5053⟩⟩,⟨⟨⟨(R Z188 u66 66),Z5287,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u119 Z1193 119),Z6236,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2162,(R (R Z6958 u70 70) u125 125),Z2162,Z2162⟩,⟨Z3399,(R Z7500 u125 125),Z3399,Z3399⟩⟩,⟨⟨Z478,Z5666,Z478,Z478⟩,⟨Z1466,(R Z6568 u125 125),Z1466,Z1466⟩,⟨(R u112 Z2376 112),(R Z7079 u122 122),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3670,(R Z7658 u123 123),Z3670,Z3670⟩⟩,⟨⟨Z694,Z5849,Z694,Z694⟩,⟨(R u96 Z1656 96),(R Z6752 u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z7209 u74 74),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3885⟩,⟨⟨Z1017,(R Z6046 u70 70),Z1017,Z1017⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z6864 u105 105),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨Z3078,Z7311,Z3078,Z3078⟩,Z5072⟩⟩,⟨⟨⟨Z263,Z5363,Z263,Z263⟩,⟨(R u96 Z1242 96),(R Z6324 u105 105),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2236 u105 105) u123 123),(R Z6977 u70 70),(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,⟨Z3462,(R Z7530 u125 125),Z3462,Z3462⟩⟩,⟨⟨Z548,Z5714,Z548,Z548⟩,⟨(R u32 Z1534 32),(R Z6632 u105 105),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2410 48),(R Z7130 u105 105),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3761,(R Z7747 u125 125),Z3761,Z3761⟩⟩,⟨⟨Z745,Z5869,Z745,Z745⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6777 u123 123),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R Z2757 u50 50),(R Z7229 u74 74),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z4799⟩,⟨⟨Z1039,(R (R Z6090 u70 70) u122 122),Z1039,Z1039⟩,⟨(R Z1972 u70 70),(R Z6893 u70 70),(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨(R Z3131 u57 57),(R Z7376 u125 125),(R Z3131 u57 57),(R Z3131 u57 57)⟩,Z5138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z5189,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1105,Z6148,Z1105,Z1105⟩,⟨(R u48 Z2035 48),(R Z6919 u70 70),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z3235 u55 55),(R Z7446 u105 105),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z350,Z5414,Z350,Z350⟩,⟨Z1360,Z6416,Z1360,Z1360⟩,⟨(R u112 Z2286 112),(R (R Z7016 u70 70) u105 105),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3531,(R (R Z7566 u123 123) u125 125),Z3531,Z3531⟩⟩,⟨⟨Z616,Z5758,Z616,Z616⟩,⟨(R u96 Z1600 96),(R Z6716 u70 70),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2474 112),(R Z7174 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3832,(R (R Z7796 u123 123) u125 125),Z3832,Z3832⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5974,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1846,Z6809,Z1846,Z1846⟩,⟨Z2840,(R (R Z7265 u74 74) u105 105),Z2840,Z2840⟩,Z4926⟩⟩,⟨⟨⟨Z159,Z5259,Z159,Z159⟩,⟨Z1149,(R Z6196 u74 74),Z1149,Z1149⟩,⟨(R u112 Z2076 112),(R (R Z6943 u70 70) u122 122),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3328,(R Z7477 u123 123),Z3328,Z3328⟩⟩,⟨⟨(R Z401 u70 70),Z5537,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u32 Z1431 32),Z6476,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R Z2346 u105 105) u125 125),(R Z7045 u74 74),(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,⟨Z3645,(R Z7613 u105 105),Z3645,Z3645⟩⟩,⟨⟨Z665,Z5786,Z665,Z665⟩,⟨(R u32 Z1642 32),Z6738,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2646,(R (R Z7195 u74 74) u105 105),Z2646,Z2646⟩,Z3869⟩,⟨⟨(R Z983 u81 81),(R Z6022 u123 123),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1892 u33 33),Z6848,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z3006,(R (R (R Z7292 u74 74) u123 123) u125 125),Z3006,Z3006⟩,Z5059⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5303,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u32 Z1209 32),(R Z6268 u105 105),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R (R Z2186 u74 74) u105 105) u122 122),(R Z6963 u70 70),(R (R (R Z2186 u74 74) u105 105) u122 122),(R (R (R Z2186 u74 74) u105 105) u122 122)⟩,⟨Z3430,(R Z7505 u105 105),Z3430,Z3430⟩⟩,⟨⟨Z519,Z5687,Z519,Z519⟩,⟨(R Z1488 u25 25),Z6582,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R u112 Z2386 112),Z7085,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3680,(R Z7666 u125 125),Z3680,Z3680⟩⟩,⟨⟨(R Z720 u74 74),Z5856,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1723,(R (R Z6757 u74 74) u105 105),Z1723,Z1723⟩,⟨(R u49 Z2686 49),(R (R Z7214 u74 74) u125 125),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z4754⟩,⟨⟨Z1023,(R Z6053 u70 70),Z1023,Z1023⟩,⟨Z1931,(R Z6871 u122 122),Z1931,Z1931⟩,⟨(R Z3104 u122 122),(R Z7319 u125 125),(R Z3104 u122 122),(R Z3104 u122 122)⟩,Z5097⟩⟩,⟨⟨⟨Z267,Z5371,Z267,Z267⟩,⟨(R u89 Z1281 89),(R Z6344 u123 123),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R Z2240 u123 123),(R Z6993 u70 70),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3500,(R Z7537 u123 123),Z3500,Z3500⟩⟩,⟨⟨Z558,Z5727,Z558,Z558⟩,⟨(R u96 Z1556 96),(R (R Z6648 u105 105) u123 123),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2430 112),(R Z7138 u105 105),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3765,(R Z7758 u125 125),Z3765,Z3765⟩⟩,⟨⟨Z761,Z5875,Z761,Z761⟩,⟨Z1800,(R Z6786 u105 105),Z1800,Z1800⟩,⟨Z2776,(R (R Z7235 u74 74) u122 122),Z2776,Z2776⟩,Z4817⟩,⟨⟨Z1044,(R (R Z6100 u70 70) u125 125),Z1044,Z1044⟩,⟨(R Z1976 u70 70),(R (R Z6900 u70 70) u125 125),(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨Z3165,Z7398,Z3165,Z3165⟩,Z5142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z5147,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z1070,Z6114,Z1070,Z1070⟩,⟨Z1995,(R (R Z6905 u70 70) u74 74),Z1995,Z1995⟩,⟨Z3181,(R Z7404 u105 105),Z3181,Z3181⟩⟩,⟨⟨Z320,Z5377,Z320,Z320⟩,⟨(R u121 (R u89 Z1293 89) 121),Z6366,(R u121 (R u89 Z1293 89) 121),(R u121 (R u89 Z1293 89) 121)⟩,⟨(R u48 Z2259 48),(R (R Z6999 u70 70) u123 123),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3510,(R Z7544 u123 123),Z3510,Z3510⟩⟩,⟨⟨Z563,Z5743,Z563,Z563⟩,⟨(R u32 Z1573 32),(R Z6668 u123 123),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2435 112),(R Z7145 u105 105),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3774,(R (R Z7768 u123 123) u125 125),Z3774,Z3774⟩⟩,⟨⟨Z771,Z5930,Z771,Z771⟩,⟨(R (R Z1815 u97 97) u115 115),(R Z6792 u125 125),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨(R (R Z2785 u114 114) u117 117),(R (R Z7250 u74 74) u105 105),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z4865⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5203,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1125,(R Z6168 u125 125),Z1125,Z1125⟩,⟨(R u48 Z2048 48),(R (R Z6925 u70 70) u105 105),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7453,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z356,Z5425,Z356,Z356⟩,⟨(R u89 Z1389 89),(R Z6440 u122 122),(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2311,(R (R Z7029 u70 70) u123 123),Z2311,Z2311⟩,⟨Z3575,Z7588,Z3575,Z3575⟩⟩,⟨⟨Z628,Z5768,Z628,Z628⟩,⟨(R u96 Z1605 96),(R Z6722 u70 70),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2479 112),(R Z7180 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3854,(R Z7818 u105 105),Z3854,Z3854⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5983,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1857,Z6819,Z1857,Z1857⟩,⟨(R u119 Z2870 119),(R (R Z7271 u74 74) u125 125),(R u119 Z2870 119),(R u119 Z2870 119)⟩,Z4960⟩⟩,⟨⟨⟨Z175,Z5265,Z175,Z175⟩,⟨(R u119 Z1181 119),(R (R Z6208 u74 74) u105 105),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6949 u70 70),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3339,(R (R Z7488 u123 123) u125 125),Z3339,Z3339⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z5608,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u96 Z1446 96),Z6536,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2352 48),(R (R Z7051 u74 74) u123 123),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3656,(R Z7649 u122 122),Z3656,Z3656⟩⟩,⟨⟨Z670,Z5814,Z670,Z670⟩,⟨(R u96 Z1647 96),(R Z6745 u122 122),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7201 u74 74) u125 125),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3877⟩,⟨⟨Z989,(R Z6032 u70 70),Z989,Z989⟩,⟨Z1901,(R Z6855 u125 125),Z1901,Z1901⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7300 u105 105),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z5065⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5309,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1221 32),(R Z6290 u125 125),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2203,(R (R Z6969 u70 70) u123 123),Z2203,Z2203⟩,⟨Z3439,(R Z7511 u125 125),Z3439,Z3439⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5702,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R Z1516 u125 125),(R Z6604 u105 105),(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨(R u48 Z2402 48),(R Z7093 u123 123),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3704,(R (R Z7685 u122 122) u123 123),Z3704,Z3704⟩⟩,⟨⟨Z736,Z5862,Z736,Z736⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R Z6763 u74 74) u125 125),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u49 Z2700 49),(R (R Z7220 u74 74) u105 105),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z4767⟩,⟨⟨Z1029,(R Z6066 u70 70),Z1029,Z1029⟩,⟨Z1950,(R (R Z6884 u70 70) u74 74),Z1950,Z1950⟩,⟨Z3114,(R Z7340 u122 122),Z3114,Z3114⟩,Z5107⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z5167,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R (R Z1090 u81 81) u117 117),Z6122,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R u119 Z2009 119),(R (R (R Z6910 u70 70) u74 74) u105 105),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R (R Z3207 u122 122) u125 125),Z7414,(R (R Z3207 u122 122) u125 125),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨Z341,Z5394,Z341,Z341⟩,⟨Z1307,Z6384,Z1307,Z1307⟩,⟨(R u112 Z2273 112),(R (R Z7006 u70 70) u122 122),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3517,(R (R Z7549 u105 105) u122 122),Z3517,Z3517⟩⟩,⟨⟨Z586,Z5747,Z586,Z586⟩,⟨(R u32 Z1577 32),(R Z6688 u125 125),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2457 48),(R Z7153 u105 105),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3810,(R Z7775 u125 125),Z3810,Z3810⟩⟩,⟨⟨Z775,(R Z5954 u70 70),Z775,Z775⟩,⟨Z1822,Z6798,Z1822,Z1822⟩,⟨(R u119 Z2823 119),(R (R Z7255 u74 74) u123 123),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z4877⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5229,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1134,(R Z6178 u74 74),Z1134,Z1134⟩,⟨(R u112 Z2064 112),(R Z6933 u70 70),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7459 u123 123),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z366,Z5478,Z366,Z366⟩,⟨(R u89 Z1400 89),Z6456,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2315,(R Z7037 u74 74),Z2315,Z2315⟩,⟨Z3615,(R Z7596 u125 125),Z3615,Z3615⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5775,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1624,(R Z6726 u70 70),Z1624,Z1624⟩,⟨(R u112 Z2483 112),(R (R Z7187 u74 74) u125 125),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3860⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5996,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1864,Z6823,Z1864,Z1864⟩,⟨Z2959,(R (R (R Z7276 u74 74) u105 105) u123 123),Z2959,Z2959⟩,Z5036⟩⟩,⟨⟨⟨Z185,Z5274,Z185,Z185⟩,⟨(R u119 Z1189 119),(R (R Z6226 u74 74) u123 123),(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨Z2146,(R Z6953 u70 70),Z2146,Z2146⟩,⟨Z3394,(R Z7494 u105 105),Z3394,Z3394⟩⟩,⟨⟨Z472,Z5652,Z472,Z472⟩,⟨(R u96 Z1456 96),Z6552,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2363 48),Z7068,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3665,(R Z7653 u105 105),Z3665,Z3665⟩⟩,⟨⟨Z678,Z5834,Z678,Z678⟩,⟨(R u96 Z1653 96),(R Z6749 u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2673,(R Z7206 u74 74),Z2673,Z2673⟩,Z3881⟩,⟨⟨Z1005,(R Z6040 u70 70),Z1005,Z1005⟩,⟨(R Z1919 u97 97),(R Z6861 u123 123),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z3067,(R Z7306 u125 125),Z3067,Z3067⟩,Z5069⟩⟩,⟨⟨⟨(R u2 Z259 2),Z5357,(R u2 Z259 2),(R u2 Z259 2)⟩,⟨(R u96 Z1236 96),Z6312,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2209,(R Z6974 u70 70),Z2209,Z2209⟩,⟨Z3452,Z7526,Z3452,Z3452⟩⟩,⟨⟨Z544,Z5707,Z544,Z544⟩,⟨(R u32 Z1531 32),(R Z6620 u122 122),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2407 48),(R Z7111 u105 105),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3758,(R Z7741 u105 105),Z3758,Z3758⟩⟩,⟨⟨Z740,Z5866,Z740,Z740⟩,⟨(R (R Z1786 u33 33) u51 51),Z6770,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2750,(R (R Z7225 u74 74) u123 123),Z2750,Z2750⟩,Z4778⟩,⟨⟨Z1036,(R (R Z6076 u70 70) u105 105),Z1036,Z1036⟩,⟨Z1956,(R Z6889 u70 70),Z1956,Z1956⟩,⟨Z3121,(R Z7360 u123 123),Z3121,Z3121⟩,Z5127⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z5184,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨Z1095,(R Z6142 u105 105),Z1095,Z1095⟩,⟨(R u119 Z2019 119),(R (R (R Z6915 u70 70) u74 74) u123 123),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z3224,(R Z7431 u122 122),Z3224,Z3224⟩⟩,⟨⟨Z347,Z5409,Z347,Z347⟩,⟨(R u89 Z1335 89),Z6404,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2280 112),(R (R Z7013 u70 70) u122 122),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3524,(R Z7559 u123 123),Z3524,Z3524⟩⟩,⟨⟨Z600,Z5751,Z600,Z600⟩,⟨(R u32 Z1581 32),(R Z6713 u70 70),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2471 48),(R Z7161 u123 123),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3829,(R Z7790 u125 125),Z3829,Z3829⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z5962 u74 74),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1843,(R Z6805 u125 125),Z1843,Z1843⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),(R Z7260 u74 74),(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩,Z4910⟩⟩,⟨⟨⟨(R u2 Z156 2),Z5252,(R u2 Z156 2),(R u2 Z156 2)⟩,⟨(R Z1145 u70 70),(R Z6186 u74 74),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R u112 Z2071 112),(R Z6938 u70 70),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3320,(R (R Z7472 u105 105) u123 123),Z3320,Z3320⟩⟩,⟨⟨Z379,Z5501,Z379,Z379⟩,⟨(R u32 Z1420 32),(R Z6466 u105 105),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2343 u105 105),(R Z7041 u74 74),(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨Z3619,Z7607,Z3619,Z3619⟩⟩,⟨⟨Z658,Z5780,Z658,Z658⟩,⟨(R u32 Z1632 32),(R Z6731 u74 74),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z7192 u74 74),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3864⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z6012,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1870,(R Z6841 u105 105),Z1870,Z1870⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7285 u74 74) u123 123),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z5056⟩⟩,⟨⟨⟨(R Z189 u66 66),Z5292,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u119 Z1194 119),Z6240,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R (R Z2183 u105 105) u122 122),(R Z6959 u70 70),(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,⟨Z3424,Z7502,Z3424,Z3424⟩⟩,⟨⟨(R u2 Z479 2),Z5668,(R u2 Z479 2),(R u2 Z479 2)⟩,⟨Z1480,Z6572,Z1480,Z1480⟩,⟨(R u112 Z2377 112),(R Z7080 u123 123),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3672,(R Z7659 u125 125),Z3672,Z3672⟩⟩,⟨⟨Z695,Z5852,Z695,Z695⟩,⟨(R u96 Z1657 96),(R Z6754 u74 74),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z7210 u74 74),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3886⟩,⟨⟨Z1018,(R Z6048 u70 70),Z1018,Z1018⟩,⟨Z1924,(R (R Z6866 u105 105) u122 122),Z1924,Z1924⟩,⟨(R (R Z3100 u122 122) u123 123),Z7312,(R (R Z3100 u122 122) u123 123),(R (R Z3100 u122 122) u123 123)⟩,Z5077⟩⟩,⟨⟨⟨(R u2 Z264 2),Z5368,(R u2 Z264 2),(R u2 Z264 2)⟩,⟨(R u96 Z1244 96),Z6328,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2237 u105 105),(R (R Z6979 u70 70) u122 122),(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3465,Z7531,Z3465,Z3465⟩⟩,⟨⟨Z550,Z5715,Z550,Z550⟩,⟨(R u32 Z1535 32),(R Z6636 u105 105),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2411 48),Z7131,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3762,(R Z7749 u105 105),Z3762,Z3762⟩⟩,⟨⟨Z746,Z5870,Z746,Z746⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6779,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R Z2759 u50 50),(R Z7230 u74 74),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z4805⟩,⟨⟨Z1040,(R (R Z6092 u70 70) u122 122),Z1040,Z1040⟩,⟨(R Z1973 u70 70),(R (R Z6894 u70 70) u105 105),(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨Z3158,(R Z7378 u105 105),Z3158,Z3158⟩,Z5139⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z5192,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1114,(R Z6160 u122 122),Z1114,Z1114⟩,⟨(R u48 Z2039 48),(R Z6920 u70 70),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3236 u55 55),Z7447,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z351,Z5415,Z351,Z351⟩,⟨Z1369,(R Z6422 u105 105),Z1369,Z1369⟩,⟨(R u112 Z2287 112),(R (R Z7017 u70 70) u105 105),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3533,Z7568,Z3533,Z3533⟩⟩,⟨⟨(R Z617 u74 74),Z5759,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1601 96),(R Z6717 u70 70),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2475 112),(R Z7175 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3842,(R (R Z7802 u105 105) u125 125),Z3842,Z3842⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5976,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1847,(R Z6811 u105 105),Z1847,Z1847⟩,⟨(R Z2864 u55 55),(R Z7266 u74 74),(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z4931⟩⟩,⟨⟨⟨Z160,Z5260,Z160,Z160⟩,⟨Z1160,(R Z6198 u74 74),Z1160,Z1160⟩,⟨(R (R Z2104 u33 33) u57 57),(R (R Z6944 u70 70) u123 123),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z3331,(R Z7478 u125 125),Z3331,Z3331⟩⟩,⟨⟨(R Z403 u70 70),Z5540,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u32 Z1432 32),(R Z6484 u122 122),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R Z2347 u105 105) u125 125),(R (R Z7046 u74 74) u105 105),(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,⟨Z3647,(R (R Z7616 u105 105) u123 123),Z3647,Z3647⟩⟩,⟨⟨Z666,Z5787,Z666,Z666⟩,⟨(R u96 Z1643 96),Z6739,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2647,(R Z7196 u74 74),Z2647,Z2647⟩,Z3871⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R Z6024 u123 123),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z6849 u105 105),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z3009,Z7293,Z3009,Z3009⟩,Z5060⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5304,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1215 32),Z6270,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R (R Z2187 u74 74) u105 105) u122 122),(R (R Z6964 u70 70) u105 105),(R (R (R Z2187 u74 74) u105 105) u122 122),(R (R (R Z2187 u74 74) u105 105) u122 122)⟩,⟨Z3433,Z7506,Z3433,Z3433⟩⟩,⟨⟨Z522,Z5692,Z522,Z522⟩,⟨(R u89 Z1497 89),Z6584,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2387 112),Z7086,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3684,(R Z7668 u105 105),Z3684,Z3684⟩⟩,⟨⟨(R Z721 u70 70),Z5857,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u2 Z1727 2),(R Z6758 u74 74),(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u49 Z2687 49),(R Z7215 u74 74),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z4757⟩,⟨⟨Z1024,(R Z6054 u70 70),Z1024,Z1024⟩,⟨Z1934,(R Z6873 u125 125),Z1934,Z1934⟩,⟨Z3107,(R Z7331 u125 125),Z3107,Z3107⟩,Z5100⟩⟩,⟨⟨⟨Z300,Z5373,Z300,Z300⟩,⟨(R u89 Z1283 89),(R Z6348 u125 125),(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R (R Z2241 u105 105) u123 123),(R (R Z6994 u70 70) u105 105),(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩,⟨Z3501,(R Z7538 u125 125),Z3501,Z3501⟩⟩,⟨⟨Z559,Z5733,Z559,Z559⟩,⟨(R u96 Z1557 96),(R (R Z6650 u105 105) u125 125),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2431 112),Z7139,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3767,(R Z7760 u122 122),Z3767,Z3767⟩⟩,⟨⟨Z762,(R Z5879 u70 70),Z762,Z762⟩,⟨Z1809,Z6787,Z1809,Z1809⟩,⟨Z2780,(R (R Z7236 u74 74) u123 123),Z2780,Z2780⟩,Z4820⟩,⟨⟨(R Z1064 u17 17),(R Z6102 u74 74),(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1977,(R (R Z6901 u70 70) u74 74),Z1977,Z1977⟩,⟨Z3166,Z7399,Z3166,Z3166⟩,Z5143⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26078 ok26078)
