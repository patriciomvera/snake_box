import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s23036 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 3539325) (lf 1138823) (lf 1138823)) (node (lf 11611234445) (lf 1098953083654127624) (lf 11611234445) (lf 11611234445)) (node (lf 121509793800333) (lf 1062942977795964970) (lf 121509793800333) (lf 121509793800333)) (lf 139654084772014)) (node (node (lf 25840603766799) (lf 1117009268907638868) (lf 25840603766799) (lf 25840603766799)) (node (lf 93091568025198314593337364) (lf 1044913185855029262) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510330671253) (lf 891820483862380612) (lf 121510330671253) (lf 121510330671253)) (lf 9445854497302006923448)) (node (node (lf 84628054252200188107194376) (lf 8043564129339985739806) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8389107765) (lf 882790193923571734) (lf 8389107765) (lf 8389107765)) (lf 6241869909) (lf 3326217)) (node (node (lf 270353) (lf 10804936726) (lf 270353) (lf 270353)) (node (lf 47834058006599) (lf 7231889373497756303386) (lf 47834058006599) (lf 47834058006599)) (lf 7986815079) (lf 3260747))) (node (node (node (lf 1188972293469110281) (lf 1144021517937393688) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 26941189316623) (lf 9224479997138087886856) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858267791) (lf 8707773023381373927466) (lf 114912858267791) (lf 114912858267791)) (lf 7852679219)) (node (node (lf 7600842271574581174406) (lf 7379409277394614468624) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 93696104730989123407855638) (lf 1098956382189010958) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426780905495) (lf 8707773038774536716358) (lf 65426780905495) (lf 65426780905495)) (lf 1144052309766652090)) (node (node (lf 120409073901723) (lf 8043744273325080887326) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341883) (lf 882798990016725014) (lf 8523341883) (lf 8523341883)) (lf 14832803997) (lf 3391773)) (node (node (lf 100617059377319) (lf 5503336481) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120437257) (lf 8560172040397571784730) (lf 44535120437257) (lf 44535120437257)) (lf 136355549880520) (lf 3375457))) (node (node (node (lf 900812294652502150) (lf 1144021518340046878) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 105015105872015) (lf 9224065668171392303116) (lf 105015105872015) (lf 105015105872015)) (node (lf 7583965261) (lf 1062957271447273522) (lf 7583965261) (lf 7583965261)) (lf 139104664330421)) (node (node (lf 7674638256168252850316) (lf 7379481339386699038744) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16711622839) (lf 1098956382189273102) (lf 16711622839) (lf 16711622839)) (node (lf 8120901657) (lf 1062960569982271562) (lf 8120901657) (lf 8120901657)) (lf 9445872513899808129212)) (node (node (lf 86322065875085) (lf 8043699252721969889338) (lf 86322065875085) (lf 86322065875085)) (node (lf 9371806279240076607646) (lf 107757643005974) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 14967070927) (lf 3326251)) (node (node (lf 128104984289447) (lf 134148203888673) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560262138234951729288) (lf 765703199473877030) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 2056427) (lf 3342697))) (node (node (node (lf 1206988891270283277) (lf 954870335869190202) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 16174686381) (lf 7453376395475658784780) (lf 16174686381) (lf 16174686381)) (node (lf 5839167571) (lf 1126010965704917042) (lf 5839167571) (lf 5839167571)) (lf 140204310192311)) (node (node (lf 46731190542357) (lf 9150422815860589019164) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916399583387) (lf 7231871355800711905300) (lf 103916399583387) (lf 103916399583387)) (node (lf 67626341195803) (lf 1126034055449444434) (lf 67626341195803) (lf 67626341195803)) (lf 1056889)) (node (node (lf 52231030431771) (lf 1157532865501102088) (lf 52231030431771) (lf 52231030431771)) (node (lf 9445588753034933305504) (lf 1108013059601661974) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1827033) (lf 3522881)) (node (node (lf 96218878664843) (lf 8559982879317617229832) (lf 96218878664843) (lf 96218878664843)) (node (lf 59928820162635) (lf 891803991187963942) (lf 59928820162635) (lf 59928820162635)) (lf 139104396091597) (lf 3424633)))) (node (node (node (node (lf 9597689991) (lf 3506559) (lf 9597689991) (lf 9597689991)) (node (lf 130303739125901) (lf 891787498513547272) (lf 130303739125901) (lf 130303739125901)) (node (lf 8117504253868195217548) (lf 7453367404769078444074) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1974385)) (node (node (lf 113809185431691) (lf 1135024766928781398) (lf 113809185431691) (lf 113809185431691)) (node (lf 134702591025301) (lf 7305604285601620901902) (lf 134702591025301) (lf 134702591025301)) (node (lf 990910679573102740) (lf 8707773037675025088580) (lf 990910679573102740) (lf 990910679573102740)) (lf 69827377979451)) (node (node (lf 7969822190145161560200) (lf 7600896314765679738910) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12685107373) (lf 765703198936973334) (lf 12685107373) (lf 12685107373)) (lf 6241820749) (lf 3293453)) (node (node (lf 1319057) (lf 5503197206) (lf 1319057) (lf 1319057)) (node (lf 1468229559387799623) (lf 882790193923768346) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 7986798631) (lf 3359055))) (node (node (node (lf 84122371432583) (lf 954870333855924252) (lf 84122371432583) (lf 84122371432583)) (node (lf 11142112670088899641358) (lf 8707502790911056789516) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 113813078204559) (lf 1062942977796227114) (lf 113813078204559) (lf 113813078204559)) (lf 8255332435)) (node (node (lf 44533509398537) (lf 7379481334988652527632) (lf 44533509398537) (lf 44533509398537)) (node (lf 135252682408119) (lf 7453367389375915655182) (lf 135252682408119) (lf 135252682408119)) (node (lf 135804653068487) (lf 1062958370959016006) (lf 135804653068487) (lf 135804653068487)) (lf 68727732019293)) (node (node (lf 981886983818403978) (lf 9371927861033094037534) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 8523341871) (lf 1125993373518610454) (lf 8523341871) (lf 8523341871)) (lf 1826911) (lf 3359007)) (node (node (lf 100067236446375) (lf 891820483057057825) (lf 100067236446375) (lf 100067236446375)) (node (lf 119310502125765) (lf 891797394118197274) (lf 119310502125765) (lf 119310502125765)) (lf 1117024664621220008) (lf 3490145))) (node (node (node (lf 11476770955) (lf 954870335063883822) (lf 11476770955) (lf 11476770955)) (node (lf 7010555477762724118670) (lf 765688907970199564) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027448525) (lf 909835981346619442) (lf 14027448525) (lf 14027448525)) (lf 136355885252788)) (node (node (lf 221205) (lf 6862900449926877265948) (lf 221205) (lf 221205)) (node (lf 12416524441) (lf 9076861011850404134926) (lf 12416524441) (lf 12416524441)) (node (lf 14564384921) (lf 9076843030437243453514) (lf 14564384921) (lf 14564384921)) (lf 14093889002893577273406)) (node (node (lf 121506572181645) (lf 8043744288718243676218) (lf 121506572181645) (lf 121506572181645)) (node (lf 499761) (lf 1107994367903711254) (lf 499761) (lf 499761)) (lf 17114587351) (lf 3359023)) (node (node (lf 12416524425) (lf 9076437670186895654920) (lf 12416524425) (lf 12416524425)) (node (lf 50033081294923) (lf 9076563787469136674854) (lf 50033081294923) (lf 50033081294923)) (lf 16846250155) (lf 3375473))) (node (node (node (lf 95117487743115) (lf 963880284506996808) (lf 95117487743115) (lf 95117487743115)) (node (lf 32439284441139) (lf 1044912086343893004) (lf 32439284441139) (lf 32439284441139)) (node (lf 6107619411) (lf 135247849734194) (lf 6107619411) (lf 6107619411)) (lf 136356019486902)) (node (node (lf 117110136348821) (lf 8043699236229295472668) (lf 117110136348821) (lf 117110136348821)) (node (lf 138001528610987) (lf 9002758786880050085908) (lf 138001528610987) (lf 138001528610987)) (lf 67626072629275) (lf 2105593)) (node (node (lf 105014032031887) (lf 882794047046451212) (lf 105014032031887) (lf 105014032031887)) (node (lf 1613893) (lf 1126034055449444374) (lf 1613893) (lf 1613893)) (lf 1810641) (lf 3227973)) (node (node (lf 1053937981860438154) (lf 747672310437429256) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 59928551710733) (lf 9224281855247157641254) (lf 59928551710733) (lf 59928551710733)) (lf 1135039063399416012) (lf 3539321)))) (node (node (node (node (lf 13355835527) (lf 918841536031588368) (lf 13355835527) (lf 13355835527)) (node (lf 12684992653) (lf 9076707886164538376200) (lf 12684992653) (lf 12684992653)) (node (lf 1695823) (lf 7453376411968333201450) (lf 1695823) (lf 1695823)) (lf 16175177961)) (node (node (lf 96217938927759) (lf 1144052856904466556) (lf 96217938927759) (lf 96217938927759)) (node (lf 1098981675520925844) (lf 747675608972312590) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 48934106587207) (lf 1098986069003223108) (lf 48934106587207) (lf 48934106587207)) (lf 114248065300118170422165562)) (node (node (lf 50029859676187) (lf 9150422816960100646942) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091061) (lf 909818389160312854) (lf 16980091061) (lf 16980091061)) (lf 6241755165) (lf 3457297)) (node (node (lf 1474728) (lf 134151224066070) (lf 1474728) (lf 1474728)) (node (lf 927851487757353094) (lf 1044919782925025306) (lf 927851487757353094) (lf 927851487757353094)) (lf 66527500509225) (lf 3391829))) (node (node (node (lf 110511187370119) (lf 1135014318951071772) (lf 110511187370119) (lf 110511187370119)) (node (lf 11879702695) (lf 909804095509020684) (lf 11879702695) (lf 11879702695)) (node (lf 122609439662223) (lf 9076843012845057409066) (lf 122609439662223) (lf 122609439662223)) (lf 68727329169461)) (node (node (lf 79724190736521) (lf 6862891440528599253016) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825655833) (lf 9076680867865308987406) (lf 3825655833) (lf 3825655833)) (node (lf 135254830145734) (lf 9003056051943247773766) (lf 135254830145734) (lf 135254830145734)) (lf 114852675792886373586534460)) (node (node (lf 33537051025429) (lf 7600959370658021179432) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819325087) (lf 5503336470) (lf 12819325087) (lf 12819325087)) (lf 6376087583) (lf 3326247)) (node (node (lf 1384489) (lf 107760797237316) (lf 1384489) (lf 1384489)) (node (lf 128107132035269) (lf 9002920919765170602010) (lf 128107132035269) (lf 128107132035269)) (lf 7315742763) (lf 3195235))) (node (node (node (lf 13624270987) (lf 981891933230809140) (lf 13624270987) (lf 13624270987)) (node (lf 3288670225) (lf 1044912086343630860) (lf 3288670225) (lf 3288670225)) (node (lf 14027432137) (lf 1098987168514752562) (lf 14027432137) (lf 14027432137)) (lf 66528440148023)) (node (node (lf 417815) (lf 6715398554930970476572) (lf 417815) (lf 417815)) (node (lf 33539064487979) (lf 747678904554274836) (lf 33539064487979) (lf 33539064487979)) (node (lf 16711885001) (lf 1062977062656868434) (lf 16711885001) (lf 16711885001)) (lf 17114816703)) (node (node (lf 8117414157133615939732) (lf 9371927876426256826426) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564849) (lf 1062960569982205974) (lf 1564849) (lf 1564849)) (lf 17114587295) (lf 3424565)) (node (node (lf 8560118009301034123400) (lf 891787497707847688) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 120410416455883) (lf 91264968441894) (lf 120410416455883) (lf 120410416455883)) (lf 62129722466349) (lf 3506545))) (node (node (node (lf 112711552868493) (lf 963882483530252364) (lf 112711552868493) (lf 112711552868493)) (node (lf 7717953587) (lf 666610811652964366) (lf 7717953587) (lf 7717953587)) (node (lf 64327135158341) (lf 1108013059601662002) (lf 64327135158341) (lf 64327135158341)) (lf 66528306077753)) (node (node (lf 116560313417877) (lf 8855419025868775440412) (lf 116560313417877) (lf 116560313417877)) (node (lf 1126004373065261226) (lf 81369363791892) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 122610245001371) (lf 3318163)) (node (node (lf 999887088878043278) (lf 78068681285646) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 178125984563269) (lf 7231871359099246788634) (lf 178125984563269) (lf 178125984563269)) (lf 1712289) (lf 3162439)) (node (node (lf 59927477723179) (lf 765686708946944008) (lf 59927477723179) (lf 59927477723179)) (node (lf 114912724082885) (lf 1107976775717765158) (lf 114912724082885) (lf 114912724082885)) (lf 17114734827) (lf 3277179)))) (node (node (node (node (lf 22541666230281) (lf 900827138058944536) (lf 22541666230281) (lf 22541666230281)) (node (lf 8707709976289488486540) (lf 1125974681821265928) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232104534031) (lf 9076689890457726533674) (lf 52232104534031) (lf 52232104534031)) (lf 9445818463007429755056)) (node (node (lf 6420178585566483398790) (lf 6862891436130552741904) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 65424633258023) (lf 909805195020877838) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426781003847) (lf 9224416979728653418564) (lf 65426781003847) (lf 65426781003847)) (lf 1144052860663447770)) (node (node (lf 3959676955) (lf 8043681222930297585694) (lf 3959676955) (lf 3959676955)) (node (lf 1564735) (lf 1098969576328445974) (lf 1564735) (lf 1564735)) (lf 16980353243) (lf 3424537)) (node (node (lf 56628540203047) (lf 91270270042150) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259987013) (lf 1125984577425653786) (lf 57729259987013) (lf 57729259987013)) (lf 13282196222757367775272) (lf 3473751))) (node (node (node (lf 110512261243017) (lf 918841536971112478) (lf 110512261243017) (lf 110512261243017)) (node (lf 11745452199) (lf 7231817308207136849932) (lf 11745452199) (lf 11745452199)) (node (lf 5436465225) (lf 891820483057057842) (lf 5436465225) (lf 5436465225)) (lf 13724936101522781667380)) (node (node (lf 114908697059465) (lf 7600770210677578252312) (lf 114908697059465) (lf 114908697059465)) (node (lf 8120639513) (lf 9076689875064563744782) (lf 8120639513) (lf 8120639513)) (node (lf 5973401625) (lf 9224434995226674561094) (lf 5973401625) (lf 5973401625)) (lf 139105067180221)) (node (node (lf 85837127537679366701088780) (lf 7600959373956556062766) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 17114325175) (lf 135247849472022) (lf 17114325175) (lf 17114325175)) (lf 8523604047) (lf 3195179)) (node (node (lf 11879653543) (lf 108860308865094) (lf 11879653543) (lf 11879653543)) (node (lf 128106595131529) (lf 1125984577425915930) (lf 128106595131529) (lf 128106595131529)) (lf 1941739) (lf 3342691))) (node (node (node (lf 7453250302387237781643) (lf 963877534855512118) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879702673) (lf 1125976880844259340) (lf 11879702673) (lf 11879702673)) (node (lf 14027399313) (lf 1044946171204288562) (lf 14027399313) (lf 14027399313)) (lf 113039213249465437307715638)) (node (node (lf 679987) (lf 7600896313666168111132) (lf 679987) (lf 679987)) (node (lf 32439015923739) (lf 1107966880112623636) (lf 32439015923739) (lf 32439015923739)) (node (lf 51133398278219) (lf 1099008059235991634) (lf 51133398278219) (lf 51133398278219)) (lf 17114587327)) (node (node (lf 34636696870935) (lf 9372081008709192351820) (lf 34636696870935) (lf 34636696870935)) (node (lf 1548449) (lf 129749620506646) (lf 1548449) (lf 1548449)) (lf 778321) (lf 3408193)) (node (node (lf 1342130966160048171) (lf 1125974681820774408) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 8634004080183119200394) (lf 1107976775717503014) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 13429734148749316948012) (lf 3277173))) (node (node (node (lf 918828891648401546) (lf 963883583041880142) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11289920815357227335731) (lf 78068681195534) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 102762974726248130400632852) (lf 1126029657402867762) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 136905775554745)) (node (node (lf 47832447049751) (lf 8043537107742221467678) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094124085) (lf 1044916484390404116) (lf 4094124085) (lf 4094124085)) (lf 999920078253801626) (lf 3514795)) (node (node (lf 1318945) (lf 1098959680723755028) (lf 1318945) (lf 1318945)) (node (lf 112163609419970) (lf 8560036932408750424090) (lf 112163609419970) (lf 112163609419970)) (lf 942187) (lf 3342663)) (node (node (lf 11068532865974057410572) (lf 909801896485994504) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 112713566560397) (lf 891806189405749290) (lf 112713566560397) (lf 112713566560397)) (lf 17114734767) (lf 3416479))))) (node (node (node (node (node (lf 1597575) (lf 3359103) (lf 1597575) (lf 1597575)) (node (lf 15906218155) (lf 1107960283043086344) (lf 15906218155) (lf 15906218155)) (node (lf 130305886822541) (lf 1098971775351799850) (lf 130305886822541) (lf 130305886822541)) (lf 131957100495022)) (node (node (lf 43432789811215) (lf 1135023667417153620) (lf 43432789811215) (lf 43432789811215)) (node (lf 11363716799950966136852) (lf 1098956382188781582) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 134705007206549) (lf 8560181070686570725444) (lf 134705007206549) (lf 134705007206549)) (lf 9445854496202495295672)) (node (node (lf 828750302635262088) (lf 8043591150937750011934) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 4094009373) (lf 909811792090447894) (lf 4094009373) (lf 4094009373)) (lf 6241869901) (lf 3178765)) (node (node (lf 1319071) (lf 17247387670) (lf 1319071) (lf 1319071)) (node (lf 12027736550504854519879) (lf 7305676349792728727578) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 7047274567) (lf 3293515))) (node (node (node (lf 1188989885655154697) (lf 878300893853155356) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 34637770743847) (lf 639588116256112652) (lf 34637770743847) (lf 34637770743847)) (node (lf 14027448463) (lf 9076707904856236048426) (lf 14027448463) (lf 14027448463)) (lf 8255365235)) (node (node (lf 7600842271574514024582) (lf 8043492064049366286352) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 135802102669479) (lf 1107963581577969678) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151126) (lf 9002920943954426413126) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2072701)) (node (node (lf 837756402579759242) (lf 8855419026968287068190) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4228309039) (lf 93463991631894) (lf 4228309039) (lf 4228309039)) (lf 16980353229) (lf 3440925)) (node (node (lf 96218610196615) (lf 10805198898) (lf 96218610196615) (lf 96218610196615)) (node (lf 48933166948361) (lf 9076680874462378754074) (lf 48933166948361) (lf 48933166948361)) (lf 136355549880488) (lf 3408225))) (node (node (node (lf 900812294652559497) (lf 954870334661230632) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12819226791) (lf 747674507313201164) (lf 12819226791) (lf 12819226791)) (node (lf 5436448785) (lf 1098986069003108402) (lf 5436448785) (lf 5436448785)) (lf 138555110105300)) (node (node (lf 7674638256168252850312) (lf 7600842268271616311320) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416622761) (lf 1107963581578231822) (lf 12416622761) (lf 12416622761)) (node (lf 14564384981) (lf 1098989367538106442) (lf 14564384981) (lf 14564384981)) (lf 9445872510601273245884)) (node (node (lf 103914386186389) (lf 9371864826031473524794) (lf 103914386186389) (lf 103914386186389)) (node (lf 516153) (lf 1126007667169984534) (lf 516153) (lf 516153)) (lf 17114587355) (lf 3391789)) (node (node (lf 128105521160359) (lf 630578717978099720) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560262142083443769480) (lf 7305676356389798494246) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1925323) (lf 3178861))) (node (node (node (lf 1207006483456327693) (lf 981891933633462330) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 11879653521) (lf 891789697536802828) (lf 11879653521) (lf 11879653521)) (node (lf 63228026200147) (lf 127550328815666) (lf 63228026200147) (lf 63228026200147)) (lf 139654621749462)) (node (node (lf 46732801155093) (lf 9297996768450533867548) (lf 46732801155093) (lf 46732801155093)) (node (lf 138001394393259) (lf 7453232284685629177876) (lf 138001394393259) (lf 138001394393259)) (node (lf 67626072694859) (lf 1126035154961088594) (lf 67626072694859) (lf 67626072694859)) (lf 1056881)) (node (node (lf 86441664234464075638292494) (lf 1157533965012746248) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1614019) (lf 1126027458379579414) (lf 1614019) (lf 1614019)) (lf 1827025) (lf 3547567)) (node (node (lf 129205167038635) (lf 9076491713382424199176) (lf 129205167038635) (lf 129205167038635)) (node (lf 59928551710789) (lf 8560181054193896308774) (lf 59928551710789) (lf 59928551710789)) (lf 139104396091565) (lf 3449251)))) (node (node (node (node (lf 11208302727) (lf 3539327) (lf 11208302727) (lf 11208302727)) (node (lf 11879686285) (lf 9002902895471056437256) (lf 11879686285) (lf 11879686285)) (node (lf 8707800064226900869260) (lf 882798990956462122) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 13577380161132188794928)) (node (node (lf 87420906365063) (lf 1144031966183538774) (lf 87420906365063) (lf 87420906365063)) (node (lf 12685058197) (lf 8559982882616152113166) (lf 12685058197) (lf 12685058197)) (node (lf 1098997070629994644) (lf 9224281871739832057924) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 68727731871803)) (node (node (lf 1269787) (lf 7896044219945569435678) (lf 1269787) (lf 1269787)) (node (lf 12685107357) (lf 91262820859926) (lf 12685107357) (lf 12685107357)) (lf 8389369941) (lf 3326221)) (node (node (lf 12148121769) (lf 10805198870) (lf 12148121769) (lf 12148121769)) (node (lf 118211393167559) (lf 891797393312727066) (lf 118211393167559) (lf 118211393167559)) (lf 6912794663) (lf 3457359))) (node (node (node (lf 92918464454791) (lf 963877533110681628) (lf 92918464454791) (lf 92918464454791)) (node (lf 97318524510351) (lf 9002650696090946486284) (lf 97318524510351) (lf 97318524510351)) (node (lf 14966972619) (lf 1098971775352061994) (lf 14966972619) (lf 14966972619)) (lf 8255332403)) (node (node (lf 82208726765350394861289480) (lf 8043618164838932889616) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 135252279746726) (lf 882783597793673230) (lf 135252279746726) (lf 135252279746726)) (node (lf 122060287959238) (lf 1098987168514850886) (lf 122060287959238) (lf 122060287959238)) (lf 68727732019261)) (node (node (lf 981886983952621706) (lf 7379481348182792060968) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 8523341855) (lf 107756703334422) (lf 8523341855) (lf 8523341855)) (lf 6376087639) (lf 3522847)) (node (node (lf 95668787273862) (lf 891820487016497220) (lf 95668787273862) (lf 95668787273862)) (node (lf 128106595147973) (lf 8560181047596826542106) (lf 128106595147973) (lf 128106595147973)) (lf 1925227) (lf 3514795))) (node (node (node (lf 13624254603) (lf 963877534318641198) (lf 13624254603) (lf 13624254603)) (node (lf 3288719377) (lf 891789696731332620) (lf 3288719377) (lf 3288719377)) (node (lf 14027448521) (lf 108857154650162) (lf 14027448521) (lf 14027448521)) (lf 138554908508340)) (node (node (lf 417813) (lf 8043492070646436053020) (lf 417813) (lf 417813)) (node (lf 16711622825) (lf 9224470993237368012814) (lf 16711622825) (lf 16711622825)) (node (lf 14564368585) (lf 9224416983027188301898) (lf 14564368585) (lf 14564368585)) (lf 14093889002893308837950)) (node (node (lf 121508719730837) (lf 8855419042361449857082) (lf 121508719730837) (lf 121508719730837)) (node (lf 96718788214909369626001440) (lf 1126008766681628694) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 14967038111) (lf 3277107)) (node (node (lf 15637881001) (lf 6124985639985762959368) (lf 15637881001) (lf 15637881001)) (node (lf 1486246156383649867) (lf 882796790993535014) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 15772246187) (lf 3408241))) (node (node (node (lf 95118293049483) (lf 1135017070347386952) (lf 95118293049483) (lf 95118293049483)) (node (lf 63225610018867) (lf 1098955282677645324) (lf 63225610018867) (lf 63225610018867)) (node (lf 7718264915) (lf 137447141425202) (lf 7718264915) (lf 7718264915)) (lf 139654554370230)) (node (node (lf 98966516727957) (lf 8043708243428550230044) (lf 98966516727957) (lf 98966516727957)) (node (lf 138001528610971) (lf 9224119715764967358484) (lf 138001528610971) (lf 138001528610971)) (lf 104576584825608357357961242) (lf 2105585)) (node (node (lf 122606218076303) (lf 1157532865769537548) (lf 122606218076303) (lf 122606218076303)) (node (lf 46734412161093) (lf 1126035154961088534) (lf 46734412161093) (lf 46734412161093)) (lf 1810593) (lf 3260741)) (node (node (lf 1053944578930204810) (lf 8707610875103090622472) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 51132458639373) (lf 1044926379995054118) (lf 51132458639373) (lf 51132458639373)) (lf 1135039063399415980) (lf 3187075)))) (node (node (node (node (lf 13356032135) (lf 963877532305375248) (lf 13356032135) (lf 13356032135)) (node (lf 15906349229) (lf 1044909887320637448) (lf 15906349229) (lf 15906349229)) (node (lf 44535523139655) (lf 891806190211219498) (lf 44535523139655) (lf 44535523139655)) (lf 16175177905)) (node (node (lf 113810124972175) (lf 5829855753602429288464) (lf 113810124972175) (lf 113810124972175)) (node (lf 1499191) (lf 765690005334343694) (lf 1499191) (lf 1499191)) (node (lf 65426915254355) (lf 1107993268392181828) (lf 65426915254355) (lf 65426915254355)) (lf 140204713140459)) (node (node (lf 3959660571) (lf 9297996769550045495326) (lf 3959660571) (lf 3959660571)) (node (lf 12684992669) (lf 91264968343574) (lf 12684992669) (lf 12684992669)) (lf 8389369885) (lf 3490065)) (node (node (lf 1474732) (lf 88521021210650) (lf 1474732) (lf 1474732)) (node (lf 963880284776317062) (lf 1062934181702942746) (lf 963880284776317062) (lf 963880284776317062)) (lf 13282196226605860044872) (lf 3424597))) (node (node (node (lf 92919001391241) (lf 1144021518205829148) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879702671) (lf 76971317051404) (lf 11879702671) (lf 11879702671)) (node (lf 13893165199) (lf 9224416965435002257450) (lf 13893165199) (lf 13893165199)) (lf 13724936103172250681428)) (node (node (lf 97316511015053) (lf 8043483061248158040088) (lf 97316511015053) (lf 97316511015053)) (node (lf 3825639449) (lf 891790797048430606) (lf 3825639449) (lf 3825639449)) (node (lf 1777753) (lf 9076843028238220197958) (lf 1777753) (lf 1777753)) (lf 139105067245805)) (node (node (lf 51129237069845) (lf 8043618180232095678508) (lf 51129237069845) (lf 51129237069845)) (node (lf 17114325179) (lf 127550328553494) (lf 17114325179) (lf 17114325179)) (lf 6376054863) (lf 3424553)) (node (node (lf 57727112241161) (lf 1157552660737228868) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455598217) (lf 1044919782925287450) (lf 114912455598217) (lf 114912455598217)) (lf 8255266891) (lf 3228003))) (node (node (node (lf 11476885643) (lf 1135014320561684532) (lf 11476885643) (lf 11476885643)) (node (lf 7583703057) (lf 1062926485121548300) (lf 7583703057) (lf 7583703057)) (node (lf 16174948557) (lf 1107994367903711282) (lf 16174948557) (lf 16174948557)) (lf 113039213253971786519593046)) (node (node (lf 679959) (lf 6862972507520915324956) (lf 679959) (lf 679959)) (node (lf 67624059232283) (lf 81367216078868) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564270233) (lf 1099005860212703314) (lf 14564270233) (lf 14564270233)) (lf 17114783967)) (node (node (lf 8117414157133615939724) (lf 8043735291414593568844) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564833) (lf 1107996566926999574) (lf 1564833) (lf 1564833)) (lf 9371950412022486253726) (lf 3359031)) (node (node (lf 1400875) (lf 909801896485765128) (lf 1400875) (lf 1400875)) (node (lf 129207314784459) (lf 1044926379994791974) (lf 129207314784459) (lf 129207314784459)) (lf 68726792233005) (lf 3539313))) (node (node (node (lf 112711552966797) (lf 981896882039767116) (lf 112711552966797) (lf 112711552966797)) (node (lf 3959873587) (lf 666610813532012558) (lf 3959873587) (lf 3959873587)) (node (lf 46734814781461) (lf 1126027458379579442) (lf 46734814781461) (lf 46734814781461)) (lf 113643749955258445950812216)) (node (node (lf 30238650343447) (lf 9150566931048665137180) (lf 30238650343447) (lf 30238650343447)) (node (lf 1126004373065261210) (lf 1044916484390141972) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 138003676356763) (lf 3350935)) (node (node (lf 999903581619609754) (lf 78070828769294) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 178126521434181) (lf 7305658335394219212826) (lf 178126521434181) (lf 178126521434181)) (lf 9445732885817342951584) (lf 3211591)) (node (node (lf 59926403964941) (lf 9224137723566407106568) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912724082829) (lf 1125991174495682598) (lf 114912724082829) (lf 114912724082829)) (lf 16175161551) (lf 3309947)))) (node (node (node (node (lf 40133852274697) (lf 918841536568459288) (lf 40133852274697) (lf 40133852274697)) (node (lf 1433647) (lf 9224416946743304585224) (lf 1433647) (lf 1433647)) (node (lf 12322848423588720590862) (lf 9224263843047671382058) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 7986913395)) (node (node (lf 7600770206283894702214) (lf 8043483056850111528976) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 65424633258007) (lf 78070828908558) (lf 65424633258007) (lf 65424633258007)) (node (lf 47834326425623) (lf 9003074065242245660740) (lf 47834326425623) (lf 47834326425623)) (lf 1144052860663447738)) (node (node (lf 6107160603) (lf 8043699237328807100446) (lf 6107160603) (lf 6107160603)) (node (lf 4228341815) (lf 1107976775717404694) (lf 4228341815) (lf 4228341815)) (lf 14832853149) (lf 3473689)) (node (node (lf 1324114368627277863) (lf 93461844148257) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 40136939708425) (lf 7305793443383040573466) (lf 40136939708425) (lf 40136939708425)) (lf 136905372803241) (lf 3539287))) (node (node (node (lf 756688309946753158) (lf 954870333990141982) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 105015105904783) (lf 7305604284502109274124) (lf 105015105904783) (lf 105015105904783)) (node (lf 7583965263) (lf 909834881834975282) (lf 7583965263) (lf 7583965263)) (lf 139104933028053)) (node (node (lf 97316510998665) (lf 8043492068447412797464) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416639157) (lf 8707773007988211138574) (lf 12416639157) (lf 12416639157)) (node (lf 5973385289) (lf 9076897071433748742214) (lf 5973385289) (lf 5973385289)) (lf 139104664527037)) (node (node (lf 85837127663781805736280084) (lf 8043618184630142189620) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819226783) (lf 137447141163030) (lf 12819226783) (lf 12819226783)) (lf 6375989279) (lf 3244331)) (node (node (lf 12416524455) (lf 1157552660871446598) (lf 12416524455) (lf 12416524455)) (node (lf 8560262142083443769540) (lf 9076861018447473901594) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16846266603) (lf 3178857))) (node (node (node (lf 1155085) (lf 1135014320695902262) (lf 1155085) (lf 1155085)) (node (lf 16174686383) (lf 7305793435686459179020) (lf 16174686383) (lf 16174686383)) (node (lf 16174948497) (lf 1062960569982206002) (lf 16174948497) (lf 16174948497)) (lf 140204444672215)) (node (node (lf 1220629) (lf 7896044218846057807900) (lf 1220629) (lf 1220629)) (node (lf 67623924949035) (lf 693635709831168020) (lf 67623924949035) (lf 67623924949035)) (node (lf 67626206978123) (lf 1108015258624950354) (lf 67626206978123) (lf 67626206978123)) (lf 9445881521099733975230)) (node (node (lf 52228882915351) (lf 9298276037806919712880) (lf 52228882915351) (lf 52228882915351)) (node (lf 1515697) (lf 134148203888662) (lf 1515697) (lf 1515697)) (lf 761945) (lf 3440961)) (node (node (lf 1342130966965354539) (lf 693629112761401352) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 8634058123378647646346) (lf 1125991174495420454) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 13429788191944845393964) (lf 3211639))) (node (node (node (lf 918828892453707914) (lf 981897981551394894) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1482805) (lf 891790796242731022) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400518164) (lf 1108019656671526962) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 136905775456441)) (node (node (lf 1253401) (lf 6862963501421172195358) (lf 1253401) (lf 1253401)) (node (lf 4094124061) (lf 1107966880113115156) (lf 4094124061) (lf 4094124061)) (lf 1126020867820175514) (lf 3547567)) (node (node (lf 270367) (lf 88521021014038) (lf 270367) (lf 270367)) (node (lf 116561655931074) (lf 8707610884998695272474) (lf 116561655931074) (lf 116561655931074)) (lf 194621209395302) (lf 3162443)) (node (node (lf 11879686315) (lf 74772294025224) (lf 11879686315) (lf 11879686315)) (node (lf 130306155323589) (lf 909820588183666730) (lf 130306155323589) (lf 130306155323589)) (lf 16174932143) (lf 3441021))))) (node (node (node (node (node (lf 1597579) (lf 3383707) (lf 1597579) (lf 1597579)) (node (lf 103915460059277) (lf 1125974681821003784) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306960629901) (lf 1107978974740758570) (lf 130306960629901) (lf 130306960629901)) (lf 139654084542638)) (node (node (lf 43433863553039) (lf 1144030866671910996) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416622741) (lf 1125977980355657742) (lf 12416622741) (lf 12416622741)) (node (lf 134704470204565) (lf 9002902928456405270596) (lf 134704470204565) (lf 134704470204565)) (lf 2056315)) (node (node (lf 972878685320454292) (lf 6863008537417445982238) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 8389107741) (lf 84667898478614) (lf 8389107741) (lf 8389107741)) (lf 8389369947) (lf 3195149)) (node (node (lf 1319069) (lf 107760797122582) (lf 1319069) (lf 1319069)) (node (lf 1468229558850879559) (lf 765696604551594010) (lf 1468229558850879559) (lf 1468229558850879559)) (lf 7047274535) (lf 3342667))) (node (node (node (lf 1188989886728896521) (lf 878304192388087836) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 25841409253391) (lf 7305550241306580729868) (lf 25841409253391) (lf 25841409253391)) (node (lf 122609439695047) (lf 9224281857446180896810) (lf 122609439695047) (lf 122609439695047)) (lf 7986896979)) (node (node (lf 1187857) (lf 6420223621556246741008) (lf 1187857) (lf 1187857)) (node (lf 135802505322663) (lf 1125977980355887118) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038939215052822) (lf 9224281872839343685702) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 68727732084845)) (node (node (lf 981871590655615114) (lf 9150566932148176764958) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 4228309023) (lf 1044928579017981974) (lf 4228309023) (lf 4228309023)) (lf 14832738461) (lf 3490077)) (node (node (lf 100616656707719) (lf 8657715250) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729259970569) (lf 9224254827052323602458) (lf 57729259970569) (lf 57729259970569)) (lf 131957033337000) (lf 3440993))) (node (node (node (lf 9597722763) (lf 954870334929666092) (lf 9597722763) (lf 9597722763)) (node (lf 11745419407) (lf 747674509460684812) (lf 11745419407) (lf 11745419407)) (node (lf 5436416017) (lf 1107993268392067122) (lf 5436416017) (lf 5436416017)) (lf 138555110105268)) (node (node (lf 7674638256168252833928) (lf 8043618169236979400728) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416622745) (lf 1125977980356149262) (lf 12416622745) (lf 12416622745)) (node (lf 14564384969) (lf 1107996566927065162) (lf 14564384969) (lf 14564384969)) (lf 2089087)) (node (node (lf 121506572230805) (lf 8043708259921224646714) (lf 121506572230805) (lf 121506572230805)) (node (lf 516145) (lf 108857154650134) (lf 516145) (lf 516145)) (lf 14967070879) (lf 3457325)) (node (node (lf 11879653513) (lf 639585917232857096) (lf 11879653513) (lf 11879653513)) (node (lf 8560262142083443753096) (lf 765703201621360678) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1925291) (lf 3244397))) (node (node (node (lf 1207006484530069517) (lf 918844288233209928) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 16174686377) (lf 8560181039900245147660) (lf 16174686377) (lf 16174686377)) (node (lf 6107603027) (lf 129749620506674) (lf 6107603027) (lf 6107603027)) (lf 139654621749430)) (node (node (lf 117108525703317) (lf 9371783744745506291740) (lf 117108525703317) (lf 117108525703317)) (node (lf 138001394393243) (lf 747678907507195924) (lf 138001394393243) (lf 138001394393243)) (node (lf 50033349713947) (lf 9224480056511715786868) (lf 50033349713947) (lf 50033349713947)) (lf 2105599)) (node (node (lf 86441664369572614550798350) (lf 1157552656710696968) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1630403) (lf 1126029657402867734) (lf 1630403) (lf 1630403)) (lf 1826977) (lf 3178821)) (node (node (lf 837765199746654346) (lf 747672308289945608) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 42336231399437) (lf 9076689888258703278118) (lf 42336231399437) (lf 42336231399437)) (lf 132507057627309) (lf 3473785)))) (node (node (node (node (lf 13355786375) (lf 878304191582781456) (lf 13355786375) (lf 13355786375)) (node (lf 15906250925) (lf 909801897023062024) (lf 15906250925) (lf 15906250925)) (node (lf 8707854109071898132620) (lf 8707746001783609655338) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 13577380161131920359472)) (node (node (lf 96216999387271) (lf 1135026965952036954) (lf 96216999387271) (lf 96216999387271)) (node (lf 16443220149) (lf 9002704740385986658318) (lf 16443220149) (lf 16443220149)) (node (lf 1098999269653250196) (lf 1044942872669470788) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 69827243499579)) (node (node (lf 2080612379) (lf 8043618172535514284062) (lf 2080612379) (lf 2080612379)) (node (lf 12685058221) (lf 882796790993436694) (lf 12685058221) (lf 12685058221)) (lf 6241820701) (lf 3375377)) (node (node (lf 12081004712) (lf 17247649814) (lf 12081004712) (lf 12081004712)) (node (lf 113812943986823) (lf 909811792090644506) (lf 113812943986823) (lf 113812943986823)) (lf 1908841) (lf 3277139))) (node (node (node (lf 110510650499207) (lf 981891931620196380) (lf 110510650499207) (lf 110510650499207)) (node (lf 11879702699) (lf 76969169567756) (lf 11879702699) (lf 11879702699)) (node (lf 13893197967) (lf 1107978974741020714) (lf 13893197967) (lf 13893197967)) (lf 7718199347)) (node (node (lf 82209907429036952849072140) (lf 7600959357463881646096) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 135252682399910) (lf 8707745986390446866446) (lf 135252682399910) (lf 135252682399910)) (node (lf 135254830153943) (lf 1107994367903809606) (lf 135254830153943) (lf 135254830153943)) (lf 114852675792889672658288700)) (node (node (lf 1286173) (lf 9297942731852075089960) (lf 1286173) (lf 1286173)) (node (lf 12819325111) (lf 108856349179926) (lf 12819325111) (lf 12819325111)) (lf 6376087631) (lf 3162407)) (node (node (lf 100066833784966) (lf 1157533969039278148) (lf 100066833784966) (lf 100066833784966)) (node (lf 110514274869385) (lf 9002902905366661087258) (lf 110514274869385) (lf 110514274869385)) (lf 8255283307) (lf 3539297))) (node (node (node (lf 10403045515) (lf 900827139937992756) (lf 10403045515) (lf 10403045515)) (node (lf 7583703087) (lf 909804095509250060) (lf 7583703087) (lf 7583703087)) (node (lf 16174948559) (lf 1044943972181000242) (lf 16174948559) (lf 16174948559)) (lf 2023543)) (node (node (lf 679957) (lf 9297870667660967264284) (lf 679957) (lf 679957)) (node (lf 16711622809) (lf 9224480000436622770190) (lf 16711622809) (lf 16711622809)) (node (lf 16711885013) (lf 9076861044835752968266) (lf 16711885013) (lf 16711885013)) (lf 17114816759)) (node (node (lf 6936696433977169445004) (lf 9150566947541339553850) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1564861) (lf 111056177938454) (lf 1564861) (lf 1564861)) (lf 17114587343) (lf 3326259)) (node (node (lf 15637749897) (lf 765686706262425608) (lf 15637749897) (lf 15637749897)) (node (lf 1486246157188956235) (lf 891803990382493734) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 1941613) (lf 3457393))) (node (node (node (lf 112710479093899) (lf 1144024269602144328) (lf 112710479093899) (lf 112710479093899)) (node (lf 3959857203) (lf 1107962482066604044) (lf 3959857203) (lf 3959857203)) (node (lf 12470512453668972429395) (lf 1062977062656868402) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 2039929)) (node (node (lf 116558702772373) (lf 8043735265026314502172) (lf 116558702772373) (lf 116558702772373)) (node (lf 138001260044443) (lf 765693306016710676) (lf 138001260044443) (lf 138001260044443)) (lf 121510733373595) (lf 3219847)) (node (node (lf 122608365592719) (lf 693632410155433998) (lf 122608365592719) (lf 122608365592719)) (node (lf 1459212463857270853) (lf 6272640667264605274138) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 1777873) (lf 3293509)) (node (node (lf 1053944579064422538) (lf 765686706799460360) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 59928551661581) (lf 1062940778772971558) (lf 59928551661581) (lf 59928551661581)) (lf 1080994218401956012) (lf 3219847)))) (node (node (node (node (lf 891803995215036551) (lf 1135014318145765392) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 15906218125) (lf 1098953083654389768) (lf 15906218125) (lf 15906218125)) (node (lf 52232104534087) (lf 8560181056392919564330) (lf 52232104534087) (lf 52232104534087)) (lf 16175145169)) (node (node (lf 96217938911367) (lf 6420151563962208682000) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424767508519) (lf 882783596854001678) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254343) (lf 1126007667170099268) (lf 65426915254343) (lf 65426915254343)) (lf 140204578791643)) (node (node (lf 6107144219) (lf 9371783745845017919518) (lf 6107144219) (lf 6107144219)) (node (lf 16980091053) (lf 1044926379994693654) (lf 16980091053) (lf 16980091053)) (lf 14832853205) (lf 3522833)) (node (node (lf 1368103) (lf 891801247240732698) (lf 1368103) (lf 1368103)) (node (lf 963883583311200390) (lf 1098962979258777626) (lf 963883583311200390) (lf 963883583311200390)) (lf 13282196226605860044840) (lf 3359063))) (node (node (node (lf 110511187435657) (lf 878304192522305566) (lf 110511187435657) (lf 110511187435657)) (node (lf 105015105904807) (lf 1062926485121318924) (lf 105015105904807) (lf 105015105904807)) (node (lf 14966972559) (lf 9224434979833511772202) (lf 14966972559) (lf 14966972559)) (lf 13724936103172250681396)) (node (node (lf 114908697059469) (lf 6420178589958019465240) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825541145) (lf 8560181040999756775438) (lf 3825541145) (lf 3825541145)) (node (lf 5973401685) (lf 9224416980828165046342) (lf 5973401685) (lf 5973401685)) (lf 139105067245789)) (node (node (lf 33537051025421) (lf 9297978763947629002798) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819292335) (lf 129749620244502) (lf 12819292335) (lf 12819292335)) (lf 8523604055) (lf 3457321)) (node (node (lf 10920724719606218145800) (lf 1098986069003108385) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 128107668906181) (lf 1098962979259039770) (lf 128107668906181) (lf 128107668906181)) (lf 8255266859) (lf 3260771))) (node (node (node (lf 13624369291) (lf 1144021519816441908) (lf 13624369291) (lf 13624369291)) (node (lf 11879702701) (lf 1098955282677383180) (lf 11879702701) (lf 11879702701)) (node (lf 14027432081) (lf 1126008766681628722) (lf 14027432081) (lf 14027432081)) (lf 113039213253971786519593014)) (node (node (lf 417819) (lf 6863008536317934354460) (lf 417819) (lf 417819)) (node (lf 34638576050203) (lf 891794094777614356) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711884953) (lf 1108013059601662034) (lf 16711884953) (lf 16711884953)) (lf 17114783935)) (node (node (lf 8117414157133615890572) (lf 9298140910026889052236) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1548473) (lf 1126010965704917014) (lf 1548473) (lf 1548473)) (lf 778333) (lf 3350935)) (node (node (lf 32438747504683) (lf 74772293795848) (lf 32438747504683) (lf 32438747504683)) (node (lf 129207314800843) (lf 1062940778772709414) (lf 129207314800843) (lf 129207314800843)) (lf 13429788193594314408012) (lf 3178869))) (node (node (node (lf 774704907479523466) (lf 1135019269370642508) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 7717969971) (lf 747675606019391502) (lf 7717969971) (lf 7717969971)) (node (lf 64327135158293) (lf 1099008059235991602) (lf 64327135158293) (lf 64327135158293)) (lf 113643749955258445145505848)) (node (node (lf 47830836387863) (lf 9298140883638609985564) (lf 47830836387863) (lf 47830836387863)) (node (lf 1126003273486385306) (lf 7305793440084505690132) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 138003407790235) (lf 3449251)) (node (node (lf 8191210140627843104910) (lf 882786895388745748) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 178126521466949) (lf 7453232287984164061210) (lf 178126521466949) (lf 178126521466949)) (lf 876647) (lf 3227975)) (node (node (lf 59927477723149) (lf 882780298319118344) (lf 59927477723149) (lf 59927477723149)) (node (lf 121509793849541) (lf 9076843010646034153510) (lf 121509793849541) (lf 121509793849541)) (lf 16175161519) (lf 3375485)))) (node (node (node (node (lf 40134926016521) (lf 954870333587488792) (lf 40134926016521) (lf 40134926016521)) (node (lf 26941189349415) (lf 9076897037348888281096) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912858300615) (lf 909820588720734250) (lf 114912858300615) (lf 114912858300615)) (lf 8255348851)) (node (node (lf 7600842263877932630150) (lf 6198817656675055681552) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 65425170161703) (lf 1044913185855258638) (lf 65425170161703) (lf 65425170161703)) (node (lf 65426781003799) (lf 909835981883523142) (lf 65426781003799) (lf 65426781003799)) (lf 1144052860663316666)) (node (node (lf 50031738740763) (lf 8043708244528061857822) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341807) (lf 1125991174495322134) (lf 4228341807) (lf 4228341807)) (lf 14832804045) (lf 3490073)) (node (node (lf 1324114369164148775) (lf 93467145814058) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 57730333745223) (lf 7453367395972985421850) (lf 57730333745223) (lf 57730333745223)) (lf 132506789159081) (lf 3359067))) (node (node (node (lf 900803498022609030) (lf 963877533244899358) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 12819226795) (lf 693631313932140556) (lf 12819226795) (lf 12819226795)) (node (lf 5436465169) (lf 107757643006002) (lf 5436465169) (lf 5436465169)) (lf 139104933028021)) (node (node (lf 114908697043081) (lf 6420223625954293252120) (lf 114908697043081) (lf 114908697043081)) (node (lf 12416639145) (lf 9076707889463073259534) (lf 12416639145) (lf 12416639145)) (node (lf 5973385241) (lf 9224480031222948347974) (lf 5973385241) (lf 5973385241)) (lf 9445872513900345131196)) (node (node (lf 85837127663781805736280076) (lf 8043618185729653817398) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 17114325167) (lf 891820483057057814) (lf 17114325167) (lf 17114325167)) (lf 8523603999) (lf 3260715)) (node (node (lf 11342766217) (lf 127554154201170) (lf 11342766217) (lf 11342766217)) (node (lf 7969930299079227113608) (lf 9224434971037418749978) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15906726091) (lf 3211625))) (node (node (node (lf 24740957921293) (lf 1144021519950659638) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879686313) (lf 882782498282045452) (lf 11879686313) (lf 11879686313)) (node (lf 50033618231379) (lf 1098989367538040882) (lf 50033618231379) (lf 50033618231379)) (lf 140204444672183)) (node (node (lf 1946361877) (lf 8043618171436002656284) (lf 1946361877) (lf 1946361877)) (node (lf 67623924949019) (lf 8559982885914686996500) (lf 67623924949019) (lf 67623924949019)) (node (lf 67626206978075) (lf 1126029657402867794) (lf 67626206978075) (lf 67626206978075)) (lf 1056895)) (node (node (lf 34636696870927) (lf 88520082333708) (lf 34636696870927) (lf 34636696870927)) (node (lf 1515681) (lf 135247849734166) (lf 1515681) (lf 1515681)) (lf 106390194915959185433296928) (lf 3473729)) (node (node (lf 1342130966965370923) (lf 7231817306008113594376) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 8634058124478159274122) (lf 882796791933206566) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 132507057873069) (lf 3252619))) (node (node (node (lf 918828892453732493) (lf 963886881576763476) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 64324987412501) (lf 909805195020648462) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311307415701) (lf 1126034055449444402) (lf 119311307415701) (lf 119311307415701)) (lf 9445854497302812360888)) (node (node (lf 84628054252200188107210772) (lf 8043555122140730982430) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8389107771) (lf 747682203089190934) (lf 8389107771) (lf 8389107771)) (lf 1126021967331803290) (lf 3211529)) (node (node (lf 270365) (lf 93461307203606) (lf 270365) (lf 270365)) (node (lf 116561924366530) (lf 9224119719063502241818) (lf 116561924366530) (lf 116561924366530)) (lf 1925315) (lf 3195211)) (node (node (lf 97318390292621) (lf 1044909887320375304) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724033677) (lf 93463991697450) (lf 114912724033677) (lf 114912724033677)) (lf 17114456239) (lf 3473789))))) (node (node (node (node (node (lf 13020250246) (lf 3408255) (lf 13020250246) (lf 13020250246)) (node (lf 130304812884139) (lf 882780299258789896) (lf 130304812884139) (lf 130304812884139)) (node (lf 8707854109071898132676) (lf 1125993373518676010) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 139653681889454)) (node (node (lf 43433863667727) (lf 981902379597906006) (lf 43433863667727) (lf 43433863667727)) (node (lf 16443187381) (lf 693632411296284686) (lf 16443187381) (lf 16443187381)) (node (lf 1098999269854716100) (lf 909834882371895364) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 69827377979483)) (node (node (lf 972878685320454280) (lf 8043600158137004769310) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685107381) (lf 1125984577425457174) (lf 12685107381) (lf 12685107381)) (lf 6241869853) (lf 3244301)) (node (node (lf 1319065) (lf 108862456250390) (lf 1319065) (lf 1319065)) (node (lf 1468229559387750471) (lf 8707628899397204787226) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 7986798663) (lf 3490125))) (node (node (node (lf 1188989886728962057) (lf 900827138327379996) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 34637770743823) (lf 639588118403596300) (lf 34637770743823) (lf 34637770743823)) (node (lf 13893198023) (lf 1044928579018309674) (lf 13893198023) (lf 13893198023)) (lf 7986896947)) (node (node (lf 9346855575561) (lf 7600815242275805528080) (lf 9346855575561) (lf 9346855575561)) (node (lf 104465954168998) (lf 7305793436785970806798) (lf 104465954168998) (lf 104465954168998)) (node (lf 135804250415303) (lf 1044943972181098566) (lf 135804250415303) (lf 135804250415303)) (lf 68727732084797)) (node (node (lf 981886983952629915) (lf 9298140884738121613342) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4228243487) (lf 1107978974740693014) (lf 4228243487) (lf 4228243487)) (lf 16980353181) (lf 3522845)) (node (node (lf 100617059360903) (lf 17247649842) (lf 100617059360903) (lf 100617059360903)) (node (lf 114912455614661) (lf 7453376403172240179226) (lf 114912455614661) (lf 114912455614661)) (lf 136355079848104) (lf 3473761))) (node (node (node (lf 10403029131) (lf 918841538044854318) (lf 10403029131) (lf 10403029131)) (node (lf 12819226767) (lf 765688905822715916) (lf 12819226767) (lf 12819226767)) (node (lf 7583965201) (lf 1126007667169984562) (lf 7583965201) (lf 7583965201)) (lf 1135043461982617780)) (node (node (lf 188437) (lf 6346391615862070296604) (lf 188437) (lf 188437)) (node (lf 16711622837) (lf 9076842997451894620174) (lf 16711622837) (lf 16711622837)) (node (lf 16711885015) (lf 1126010965704982602) (lf 16711885015) (lf 16711885015)) (lf 115457138711704186634616894)) (node (node (lf 103914386137229) (lf 8043735281518988918842) (lf 103914386137229) (lf 103914386137229)) (node (lf 1056831) (lf 1044943972181000214) (lf 1056831) (lf 1056831)) (lf 14967038159) (lf 3506477)) (node (node (lf 15637815465) (lf 7305550239107557474312) (lf 15637815465) (lf 15637815465)) (node (lf 1663051) (lf 8707628905994274553894) (lf 1663051) (lf 1663051)) (lf 16846250187) (lf 3285391))) (node (node (node (lf 1207006484530167821) (lf 954873085252239432) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 16174686353) (lf 9002902897670079692812) (lf 16174686353) (lf 16174686353)) (node (lf 63228026216531) (lf 134148203888690) (lf 63228026216531) (lf 63228026216531)) (lf 1144050661371592886)) (node (node (lf 117110136316053) (lf 7822338307344378200092) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015911211163) (lf 8707610881700160389140) (lf 105015911211163) (lf 105015911211163)) (lf 67626072694811) (lf 2105597)) (node (node (lf 86441664369572614550765582) (lf 725164211797442572) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1663171) (lf 1108019656671526934) (lf 1663171) (lf 1663171)) (lf 1810649) (lf 3195205)) (node (node (lf 1053944579064430763) (lf 7453232278088559411208) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 59929625469003) (lf 909818389697478694) (lf 59929625469003) (lf 59929625469003)) (lf 139104127393965) (lf 3506553)))) (node (node (node (node (lf 11208351879) (lf 900827137522073616) (lf 11208351879) (lf 11208351879)) (node (lf 130304007577741) (lf 8560199052099731406856) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854107422429315212) (lf 9224254835848416624682) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 111225898279994892218925104)) (node (node (lf 113809185431687) (lf 1144034165206794330) (lf 113809185431687) (lf 113809185431687)) (node (lf 16443154581) (lf 747675606824828942) (lf 16443154581) (lf 16443154581)) (node (lf 1761367) (lf 1062957271447388228) (lf 1761367) (lf 1761367)) (lf 114248139091603013227069530)) (node (node (lf 32437673631771) (lf 8855274911780210950174) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685058205) (lf 891803990382395414) (lf 12685058205) (lf 12685058205)) (lf 8389369933) (lf 3440913)) (node (node (lf 1409192) (lf 129753177489430) (lf 1409192) (lf 1409192)) (node (lf 963883583378350274) (lf 84667898675226) (lf 963883583378350274) (lf 963883583378350274)) (lf 62129453998121) (lf 3293523))) (node (node (node (lf 92919001325703) (lf 1116999920441557020) (lf 92919001325703) (lf 92919001325703)) (node (lf 97318524477583) (lf 891789696731103244) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966972615) (lf 1125993373518938154) (lf 14966972615) (lf 14966972615)) (lf 2007157)) (node (node (lf 82209907429036952849055752) (lf 9298140877041540218896) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3825655861) (lf 9002893891570336563214) (lf 3825655861) (lf 3825655861)) (node (lf 135254427492550) (lf 1126008766681727046) (lf 135254427492550) (lf 135254427492550)) (lf 114852675792889672121417788)) (node (node (lf 15944730714125) (lf 8043618178033072422952) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325103) (lf 111055640870934) (lf 12819325103) (lf 12819325103)) (lf 8523604059) (lf 3211559)) (node (node (lf 100067236438150) (lf 107757643005985) (lf 100067236438150) (lf 100067236438150)) (node (lf 128106595147913) (lf 9224263834251578359834) (lf 128106595147913) (lf 128106595147913)) (lf 7315742795) (lf 3162467))) (node (node (node (lf 11476787339) (lf 918841538447507508) (lf 11476787339) (lf 11476787339)) (node (lf 3288702993) (lf 76971317280780) (lf 3288702993) (lf 3288702993)) (node (lf 14027448465) (lf 1062958370958917682) (lf 14027448465) (lf 14027448465)) (lf 66528440279127)) (node (node (lf 221207) (lf 9371657643955939688476) (lf 221207) (lf 221207)) (node (lf 1531963) (lf 693635708220522516) (lf 1531963) (lf 1531963)) (node (lf 14564368537) (lf 9224434997425697816650) (lf 14564368537) (lf 14564368537)) (lf 140204578889919)) (node (node (lf 8117288054694580748428) (lf 9298140900131284402234) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564857) (lf 1044946171204288534) (lf 1564857) (lf 1564857)) (lf 14966972575) (lf 3391797)) (node (node (lf 128105521160329) (lf 74770146312200) (lf 128105521160329) (lf 128105521160329)) (node (lf 1486246157188972619) (lf 909818389160411174) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 68727060930637) (lf 3482023))) (node (node (node (lf 95118293082253) (lf 954875284275494988) (lf 95118293082253) (lf 95118293082253)) (node (lf 63225878454323) (lf 1125976880844521484) (lf 63225878454323) (lf 63225878454323)) (node (lf 1744981) (lf 1099005860212703282) (lf 1744981) (lf 1744981)) (lf 66528440393833)) (node (node (lf 116560313385109) (lf 8043744272225569259548) (lf 116560313385109) (lf 116560313385109)) (node (lf 855787295844155546) (lf 891794094777843732) (lf 855787295844155546) (lf 855787295844155546)) (lf 138003542139035) (lf 3252619)) (node (node (lf 855771900802187406) (lf 693632416597884942) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1459212463857270853) (lf 747682203894595610) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 1777825) (lf 3342661)) (node (node (lf 1417261) (lf 7453250292487068925960) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947084) (lf 1098969576328806438) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1135037413930401964) (lf 3244411)))) (node (node (node (node (lf 1122313) (lf 1144021517400522768) (lf 1122313) (lf 1122313)) (node (lf 130304812884109) (lf 1107960283043348488) (lf 130304812884109) (lf 130304812884109)) (node (lf 43435743043599) (lf 8707755008982864412714) (lf 43435743043599) (lf 43435743043599)) (lf 16175145137)) (node (node (lf 113810124955783) (lf 7600743184681767469072) (lf 113810124955783) (lf 113810124955783)) (node (lf 30239992635415) (lf 891790796242960398) (lf 30239992635415) (lf 30239992635415)) (node (lf 65427317907539) (lf 8707908145663846449220) (lf 65427317907539) (lf 65427317907539)) (lf 140204578791611)) (node (node (lf 50031738724379) (lf 7600959365160463040542) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091037) (lf 1062940778772611094) (lf 16980091037) (lf 16980091037)) (lf 14832853197) (lf 3408153)) (node (node (lf 56628540153895) (lf 1157533966220705818) (lf 56628540153895) (lf 56628540153895)) (node (lf 1646665) (lf 1107970178647736346) (lf 1646665) (lf 1646665)) (lf 13282160193960348811304) (lf 3424599))) (node (node (node (lf 110512261177481) (lf 900827138461597726) (lf 110512261177481) (lf 110512261177481)) (node (lf 96218744414351) (lf 693631311784656908) (lf 96218744414351) (lf 96218744414351)) (node (lf 8191291231262545068174) (lf 9224480015829785559082) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 13724918087124272185396)) (node (node (lf 97316511015049) (lf 6862900447727854010392) (lf 97316511015049) (lf 97316511015049)) (node (lf 8120639529) (lf 8707754993589701623822) (lf 8120639529) (lf 8120639529)) (node (lf 5973401673) (lf 9076861042636729712710) (lf 5973401673) (lf 5973401673)) (lf 139105067245757)) (node (node (lf 51129237069837) (lf 8043618181331607306286) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819292319) (lf 134148203626518) (lf 12819292319) (lf 12819292319)) (lf 6376054815) (lf 3162411)) (node (node (lf 10920940896786848227336) (lf 108857154650145) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 119310502109321) (lf 1107970178647998490) (lf 119310502109321) (lf 119310502109321)) (lf 7181262891) (lf 3309923))) (node (node (node (lf 13624500363) (lf 918841538581725238) (lf 13624500363) (lf 13624500363)) (node (lf 11879702697) (lf 1107962482066341900) (lf 11879702697) (lf 11879702697)) (node (lf 16174948553) (lf 111056177938482) (lf 16174948553) (lf 16174948553)) (lf 113038991888536552793096246)) (node (node (lf 679963) (lf 8043600157037493141532) (lf 679963) (lf 679963)) (node (lf 67624193450011) (lf 81369363562516) (lf 67624193450011) (lf 67624193450011)) (node (lf 1794139) (lf 1126027458379579474) (lf 1794139) (lf 1794139)) (lf 140204310257855)) (node (node (lf 17044242358287) (lf 9371927886321861476428) (lf 17044242358287) (lf 17044242358287)) (node (lf 1548465) (lf 127550328815638) (lf 1548465) (lf 1548465)) (lf 778329) (lf 3375425)) (node (node (lf 1342104577880981547) (lf 1044909887320145928) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 120410416439435) (lf 1098969576328544294) (lf 120410416439435) (lf 120410416439435)) (lf 13429788193594314407980) (lf 3228021))) (node (node (node (lf 918820095555379338) (lf 1144026468625399884) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 7718002739) (lf 765690004797308942) (lf 7718002739) (lf 7718002739)) (node (lf 64327135043605) (lf 1108015258624950322) (lf 64327135043605) (lf 64327135043605)) (lf 136905775554793)) (node (node (lf 47832447000599) (lf 9371927859933582409756) (lf 47832447000599) (lf 47832447000599)) (node (lf 1126004372998013082) (lf 891794095583313940) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1126021967399051466) (lf 3482023)) (node (node (lf 999903581619609742) (lf 81369363652628) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 117111747322053) (lf 747682206042079258) (lf 117111747322053) (lf 117111747322053)) (lf 942183) (lf 3293511)) (node (node (lf 90673421238059478307651596) (lf 891787497708077064) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130305886871749) (lf 882798990016790570) (lf 130305886871749) (lf 130305886871749)) (lf 17114734799) (lf 3391869)))) (node (node (node (node (lf 40134926082057) (lf 963877532842246168) (lf 40134926082057) (lf 40134926082057)) (node (lf 26941189349391) (lf 9224470989938833129480) (lf 26941189349391) (lf 26941189349391)) (node (lf 14027448519) (lf 8560199070791429079082) (lf 14027448519) (lf 14027448519)) (lf 7852679251)) (node (node (lf 7600842271574581174410) (lf 6862900443329807499280) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 65424633159703) (lf 1062927584633176078) (lf 65424633159703) (lf 65424633159703)) (node (lf 65427317907527) (lf 8560199086184591867974) (lf 65427317907527) (lf 65427317907527)) (lf 1135045110511911098)) (node (node (lf 6107389979) (lf 8043735266125826129950) (lf 6107389979) (lf 6107389979)) (node (lf 4228341791) (lf 93461844148246) (lf 4228341791) (lf 4228341791)) (lf 16980353237) (lf 3522841)) (node (node (lf 1324114369164197927) (lf 1062942981353209898) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 57729259986953) (lf 882790194863439898) (lf 57729259986953) (lf 57729259986953)) (lf 136904835670185) (lf 3318163))) (node (node (node (lf 900812294115631238) (lf 981891931754414110) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 11745452175) (lf 8559982881516640485388) (lf 11745452175) (lf 11745452175)) (node (lf 5436448841) (lf 1044942872669356082) (lf 5436448841) (lf 5436448841)) (lf 136905641074869)) (node (node (lf 7674566190327676371080) (lf 7600815246673852039192) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12416639129) (lf 1044913185855520782) (lf 12416639129) (lf 12416639129)) (node (lf 5973286937) (lf 1044946171204354122) (lf 5973286937) (lf 5973286937)) (lf 9445872513900345000124)) (node (node (lf 85837127663781805736230924) (lf 8043681238323460374586) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 17114325151) (lf 909834881834975254) (lf 17114325151) (lf 17114325151)) (lf 14967070935) (lf 3309867)) (node (node (lf 15637749927) (lf 141302814277714) (lf 15637749927) (lf 15637749927)) (node (lf 8560226109437932765320) (lf 9224470999834437779482) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15906726059) (lf 3309929))) (node (node (node (lf 42333143965709) (lf 918841538850160698) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879686289) (lf 8560172032700990390284) (lf 11879686289) (lf 11879686289)) (node (lf 63227757764691) (lf 1107996566926999602) (lf 63227757764691) (lf 63227757764691)) (lf 136905775308983)) (node (node (lf 29139004497941) (lf 8855274910680699322396) (lf 29139004497941) (lf 29139004497941)) (node (lf 67623924883483) (lf 747678905359712276) (lf 67623924883483) (lf 67623924883483)) (node (lf 52232909905995) (lf 1108019656671526994) (lf 52232909905995) (lf 52232909905995)) (lf 1056893)) (node (node (lf 52228882915343) (lf 137449759055994) (lf 52228882915343) (lf 52228882915343)) (node (lf 1450145) (lf 137447141425174) (lf 1450145) (lf 1450145)) (lf 1827037) (lf 3506497)) (node (node (lf 102816082665643) (lf 7305604282303086018568) (lf 102816082665643) (lf 102816082665643)) (node (lf 1679437) (lf 9002893904764476096550) (lf 1679437) (lf 1679437)) (lf 139104127639725) (lf 3375481))) (node (node (node (lf 1171471) (lf 981901280086278228) (lf 1171471) (lf 1171471)) (node (lf 11363464596172608782356) (lf 78070828679182) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 134704738771093) (lf 1126035154961088562) (lf 134704738771093) (lf 134704738771093)) (lf 9445854497302812229816)) (node (node (lf 84628054252200188107210760) (lf 7379481342685233922078) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094074909) (lf 84665750994966) (lf 4094074909) (lf 4094074909)) (lf 1810525) (lf 3293449)) (node (node (lf 270361) (lf 3355713558) (lf 270361) (lf 270361)) (node (lf 1630279) (lf 765696602404110362) (lf 1630279) (lf 1630279)) (lf 1917122) (lf 3244363)) (node (node (lf 12684992683) (lf 1062924286098292744) (lf 12684992683) (lf 12684992683)) (node (lf 130306960629957) (lf 1044928579018047530) (lf 130306960629957) (lf 130306960629957)) (lf 139654084772046) (lf 3506557))))))
set_option maxRecDepth 524288 in
private def p23036 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x375a1e0c189078133ae1b18cea8f530c4c3d44d4580ae3512399c7e30e65376e351869e8fc3182420886028ec30d2c2ae87e10ec11d5e3ab834a9bb30d2c3b187609b4710cc0088394984301140588078934f16cc2da85ad184126364c689a718fe18b467149a78c5218ac634498d8c4a189c3118c6a900b0f8c1b84749900a1d223d7c7af0af5260e0278da28fe726344d380d313051e0e3f987829baf16fc10481ea9bab34341e74d8f9b1e0e126e9cd8d06e137461cc8dcf88e20dca6e6c39906d936ee149848f0b1636ea6e5c4a107111e663c587cf0f3137260d9819c8fe31f1c3f84dc7801a001a6e2c1b10e5d33be67787409b870f8c6924dc199ce1d9a6dfc76506e933c61f283748fdf33c43f747b58f6a15ea6decd29033936ee698819e8f731ee42bd47b18f6215ea6dcc48f071136de1ef8d229a9716dc6a54db587320dc26d9c083010a240267bc57b19ee0e126d8c17d01c20ad40804daf84be03021e0c45b04ce030a1dfc3bf0ada0f02461c449118536b622885170ae51836371860c8c83190428f86be9b571b9c163863d0cfd05560c281548a63097c10c431f860a1aba0b2c5050dbe14c40bd82fd0d16047418f81650d5d36a62af85630819369e2628547089615ca394c5b90c0d059e2ae872902cd369608e868b04d22e621bec5e706f9142e36f850b0c621ac2388c2b90982157438880fc816f002405b81c5007d1cc62c587310339368e11b81ec9b2b0eac2d04d3d8092001a4a8c3f9009601da3d5c7d10e271eac38948f784a6111c056413f8a2604fc46786b091cb0d941d68378919f1ffc392c7ab0e491cd639a88f711ca047446747358e6a245408889508e571b9c372869c82cb20040b286fb8df61caa4ddcd3d0c1d1cd608b810f12511c6e0288006836b06d438d87cf0e691c5e0bf87168e331f8c38c475b8eb60d2a387c17f020202bc38c87e30e1d1d4e402875293671f9c38ec7ab0e3926b60288d94827f0c1409f4961937625844d6839f13651ca639487a09b4302c421b47118e321f8c3d246f78dee1c42394c8050e51367e1b1837c9b3b015c003471782021c5c09f47db8fda1f6a6cdc1bd032101a60348006937725841d289ba9b3302940124d978096001a017c28f01d600bc0c849bb873626ea675c3b906f125960278cfc8e2b1bec38a49638016001a4abccf70af50a0e0be82828ff31bac37481bf0b451c862bd8ceb07951c5e39087f90e2d1f3637b87cc9287250c345895692c3258c4b0839912c9365600780069b2701540034d918b160e1c6c7c3731b1b34143b84d8b84a6111c30747f78ff21fda6c4ccef03b51db63cf876c8e3f1bec38f4d8786e21d962bd87650fd61eba6c2c04f000d34be02380069a330f9468c47318e6234bc1c34d83809a001a6c0c6e50a9a15ca6bfc59b0d050e561b2839492d711444b5438d8896001c1c6836307791e46023807888f715743c8847a9af715746bd86c69afb15743658d7b8e9e1e82401c803100a1fd26bcc18506160cb41b048b5810a020c45a4d7784aa08624b5c3770779245e1b1844b0a8233b448b857307a2132c1be46198dd6115c30c496992d225ac1b04d738dd61862676c5150a2e0df2461c3d1086d22e645c808111851d663ac834a927315ec67681d8922f112c6b9857291ff245c042808311fd245e48b8081127135d61b1837a9ae70ea421b438d86ca0e340034d71808e01d23f0c6fb0f591bd637a87e08e871fe43a1427f863609fa3d4c1850a4a01cc0a947918f461fe43c846f98df21ea42ae4d6f8ac210da3c3c7ab0f0d35b61a586cb0eae1d3e402880285f30f4427c427f85f20abc134834b04fe1d3c3fc87589ad70b745fb4d698b7617ba6b3c59f0d051c8e2dd85ec850704fc14187230ea31f8c3a84d658b9215fa081c187020505be0c1816e9ac7132c2288377078935862dd857e9abf17046aec2430da2181a6adc5230d85356636886009aaf0cb41774d558026001a6a9c2851aa306ec0c84d4d81d635340784d4f859235362678d489a970f2c68bcd1703b5041e0c384d3020d35260c381068fe71e7c3f9472f8af61cbc0cd4d478b8a15fa6a2c3670b960f726a1c6cd0cd535062e0857e871f0d941c746cb8dba1b2a69fc7f90e4134f61a587cd0f9e1d7269dc7dd0fdd1e762ae879d100a1e823e4c36307560e3a3cac8050f291e263e488050f1134e639b87c38fd61f0a3bbc28f03251cee3cf87768ddf1bbc39d4741844a0772379c6f30e8134de3a083710de61dba69acd0d070934ce37987309a631cc41c48d2f8de61de2696c4170b5e347668e857a8eff1f743bf4d2b86ce0fe41be478f8f3e1e3a3c6c7c70f1934a62bd872f8e5e1fb43d84d2787d23492381c7eb0e0534962d78d238de20f32675cceb0efd1d2e3e3874a9a4302c40048d1f808a027268ec7b71a3734541e74d19879a341e68383709a2f1cfc68ac79f0f051bc63c1857b0de21eda689c0451a2300440034d0f871234363b9877c9a170f8c684c3cd06ea341e3bd8d058fd61d92681c04501620272680c1b103351bb639c86ed0e5e066a67fc04519fb00240034cfb808a001a67cc3e306e933de3d887738fda1dca39dc73b03b533d62bd8ced03b933ce3ee873a99e31bbc3d9c7b30af533be2bd8ced8e7633ae3ee87b299d31ce4673c7ed0e5d263606c80d11319) (q (ReplayFast.packedGroup 6 0x11941ba4e29816601d2713c3970721389615481a89c431cec1c34a7b81a629ea706c0d31655070611881c10355382616787d89c030ee46ba4b2d81a62cb26f5c3ab06f1378606b8ddb81b22e2a596c0d91659343e1b88065190b1c2c3b74bad8de6076257ac3a707212abe1d58390951b03645854a67872e11bc6ba4a5b99d207623d1c7730fb638241c4429d844a067a14ac29d052a1d823c5c41b0f161e8a515c3ab0725282e4ab8386932f161c4b0498787c61c824b4c7651009259e263867e8fbb1f741e5496181b22f3232bc7b3044a33cc0ec45918cae16440ce482f86ea11941e647eb83e60fa42c984d707991cae11281d88ba30f7c1e48d9f08de11b22cac39f070d164e0ed85db059e376a09ccdff0b021ecc679857b1a2a1ec43ed87ad0ee6170470a813901ae382c10d8243048a07640ee81f3059e35fc2ca866f0ba2378c2c98bad105e2a341cc83e30fd5164e0f7857f0eee00146a88193031e0a340d881bd0b260f3426b872b1bda0d840a8818900ea259a2e8c5c10b2a19bc0f785811c1609141218e1504fa174441783e3079a135c4b0800502521a7c2938193061e1b0a4b0ce011a1e34bc51545958b02195c2ca8293036206b2417cc850f8e2aba2e8c1ef0b8215fc0028d510326063c14681b1037a164c1e684d70e5604a40c28e268b2707bc1ef83e30ba225a42cb807912c206241b0427d8b82378a09cc5810af634543b684991c1a04e4417859304fa0f34272845d06ea2e6a13ec3e304f9164e24c85c10b021ebc3d387b30f6e33cc2bd8d150f621eb44c3866f0b260f341e5845d082218dc6f08dea8b270f7c6cf837908de0e5c2c9498781ae2eb2417ce150b82378c6a8827d07c60f34272845d132a265c1b68e21074a277a13ec0d7173504e67068497093a124c24c85c10b021ebc3d387b30f6e33cc2bd8d150eda261c5338139079a0f2c22e84111bd607bc13e866f0c6e1c9e13d819284fb32141b683a5031e06f450541398c9a0fa41f383e307c2296c64289ab135215743378d2f0e4e30e409c847504f904e652d810b15ea04e46a981410cfa20ba533c4990b8216043d787a70f661edc679857b1a2a1ec43d683631c4a0f341e5845d082234bc6f581ef03e6064c533827b0cde18da13ec27d0c6d38961b183df07d2367c1bc846f072e164c70049879c2a17046a88e25079a0f2c26b84110dca261c713ce1b1bf538962e08de307c6388e06c8c389c1b123c2c0857b1a2a0e542088e0c8b2716042c94d0f882e343c1e54e219b3606f414681ab035a0cd41b04bab99062eac70fc3e309ca348a70dc2e51c3537ee2e086a10d3e1b4435b83609aa30a1c6a84a658932320c532857b0eda34546fd4e1d88aa030a70dc2eb06c129961f483e314ca37946414e1989aa03ba70bc28b032538561188e13837206aa200c4011b3d384606c8a509c1f0cdc0bb4e0d88d20f3a3f6c0a700c9165632985950d8a18242e887ed0bfd382e0d781ab0526196436286070c0238162268e049c13104432c86c50c0d381e3f683909c0b09946b94e0387c611cc1ba4e019a5e299a6ffc0d91bfb034c5994dfb86ea11741e64b4781a62d1a6fcc4d70d3d37de0328df58e121cfa6f9c24503551f860ec83cb0bb2086c3f04df1862a1b0a256c4c3095937be1cb8411072137b635a869e9bd707642ec8de9843618243014de787c6341c1e54de5808e0d8c0034de386c615fa6f0c27b1bbf07bc0c94db18cde1ec43ed86569aff17046b3c3650afd343618482189633036445cc0d3161522d60698b188c6711746ee45cf83e60fa42ed45938cde18cc2e785928fdb10441e547eb882e0e1c68683ca87070e0c3f1c3cb072e1f761ef83788fb3011c0a08128817302e46b947d587d20f2a3e7c0d316291f1e20b83888f8b050407847bd89ae376a3cfc4851b3d1c460bf8710827f05f409f428385fe0a0a3b1c8b511711d5625e8db086fb0d8c1be431f8dbe0c7a374c6e91afd1b263748d668ceb1b8433a413d82fa04f209dc17d027504e60be81388d8f1b7436341818dba1b22055c181015519ce3708672815f060405740ad830202b2307c6e30c1d04060bf810081fb05fc07e40ff82fe03fa356c6df0d591ac636f86b08d5f1b7c357460b8dc6182a393c7630e4d1d363aa874c8e171d5438547018eaa1c02384c79f0e111bfe3cf86fe8f171f3c3c547458f9e1d123cbc7e30f2d1e4e3f187928f771f1c3ec47b78fba1f12383c7dd0e0d1eb63f687bc8dfb1fb437e47a78fd61f523d2c7eb0f7515ee3db857a8abb1eb42ae47a38f4e15723d0c7a50ab91d7e3d1855c8ebb1e842ae434b8ebe0d2a375c75d06951b9637586e50bfd33ee1b18cfa82c705ec0b148c38a82230a373c58b033d190637386409b5f06246d7450b8602142a47bc18111ed362e3718d8a99db0d8c676496b899625aa6adc6e71ab503160c480c4817f062405f40c38312030a0a8c18502a10de61b1837881830624060414f830a053a0a6c1850299054e0c2815287b30d9c1ec4177830605da0b9c18302e537762db83cc87270d941c9439186ca0e421eec36707b904260c38108820b061c08243db86ce0f6a361c6e70d851a0e37486828d031ba4340467f8dd219fa33ec6e90cf905c60c1817082eb060c0ba46db8dca1b6a360c6e70d811afe37386be8d7b1b9c35e4dd78092) (ReplayFast.packedGroup 6 0x2ba21cec5c10b9a0f1c0e982d19afe03645e681c1037e1fe412181ad0322063c15d830d1aee0d842b58571030a06242038077000a15fa15bc191031e0aec186829106c2061c2b581850ade121c076429b8272088e7338d7f12c1087609c81f10b9a074c1b1821d038206fc3fc8e67035a06440c78243057607bc18681d91aee0d84697873f1a2a035c3ee8994843b392c4b041398b9a04e458c41f1932e35fc1ce829b043607c41d08223044a08741d185c10d0a1ecc2bd87b119e61dfc3db876d056e0f84373829f05a10f8625082d185a2073461e8e4313f50b462e0818f03de1f841f18b40856f1ed43a587b10fb6339c2bd873b0f661edc3bf8cf3053203543d1819d07c2125424f81b10822104c30386c50caa1b8415b8191031e09ec0f782790fc20b441f383e3135e1d821d1c5c107421ecc2bd87b119e61dfc3db873b0fd61f8c20886030c2e0e8c373829909250e8e3d9877f0af61cec3f184110c0e1b142098415092a0e8c249ca9b19f6293a1d1c7b50e961ec43ed8ce70f661edc3bf8cf30b9a074c14c8655033a1b840d882b70322063c13d81ef061a09e43f0821905a20f9c3b08cfb12e50e8673383a115220e8c5ee89870f6615ec2088cf30efe1edc3b687eb148a340c72189e88747399c1d08a910f6633cc3bf87b70fd633ec52243a1882e261c5ee82958f6615ec3bf873b1c7d07c62e0821b1cce26e44db8be1044a0874559849319020f8c4c387b30af61ec42088cf30efe1edc3b68ce70c0637743f087eb0c1207bc0f88a630baa340c282818f141206c440283a30742067429682948927312c3d98cf30efe1edc3f580d509262ea214dc21b073a399c2e08d7f132e15ec3d8873b0fb613ac26c8499053639bc373838901b20e5c14f84110c0e1b14329866d0b4e07344e7839b16550a6e2bd873b09321ecc3bf87b10fb61db42e0821b0712104430386c50cb239a45e5829b161913664cb8d7f073a13ac3d9877f0af6086c2c984d901ae1db47348b9a89b31ecc679877f0f6e1fac2bd876d0b821364026863308221b9430180a30c2e060c0698b3d145e0f8c7018ddd15aa135c72d4633930e388a2c9c21b1cce08944b044eb8af61e3c39d87b30f6e1dfc67985c1043617341e3836301ae13ac24c8e3f070610442e886030fc218540f7818f0b3a0dec1bc851d081a03646f28cfb150d13ae06b821b1cce25841128ddb1cda29ea1cecd7f132e086c1ce827d0f6615ec679877f0f6e1cec3b687eb0b82164c3ce8633044a26c4208878b09d610442e085cd100a297468f80b5016635cc30149b1930e372a319c79d0c6626a63d887db0f5a15ec39d85cd1c1606ac0d881bd135226ae4c38a07073e0e123cecc8d0f3a261c20b8abe8b271ec43d6857b0eda086c6538a631902261c20885930356180c0d881bd0c1228241d2859689d70e641cf8a5d1a06281a1f0c98707960f3c1c489b1135e0f9c1f0852b092a13aa3cec57b0eda3234534896f130e104468144eb8f3a13aa4d4c4110702180c304859692df32347218a128f172afc7208aaa8c6715ec3b68bdd1c822faa2c9cbe1044a2acc6818e651411137e0f781da892f105c1e544939bca298a1cec39d0b9a04e458c822504361ecc2bd8cf30efe1edc39d87eb09be18cc24980d7092e0e1c1c484110b260e641cf8a391a0627722c9ca3f1742340c1cd89e0892f15ec3b68bab14762e6c4c384111a0639944ef44938f661dfc24c8493092e2eac2c984e5079a0f3c1f383e307c226a44d5878a8b2715ec3b687b30efe28ec5cd89870b260e942088d0313bd18ce3d98cf30efe1edc3f5857b0e7618cc4b7838701b2034c5998399165525be3d9877f0af61db47348e2292db135c7044633893212745328b3d0af61db43d9877f130e164c20883a513a2340c517459387c618cc1b644df8f661dfc2bd876d0e760e742e681391632089426f84d9070e164c1cc80d91529164e06c8a9c89bf089424c84d99cd22a9a1cec5cd02722c6410e82250f6633cc3bf87b701ae1fac1ce8e6d01b233ec51b439d8f6633cc3bf87b70fd61ec4673857b01ae1cec2e08e7106f20f7c1e58ddd09ae137c26c859303de07c40c781b11ce62a244b78a8b12da12641c38413073a0a540ce4e7381b237945114e7186c60e5c7378a251a5e2a22737c499070d39b61b18d829cd711341c84e6987c638ac6ee4e67837e06aa378c6f10fb939961d288049cc71dfc1e64e618586074272fc61904ca09840c749978436161c2c08d7f132e06ac0df8e5d9bfe329a4cbcd7f0b12161c5f08589132d396e3ec8e1b1cb3072c72bc28503210a1e14381909cab11546d74e5383de063a728c0d9019a2b7a727c1f300c939360e683af0b49392e1b2864d162a2abc51583ab0a8e12b41bd4b158b02162458a4bad975a1e126e5cdcb1681392620f8af49c8f0c443614e45858219fa721c39b100939061cc88049c7f105c3f14e07801623941d683df1c0d38f66258e3b81a22d12156cbb3019e2d5a155c2ad069e0aaa3f1c7e3070938e61ef8ddc8dcf339c2c48e390dcd1fae2e087ea9c73086c3d14def8e7e1db468a83711bde0f2a58acb1501a22f4a71bcb1301a22f4271ac2cb0cfd38ce2c3858917c138c622b84cb07751f761d5839108221f72717cbdd044a2aaa716c5890b022faa417c7b30af61dfc3b6882e9c57))) (q (ReplayFast.packedGroup 6 0x3b1622685fb03d207ec1018d729af307a40f58d791d553b0e2e5833d0666277a760c4d1099a0dea75fc0570b963a940c9818f03d60c1c4f04ebd80ae172c75c8e889d7717fc303825b1ae52e865d0854706f6130c1b04eb99b3e0f6c1bc84cb0a8214542258360975714fc5d54eb787ca0dc275ac2030bdd3aae10089bf1d3a3aac0c9475f8ebe1ab2756c00103d607a40c781931d4a0c1c7564eab860e3aaa759c5c503d13ac617681289d5f0bb434f49e18b9627840f48ead865e3aae12b82f69d5314940aa4ea78a420552752c1930586063a751c1c9031d3a860e481909d3f0e941b84e9d840226fc16181929d37004c1c84e99814e009274bc1bd1d1d3a560078245035d3a4e626839b187d3a4628e8360828f0a2c0a34e8f831e0c340c84e8d837e063a745c01307293a2602b83d8881f0c1c0c9440b881e15a4205476f8cca19ac26386828e031c043b74e7b87360dc24c1ce230b3108de0278237001e171473d89829d0f08e40f44e858b8a07aa741c5c50c0d2eae2628baa8fd7172411c87ea9cf3004c73c4207840e3a0617181ea9cff145c2044e79835639e40f64e7d87ea0ea41b04e7b835639e60f4832d1cef0af41844e758a9e05da739c33102ed39c62a785510c0d27862e589e09cdb1cec721430984ba0c2417b4e69837e169a72dc189030e002c0de803a9ca706240c182370131392e24387770911390e2c383868c830c442f086411b3d39062f585ed062238fe29186be9c67160c1cc8597070a388e39d87be82e3152c0b84e1b8d9a198a702c6010c0e38140d54e0b80ca009437e87049c130cc42a2812102e534fe6738773070e19440ce46c985961b2209ec5130fee34fc3a186af027a0b7c0fb4e038a92380a3d1c0a1013a152c19b87a29c070ce433086da9bf716c40ec465587ee19526fac3150bce1b026edc26701891f060d985990f8206726e9c4d50992199a6e5c4d5020937162fa857e828f051c0754dad83e6393c6fa81d89b4f13543414d7b88060de26bcc04903d20cbc0f54d358c22347c19e85fe9a3f18443014d1b80f601dc12f80c29a0703c407682c51a9134062dc840519f718442f647f3966211c459541c18fe6070267bc7f31bf52eb63f98e1a97571fcc6d64ba18fe6369a48bc7f3122d15ce3f98d7886c31fcc2b942f78fe60d8217ac2f5069a0bda5cdc3df08220f6259eca5b124d238e08888e291fb14f41958d7a91f723a448d810f1281231e46388fd022e23ea58ac5c905da07aa586c5891b792ba60d9819a8ba734ec67981db0ba61a4256ac4a1053e1cc2548c58b03352a2e16d8cf49513188c2bd4a658b921faa52dc94f021e23d251fc5850f6528ee2c2872e8deb1bd43d04a39802606b2517c7a50f5d281e023814100f527a62c183848d8b0e6436249059216241407b88b6922b1a1c48a49e180ae07aa4efc05703d9277620b879c93a3004c1c949bf8402063a4dec3651ac926e63d387ae936f0b6c0ee49b1801a00fa4d5c1bd031d26a668a8ddc932f16dc4cb47c19a661f024ccc2ed1bad265e5d683ca932b16e42bf49738fe21cf24b7c61f08e211b24b0c00d072524e62df8209009207a23afc7f70ebd20163b283728ff3346c39f47eb80a60bb40f647e387a213da10ec58104391f862db87208fbb1ec43d685988f4701340b9479d9a6a0f2a3c5c00f19f51bc60de800b03551bbe52d819a8dcb0e6437246e79b1a0e12372cdd307091b162c18cf68cb316e42ff46558b7a0f620a7c14f02a60c3c077465386260862319c013035d17463db87b28b271bbc3ba44d982d2090405143a3844a0e8a24fc59f0c910ade0f7819304f60f7c2e982ad9b3e11bc31c429b8286049a111c44d1ae507c605981d083830c3412a836082730a6c2e0813903e217341e381d304fa088c156849f038206fc15b449f97ba261c3d9857b082233cc3b681d903de063c0e689e9100a0e5c1cd839117c10ab62e082ad037e359c71942ad8b8217341e381d3055a070415bc7f9056e399a156ce3317ba394c24f422384fa170409c8223055a15ec3b684d9037a35fc2c985d1130e399450489a9082e09143c545d18af61db42c9873b190226a44d58417048a2aaa2c9c96f194d13662bd876d17d62f741f18d7f1b6a2f82156c13903e2161c2c08ca7191a0d941f18def03b207cc5348007008e0ab2111c27d03e2136411144eb8d421a6c28c8e4689b304e40f885870b022c5465381ad0356090c70a89bf137a323424f81ef031a0aec1b0828b092b1254631449f87c637bc0ec449581962be21c1c5c10486356210ec66f0b3104e60f8821d0272161c1d14139843a07c409c83830b0e1ecc2bd8cf30eda07640f7818f037e073406c89e51c862f2a1c1c5c10932161c3d9857b19e61dfc3db873b0f1e035c0ec87eb070607bc20885d1031e1b946ee81bf038e135c06c899914862dbc72d8e50892707bc6e2818e87c319bc31a43a38f661ec46798ce703b207bc680818e843b087414dc1f105350e7672f826506f20b462298d7285370a6c0d885890e5d0a6e2c48223831e07bc49c421d8b8217341e381d302720874111829b05a10ade12181ad056e1fe40df857f000a06440c78d51061a35dc1b0856b0ae206140c4840700ed0a6e111864d053606fc12181ad03220aec154429b8de2258210ec139043a0e7414d43a188e2) (q (ReplayFast.packedGroup 6 0x19fc3648a5b0c9a24fc28984bf11f90c960c388c5030a23740c1890d02f218bc31f863d128e296c28684bd0ebd094607c88630306243405481850dba1b7c4af87350222296a0dbc0f9064a0a841288187118a061446e81891156060c48680a90ade0d740bc834b0eb21d6c38e87f70e660d7c49780190eaa251c1a986830b1a06da1afc0f9064a0a841288189115602a4781835f088e252a192c863030624340c2832b064a1cd408c893c8543061407c88dd030624341ac856b05fe0c1449d82a114b50d7e0c388c5030a23740c488ab030624342b7817906961d6438e87f7022624fc3648353128e143425e80e10ec2056c07e41138e3a1c4c25f811286a718bc31d8a5b0a261ab2128c18911560944129892f1e06252a1a3c56f03060ad415988f9120618fc36441178ade0d740c1880b10021b1c326867f0c5e18ec08b43458aca0d4c32d8efa85a7060c41f818506360c8448381190e690a8631e86c2823b060c087818911460bec2b7835d1b561a047228f07124e163431786ad0ffa1f3425841198aca0d4c32e8efa822f1ab4493411380361114080812f015d03e608980f882231a4c2bf40f98306061407bc119119502a62b2818506a61a1448986db023a197432d80a902220b7445d80f7021e23bc46b80f9130103de0c18907124203dc4c041118306061c2b583590d0a1b040c48179030a15c41af890d1156253c46e88c5129224f436f8513060a03e425c853705620c944c786a5132219dc6b9894b04a6111c3b040a98d0a15941a986db0c9a15ac1ac86c1030605e40c384dd09ce138408b83450fa61b7c0548111068e241448584b90f421e5c25140a98dbe060c0c48179030a232444c88d511b603cc15883250972128c4c7879b0f2a1aac38f87570eba02a407f41178306061408b411d922615ac1ac86850d82060c0c282a105a6045e08e81170d162332169c6850aca0d4c36d864d031206143ef82d30ce60d1c0888899088e10f446f85f711b119ce1a284c1057215ac1ac86850d821f4c36f84e109ba06240bc81850ae20d7c37a86f90b1a1f9c6b986730d4e1d8435481111132094c46f46a98312060c44f8253121d0b4e2b583590d0a1b043e983450aca0d4c36d864d0d520b4a3efc183030a244408888e08fa7060c0c288e28d5306240c2834702220c9c44c88d3088e17e446f43478312060c44f8447087a243c2fb8908868b060c0c281871162044445b42d3868a0d0c1a384e109ba060c0bc81850ae20d7c26086f50df216343f387d11ae619cc352860b121e044446f42a18d0a15941a989130db619342b583590d8206240c181790ae20d7c0c382a11ae61f4c169890d1156253c462894d12961b7c18282b90982094c22386a90e2a1c7c6ec815d02b21d4e47b812f01f90b4e0c4818302f20b4c16b88bb021e249449388a30ea6248a3e9c18902f206140c388dd11ea23cc44d88b311e20b4c16b87538dbe0ae42608253088e3764354c7e90fa619cc352860a85431a142b2835312261b6c326856b06b21b040c181850b1a3c1416e82d305ae1aa4150866191e6043c49242a1917619340c48179030a1b8415c84c10cea1f7c3f287e90ea61f346ec899f0dea3c24087853b0a6e056c44d88eb11de0a8412585fd0cc22342784c1890306228c258824b124617e4480499f8312060c4cf810f114612c421e89230bee24724cfc189030a226c258843d11e217dc47546a985be15ac1ac86850d82060c0c28f07105a23d43548d47133d3c1e0878513124d22ee0c18185030e22ec08788b28deb1b8415c84c10dea19d2782c189030605e40c28187121a22ac4a788dd118a253436f85130572130433a87e50fce1f34258894b0bee251429d843d0df13c0e2b8835f0b3635ca489c183030a1cd42b583590d0a1b047808913030624340c2810d11b93c060c181850d1a1a2459e49138306061434388e391c6244a6f6c58b0339268628b8dec92ff268406c80d312fd26864c480d113413bfe29f84aa94170e645054109858a039c26781089dfb17143014efb9a821b6a744c5cb1d113be6163863f0d053bde12f80c49deb133c2434ef387ee0f6a778c5c5047e07b2777c39517560e42776c5bb0d413bae0f983e91a2d190610a80a1080617b432085ee92c30eb44b0423b88de03c2115c23b04560bda1ebc5bf1d590f461ea83d107ae3ae273bc32d032639dc0c84ee9875235d2773c5c307b93b961d585a49dc71b342ff409b8312060c008842901353b8633b86449dbf1a9430e85d18ba2176a68bcddd0b6e345a76ec3050d593b6e15f81ac8a370b0c15d81ac814308540c9409f813e000405041558246146c0aa4ed9875e00341c84d0f87ca343a258c253088e1832257c4b10ac212ba76bc36506ce112c21b4ed5857a095c0d081d09da715440bb4ed18996130c1c94e6b8426083417b4ba18416084417b438b80a210a41ec437b86ca0e2c5d083790a3a0dea701c3950c0618142e08e028c3318647358d729be7003c6f9437d86fa191a767c5c3085a0f621e0c1bf1d960f0405f84590b493b360df8ecb031e0f0410585a508b2030a765c1bd0016399c0c889ab1d9306b419a82bb038105d619f855102e93b1e0fd8ec6846b07ac0f681ff03f608d417b41e1837e00040c781e11ccd3b1e0ff81bf03be06a4196819105760bda6bcc2011af1) (ReplayFast.packedGroup 6 0x145428e83da8bf729d40688a8e8bcf0e6416a45d3899203ba2e7c3731b1a0d622ceca7f01a22a6a2b8c66d1c3515be0698a76891b00341d78392891712342b3848a8ad72a740688a808acb2a0c0688aa08abb034c53e455787c6155c2328d228ab711841b94445893611122abc5af0a770f8c6df44fd9cc61da227dc48f05261386336866889bb034c53c44bf81ae2a1a25ec0d301b229e208ec205023912e65d583dc8963352408384c9071d12b60fe822d03d1128e2db83a2888f16c42e944458b06282a221c17b11f904e62d78138887b16bc4c34135859e04d21e0c3c103123b3220cc5850f810fbe02b89e087c30cbc75543d7874e39f21e5ce790c650f1675c83d886ef186c1f0405d80ba33da1afc5af0b9d0d763708710827f0c1409f40ad84a602b208bc587022d0d662c38e6e836f16fc0db41138c7a044a086c2cb021902a626080a886a7144c76e43478b7a3bca1a2c4851ae90d0e2e08ee2864f080c1eb431f8b72347a11bc2371d290c7629f84ac863716e469a42078b92081a181c04f1ca50bfe0f98dfa85f708e474142d78b6e0f2a16ac58b070d04f62e5813c85a7133477c409b80a2026a159c33f1da50ac672d8eca854313443644251859a369a127c3631d81093622d8dda83f3014c58a41f7859a372a0c3c5231be9060e2e589de82f334fc2cc415b874a0dca0acc2c9020904f602b83da82670c5428f86c0823f18442d1411d8b923a0208dc35106b60a9a056c447015a1eac0ad411989fa157c27d411789420e1a089c311058e1afc2b38682821f0954124410d899a1ba207fc215031d03e6126860c81ef095c19a81a1049102be00688c281530ae433a405d82b2017408f805d02b204540ac805d0306061408d88c880bb061402e88dd02b2060c07b405d82b202a42e68183021a22ec0878117023203e41a182d705a6061c260805d04a23c1c18f87fb0e3202bc06780fe815f0564086810f0306062445188bb022e046407c83430152173416b805d1e0e094418f87ff022624643fe87cd063a240418d8907002e006447c8ed50b1a16746c582fe80bb056408688bb021e045c08c80f905a6061c2608183030a0c8439a831d12020c6c48382d50312228c17d80a90b9a05e42fc82ff088e017446385e71236017c28880af0fa21c4c3c386f9015a0fbc20c85fd123902be0c481831146111c0ad405d888e01740fb87470e861c4c3e580af0c1e005c00c858d1daa23e208cc18903060564086810f114602a40c286e30dbe0bfc49385e10bc6246c03e805f12b9045e0c4818302b2043408788a304a60bfc0548185049e231c2ee883f0afd03e60c18159021a043c41f82fb117605e40c283590ad603e42ab855b097212f426084bf1242247c0c38919068a0d1c39a8dd9022e1a14780863b0d7d03e60c18159021a043c41f88bb015217340c280f905620ae41598907030e240c08c8735026609447838f01063e1ffc3fa874f027a14d4490865f0542047417f413d8312060c0ac810d021e228c0bc86f9088e1b1c17f864d054104ce05483590ad618f477686be81f306240c18159021a043c45182fb117602a42e6856f02f206142b886eb1bb21d641a587450f9a200438e8113123204f419380f90ec23c1c28881330a1a23ec080891f0bc2005c1bb82ff078a163418140f982b2043408781830312228c17d80a90b9a155430582ff03f2094435780f90bee17e46d9891c83f306240c18159021a043c45182fb015217340c285e3118e01740fc432782f2043417d8759027a1bac3e686f70312060c0ac810f114602a42e68185015a017402f88c711f617940ad82fe827b06240c18159021a043c45182fb015217340c28443088e23ec17f85e10bca0944463805d02790c9628986b0821b05640c1810d12190c0e129844713750bfe0c1818511e2043c49142a18ade0d7434086110151061e0ac8187129909460ac8183030a2cf20dbc20303cd061e0c181850cc1060636686a082b3060c0c2812702b105860278ef082bf16e4308860082bb10b4773415b84a6182a054c183030a049c054815992f603444c94137839a063a09ac13512aa1a344ac413592861a1c3448940826319dc2d1412f89c6348a088c5ad1dbd03e607c868b0d1224a207cc915121902a607c811f015103e60548183030a03e408a88c881f3046c054c183030a03e44868111129602a419583270e6a17e449b40a9830a03e446e8183121a218c088894b025e296c1828513030e23140db894d09820ae41288189115602a40bc81310e6a14f40c0880910161be46ec843d049625142fd8936826306244558183121a05e42fc85f7126e2514125853b087a1d82097c3590ad635043604111830e03e446281b7129a130415c8251030a23740c488ab030624340bc83590ad6094c223812f14b61b04088813705fe0c0c0988135127624cc3878019031624ba088c863030624340c2832b02221cd209bc159088e094c3b0834b026604dc389871d11ee055c07e415984a60562097c25309820ae4182812f02b305840af815b06961c4c38e8752825f0c14289844704a6130415c87610aba05740ac871511ee04bc38841b784a203e44318187118a061446e81891156060c48680a90ade0d740bc83590ad60a840db82b505620acc497893d12763c0c08c894b0e6a111c29e83250d86)))) (q (q (ReplayFast.packedGroup 6 0x2e9e1658ba584ba074238dc0090e3527064bc81af06760bda4dac3e51a1126be0c88309032525e60d68257035d200e2678ba4818b098c06246db8316192a356c9951ae514e618886be84a714e436e82531ad90a0633486da84d30abc13482808d1314d434486c710061ab24bbc379091124be4bb8ba7125e32724bbc977195e13a45d4497789ca138c5d7497586ce364a41dc381083520de41d8006906b20dc0034477906a001a23ac06f1b5d116e0d582a684cf116c133447388e626bc4bb8477138111ce239897508ea26d2239c47108e625e24cdc1fb038b07140c7465384ba194a4bec99b01a225f2364c2bb0d912f9e2dc86131c811f6e1178e128b231f6c67387730b1618b424c82990b220d62468c8d103b103ee37f876d004e0dcc07d846f01dd054e07580ef0a42054a5efc3b10b492e960738104880b08f42024b9d973a2e9427284e719152e9664a84e9190d2e765d28b9f09c62e725bac0570b9608d2485c90b17e62ddc2748be69217242c27384e316e9242e4858b7c97bb16fc75a4ae180ae172c0f447ef80a61fbc09143a187422f745ef847515c10e8668583a115c9342e23b847317dd17e60dc85f88fff02643ff809c8aa315440b9426784ce03022fcc1fb031d068e33b81a7034619942fc81309a030cd412d82f699ef06fc0c8408f80ee113c0478d1a8a3f184418ac5ed0bd20c5428f86be8d1b17043464ccf83161692642ce190c9130d61f283cc97d3115c2f44bab86620bc259ec4e30b661a3a58ac2f116130cc40924ac7828204921c3c583070d2ae66ba837909863a42547c1230a8a04a2541cbc101a22c22540c3f906f129ee147819094ef05040c441e5809a0792372c5830dc929d62d88dac88871b7422148cb8092232a470c36711c11bc600586f0827f1b7c09f49118b0a37223e5c5b1122110c600884308b8f18b43e540f9887603e2256c04909590f7602a85c6860701541ee4237846e003c1814a739a9203ba538c1410245296e27a87d8946b0d9c6ce4a0b86ca344a4f0c2390355277e2db85b1194126ee7628600935b16ec6b3499f84ba0c5410c49938ac213e234cc6b30d3126461018776830b01240c2498f88220c7a475c04911d5261e1b28dc692f735242b3815292d307340c84429800623d204dc0510852004404d495f86ce26b24aec6b31ad1256630885a09197172447545c78b8e232a1eec5c707b9252e10181f8928f130c33449438322064c0dd8ba092830a9412081ae9277138c1f18d16926f170c2bf46918b5a1a42499c5b90bdd24be2738ca492531acc2f44927842a1dda492c2630185248e30885a492431914750891c923f1acc325491d899a1a0248dc5b904063a1a48cc2151a01245648a8c1d0b6630ba48ac5b50b6e331a489c911134e30d2488c5b50b6e333a487c2dd18691e563ca84a4921713945f4490987ca28d246fc8df0c52189461b480b8b5e387a04dc39101360e5237dc1ff1c2d1bc672d86f0879708e42e283ca89731bec405438b8cee192204dc09b085212e41c546ef851e1bbc3bb490784021dda477c28f0eee07bc2ed86a30c9506160c288ee8ddf06440f781b10ddd24161008192920719dc33149018b9207b247ec677032623ee32481338266191247ccc2f0c562ff20f2c2f704560b9c0f246f19d2e1bc40de89ab035a064412a83350a360bda47bc1911d1e0a4247ace67037e0644764818e91e72a9430e8aa091e3146c0e048ef8b8a35e2475cd79030b08040c248e3851a064a306c5c30c1923862e3857e91bf30b43118c2e91b707bc3bb48d998d2186c63348d79546188c55248d58b5e342a469c62518bd234669c85d8919b090c1528632886312a42188394919713d41ed48c98c523152463c3150d3522ee2d88bfa916f189409c48b3866a0922458c2dd183522ae253839291472c2c6f98a78913f13e435042c185821a0a44dc4171baa1f1a111c26104451e4e17481ec8e9318241a142298e9208a223cc79308f11f462c187d0913307cc3e94801990a019a3ffc54f02e51ff62088db88fa31f443d747ef862607aa3f4c2451c091f9e3f786908fcb09846b947df87da36d23e9c5b103b51f466828db48f9b086c0cd47cb8c4218ac67047c18c422f421eec4f507b91b9e1cd86e68f57318c3158cd68f37303c5d282d9188d1e5e0d782bd03551e1e05880748ec30724142818c8ebf18b430f8c6e8eb7160c5e946e78dce39ea3acc62d0c4a31123abc39b07091d5654d862b15891d4e314862d15491d1e30f862d154116562c1859482b3056401f47338e6600ea3a2c39b1b1d1d0e24d83888e6b08e40d7473382060414269803e8e3f157c2b384aa8e3b0e5c2088e9a8e330e5c24789d08e2b050407647138ad2147468d47118666181a0c4c0751c3a01ea0adc76502b506160c2818900e91ba6187830d0dd20d5c187830d018601d2387c23103511a463528690880b08b417b4149880a052403d46f7854a090c0d746f5880e346a375c33d0cc91ba603d845500e91b2619682f68d5f0e6c72146ab865a0cbc31946a98b5e0e6c4b446a789d2348a349c32f035d1a3636686988ceb0cec0bb467384b2030a08ec0490239198606880cb14e118fe31f8ab90b022ad231fc5870b062b1a10bc217041e0bda31dc0cd14e5183e0688a7e8c1b109c1ee8eef07b1182e53d8ab28bfb) (q (ReplayFast.packedGroup 6 0x29fc3938b5b084e17146ea4427836607bc1008a33014e109c5a0874d0fda04443828b5f19ce1f34532474d87be0fa46e48b4c8e4f2c4c4ea81b30b1a241c1478777032228cc0f781fb014e074416480ef090a2d04213c3a507da382a04dc0d101b2026c5a6874d01a20364735872707962c4c1b28e070c560b6c2138d83094629fa213c011001a29fc4ea82251d2d026e06880d91cd61c9c1e58b131c0e01542e18427013618341818a7f001a2d7c11289d505b63a5e0d986ed0e811c9e2db85b5169a2d7c2138302879703640688e071cd6004c765863304360f2c591872704e609d474b8cf487970f2c7354ecb81a2036473582930e4e0f2c591472781a203640098e6b0e4e3a5e2db8b4d00aa1832393c0d101b2381c74b872705b61d3274bc0d901a218ac3a6cd670b822d7a393c7b91b121d340f7872704f1381e73580d901a215d42c285831d2e2c4c5a283cb06ca3b2c5918d2f1a8229fc5198b5f05b60d946b389950b862d645a683e903e6076c39f8def0e1234545a087ed1c0e2752767c2f70516050c6a64ecd814e0fa453a4ecb86ca360a74dc3791aea1124645437b9d362744224837a951718ac5454dbf87da36fa136c62104d93b2606a8ec781a22c125b0c58716c124261f189089ce7049473981289d8b011c0a087d9141639cc0924ce58c561884672441985321062659c58519653b062d881f31b113afe07d857a9d7b105c3724eb985da058275ac5af07c61f42758c3e313b93abe18183dd08220f7c3724b9b8e761db41c28b9b06e13ab602a84f51d61111e16d844696eb2dd45af4eab9b6a0dc45a283a5130e275274bc5830b0a2d140098b129d270364748c0d116993a1e65a858119793a0e05a807684db1a94348826d0c713a0606880d9168126e64dc86369cfb03640688e798c422d6a580c0d501a22c020a7c14f01d936362c3857a870f0e643ef8d8d070d39de26480ec810b02140124e6f8282023a735c0d101aa398e06c8b049cb7032c06c8e5381a22b5a4a9c3e9022123b619f85509077099415e82f685e70c1c19682f28f1309942cd86ac88771b342e08600883710e441d40f9887603e43c4841a91d30cb418448e78c5218b45cc46f98c3e18b4500450d8b4a168412b84bb85960bda192c3050649110636e84411af911ee25d836b08f5141e0be85070df10ed61da8d74806b00d408345018a1a23b4473850111d123b6281850911d9143628685110a0e254a26ac123024e015427b42cd859a13546a440318062041a6d9c4551b65391626a82cd0cfd20ee299883a92cf196c4b34e438c960a8270fc68303a209743bb4e1d860e0cbc17b412f8c5204ba70cc62909c634726d1c0d901ae2e323d1c4330f46368a674c0131c0606ba478c013035628e40c8818f0cb30cd447843cb80a60f2a32ac6110cb10d1e32a8347122e35e25bac5cb09ea3aba4f2c5f905ee0b9c5ba463183e60d7c34581da8a0b170c1fc83c488bb161c312895706b1113e0cf8ce91a7d05fe22780c481c714140bf80e30c6211721cac4a90729272e4f280cb139527d64fa839913ed2fbe5f789f513ee0e644fe4bef9d262bde1cf83a518712bbe57b80d915dd15262a385490c0d2c6e5878b1b09322c4a5a4c0d116912efe6458d74883f107c1b04bb581b23012056c2250159233e06c8c9c8277233c09d4bb184c2180a520c0d917d922d645c8bd08f4322d45f747259c2229a2295cc4107ca316a25ac4b514b20b6452044b585be0b6c51b434b86961c9409d447997622ed42718bbe88bb14ac22e84b508f21e82081c2c50205384e1cd88048617049418582f0984b256476b831e8fdf0b843f743ef9256080c37d81c907dd149e293831702a106062e08180936311244d3c3b106f101a60068365026e073403483af875e26c2489c3550586054a3e5c7cb134e244c2d78c249bf703645bf4d3197720b6c5c749818b1634c4548486590ca15fa478c98111e110164c084049573260455c4c8b9302322a680c9811a01342e4c08d0a96eb26045ba46c993021b224d7c981135d27064c089c08853260421449439302250a47ac98111e90f2e4c083ca83cb26040f2460d9302183210bc981042d2e864c08ba0846b260411a4df5930239aa193c981064d08ae4c0822a87a326041e84ddb930239da1bdc98106f50f064c083c09bb3260476343ef93020fba184c981061137564c08eac87c326041f04dcb93023afa6e4c9811d790f5e4c083d6878b26041e241c1930207025d6c9811759245e4c089169b0326046c0436193020d8217bc98105ed371e2388d089b730e9c1f8837882bb01440ae4db380e23bda6d8c18f06f217942d24daf841a09940c74dad8b5e1c826d5c6cd0c0d369e2d6857a8e87255c3a14d9d8c3a1a426c9c0511d9d164e0f785929b1f170c1ec4d8b84723aca6a3c3651a8d0dbe1cd836e9257080c0c747d58b5e1f520cec589033922f62e28de2914b24ac452801b1179262e4c58740913716dc44d4d7987ee0de26b6c3ab1ae935a62c08db09aab06fc0d44d3f8b6e076220cc66f083134d61ef8d1693471cac4c5cce90539007600f801d112926064c580d901a626024c5c98b01a2268a3fcc7f903b1347e02b8367000e065400a471b86ce1c6a0ebc27303ad228645480871141344e1b28d549a17322c2008ee906c1322e23e848106c1) (ReplayFast.packedGroup 6 0x1dbc33e453580060cb434941138226064c284c2610bc635ca25cc005151d0b4e59980cf1721059e19b812a82271ab418882c702260b4c31e8d5b04a21a0c2b384c709a2391c2f085e3031e058e25985610ace193434283650afa0d9c13282f70d9a350c18c8335065a0cdc30386a10cde13e44bf807f0216058c0b3888b0a6e21020b3c5590aaa110c29a883c82c7000c00284b90a12059c43e8837110a058c40e450980060014434883510da058c40c41678a120d8c21f836b0d8e222c420882101ea26140b346c78dba35f225cc871103620e443b816381ea1b1c25c81629adf10ac75d447b887e142423d4d5b858e18f433e4cdf969a2cfe0688c568f132cfc0688c3a8d5b350408986ad0f1209840c646c786561b1a5d3c5630ada12aa5bac3f106c12d1606c89f0964318a43d746998b761a62544c58715112b5e147877714f62e9c3244acf88e236424bcc979035e146c70e4ab1828203aa557c9cd01a227b2554c6d10d352a0625389d093630e4c1c889b108ad28ae1f88c8a87b339bc1ec49e58b663862282c04b0a09107e217841e93bb14741b049a3837e29ea459c521090d0d0e747821884b717041a1860704b622ca4c4c6d5054a1dba4a5c18b0351251e30e8da69283003c4a049078b821b346a181a70c0d23be19683370245239670e833b0245236e06c89fc916f090c7028339035d1f9e14582f68fbb06ec15181a88f9b16bc758479187320d62293c07d0bde1e4429347a3808a38a23bcc1c7031d1d36154834d05211b2660580d316411a9e6fd8b848d232ab45588aa9116e2aaa347c0d3019a2b3a338c0d70192033c56b466f8ada35ba32cc3070d9114e62a0844906c1136e0fd82f706660cf40f6448d89a219fa22bc5471571109e2468e0111ca3b64261851d0a8e26c41b04413885215fa1fbc4cd128d0d5e1a6835704910fbe30d8d8c87b7060448543bf8b5a18743f3437794562abc1d585471d350da61f68e7a862b160430d866f0fb9093621987a3049a380a138c5b30d4d09b637d81910326097417b4085810a066a129c1a70cb1075e2be81d683eb014c0f4c5bf040624ac0ebc1eb03d2064c75282571c3902e614c89108137189c3108cde80c7101453240279c0e39ac2c680cb01b2034456b809b168a02e44ea839f03ae2d041388027169a25d413683df07f20fdc1f883f514662d640318b5f060610441c287730f62109c591842d07de0052031c055131216b42bd87af0f661cec38487c30f4e34ec4f484111dce135c2788c8b06c235d426988ef01de03b45ad827b025a1a94088869100c617541bb86350d1e07d4190867104a509b673580d901a2009c5a6805503ae2d042e183c4804f036406881d716820d8c6a080d101b216340658ad7013602e40eb8b4104e22d144ea839f004e0f7c6cf848516b60de423e83c308ae11bc7038b5f0b6615ec3d787b30e761e9c69d89e9079209b45ac85b90629009e2c68e6b019603640688ad7013602e40eb8b4104e20d8c5a289d5073e381c1b48b5f0b6627743ce8a7f082610546c1800f162606cc013435d85920742013c5b30af61ebc69186ff0f4a136c013835d0b310da606c80d103ae09f45a042719cfa0a3c24283451b3e321422883c283af0364068809b168a02e44ea839f01962b5c735858d06d20efc0eb83db169a14e45af874d04e218845ad8d41051e21323a6ceb50fa22d642db894b164514e631585b30fa10f6e0eb80d901a2026c5a28e6b12ea3abc5af862b0fa216d42d68b23064e2d620ebc0cb01b2034456b809b168a39ac1ef81d70eee064c5038a3307ca0fb45a68b591d5e16f42f785390a3201541ed41d787be02e406580d901a22b5c04d8b451c0e39ac0f781d7169a25d47578b5f0c56364c00a83ef16460b6c2da8d8887df354c37d89e483af0f941f18a33042a2d6205cc0cb01b2034456b8e6b03ae29fc02680090e36001c5a68363168202e41ef83e507c628cc5ac8215140d02e606c80d101962b5c0eb8a7f0e362d3404d8b451cd6013400480070afa0d8c5a080b9164616dc75587d10ed209dc3108cf316b6236c0ed40b98012163437d899b11d628cc1f286e5082208fc382809d0c06080c05c41d7819603640688ad701362d147038e6b03ae104420b8b4d06ce01544ba83030b86258c5af83d9162618ac1ef874d16460fbc6ea8b5903de16b408887d10f5e2d6c5a087c3090a23ba3a6c62b1c0e16d416d8cee83af01fc06580d901a22b5c04d8b451c0e39ac0eb89e9072e0e645a08379068a0f7c73e874d16461f845a6805515020d1c3bc8a3303e62d623bcc36300fe036406889631626128c5a68a81068e28cc5ac8ec10b6209cc4d1474d96b60f7c1b180530df6001c1938b591ab636b45a68dcb03de04445ba41d7819603640688ad71c0e39ac3bc8d3303ae07bc0c789ab032606c4589828b03360894591872780a61c120ebc0d901a2381c3938b2303ae1bc458941d78ef234cc3ba8cf3053a08940eb47278ee23414381873b019603640688ad701362d147038e6b00a61bec0c28a330e0a080c5ac87df16820d8c3a6800700ce04b40178e7d1b4e36b45af8ead16991c1675284051d65109e2d885b716b22d341ee8eaf07ee2d021e5c34707ee364a04dc0d101b2032c56b809b16460f2c5898e6b00a6261c4ea83651c0e001c193801116b2))) (q (ReplayFast.packedGroup 6 0x35a22aac2bb0e990936008824c89b707fc26d45518b6a2a2a29ec2cb1c3d04be2d9812e8a732bdc4fa453780223612047c001011d147e2dc851e82770c1409d43d785760f5a0ebc00503ad14be1b389368a0f18a459e40c18182141a02fc59b00bd14a63138ce4813718b404d4521864e28d2287c28f1bb5142e00787da88670af4474428388660a0a283c5170a7112b62e284ac834706b40d181a88a070a3435d8ee0806f116401b89248a030c9c00344ff85ee2e843bc44d18cd6199438f8ba70a96130e26383608973161457440af801202ba259c4c31ced129e05383ed14e91276226860689371b343b7447b8986174a23bc5b70ff111d62538360857310b418140a9857202a2204cabb155a0f9451443538a66102209dc3530a2604ea239cb1b08e62f9424d8bf088e712742508be0887f2cdc14c8b668873035457e429f853e31ea212c0d9163d10765fe80d716fd102625b838108721e543ae43bb9262229c00d88be86570cf4197869a842f112429c8d810d31083e19781c083ef236c50940e181c2265207ec0fd01a2033c3478b8e829b033456d40fd8ce2398c57f40e1923e03f418686b30c860b1c2dd836706ca0d8c10b8425029a07dc070848f0656098410785e908ea0ccc34686808667159c2b6840886570b1c17b865906661a6433586810ace264a0fbc5bb0d3e1a6c2a184f90ace1b34340414d865611445f440e18d66247c32182c701fa085c1b3830d0b76038419882f704c217a42a8841c81c31acc48f8643058e03f410b830d0b7611cc10a8477029a17a413082f7066607dc35986430c5e0eec21f887d1056038440f4477858e08541b1836708ea1a641998df488eb145c27c8563081111ce147891e8887131c77f443f907a21c4444887d10d2222c0bd853d0dbe11ea212c6110d66247c32182c701fa0d8c1b385bb0bd21b6c6fa80ff0b4a1144204851713420ccc34c4217923e03f418686b30c860b1c2dd84250bd210fc10b818b000a29ec6fa80ff1d520ccc19f8122842f0d8c1b385bb0d661a6c34c82eb0a2e085c204443f8d6616ec321891f058e03f41868425087e1a6c1758df4887f16ec2f48451089215b4163843f0382180a21fc2c70d9e333c34044258b761acc1308bad15520bda20ec5bb0d661a6c34c85170a8a048427c43e1851a0bda1ebc307065a340441d845a87770d9425784c71dfe196c34c40fd9ac21acc321891f058e063c002895d0b761acc2f5826503ae0a3417b86d10d361a645d680fc865713441dd432581b22cba17cc763112e224c043889485df035c57f40fd85de03f4197872881fb145c2a082f8815302a426089b301f9039e7368a8880870ee47008969039a039c0214321854a0a8c17b405180a20044306431980860c4e16288028613032c58543019bae0f8449c42fd951a2c4a157c2e905ed0a863ea83e9014e1dec3818e4e850700441c842698ac6170c6b742518012011405887fe84770894376872a833b004c0d5413185520bdc130813082e707341dc8db082cf05046b84165853206720b1c3ab0b4213346b64151884a10746458e9b07ae367a09fc541024d044e1d589b0821b293c072c0d31459038e3818d0500ce0dd4096823a818315842b387e280bf09946b9899504ca35cc2dc82cb02260d9c0c985e500be192c128867d0d060a840b285670ac212cc2638537018213dc27c816301bf0b9434d40c181de0014060831302a215cc0b382f681831934077864b06c600142e6850102e6030423980df111621b4448885510ee223c41086df087e038a06fc003000a0abc06f86cb0d8e201c3fb80e50a1621ac21f887481cb213421f884e81bf0c64190832b061211da060c003000a219c4378883110a21fc41b843f0d0e110a02fc2651ae6064c2f2836306ca0b2c0898609099a38c4086868101ca017c27f855f090614540b282690596001434081730cbe193431780030b9a07dc1418319018a0cb40e8803d0182037c36e82af0d96201c40487f705fa208c418882b027e209217ec325111221ac43a888d087e12dc28342af8a5e14f441f40df90aa20cc06f882085070b2c6fa4173866e0c24094817284d309946b9819305961334340816500be0d9438f866a82cb0b2c36a8df4818b000c37b40c185961a04346864d0c5e0d9400282cb036208545ee8df501820c6436a82470e521044049812505ea0d0432f8aef018a21444468863111e221c09fc3010d1103161b18367173a38cc57c80d715b9017e1658265032635cc2f284cd06ca0d8c718868101ca0434317811306c225dc06d80eb00be00cc05080c480bf17942dc85cd059611d410986d30a5219342dc85cd04ca0bdc18c81651a020cec197866b0d3612e429f8503027e216c40a885310620abc02f8511050504fe2878269101a209402f813e84d30bf435887f50ff61d3c3a886cb10aa09a442e4503909e21d441c887310be369442b416586321b4c294864d0b72173473887290a8e1504335832d12fe140c43a8811108e20e4439885f01020592281c521104620b4418882b1066209418085030d11148621f85110a42017c09f8889112212dc3634521902a20344098817060a1a2223ac865104e155402f880e81cb000c189852105ee0d844bb80e502da11d401e86f703a105b60018005086a05b412380a28aab209c09f886a8a6f) (q (ReplayFast.packedGroup 6 0x27d674988e884e7225c45489dc833f162c3d88cf519ce09cc0cf49dd912e26e657880c7166111a63d88d1d0ee611a41c444898a3a12224d9cbfb11b3036460e409b813623624d8c36319f926863128c048c1f036430749938c4230aa4c3c0d101b226160138b56930303445ae497f859619924bbc053130d25ce0688b4092c3036471d495b81a22d5a4a1c0d9114d24de0688b4e9263189c616415582aa04aa491c2ed14ca1f6432f84f30ce9247e6bf8c4a918f0f8c7158dc28303170436688c7030118ee31d8a9a921f034c59a44dd89ba2a6a2fec5fd0c4a255a474c8e518ad239e49181b1130123960698b2e91b7033c06a8b2e893b1704366849d08751e4e33b89031b761992361c4050f260bda0c0c6cd0b82060428cc69b0a321b0a468c6250c3e31ea460c61f18a1073e0e78994892f16bc24b438d80060e3245fc61f14a922ce312862d154522c606c89f8915703ac45980ee9153032c72948a781a22c8a452c3dd1d5a01cc0fc489781b2033444ac0d315a5109606984249127034c58f48918366190a447c5b103e6195a446c621158115c62b88598815b187c6214025815a0092445c3671ac1203e06b880e9113162465948858c4a18b4629484d81aa2132441c48501c10a763138299053908b6473822c86ef004c1bb487f880630823f4c00f0fd121de20b875690eb0f7c0b047d38fa621ce4b98d9c8ffb339c3b986cd0b8237b454882930436350c3fe860690db10446a5486b8806367a433c0c701962bfa432c4e30701143630f83818af61db43c78dcf1a3a0e044b7422d977218ac5c742078c3e18b45ca41cf800a081c00185bb1ace1b34308865502be08fc11e822d0cde14340e7838c8a7716bc238861f0a75039e312849901ce299c236485d836636f20b1cee51b2a058c71a485186c626521c8c00d072120562718dc288bb16cc2c3849915121e3c22e846d06d604ba3fcc2db1b11125e1f184968d1721445cc45d19b8617443458d888f9b2054406477585322c32357ca8713b633fc51b46418b7219021bdc37b06f10ebe1478345020e18f21bec28f0eee12141be43ad83de05821c9c73b09321aba01cc28f068a00e431e42ad82221a941ef82ac84cf0a3c242838b15ad08761d6800d072639242548ab8811312641cf85951c460872034c1cd1db201a472683af0112099a3b8c3551a991ab624c86ac89fb13f45c64041808239142d344fd81a22c0a233c2851d41117e2c183990f990ece20887f886db16bc3da42d5876e0eca0acc57902b20b5422f846709fa0db20acc7710eea34143bf836d08c6377201ec1590079216e226805e90ab11244ee453f85320a5c5a944b781b22aca20dc4b70835130e29f84c286170c2c0954799860e0bc2349c58b0a670b6c34944a5979a0344587441b8a660e0420d879909491a4e315869290a71134300485181b22ee2426c0d717f920464088b8e908f138c2748b8e9083033c59d42d990820b644878b8685b30b6c16c8bbc9083300463c82df172520ee23889b8907308540b042c18cc60b0433548379cbe0de209ece89122e04f2339c4550ce51b060c386c10622064a41ac83517f222c45c14835906e20d416f8c54906f2e2c16d8bae861b0c3410c483585ba0b6460d483384ba3432418c3fd06f111d6254847487670ecc1b0482d87ea2dd2415ca050b5a27fa413c589128d20960668ad89047035c583482181a62d0a40dc0d91c1904263168108896303c425880ec903306cc51d481781a62c1a40ac0d91023034c57f480f81aa033c598480d9d8e2e3a404c18f1d1e19ea403ca4f1007034451942ff87da0bfa400cc2f0d4a30aa3ffc3670afd1fee5ac80d118c91fe625c8de90eb91fde6e08e9e8f371e6c3fb82df05b62e223fbcd6b17011fd60688c3c8fc720041b842ff9a6e0bfa3edc2ef0f2b3b243ca47d581a22c4a177c0d901a60bba3e3cb2301a22ff23cacb31019e2e3a3b1cbf7152a08945e5475d836616142cb47519616033c5b7474f9666034c63144b1858a12c23a6cb01187a035c5c4441d883a036406a8b848e330d9c4ca467b9aee2ec410c41cf8e32101433d81cf023d1c660af86d30daa3b5c61282f70596248a37bc1b903760bda371c1b903760f844a1428387560a0a2accc6b01a22d7a18ac3150e321562370c3e30bb51b7e37186df0dc2256a376c6b70c891b760538e0a8977097425d45fd89321f1a265c5fd09960d82365c0e91d4d1b1e51680cf146d1aee30e85b50f5d1ac607780eb1da222ca356c39b159d1a4e2da8cee8d1f16d414c82db13151a3602a84f502551a261cd8dce8d0f0b240198d4885870d94255420585863872024c20500923a12262c0711ca902fe22a80be885b131425541c3838619ec2d1857d1b8a1f720b0c5b919f5057602b815d1b2610b40b0823f1c123acc340cdb3013d19f602482011b150a762c48d290539197e0238a708cb70d9c6cb4643874a3a6203ac07500ee07bc69a463d890a03ba306c3a9115517961648eda89cf139c63584e918ad139e27284e718c1042630f862918f9040e3108cd8803b04240818285020e35d200cc8a5003a22a400c88c08a070d944ca4179873e06cc2c387ad02f1072e28181cb038e0bda22bc40b081a35cc28e8e00872325841d68e4908ae0e422e9c35111c916862d888d08ae711fc64245598c36) (ReplayFast.packedGroup 6 0x37e36680de95eb18b43108c9095832bd460e85b1198119c65608c090b623222064c0c90ce132162c1874e984b2ff42db8c56936f31742d98c7c917722ec2d789b6917722ec62d4c0f8c56331a005c00b12e9081e3168206981b2ff42388c02980b31ac2da8bfc97e3315c3148c6097d3311c3148c3c8b8f04242e343d980a60f62469cc7f0b5a31da3b8c9fb0c52281218bc8d318ad058630885b902c217ac7208e3f062e1dc21a3c055068d2a160688a8497cb14bc5a64bdd8282346a5dec0e30ef52ee63ed80530b8a2ec61ec80030afd098e1318166975f105c1cd8de6974b18b43108a14911b18b44464b9d8c5a189c5614a1b94360e6c64c4527895619a2219c0370a4d0f662e2823913c21cd46c5843303d9012e02583d8972b160465d4b8d87da1fb25c4c0d316712cf651e8c6a8e9311bc2388b3c8b4310443a485a0970f035c5c5446588de119471c8d9e9707034c59b40df8b76037a5c0c62119552dd63e284cf156124c63168930932718b44c94b678a5e00325b2c0d5175129d64428a7496c30f940714b5787322d8a5a8c0d911c9276e06b89da9227034c4894b438b6e16c46664b3d81c23142594c0d116b52c6e2c1858718e10e062c383ef07021db423483c91c55050e17b8bad0285037e35c80de8287050c09444e781aa139a40bc0d7102d244e2c18b608843244c2108bfa96272c7c2da8b3a961f05ac27b4b0b85e20c1c3b84b038a2e13da57dc0d316a92bce208809c959b18b43148c06904b034c4124ac5818e2bea246c48d0b4928f60698b3a93730364629498581a62ca226cc00f09b1232631688c8912f225c4c289b88b8f171c635861d18cd1f7e6318c3d18ca1f7c5274a3798c61f4461e4a0f87320e6c50749e9966218ac5af47f58fea2d022f6cdf50bd9262e06c8af292ef0ff44d342ff87360bfa4abc4711b7d203e2b3856109ed1176271845c8dcf0c0c1ee841107be1b9a3abc9570ead1abe0078d828b1f01541fc814112a2346c22cc45906f102260d9808887670e7c1d94085873e06cc04289e887670ecc4f442ff973615ea089c0010225081e3158a18829b0ff4645400d931623a41c88ac51316203c0068365000e163c4bb8a37029a34bc02680690d5e37f41f28585025e081c17f8d7f0ea50bfe1f285b706ca0bfc6bf899518f11abe5288a230b0a128c3148d7f14b105361b28069158a262c4078017172216140a686af07ca04bc6bf8b98840f16142db882e829b16dc11284a3040e1bbc0a64a378b1e0d94006800700d22e2461f804d152a28dc1b286291a82311a51bc585094525de407898b158a163c1b2800d000e25dc51b8053112528de1b2800d00d22b144c5880f17222dfc2c28d3d146e0f940978d651731163e1b2800d000e01a45c78c3d18c634bc029804d149e2ff454d83e50b6e28f417fc2250b0a07cc17f85a10b1e08ea417c3e5105d2b16562898b0de222e24bbcb8900a62fda3e6c80f12ee1f32562c98b0de22f4251ec50318c9262e74980d91316109c4c2498b81b2262a513c28f1599262e5858e811606203c006836500d2001c5878d7f144e256c1b2800d000e16dc2c28a3d0c5608b44c5804d158928f62c2800d1601289e51e8a6914de01342c28533144d262e13b827513152c3e00683651a5e39aa586c80f001a0d9469787cc961703647358977114d2c1e315862d19292c0e37887d581b21f52580c3e50b6e15ec3f0876d0822389c75b4afd87ca04ba4c2c0d113092be66bf898c95ef2fb42c28cd095eb16dc2d78c2895e302840c9820300b11b2e7168cd50b0a2fc204dc6cb01352bbe0678b128eb31d64649862718792ba659c858116651fde3fb891082ff05fc04c44218b6e16d46304175802210820b7c17502de0cdc33544418882194a571c5e51a912b7e5aa85ad16a12b7606a84fc95b7032c571443981a210e256ccbcf01a22c42246c48d0b4520c61d3883095a7098c0c44ac18b5e16dc60648d79582235a567c191174a064a413cb3b166e2cd44138b38959b03c4329c1910ca6064a256c201095a2222565c5b70b66303a560c6270c562b32556c5af0b662d92548c62b0c422b2a311c5af0b6631e2294c5290c4529de5568b7c8ce319c456d472184861bda38ec7e703250dc61f287af1a0a1c8438e8370862b004c0d781ab052606c418a49b78b6e3002489c5b70b66301a468c2df129d188e311861d0c3631fa311cc7b0c4631f22f4c6110b7205842f482130d7d01a61b2800d00d2001a22ec62508b9115e229845684b71b3412d45fd8b0e17f2447c585111d1ff62c587fc9077187c41d413d827a0de2444c04714ed174e1a785d28d830b2448942678072099a291c5230d811a3e2c4868e90cf16d44db46cb8c5a2342064c0c910cd18c62c58888807300e453d4441861e1b2a102c25704090d2e2d9863082fb05f41a54329865211024c4c34f13111bd654886f495771d745ed484181aa2102556c0cf16392a4606880cb15a11d760688b1c8deb2c2c0638ade8973158c37a402583660e9473284b9004a1d72547cd0705ad14de1b2853689f305b427c442188422bd2480c04f12012a360bc89f88e67059c3994a8b8c4a31c24d8c04d13612a262c48585199129d63138cac94e303646094a6781b2283251dc3651a2128a67068c3c9427250c4498bfc93ff0134279816b0249))))) (q (q (q (ReplayFast.packedGroup 6 0xfc409e882d09961f9426980ef050a101426d8600876f01fc2e68c7318c237246e583df07ea0fc41fc81ef04d20d8452c813d072e0edc50281b30db9044e0e981128313065413385c703a60ab40c485850b1639721e2c467078906260ca826703110f164cd82f70b8a061420286d50c02115c41b42ad8b5e171c10e82658cae315210ec58b0529046e08d88bd03a608742978c1c843b03642978bfa8237065413385c700420994566821d02360a765948c668237065408d86fb130e318c527858512a6349c0f78727108d087603f80d90539046e10e89bf106224146858e610ac212a408d853d0cd10a7614e85851bf90a76271821d025e349c1ef80d701a60de457f83a7145a014c5ee427f81b231f2132c19504ce171c01081d302261f1c0ca8267043a0364110cc0309c625f42d780db13da26745ff88190b0a217411087af025e0efc3d382b704fe0ab2089c985185d008601088bd03a6044c4d981638b86378a0a8c6531a99044e45e81d3032a173403f83c70226058c24981510a5206262d785f482c716242c58c1882a316bc61b8c2f0bfa306a089c043092635b46f5811302c61204229840d03120992010c5cd0926074c56683cd02a20a7401086fb1cb2148c3238adc8043074c2e684930b8e2b341e68151053a16b4326807f0086163406d80d9183a304c61589f11002162c4a387af0dfe1e9c28285c31492029c06a8021170a07bc02a811107be0f12010c193031e09ec0d880d10c6a02a4010429d853a148c62b86fb1cb2148c20fc6471b450a762d68c0317fa2fe45fd86a50b162c843e185c301ae2dfc02a83c507be1b0c2ea86d3085618242ff4151879a39640e98d6d0226054423e8481083e0a742994189937e241410081c701d20622299c15111b1107e72c829d17f50f3656685cd0926171c03f80431cb2074c1e385330b160f3420f80d9182632ac50486fb0d4a061435e8a6307d2029c3238119125e22bc05f89548c8f10142e2805308eb1c140f681fb05ce0bda20fc1d3159a173424985c70a66162c1e68e591ada044c23e8481053a35b4240847d01b2044c6f583c700fe035420f8b850f9211d425483fd09ee39cc0748652879b16b403f80430c8e2fe44fb8c4b0df6138c0c28a4b07d2029c1e68de10ef6014c381870503de0192323ce591ada044c23e84810c8e034c14e8bfc8c8f0a7458f45338b5a14cc2fac2950b3e03646098cab0df603545d48053030a1c1453181ef12a5167e5fc8c4b09c6349c0c28a4a8a6714cc06c88a701a21bec6f583df022617d45ad45339bd60f7c089859f0df614cc63385f5822207bc38245339bd60f7c299459f97fa14ce2718d248a47396437d84050b8a37246e580570d86136c21586068557301c6308a050b9637246e588eb0f660f7c0f78a590e0e1fb2021cceb026e1314021429d8df61714202841f0e0a136c30341d38b620894155853303a60a74377852907450a762978a8883a714cc15581d30b9a06544c685f50d1e0a72249c485068a29ec3cf828f0b3e148c323429d8a6626342d881d30b9a06542fa8493053a0e8c2c58cbc8d27036467045f58a5e0992299c2ab032a099c2e385f50d261b1c299858501b214bc65f46c78b620e8c2c2852f18b11a4e2d883a30b0a14bc66545f5832a099c2e382ab0bea1b1c347c68f0d262582347c5b10d1e14bc62446c7855605444fa45f5832a099c2e385b10bea1a3e2c583a28beb065413385c7055617d4249865781b232ba249c2250b6231542c584930cad17d60a885f198c20e3e0688b5482a335b42408db902a228aa155c5b1071e0aaa1d5c18f038e22221c7c2250b161bbc2e384a2863b064c0c881ef036208ea155c19505560c744c6838f01b21b2c251438f894616142c48c70863b0aac0ca82670b8e0c74251858512b6318a18ec0d901a6128c2c28b3285572b341e381d30b9a0654363882704ca312c3478cac84cb396403483ab1ada37ac089834508fa12046a482ab02c619fc6b384530b4e17d42068d0b04ca107c2f88147071e0bdc18e854b06822b1c17a48278d8e2b342e684e301b2034c59683ab1bd60d141ef89a9104d1b1e112819515be38f41338e59078e074c03f8069075635b46f5811308fa120420f838f08ea12a41fe861509ee16946ca81c712ce18141248675065e04ac73586c71d9a27ea56fc22501b2034c5968069075635b44e7847d09023b3420f8a2d071e20c423a4acd8ab22a4606c8a3c90cb16cc43249578c3e255a4b6cb0717d124a62dd89288dc316bc37048f99cb226ba479cacd11f118f654888f289b3013426c461d851e18f2156c61d055923560698b6290cb18a443244b988e22352047c141008e005c1e385cd011e135c76284b18abe12e2047c3e302820d9469780170b660f1c684817108de0b3c25887d9085e2c0c04748739b8625b467a474199ce02e20b8c8730e8105be0b8816e945711d43e443ff87fe12046cf4867844a219a3c9c6cd0cee1e4c332841104b501261708048827b04f45158d7484d31b4c13446c387e20fd41dacc8b076a0d8220cc39f083112862e486c287df0fbc250839f1c412ab65568ade999302ec0b34cc18b0e160c66a4469882e11a2659c54502ed32662a284f69923105c1504c898c5a30263158a6e94d718b43108a6a9673034c59b8dd116651e4659c87911665) (q (ReplayFast.packedGroup 6 0x15740af41818d9a170427581810325081672c832f11f20814107818e8abb396412382331bea1c72299ce5917420eaa294cc0b18521aa44f845238a46230462545238c5a2e02283c4a3152d13ee23e8ee889c3100c10a80ff1d4a1c8c6d781d0896f12f425b8a7089970ba42e486d1047a18041a08615086e150435044bd93be305c2d78c10896f0e8c25b449f98ea187c632435f8f721bcc44c82cf0b821ecc3db83e91a461ef41af407b90d6100c10a80a101d201ea249c14113fe12444d8839f99160e7a248c04507fa3a0a236c6fb1cb20df411582f705d224021fcc88d07f1119662e861f18ad107e20f848500722b5a22bc0e9006e01f220fc485068a29ec147849e8833100c41c44158ebe318a1fcc74715350fc637c89fa87cf036456043cd93260f32010c27d00410f365fe861f18050f1600a8006876f0d3414588f886831014303419b8b1637b40cd829304360d021cfc715003a1f12156c2ad0b5e16cc65c43918a92199a1c7c6111c810df60fd877886db005451a435d946a06540ae801486532fc43168c0e860f261c62b42b7863e15340af422184420ed2156cca10b5a3292155ca2f0b2d05d621880110c1a05d41b0402190a200840bc42838c5218b463c4265965a38f2110c3fb134d061e2428777068a29ec3cf828f06fa061c72141858d860de46cf83b1191505e63fd80d9121d04f62c283a31535046e2718ddc8173036406b8b92811300446c14021804206542e680b90a5e0222088c2db113102e601c84930279022605c80890222061408d85850b1614dc653411b8ab20d8c2e385371c7a261c2d68c63023625944fd411b8f621eb43b9885d02f20a4c08d8c688223022405c8e590df6044459880cf0c8e2e3a0c2c59d011302e42e38221097a02240c285850b1614dc5a3418596a2034c0c282828113022429b838e811317c402785af147a034441189b114760222110c0b905de074e72c81138df6191a073c0d3155902e608980e70172074c05c85590b8e0ca42e687cb0172171c3d987b70f8e156415b80d118ce315c352822106be0a1452781b3832206261648ab08173039c08985cd0f96171c05c84bd05de26c402682ad01a61ec43b98ce70f5a2cb40d98b4f165e274c2c8891103122d4a0d9c7b10f5a339c3b981b3164a2c7c4e685911222062459341b389c61ecc3bf87b10dfa0aac6ee814101b20f7c59989cf00ee06cc1cf8d98817317343e580b9071e205c4d880898f6209943b987ad01a62da44ec8b6310ba0224149811b16d5039e08980e7060e162c71e430781ce15642e387c7060e0ca6764808598ae02143f8836c860f039c2ac85c71cb20adc59f80d104432a6c63389b10d4a0db435d87bb0f860d7c52781411a9a09ec00e82210c710ade2e385cd0f962cc453f8b4d16b60b6c02686a50d760efc3d987c309ae33cc1af81db146607bc0a087d9032604941838baa81cf044c54880e7055b162c596422188de1c52073c0e705de08845a882ab81a60a0e09780d907d228b2110c04d136239640a08d4d051613fc0b4865f024a0b3c26b83bf043b03645c141d38b0a162c65341898526046e0d9839f0b2a0edc2cc40e78b9a1f2c2b7855d0c521ed43c687af0f4e1ecc69d87b70efe33cc271812f13ca03641f3846512e22a8454b846d0d4a0adc07384150922175c28383291a7d044e2e687cb06c6044c08d85c70ab2261c54d8c630022360c51f8d3b0109046e08982830b39044e1b184bd0022360c17740b9950a2a92042cbfd18ce315c5c782df108e3672010c5cd0042044c08d81890df602144cd846705ee02e46e48ec307e20b4421584050c0902e6042846700721bec0e98221017204463238e6a8173263431880b9083e315a05cc5ad043a167a042c1d30b9a065409e82ad078e37246e583df03de02142d680b9079a1a4c088865701b2106450c411181b2338a05ccc55140a234c6398c7d011231aa042c98d0c620aac08886310f621dcc37e8ce706ba115c04280b901b22852042ca1d010a32ea1aecc5118de31ec0bc8a008557263431882ab0f620f343b986fd19ce0d7405c80d914310d76510808519790ab60ca813d131a074c11085ad032a04f431887b10ee61bf467385f504ce233c49b82ad02f2299a156c0851421099e6248c5f151a3162110c2ad0be106260e98a128237044c01081d3023616142c48d471861046e6a381d30226237c01085cd032a14bc1c887cb027a046c3d88c23183e2fec3a089ee827b1ddc53d861d04ba0d7208dc02103a6044c46f87b119ce046c09e818901b230b405c89f0831308845fe413d89962ffa08dcc37180e30cc05c89f28227008403f81d30b9a046c0c481130b0a162c60a813d193d044e0898189032a099c2e383c507f1115e06c8cd2878b1bec03f85cd027a0f142d687b10f5a339c3b985c508ae24dc46783b314cd115e62489f9076631621fcc5cd03a606241fc89b304d20fd61f883791b3e120416a43f187ea0fc416a8bbe87f3065413385c7022616b40e987b10f5a339c3b9818907f2170c22b84cb14e20ecc5a244cb81b2309a22bc9ed17f20ecc5ff43f98f621eb43b98c1f182227bc0d9885d073e165427d8598876f123c270438f8b0a162c65a411383121734089838f076d093e1278682879b036466b438f80fe0e3c09ec5c50df6372402b8dcb04d2) (ReplayFast.packedGroup 6 0x282c5808a4e804b008408f809d187a050c63183990d8a128c3d8857b08222a6c37e8ce70f5a1db475b8a4f02be00944fd415f88ce08cc6904143823e02740108c3d1cb2050c2b78c650d5210f41af823313f610446908a4e8287128c54d411f91c2047c2c585890b0a050c04e89bd189a314c0e783808273057c54f411f9afe050c08f81390e36057209cc143023e172451a8dd500ae07ec37d81950942119c00a411f8a52050c04e811f009e07a4465846d0272066c3bb828f03de0e1c5258c4f07ca16bc24bc0e30f5d0e1e48785af07c63ad43d780e314a1066e09c819b189e14ec628419b83363ae405c419b8b5e3ad4637895714a104e62e48c4918b2316c52683ed0dca0e1c208849918be08fc6d5411f8a52050c04e811f028624ac10181d71a81047e465802102721ddc53d81fb0362047c24b8c4918b2316c52683870716126462f411f8df6396408f41399196008409c819b092f125c6278c6d153e294c2958ebc892f16bc13c8507152d09e6234882f1495066e4658c4918b2316c52683870932368c62f82ed030104e637d8e590271050e6bf814282bf2a8429d8a9881130d940444143813a050c2c285890b16066c6268c5311c21b342e08c49070215bc0af86550436081420882790d410e0672c805d0302081406b843b09d62e2a0cdc58b17f1050e294809d0ae2050c0cd874917f216dc251857b152e1db406b8b8b0ade31340ad89f7057233c452542b9842a0e020cdc1430ae20f1c294809d032a14b42db84a301ae20bc0cd855b0b2e15ec3b687b10ee6034c15c80ff03621ff43c842b994a2295415c86c4833715bc0cd444b85ee2eb4222c1690cbd066e5438a23042a04dc1d541438ae20f1c294809d1176050c2bd876d0336231c62743818162059a0cdc3c7013a22ec294819b0aae31b42228b34833714a41e3809d1176035c3d88ce71cb2125c41785571726294c1c0877714f6082c5d081b1175a05a4368819a8703155c3d887b90de6112c63a838118ed125e60086a913da25a4147853b1805050e1e388bb0286125c5fc8c4f152e3134405888f044a2e2c4398a4a892f0f1c45d8497082e2a7c283ceb51539125e362843d18d9050e0a1850717f1050e72c83c7117615ec68a80d7092e128c4178a9f150e288c6e1843d10e6011c26b84110436050a24bca93092e30022cbc4f9079115c647085708ab71ec42bd83a30ee61db454e85e70732156a2b8c09d11c914f662488bb18b21114597452d813a224a27cc6cd1a8216ec3bb8a7b051e1acc070869904260834322869b090619e425d8bad09f114a604e851980423832287cb590af61c240688dd514fe28cc4ea81ef171914360108972813b35fc04e44bd969e28c44e9889114f912de5d0818e813b02744c3447f8df6266c23382f688ef172417486cf038d03de07b849a879329ec14786b301c2191423f89210a790eb61f1832b0b42265a07cc3e304761ee43d9843d1b861bcc3db852d1a7e03e42ec438b8732162c366838b0526350c332848f0cda260c2f3438b8b1637b4398872d091e1e942b8432b84360b0621d849d0fc90ae628684710792373214ccca31942255c53042178d9a1274303866f086e151c16041c78a321a8209cc37d023f132c17b409d813a396437d837d023e015c250411f813a396437d837d05ee11b4265409d9cb2047c3bb8a7b051e07340e381390b761acc0708df50c8a11fc241832b0b3635844948005000636cc10b809c8273047c53d81b100ba238409c84bd0eea01745a441398b1629ec0e681b1051e008415c813908ee0a6423781cd16860eb41c58cdb0d52285a23bc28f0ae629ec0e68e5914e50eb60e6846f0716035c12d8bbb0d52278a1c5ce13142104e66a08003004229ec0e682b9071603646438139191d0e2e01086710b820a3c53d81cd0572162c3bb8c930dde086c1c586db0c921adc2cd8d5909750e2e06b8ba304b7073472c8d4f1a9a2ac432941c7823e1ddc72c81c70b761acc6fa832b1ac20d9c2ae41c791c2047c02e825b096e16245a4405d94f6071c1478e59071619dc23f8e1b0d9a19942878eff00b9096e08f8a7b039a06c43bb81ef0042162c6a0800304b60ae41d6847705330a6406c8ac11b7911de2c58b430476272455e86a915910eb6348867104750ae62c580d90571096e2e081950d9a19dc3c989030cca086c2a4825b093a10da15cc5291839047e08f89608287170430186070c2e1b440a1427989ae230c1d68476823f250c06c811f057215bc2c585c11cb22b043d987b50af603443dc82330f6233cc3a5873b1a66112c5ae829902ca06c40c8818f1d1e09ec13c82cf09be104421a8385072e16942d386170bee391433f84cd0432159c38a889e89bf170433d86070da22e82225c1810ffa0b3c0d884df031d047e2e087ff01b2250c72c8021032a16542ce855d0b2e0c6c337867f023e25640e6844b077916762c58ac101a20e8c53f45958b8239640ca8d410d9a165432a815f0822086c10285970d420cd42a08d431dae123c47342338b16086c12382330e5e0bdc0d88e8e8b2f37d43bc82488b2b170472c86cd03020edc102843b093a181c30b8437175a151c6ab8d428b230084740456f9cb2083c3688df5031e064c0e387e685730ae4735455d8c2217040af82b7063e1b4421b84490bd913ae30b8bac841f))) (q (ReplayFast.packedGroup 6 0x1e6a0e3c1c70042073e2868c3c838f066409d8011038e085443a812e838f04ec0cc84e31cb201940108025159600441d187b3025e0f7c0cd819f9886111c64d419b81b2310454a83bf059e1e6c32f8a0702d22e820ccc021004a208464a413d84b61f1209dc0210f11045616f84e91a2d019601086c88023019400880b79706319a008c0b7004a019421081150276066c62b8c6b149e312c1f2800d027a00440448def02320bd45c7884705be09c40ee821b0332093449e413d801a27ec62b83e5004a108454d813d044a029c6318ecd18ca05840f78df70e55066e47280e508e2009421089b501a6138c59d413b8842301c5fd8c0d17fa291c27189b4816f00940328421022a162c05b8c6718ba20bc52a40b78b16009421080210f721ebc37987c3016e0e8c09d8c5718d6293c54d83e51a4628dc3f0834b1cb210446328233063d04ee21080d3165e21944178a58816f301c5fd886517f9019606c8803022a02dc4a180d91d2201944b080891cd5019601280d107ca261c4b08a7f16be0034112886713aa1cfc0538ecd0e12019409d87fa83031844730416d8b720e3a05bc943022a009406c891501a23a44519858b0af61db406883a307ca3adc0cf87e1072e0e6c10d841114fe261c4ea81cd026e0c7c05b8342827707bc0b041158042164451440ad804228a202ec97b1a99009e1d286430e023ada012c8e1004a009c056877714f604ec02e86fb132204540b686cd058208f420284bb057a199208ac9bd0301017609d8027004a01746bf818080bb35fc09d8115015a1ddc0f7828f004e00942bb8579004230e45fc805d063a2a5c27c83ad189d06064428c4a82770454056828f0eee009c01280210c5a04ec0cd8181119626440b689bd081632a41f18d410582213c0ef826f10bd066e57c8a7483030094316813b022a02b43bb81ef004e06046bf8c13195201741d64181804a18b4056828f004e15dc2bc89ad18260c7427c8ab282db17246b3805c82bf097410c899f06aa3b840e8413b804e00846bf8c80822b009c08a8d7f1891045601380250c5a35fc64e40ad804e00946bf8522813b119431686211985009e01285770af2009c465809d0eee29ec10a81b1015a04ec08a815f052e1bbc10d82c102da0e640c08c6915aa2cc20c0c62502b20f8c63b416d9516318a0afc3170716316208ac777004a15dc2bc80210eb204545fb413b815a027453d81b1004e1ddc10a828f119600942bb85790c4e18b409d8277053e0c74377821b0582336c66a8b9d07c60e643ce84111a42285c13a87f682771ddc01285770af200843ac8c0b022b0cac37740ad813a29ec01387770422085414788cb06fe00942bb8579004239640af805d039a2e840e3820f063a1bbc10d85c11a821b4426f85730c02104442d86150c8a192435a846f06c21d140b689c4813b009c0128021013602b404e813b022a105209dc09d004200940568027013618b43108cd3022b0e2c0d88191031e03fc142820b0302196424d409d804a009c46583cd01360dfc2bb85791cb217042ca86cd0ade060416783b7040a10ec303861708220bdc19686650cd6166c247818f0b260e22013c0250d0a008406d819b039e1bec013809d0c5e26443bb8a7b03de07ec0d8826b05260d7c08a8a4f0c4a0e2c52b4115873215e41f28db51a321f8c3b4846b022a1edc632813b0dc10d7e631862506be31c2149c35f062d09ae3ac8d410d9a001425082bd12fd027601381cf0b92066c0128021015a119420a839901c63adc3b3877319ce1eb404e83b307e1038e45f8a4e804f073c37d819b004a0084313862d004e26443bb8a7b051e07bc0fd81b104d609dc0718a69071629b2071c3e501c61cb413a8dec84ef32fc1c58cc484d7102c3168a5d190e323c1f48d41000a213c250826b057a215a0e7c19b004a06540e7877714f60a3c0d8825d04ee0a4c1af83c90432267c1aa86ed123a192a1afc57907161ff46318c5914a21d9c3be83e506ea118c61a42e987ca056214bcbff0716083a149c277039e1ddc147819b004a15dc2bc80210eb22fdc18e86ef05262a5213bc1cf14f606c43bb81ef033600942bc81950c4e18b414b829f0b8209dc6628cd5079229b41cc8833133e37e468c42778af21ff439c827703b50a7e3168c27071624c214bc1cf0eee0a3c0cd80250aee15e4010875918160c743778aab0527086c27c82c0839f066c01285770042026c1e680ad004e119420a85c10d9a0e2c0d88191031e0a140f7849b0526113c10d843b093a142413086590d35009e3168621004e334a0cdc37f004a39640cd86fb08da073c14784cb04d9073e04d837d1aca0bdc00281e908ed066e012837f1cb215dc2bc819b14f6073402e81cf041e1bbc10d82970ade157214bc28f02a1083e4d08bfc839f0dfc0cd805d004a071e313862d1301066e012809b1cb20dfc3668595041e06041db82050876185c5d682191aae063c2cd866482bf1d6402e80ad95ea02b461e4143944a36fc55b411f887e0a5c14f409d8df61724233847f080a0ba436881b7038d0096470811f013a00942c5891e804b047c04e8021187a00946a38c571196293c1f286fb1896050c027846d03d2318c75a8c648287315c6258a9b082e1b9421e8c6318ca3964202855c804b047c04e8c57004230f45fe8c25004a312c2518a9b0022) (q (ReplayFast.packedGroup 6 0x23f404740698042206a032cb5716950036297800c802327145508689152d0036008828f0eee00940328215001a02b42c2858900d2318c47e8c6880d300840128011051e003405685850b12162c07c80690eee019410a812f03de065408a8af7197e335c1f182db01aa345c0c48bb2822b00840128011051e003405685850b12162c07c80690eee019410a812f03de23f40b08cc519b60b6c06a83e3176e062468b40f982923232056c069001a0094008877700ca08543e581ef004202b462b8c3d18d631941f185d0815b01a4006802500221ddc03282150f9604bc0f7828f01aa1ee437981db059e03e46984085943233743548cae80d31f1c006c0110eee019410a812f03de0a3c012802100d216142c4858b001a021406c8c5918e630fc63683e31276045416780f917210216008806500d216142c4858b001a00943bb8215025e07bc147802111fa036463f8c77015a317c1f1893b022a0b3c07c8b96801b1ddc10a828f14f600940ca8085182a0034047cacf15ae0b2c0994085804a1ddc10a828f11fa2ed2034c02500221ddc03282150f9604bc53d81b103de0a3c0108069010a08ec06c87b90f661bcc3bf808f03b60b3c07c879b05b20f8c405811b173103e63e2813b0cbe120c64c408f804230ec54c8a0b0a79021601280110eee019410a802101b22fdc5fd8c07102a3002034c02500221ddc03282150f9629ec0d881ef051e00842c6896911fa109411d80d9010a146403484e31b86243a034ca0500d231e2042cc5f187627e454c8a0b0af60e4c62440698d5203e2032c011051e29ec3bb802500d2021448a808f0b0a16242c5813d02be059463480651895057e2c58585032a1b2c653800d0a06057a0b2c77703de0a3c01280210292058416d81db01a21cdc5b08a3282c3338c0328cae8293324c0328c80827b309c61680651825023e0128085122a01a40088a7b03621ddc0f7828f0042023c09e823b0292293c61e8a9b07ca04545c78089189628dc3778969043627ec354839b18ca263c3ce41498022009404289150eee07bc09e87f9011d04f60128085122a01a4008877703de0a3c0108a490292302a047c025010a245403480110eee07bc1478021192a0524537408580d200443bb81ef051e0084047813d0b6e02142c2816109c605940728e1082cb162c2c28c3f14be320c16d8eeb0a06325a0b0c585004a23520a4c3e5092d017e2dc86d50e521804226850900be191209ec06900221ddc0f7828f004204f427185b301b22fdc0728a46811f01a4008877703de0a3c0128021084a16dc04285890b16023c27180d9015a039452b80651495039661a83e5177902b662280651871023e2c58589051e009406c8c7f00ca3152042c069084a00443bb81ef010a023c0568afd01c902b6008877703de01a42128085015a023e2db87f8810b01a421285b7004a008406c8a59105e311a034c0110eee07bc01289b316a2245462b8cc705b6076c39c8cf319ce01a451f8cbe80d329ec0d88777051e00944b48165198a3b8433b88fd039615cc2ef857f12b20c6c002838c80cb140c47e401182c20a740cb816100d2284c008812f00ca00940b680850b0a162c6318c4b011e08540b8408f801a27ec01280210d7a31943528a0b1536023c08c82f5171e211c468408582da0194509819702c201a42da8011025e00942518a9b008a0214632821502921afc0cd8199171d066e13883df126502166e18189010905b60328a13032e05840348011025e0094010819f042a03fc0b680470276059c0a484f70ac2121c343871482db00440328a1300d205840cb819b033e028410a8585004a03540b68bb2833f0b6c097802501aa203409d84d70ff60f8c6ce87831bb9066e16d85b5025e00943dc86f303b607bc73581998276281c26b8db6832f058466f4171923218442dc86bf0bd505860328a1300d22d44008821d09c616d40b88215014203fc13d81b1032e16142c58161140e0f7c6e34161842a03640128b87001a035c0b08b90832f138c2da8b2113ca128c2bd883b1a0a1e3c0698dcf12de36f4328841a82e3036427184b9121d01a603480250ab101a65098065002200940cb80690332161406c821502e231ca0ccc02504fe08542db802508e2128c2bd876d01ae03645528b9914160ae45038c55140a0f7c1b74069942600440328197004a066413f858b0b0a009406c8c7918e6315425c80d700d2282c26b8b990a661f640a0804716110666012827f0b6e0094238857b0eda036467c8c78832f009457d418989ae04ea0b8c13702c104f60128984827705040238b150fb104be1458211032501960088025004204bc2c28065042a028409d80d902da323209dc16d187d019609785850042019464680d9187d01960cc812f0276019400880210fea162c01080251596138c09e828b01b21af46208c431872003450580210d4a00940ca8a950ec605c4167879b0cbe1f640a08047075614cc2e985451c1e062c49a8197125904f62718021004a06440c981ef01b2310462187d3027a1e6a097c13b00ca00840128acb002206540cc81c70312085405080ff1d4a04bc61e80d50aa22e7c71782b917ce0742097cea5032a03641d1812f152a0f7c0228c2103e201e20c4c021039e00840128acb0f660e8c271812f07be067c06c819b18820a141df81910312) (ReplayFast.packedGroup 6 0x54c2d78bd5014a032c5734153801a2f3c0068adb014b0d3c23f406580c603f4006816513ce16bc4f58203060207e403289ca80c703f40b2800d02a602940318170814b0034052817182e22dec2d784fc82a700340fa815881fb05942d585f9031203f40c0823481fb06240b283550376362c11c87eb0352080415d82bf02a603f20c4c165000206240dd89e0831305940f080010b5617e40c0818903ce06dc0ff88b705ed062611c816483030b8c1574171819e2c442d78b1682cb00340b2416d90821a2a0b2c52f02ca05c40b641738dee37d470b41718b6e1bc4557416d82ca1bc44588a0c82cb2a0c2db8ad9150616c42da8b1917e6222c5f64161885601542788ee682bf37c4723819282bb18943168bd882b310e43a841499bfe1eaa0a1ca55149e1a244e1413d8b5615fa09cc11f1742238c0564137866a1baa099c3e50dca1f4420b85b31549047e0e48286823703fc10a8641080635ec2dd8432822b26b463240e5842a21fc0724045808a1e1a089c2f70c2617b2084c6cf0edd03e60c78e411b5e0602047cba7085a2ae2042cac516b900260428009011d039e329830f01cd03be67684f681cf3a9c7548d9e81cb190420c84e081730cbc056c2f717420712042c1730109023e0e6813712d20ee46758e01098a0c62042c1cd026e0ee47478531007d01a65d283f080a329643148a4e804b0ccc244400d801a00944ee404f8eca0da2012c025001a22a2012c0cd01b2003444a401188a61812006c00d1a8e009400686fb0022162c2c28c4b194e39643238b64804b0bbc0088585001a1bec07c8dfe8023008400887f500d200460088795001a009405284670c8d0096006802500a212b2012c011001a07d4027853700a60d940038195004a0214297808f19be16bc3fd408f8b8a37540f787b90e16023c63289fb149e2e3454d408f81a2143a027c195004a00340fa804f010b263404785c6809f013c008800d03ea009466f80850b66046c0c981ef00221ebc5b08806809f0d7400640118022003401281950f9a013c4c681091322023a027c00d002214dc02787cd095a0bba027c2ef001a00443e68537004a07d429780e51cb20a140c882c901de11bc07387b10f5e1bf468280d3097a24241ba4011801a00940ca8011131a04244c8828f0eee023c47e86fb1d4202e423f40118022013c2c4858b1371017602e8152809f013c1774065850a1b040c84051840205043d186fb1d3a0792027c051001a1bec027846712ca15f4099404f965a0094006805103a6013c0f4819500ca1ddc53d828f027a2b3a032c025001a01440e9804f03d202b437d8011022604cc14281910362039c2bd8dbd00ca047c06988650a7e2cba089c5ab0af61db406c8b3881f3396432340ad801a057402840a580a607fc1708e8480bf188c62d85ad18c101461778113001a00940ca805100be064c101836d1bc2029406c86231b45029606c80a5097d017e0288011001a017c07c80ad1bc103e62df82031256075c2bf40ad851e009406c8139014a234c41586ad136d017e0288de1001a148402b85cb004a036402f82ff13b5014600686fb004a07d408d8191032606c405680511a3e0ab407c4051815a046c0c8800d120a07d401280e500a20b2415680ef053211bc06c8279028502b608d8191036200340fa86fb002200940108d1f0c8e396416480ef08de036405688d3022a173a056c021004a1ec440280ad04ce0e6422e8a1a827b0b2c47d40f991f603e425d411b82360032008c00d0022162c6f086fb0b1616143238e59168d004617780110227119c072c1130019004600680250042065400880e5009e07a404789050322064c37d813d02a61b0411585c509b607b46ed8dd31a9104f637d81930322013c0f485c50266396416488ab0ada1f9411f815d1dfa10440738b2d0e861b143ab89d68267013c115847482370a1414586468023039400680250326080c008805f032a009400681930406023c0c886fb0042191c16482bd01de0fdc4554115941e0e642d98a1a80230654012800d01ca064c101808f022a347c0084115832a009400680e50326080c04781910362008402881151cb20b24455872f0ada19bc10d87e51df904560068191036209b407cc2e700a60654397821b03da15f41e240e585160a14006864705dd00460088de08173171420286d50682088c3004011802202962348da280bf205c2d680b880a3347c00640118af61db406c8010801b00342bb8579004a00844b685c711e61ddc147831d03de017c0288755011208b401280cf13d101462bc86290c5a1d4c044805114162e641948a5909ca039202fc025001a171c14785770af223cc18e8a7b0eee2634010896d0a5e0ca407c8755014a073423386ef0436017c08d8115189618ac657411b801202c45d080450daa026419b84d080bf017c6fa41158f5625b41cc81b10b8e15dc4cf86450cda16643df876d1d6e30243ef40a5804a171c14785770af20c74010896d131a03e43aa877703de065404780a113d203443778c4b0ee2293c10d80cf07360f94687822d132a2a3c052804d00062bca07cca7b0eee0094314862d119203e40e68c73073205641f283e314b2085414140f98c5a18a41478025032a023c50280a107360ba452c40658e76034c032835916d502b6501839b1d7d023e1478a7b0eee)))) (q (q (ReplayFast.packedGroup 6 0x35120b7c16708aa281a0abc67d0282011c1088137069e23bc121894b1a9904e65e38bc31792161c696413785e200ca091c7c51dea2ac208fc5670ac2043e27b8e72820b0504023807704be281a080c141008e1f6432f854509ee159c28a85170e2a01dc0148d02800f011c0b38029000d014e2e280531d6607ac170840481e7050402388ef054e0afc15d8ab0814b029c10f822702fa018202bc0a51a91013e02b804e81bb015c4ab40bd80ae0a5205dc057175d02e602b8d188163015c1b840ab80ae0c5204cc0570d89020e02b8d888103015c3e8407f80ae1ee203cc0570f6901c602b87ae80df015c3d9404580ae0f3a020c0570bb500fe02b81da807b015c0ec403b8d4a253a01ac00519fd001e0028006806704a46598122802f0a14075400580b6005c1b180030de2003400281c9014a395c751811f1d4200ec037807109160e841638829103a21bc42188810a22130406e8100800b0d942be8367008a01fc00282b3067600cc2a781a8806715f43034005801a1bc403f85fb06ca026423984af008a0bf41b18005107a055c01e8879010e020c425881301720cd442c80f3103e00d401988690322063c189806f00e221f4091887106d62dc201ec6f1001a0bf403f85fb06ca02642578473107a055c0018363000a0d9c3378041086e3b5c05e8449007e00f403c8077039a08540a08b7916f62dc427e845f16e501061b2836700fe19bc04c84af0de20034239883d0bf601141a882fd000600142be85630a82153444381b501720cb4425860110b202040798813103e00d4019810501fe29ec0208d7280ff011412380b1008a063403f83650de2003404c8473095e016c00b80ab109502660228003000a02ec0588137013205a408741378176091c02240bb808a1bc400682fd0afa23ac1b2800506ce17ec09c80b9067a0cec09b8335017619ac5d3871f098e130c16186a1036a151c431883f10f620d40ab841709f904e602286d5000a04e400686f10bf6011417e857d11d60d941b386070c02113421b85491ce21504335819b065a05bc35081b502ae2df44318b6d05b62dba0d4c853086d04e6378800d0de901162be88eb001a1bc41b18139174202b40d4804503260a2c1ab848b07422124430884503aa2a0a0dac6a10256242a022cba1015a01140c941a99742103c05640b98afa23ac3788357017105be0b783650afa0d9c1538339065a180422684370a820f6c41f40ab86ca12bc239881310b2092c055832304521c320cdc14106ca0d9c0cd8541035202f46d041a980060d9400280770132230a0cdc005158d043e0018365000a02c41288099031a23b426840bb8de2000c0cd8249021e02ec12b873283370d9400283350daa0cec09b866b088604aa022c30f008906360018005066a0cdc04c4101856a1c5c0808349036905e600985e515c6041c540417380ae160c1f7415b80ae15ea062c179018a054e6a98df502e6063a062c243018a06340d54133930e1372062c1bf0a06054c0c5815b10a2085406288d70e32182c4c38132831b000c4ca4133953a2a5454c81331445056e12185b9054a1b54394860110b60e44333847b0955054e2dc80c50eee064c7208609037e214431e81b10a061bc42b58153130e14e20a9c1530b06182a0a9c0570555045e02b8d8681ef06ec28d818c818b26b407b85b90826031431f40f781ee26b40a980c5022e09f455540f7935a03da07ec0570f6103de2dc84130de2214406280d91166056a062c5b9082615fc47086cd000a000c06280fd1c2a05b428d8df505ee063c14680f7042d056e02b8a95153a27140cd815a82a71bc42dd841315662a5c316827d154e054c0cdc46f08e2066a08bc0571586067c55f839903521ec43b9811714fd06a65ce8a9a833f10a46b0419b81c215920ccc1410f8a2ac426784870abe13b473941798cc218ea08dc11b014203fc6bd8403042a115c4354165825e04ea0a9c057138e2a9c0ad8ab480af015c0a9819680bf034c5f0405780be059402b85b71645059602b85b70849017e06980d100ae0f1c612405780ae14bc02f8b2f01a6309202fc19700be018e00988f5130d017e02b806300be13f406a88e502c905b60c8819304261bda031c8e100be018c2da816c80c7015c02f86a700ae213202fc05f0b56065c209817901a60c1a02fc05f00aa0f2c02b826500c615d40cc80d101b22d043738b230b6a2d7a0ccc19901a630f403185750dce30120ccc0630aea2cac3738b12832f00340c4c8b5030300343ea405780ae054c0068ad882a7017c101819302a6017c19385f90cb21cd202bc05706ce140402f4179864a2d320b8c67503d9059606a8c2482a708e40db40a5858a0b240c8405f814a017a09ec2431cce22da07bc1bb01ed01966a886e3096d017e02f88bb07ce017e02f85ab027a003456c805f00ca16ac09ecbb1047217e400081e10f2e22dc0c082f703fe079a032c5af001a2f542d7800d1481018e006806300ca04f42d98bdb027a018c03285b30eb904f60068065014a2b62032c0a500c605940328327046e08e448d873507b206dc1798af081fb362c11c81ed1bb226ec17d40cb837635443ee8d53035215540c8405f955a034402f40a586ce04f2032c06300ca02945488b5e814b019403180d1167901962d6817880c7238403180fd001a059403281c91256) (q (ReplayFast.packedGroup 6 0xd60328bad002f354c44b4003930e010c0248851135600bc0018b1b06fe16ec04d807901fa1eec3b9801713ba054c0c980351aba09ec35184110c720e241c284610a72318a024c9ab000600bc42885bb0b9a017c03a8049002601dc07b811280ef090c03b8b89022901de3a780ab002d01266268c511496314c61c8c490a72186c2c0804880eb017c42883df135a31346288c53187214e430d8581022d010e01785bb0d722144021400380ca00bc42885bb1ac2000c1b382130d720b940214065841a011e0dc818e805f0014023821501fe02844d58ea503722eb40178291069a1ba474a80df055100be2dd802e80bf26b44b040538b761acc1068d511bea2eb4554404b85d616ec36883830bc61a6a024c3e5022d000e6b08321000606b40dd86f7054a0422021c0110d3d00d62dd80110da21a72012c0e112ba1ddc012402f8d662aa4032402d8c3e1f02015c3791aea0fec64540299226330200bc987016d00561a68337138100462f785eb08a639fa005cae501a62b42003c00d179900160a08047000a001c092816900162e8414281b28017001c3ec8141000a011c0928169009200d458582e50926281c3d18777012a0bdc1428122800f00440028035001a01240a0804709ae001c2b084f30a8a150432f82cf002e281c3bb83df025e0bc426c8ad90f42005403d8a831bba002c3c04017800e151432f82cf0a8213cc26b8005006a0034024814103de085410882f1069e13646a6828f0f422a0c01f873d00171fc40054007800a00d40a080070ace145468140078052281c00280170166001c00884f706c22dd41428bad088a2e82014c005002e02cc00880350a2e36cc27b812f1d4a112a00bc0070022001401a8141008e35c403b82150a2e01d42034007800a00d40a080470ad215b424880b500ee11246818007090e2ac46a78a7a802300140a08047002e13c400883f31d05004600b84ed00220d841458b74802f001432d80490282011c0928165012e0c0a008c00509da0d846c9800516ea13d4142865b01820f4c00380b3011a022c17b87110cbd002e3ea804a800f05046b88005008e0a145d081690ba6027a002c0490282011c00880051ae201dc108813b000e145c2b183f309ed001e0238141000a01dc0218d71042a012400882110276145c2978406800b004402180490282011c0028455098a1ddc0b2851702460a2c003800b161a005a003c005002201240b28517098a1154021880f080e392c07f8715000e249200ac0951c96340a005c005098a1ddc22a8011008601240a0804703320a2c00a800b002f04dc1a880c2802b0014262865b01260052002c105000a030c2b1856d012100160248011140e084409d80430282011c0028d2f005e00a438a8171090e203c6c783d50afd00460a0804700a60014697801100ee00ac00b4011808e0504008855f0a2e39ca008c0ad0416085402980051a5e050401780470086048c1428ba1175a174c3ec865f14b602bc1598011080d005e056820b042a014c002804712c603cc6978141005e00342fd82fd161a010c02484c5005200b41ee8715002e2b640b88487099a2eb425987d90cbe135c1598667013611cc02f81391136160c2c385a717e902b602980051a5e059c049c02b031d014e0218141008e014c04985670ada346c73984f5080e085407f8ad302cd024e0298091808605040238d031ce61454243828f14f62ac41648d4c80a7010c0a080470abe158427981250a9e340c1818487124e12c2021c12f0086014c03a856109e61f64175805715620a145d082f704c612da03ac04702820e7c1fe845900ed014e0978467015a0bac3ec84ef09e60b546ba814d06f1010e09780490276010c2c784f107e9010e024812f0276011c03d8de5020203bc17885630a82150c1a8832f00a6010c6b9860480a704bc0248de502020bc41a888890282011c09d80ef0ac6030c16784d7001a055c56c80751505012e5ea8d9d17b5012645e804b0282011c0908715156201244918a65023a2664176822b0fb2197c14484ef0122121c03b856d080d01260908ab10e2a012c0a080470092014c0be82e105ce024c2b3851d0a2a281c082812503160bdc163816a8127012c090871500a605f417382e115620504023809302ce281c0b787a3080e0bdc49c82890122121c40781248127012c090871500a605f417382e1046e03cc5588141008e07f410481e303be0bdc1638289090e15b42b084b3101e101c092807701260a0430340538092048438a804b0282011c3898053041212c4087405382422ac4023814100921c54389804b023e121c1448052809304845588715009605040238005006a34bc024810105ce05c408f848705120bdc0fe8cc882e3157c28a8e7282d7012c0a08d0302fa077c10481fd008e05ac0b881831dfa2154049807683071f941688e8282fb1f6432f8515161d05c6505817100ee02544b5836108a616a20b8ca0b016a0ef42d34121809605041008301140e05bc0038407012b159c28e8d0280970504023804b012a1f640928d45066239d204ac04b0b96011c2788095024205c204ac09504022b8204ac65f05ce172c3f7804b03be059c50382590ce61d8417b404b914a172c32d8141008e1c6c025817d0182025432f8183011a077c6b841838d022b8204ac0951c12060a0bec125012e) (ReplayFast.packedGroup 6 0x1c8451c401d96ce016c0cb80131c2a0074466801a803b065c00988f500f9006e0a98013032a022c0158019832a022c1aa821901ed005e03181968013003404540078012008400c86f1000e109c252400780321bc40108017000e006437880090042005c7038be2802f2d9c00c400980321bc400b802101160dfc2c180090f9e00ea00cc02f0032006c0a983ff0442090c15b401b805e006400b8cf705163a34010808b1aee35540df8041061a09842d1866d0cba2f7c1a888f5001e07bc000827b06ee015c1b181631a82181435e8799082210dc2a0854f1b5204ac6cf846f00360084045841c803715dc049801b0ef61e143d386f30c6e00fc25a82d907d204d450f82a10ac9006e2bb82d7008a139c23c86370fae33cc01f84b507d20b6200cc02f1aa6005c010808b003208c412180648033012c00c805d005e354c00b8057049e0084045885100820e740a8828b003a1bdc1c1852f003600a42b185611b520f0c1bc4029802e14bc010808b005211040a28d9f1aea11440464029802e01041ce838300ae14bc07784af1aa6093c010808b01da39cc2408001005206ba00dc4af003500a61ce83830a5e06e404b8339066e06940148605027e1352020c0210116010202ec04b003200bc6a9801700ae093c010808b06c6003c357895f1d2a091425782a9069a0ce402e801d00520ffc394814f084610d46454029869a04f42e0801b8052006a00cc017005e015c6a9802101160064285894100cb054c015c02b05ed015e010808b090a01945134019803200bc6a9824f010e012c0478668803300bc6a980170042022c1528153003200ae1458150803300bc0438019054a054c70780170042022c19086f7008e06440218001005611046cf84510a4a1ea420688e106160f441e988088057021c0178d53054a1bdc0c88321008e010c000804b011e383c12780210116028c1b186630afe1a5c34a81270fb500660178d53049e021c02580170042022c1bc8d751d3600ac240847d1916057c22084530dbe02cc1528e0f095635341458321008e07040218001120e00bc6a980210116005c6ba8087005611046a6828b0dee11f402584ab00ae0de441680bf1d3619340778b0b026e02d42c1856b003207da05ac835125e24344a7893f1292251446e88c502f6144c07a8352816700bc0438d7508fa354c127804b0a4d021e017804b0ac2158c1e1834506f2021c6bc8268814704dc3ed40879aa6093c00b8da902a60a9436b8664809700bc6a980170042022c0098d1311e206e4297807d010e016405184a9072a00d42a685410096093c333809705360c82051c37b074e13ec029408786f60e9c27d88f1128210c40ba86f71916052c681405380a60d8203ec98715d2034c634858118c500be02f802e800f1d6c003405f80422c62029cc8b028a340a017c021005e2fac0108e0717a100be010805316ee005c522802117a2396420f808b01b602cc1b18d41005e0f7c6cf83790a3e0ec45f68c8b07d2058456c402f95760b6c3d0802f17da14bc02f8df515b207bc436831a80a70084577403b97d6160c5f04017800a0084045812f002e396420c84ff00a6157c01d878b19ee06fc1bb8e8d07820a3c6f8806d00fa123425782430db235546ab8337010e04642a985f31bc5021e36c8d5f0a821a7203ec2a504863552036cd2b01d22542029c977076a322c200403b800a00840ac401786c63504010806d083e1e8400b812f000a014c35e850501160bd408c890b00fa021c5b68bc705ba00ea043c2db01b2253c3528bec80fb242c08c808b1782022c17a8087129e1a945ea406d825e0014010808b0f16354c08d80370096093c051835100da12bc282802900360e0c16888368037006c17a86bd023224bc41a8e87129a253c4a486a50c9e32da036c12f1aa6028c0258988806f1e2c478837b006e13ec68980131aa61bc405a804300da340c6b1807c80db03a40368d9e816b064c0358d4c81672bb40108bc4810f0b6c16f8b6e804b06fc20981c311ed007e2b28a79138a2a8c0b98a9c80372e54658401985f2009400c801f00360eec043889c815f1bdc38782f6815b06fc2098e8d0bba1232040c877010227f2055c12f1aa6028e37b84b6808301040c781911d1e0c346bb83511c4902866aa8e8d043607bc01e409f82fe028a04cc22f04820bda040c09901023ad420b80c50811025e32c8dda812b2cbc4fc8c5918be31740b98c488127236c27e4091800a1f6a046c40d1916367a045cbb9031101ee0b0818480f335042e3404980923522028cc8900a101de53580e280eb081c3b84015869e0052032c883030d017e2dc80f90325014e58e8a77018e0014575404b80720eba024c10709922742021c18b035a094c0d5404186b60d5410c8ea4806b153c2a58e8a805f1a940f981111a720102016ccf300dd009647f88a11159005e072811a8007005c06c80030b76104c00688b9002f0094006801717a100960c08017833e000e00b837f0006003402f88b4802f000c00b800d0949005e006800310a2005c5e88bcb17a6009456c802d14860014728402d87322f441f280b90102135c0ae802d0d9a1a645eb402590a23abc5e540178302000e00184f507ba019444b8d5302a62eb4346833f0d3a17841c1400390a200bc00180530049000e01a80170006084c032804b05ed))) (q (q (ReplayFast.packedGroup 5 0x99400980910032012401880070d620a2c01c81b90356086c01d806f19e6261c01e8c6503e6293a01dc029006a01a41fc84a700ed00e6009801900720bda013c7db130e04cc4ba8026807314bc121819d0362261c099802793f6315c6318027149d00661ad801880430024010828f1aa2366c0488150804300c401c803b0b8e008404d403b8062001c01d40398062001c01c803b80e234143ed8987000a1f7a01cc00707f200d437885c700d202ec04e86e70fb500d60818c64806310a40df8a7b00f223d400982650562001c018803516b22754598804f1cd600145194035800e033c068881113f63194002804f149d00c600381bf14f6035c06c8811000a00ae069802a805f00243bb828f01d601ac0a8401b9d0228a2008c0090006003c02686af0afa142c00d815302da1e64017851b00860a441878311002204a2017cd5107c1006e378804d069a05a429a801b02a900ae5168b3501ba2cda014c0091425008e0118056804b23c40dd81b900261aac04b8979135d00560098035002a05da011c61d0f3e0d1401c84d307fa0f0a010c5c10d9a003c6f98e95048a25043f486f7087605b435c83d70d35005e12a80468017005c2c580070016005c2c580c70611005e00b80230042001c01240238b0e001c0428587000e2092010c1bf03460a8c1528cf7051a04c47464017802e160c003898b019a005e00385830929001e01180070042005c0678028800f005c08580070e99008606a80168037003c285804d1aa60bdc04c8015013e06aa00bc017130e008200bc197002e0244010802b0036099474681ef11ea003c06880d91466275453f839b014e343c5f2402b8042001c7404021800e28a400b802104c9008e00b82648043065c0ca808b005200840698bfc8043065c642842901223504014802101a6293a010c1970052321467b828f0042034c6334021832e006c4088029190a10a435780d3153627ec0cb801b102200a46428e8d03de396447a802119ee0a3c13d80db0736034c4d2802308de03b409681450fc60f7c1f685e918c9008e053857706e61d9c3b4876b0dfa1c1c67987bb1d32008c3f68061007a18e415a83eb060a0292014c197190a33dc147827b037e006c2c185870122065400380db0aee28b459b89cf11461fcc1cd80a706e61d9c3b586fd0f76008c0548636804300c41668e68803b090c057401b8de2065a00bcb67003a065c00988f5002e1c942c08197002e007400d8e0714ad005e0cb801311ea261c00b8581000a065c01080d7003631a2010c01b172d005e0cb8013000a23d400b82d28037004c70a817900420d340a3801a8043004c70a83210c66) (ReplayFast.packedGroup 4 0x6c747819106c60a4426e80790012064400580bd0022315c1e5806d030a170c21588088023034c177807b165d001601084dd001200a40108005054a006c1518265001627743ed815301563b3c0a881b9002e063c22d81ef0002004403780830e0e0b3c019812d01d2367c1ef8067021900460148069004600446488076800b006c01082650016026c00f80bd13ba1f6c04a8005068e25d40d280408047171c470809c8043099400580d101b2035400d8e5b130e29fc5ad8b050c4201ec05e8b4c803709cc4d180228007065c001801a8033026c24d85c68007000c1394011893e18b401a40038de200a400c81531aa6001c3ed8003002206fc53d85c7015a0a9401680a0802300643ed800500220314001802100a2171c0a480750eee1c6405383a503de343c194402180321f6c0028011018a001c0108a7b051e06c44c3815b0056001c07e877302b6009c1328bef010203ec4fc4021930e0082008c95f00210086003801900e234140ad87db000a00ac008802111e206c40134021804223a2015c5bd12ea0154009826517de2e6a013c013004e034c51680b1165d006600c80d90032001c048802b001229ec1478d51037a0542010c26517de3adc0a14019804209945b3802104ca004c04880191a260124017803101121f6a018c0290042)) (q (ReplayFast.packedGroup 3 0x9cc000879f090a1ddc147805700e603c2000c00511ea09cc6a980070002006403f86f30052354c00081af0436007401e828b1bbd001600280d106c601e400282730026003c0048265000e02f4069852f18ad00161398013001e00241328007000a2cc459b861f017a14bc5974005805209cc0038001000a01fc37980a1130d002630784dc800b18b473c400186c6000435787da8003000400988f5130e0014000801311ea00dc1b18d2f0191001642880090002004c47a88f103721864689852f00b206841bd83a7075200943788ce9122e10bc02980e7002a049a000c6f104ca008400288f5037e0f0400081a70196) (ReplayFast.packedGroup 0 0x18005001a00047288006800b0014003c00d000238da002c05f0003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23036 : (runProg 6 (evenMask 217) (s23036,get4 s23036 0) p23036).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6249 := (m.poolC false [10, 24] [15] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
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
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h66 h75 h82 h89 h105 h114 h115 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s23036 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z3879,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u82 Z1127 82),(R Z6836 u89 89),(R u82 Z1127 82),(R u82 Z1127 82)⟩,⟨Z1968,(R Z7638 u89 89),Z1968,Z1968⟩,(R u119 (R Z2835 u115 115) 119)⟩,⟨⟨Z308,Z4664,Z308,Z308⟩,⟨Z1330,(R Z7062 u75 75),Z1330,Z1330⟩,⟨Z2180,(R Z7734 u105 105),Z2180,Z2180⟩,Z3103⟩,⟨⟨Z591,Z5230,Z591,Z591⟩,⟨(R u32 Z1532 32),(R Z7297 u75 75),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u48 Z2349 48),Z3359⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6250 u75 75) u89 89),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1770,Z7424,Z1770,Z1770⟩,(R u49 Z2577 49),Z3666⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4120,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1154,Z6883,Z1154,Z1154⟩,⟨Z2010,Z7662,Z2010,Z2010⟩,(R u49 Z2902 49)⟩,⟨⟨Z351,Z4774,Z351,Z351⟩,⟨Z1383,(R Z7125 u89 89),Z1383,Z1383⟩,⟨Z2209,Z7771,Z2209,Z2209⟩,(R Z3157 u121 121)⟩,⟨⟨Z660,Z5298,Z660,Z660⟩,⟨(R u32 Z1576 32),(R Z7333 u75 75),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u112 Z2387 112),Z3452⟩,⟨⟨Z967,(R (R Z6505 u89 89) u105 105),Z967,Z967⟩,⟨Z1831,Z7447,Z1831,Z1831⟩,(R (R Z2675 u114 114) u115 115),Z3758⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4252,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1191,Z6945,Z1191,Z1191⟩,⟨(R u48 Z2044 48),(R Z7692 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z2991⟩,⟨⟨Z403,Z4969,Z403,Z403⟩,⟨(R u96 Z1446 96),(R Z7155 u105 105),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2261 48),(R Z7798 u105 105),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3208⟩,⟨⟨Z702,Z5720,Z702,Z702⟩,⟨Z1624,(R (R Z7355 u75 75) u105 105),Z1624,Z1624⟩,(R u112 Z2429 112),Z3525⟩,⟨⟨Z1022,(R Z6641 u105 105),Z1022,Z1022⟩,⟨Z1868,(R Z7567 u89 89),Z1868,Z1868⟩,(R u119 (R u113 Z2718 113) 119),Z3800⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4528,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u96 Z1242 96),Z7001,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u9 Z2087 9),(R Z7711 u89 89),(R u9 Z2087 9),(R u9 Z2087 9)⟩,Z3044⟩,⟨⟨Z472,Z5145,Z472,Z472⟩,⟨Z1500,Z7217,Z1500,Z1500⟩,⟨Z2311,(R Z7831 u105 105),Z2311,Z2311⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z740,Z5992,Z740,Z740⟩,⟨(R u96 Z1658 96),(R Z7386 u75 75),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u112 Z2473 112),Z3619⟩,⟨⟨Z1071,Z6787,Z1071,Z1071⟩,⟨Z1927,(R Z7598 u105 105),Z1927,Z1927⟩,Z2774,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3885,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1131,(R Z6849 u105 105),Z1131,Z1131⟩,⟨Z1972,Z7644,Z1972,Z1972⟩,Z2840⟩,⟨⟨Z330,Z4688,Z330,Z330⟩,⟨Z1349,Z7073,Z1349,Z1349⟩,⟨(R Z2184 u105 105),Z7743,(R Z2184 u105 105),(R Z2184 u105 105)⟩,Z3109⟩,⟨⟨Z617,Z5260,Z617,Z617⟩,⟨(R u96 Z1547 96),(R Z7320 u75 75),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u48 Z2359 48),Z3378⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z6265 u75 75) u105 105),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1791 u3 3) u33 33),(R Z7434 u89 89),(R (R Z1791 u3 3) u33 33),(R (R Z1791 u3 3) u33 33)⟩,(R u49 Z2590 49),Z3680⟩⟩,⟨⟨⟨Z172,Z4164,Z172,Z172⟩,⟨(R Z1173 u55 55),Z6896,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2016,(R Z7668 u105 105),Z2016,Z2016⟩,(R u49 Z2910 49)⟩,⟨⟨Z372,Z4816,Z372,Z372⟩,⟨(R (R Z1409 u75 75) u89 89),Z7129,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2232,(R Z7777 u105 105),Z2232,Z2232⟩,Z3166⟩,⟨⟨(R Z669 u73 73),Z5306,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1581 32),(R Z7342 u75 75),(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2401,Z3460⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z6533,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1846,(R Z7454 u105 105),Z1846,Z1846⟩,(R Z2680 u114 114),Z3762⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4396,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1195,(R Z6975 u105 105),Z1195,Z1195⟩,⟨(R u112 Z2058 112),(R Z7697 u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R (R Z2996 u114 114) u121 121)⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z5062,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u96 Z1456 96),Z7165,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2275 112),Z7806,(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R Z3235 u55 55)⟩,⟨⟨Z715,Z5738,Z715,Z715⟩,⟨(R u32 Z1633 32),(R Z7368 u75 75),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u112 Z2433 112),Z3536⟩,⟨⟨(R u82 Z1029 82),Z6746,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1873,Z7576,Z1873,Z1873⟩,(R u113 Z2725 113),Z3826⟩⟩,⟨⟨⟨Z276,Z4568,Z276,Z276⟩,⟨Z1255,(R Z7016 u105 105),Z1255,Z1255⟩,⟨(R u9 Z2096 9),(R (R Z7716 u89 89) u105 105),(R u9 Z2096 9),(R u9 Z2096 9)⟩,(R (R Z3049 u115 115) u121 121)⟩,⟨⟨Z504,Z5160,Z504,Z504⟩,⟨Z1507,Z7224,Z1507,Z1507⟩,Z2315,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z764,Z6062,Z764,Z764⟩,⟨Z1712,(R Z7396 u75 75),Z1712,Z1712⟩,(R u112 Z2478 112),Z3635⟩,⟨⟨(R Z1091 u81 81),(R Z6811 u105 105),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1934,Z7611,Z1934,Z1934⟩,(R Z2781 u114 114),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4016,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u82 Z1138 82),Z6861,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1977,Z7652,Z1977,Z1977⟩,(R u119 Z2867 119)⟩,⟨⟨Z334,Z4732,Z334,Z334⟩,⟨(R Z1356 u89 89),(R Z7100 u105 105),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2191,(R Z7751 u105 105),Z2191,Z2191⟩,Z3130⟩,⟨⟨Z622,Z5265,Z622,Z622⟩,⟨(R u96 Z1558 96),(R Z7324 u75 75),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u48 Z2363 48),Z3395⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R Z6282 u75 75),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1814 u115 115),(R Z7438 u89 89),(R Z1814 u115 115),(R Z1814 u115 115)⟩,Z2648,Z3708⟩⟩,⟨⟨⟨Z176,Z4184,Z176,Z176⟩,⟨(R u119 Z1181 119),(R Z6924 u75 75),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2021,Z7676,Z2021,Z2021⟩,Z2965⟩,⟨⟨Z380,Z4910,Z380,Z380⟩,⟨(R u32 Z1419 32),Z7135,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R Z2241 u75 75) u105 105),Z7784,(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,Z3184⟩,⟨⟨Z677,Z5374,Z677,Z677⟩,⟨(R u96 Z1601 96),(R (R (R Z7346 u75 75) u89 89) u105 105),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u48 Z2405 48),Z3506⟩,⟨⟨Z989,(R Z6543 u105 105),Z989,Z989⟩,⟨Z1856,Z7465,Z1856,Z1856⟩,(R u49 Z2688 49),Z3767⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4452,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1218 32),(R Z6986 u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2067 112),(R Z7702 u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3009⟩,⟨⟨(R u9 (R u1 Z420 1) 9),Z5103,(R u9 (R u1 Z420 1) 9),(R u9 (R u1 Z420 1) 9)⟩,⟨Z1471,(R Z7175 u75 75),Z1471,Z1471⟩,⟨(R u112 Z2285 112),(R Z7818 u105 105),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u119 Z3252 119)⟩,⟨⟨Z720,Z5746,Z720,Z720⟩,⟨(R u96 Z1645 96),(R Z7372 u75 75),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u112 Z2437 112),Z3566⟩,⟨⟨Z1040,(R Z6770 u75 75),Z1040,Z1040⟩,⟨Z1899,(R (R Z7581 u89 89) u105 105),Z1899,Z1899⟩,Z2750,Z3831⟩⟩,⟨⟨⟨Z289,Z4600,Z289,Z289⟩,⟨(R u9 Z1264 9),(R Z7037 u75 75),(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨Z2144,(R Z7721 u89 89),Z2144,Z2144⟩,Z3067⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5183,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R Z1514 u89 89),(R (R Z7241 u89 89) u105 105),(R Z1514 u89 89),(R Z1514 u89 89)⟩,Z2336,Z3326⟩,⟨⟨(R Z772 u75 75),(R Z6125 u89 89),(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z7413,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R u112 Z2485 112),Z3642⟩,⟨⟨Z1104,(R Z6822 u105 105),Z1104,Z1104⟩,⟨Z1951,(R Z7616 u105 105),Z1951,Z1951⟩,(R u119 Z2815 119),Z3870⟩⟩⟩,⟨⟨⟨⟨Z158,Z4084,Z158,Z158⟩,⟨Z1145,(R Z6868 u105 105),Z1145,Z1145⟩,⟨Z1992,Z7658,Z1992,Z1992⟩,Z2892⟩,⟨⟨Z347,Z4757,Z347,Z347⟩,⟨Z1375,(R Z7120 u89 89),Z1375,Z1375⟩,⟨Z2203,Z7758,Z2203,Z2203⟩,(R Z3152 u121 121)⟩,⟨⟨(R u9 Z630 9),Z5272,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨Z1572,(R Z7329 u75 75),Z1572,Z1572⟩,(R u112 Z2377 112),Z3434⟩,⟨⟨Z954,(R Z6406 u89 89),Z954,Z954⟩,⟨Z1821,(R Z7443 u89 89),Z1821,Z1821⟩,(R Z2652 u50 50),Z3721⟩⟩,⟨⟨⟨Z187,Z4220,Z187,Z187⟩,⟨(R u119 Z1187 119),Z6936,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R u48 Z2035 48),(R Z7688 u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R Z2971 u50 50)⟩,⟨⟨Z386,Z4929,Z386,Z386⟩,⟨(R u32 Z1432 32),Z7143,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2249 48),Z7790,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3193⟩,⟨⟨Z693,Z5543,Z693,Z693⟩,⟨(R u96 Z1605 96),(R (R Z7351 u75 75) u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u48 Z2409 48),Z3519⟩,⟨⟨(R u82 Z1016 82),(R Z6575 u105 105),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1860,(R Z7473 u105 105),Z1860,Z1860⟩,(R u119 (R u113 Z2708 113) 119),Z3774⟩⟩,⟨⟨⟨Z244,Z4492,Z244,Z244⟩,⟨(R u96 Z1235 96),(R Z6991 u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2074 112),(R Z7706 u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3025⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z5140,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨Z1483,(R Z7186 u75 75),Z1483,Z1483⟩,⟨Z2300,(R Z7824 u105 105),Z2300,Z2300⟩,(R u119 Z3257 119)⟩,⟨⟨Z736,Z5816,Z736,Z736⟩,⟨(R u96 Z1650 96),(R (R Z7378 u75 75) u105 105),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u48 Z2458 48),Z3615⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R Z6778 u75 75),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1920,(R Z7586 u89 89),Z1920,Z1920⟩,(R Z2757 u50 50),Z3847⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4628,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R Z1276 u17 17),(R (R Z7057 u75 75) u89 89),(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨Z2159,(R Z7726 u89 89),Z2159,Z2159⟩,Z3082⟩,⟨⟨Z531,Z5203,Z531,Z531⟩,⟨(R u32 Z1520 32),(R Z7272 u105 105),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R Z2343 u105 105),Z3337⟩,⟨⟨Z777,Z6221,Z777,Z777⟩,⟨(R (R Z1761 u66 66) u114 114),Z7417,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,(R u49 Z2499 49),Z3651⟩,⟨⟨(R Z1121 u18 18),(R Z6831 u89 89),(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨Z1957,(R Z7634 u89 89),Z1957,Z1957⟩,(R u119 Z2822 119),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3880,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u82 Z1128 82),(R Z6837 u89 89),(R u82 Z1128 82),(R u82 Z1128 82)⟩,⟨Z1969,(R Z7640 u89 89),Z1969,Z1969⟩,(R u119 (R Z2836 u115 115) 119)⟩,⟨⟨Z309,Z4668,Z309,Z309⟩,⟨(R Z1333 u18 18),(R Z7065 u75 75),(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨Z2181,Z7735,Z2181,Z2181⟩,Z3104⟩,⟨⟨(R Z612 u75 75),Z5242,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u32 Z1533 32),(R Z7299 u75 75),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u48 Z2350 48),Z3372⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6252 u75 75) u89 89),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1786 u33 33),Z7425,(R Z1786 u33 33),(R Z1786 u33 33)⟩,(R u49 Z2578 49),Z3668⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4140,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1159,(R Z6890 u89 89),Z1159,Z1159⟩,⟨(R u119 Z2013 119),Z7665,(R u119 Z2013 119),(R u119 Z2013 119)⟩,(R u49 Z2904 49)⟩,⟨⟨Z352,Z4779,Z352,Z352⟩,⟨Z1395,(R Z7126 u89 89),Z1395,Z1395⟩,⟨Z2212,Z7773,Z2212,Z2212⟩,Z3158⟩,⟨⟨(R Z665 u73 73),Z5303,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1577 32),(R (R Z7336 u75 75) u105 105),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u112 Z2388 112),Z3454⟩,⟨⟨Z968,(R (R Z6506 u89 89) u105 105),Z968,Z968⟩,⟨Z1833,Z7451,Z1833,Z1833⟩,(R (R Z2676 u114 114) u115 115),Z3759⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4288,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u119 Z1192 119),(R Z6960 u89 89),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u48 Z2045 48),(R Z7694 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R (R Z2993 u114 114) u121 121)⟩,⟨⟨Z404,Z4971,Z404,Z404⟩,⟨(R u96 Z1450 96),(R Z7156 u105 105),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2269 112),(R Z7800 u105 105),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3210⟩,⟨⟨Z703,Z5724,Z703,Z703⟩,⟨(R u32 Z1628 32),(R Z7361 u75 75),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u112 Z2430 112),Z3528⟩,⟨⟨Z1024,(R Z6720 u89 89),Z1024,Z1024⟩,⟨Z1869,Z7569,Z1869,Z1869⟩,(R u119 (R u113 Z2719 113) 119),Z3810⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4536,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1244 96),(R Z7002 u105 105),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2089,(R (R Z7712 u89 89) u105 105),Z2089,Z2089⟩,(R (R Z3046 u115 115) u121 121)⟩,⟨⟨Z475,Z5146,Z475,Z475⟩,⟨Z1501,Z7219,Z1501,Z1501⟩,⟨Z2312,(R Z7832 u105 105),Z2312,Z2312⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z746,Z5996,Z746,Z746⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7387 u75 75),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u112 Z2474 112),Z3620⟩,⟨⟨Z1077,Z6791,Z1077,Z1077⟩,⟨Z1930,Z7599,Z1930,Z1930⟩,Z2775,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3886,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u82 Z1133 82),Z6853,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z1973,(R Z7645 u105 105),Z1973,Z1973⟩,(R Z2864 u55 55)⟩,⟨⟨Z331,Z4692,Z331,Z331⟩,⟨(R u82 Z1350 82),Z7076,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R Z2186 u105 105),Z7747,(R Z2186 u105 105),(R Z2186 u105 105)⟩,Z3115⟩,⟨⟨Z618,Z5262,Z618,Z618⟩,⟨(R u96 Z1548 96),(R (R Z7321 u75 75) u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u48 Z2360 48),Z3380⟩,⟨⟨(R u82 Z920 82),(R (R Z6266 u75 75) u105 105),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1796,(R Z7435 u89 89),Z1796,Z1796⟩,(R u49 Z2591 49),Z3684⟩⟩,⟨⟨⟨Z173,Z4168,Z173,Z173⟩,⟨Z1177,Z6898,Z1177,Z1177⟩,⟨(R u119 Z2017 119),(R Z7670 u105 105),(R u119 Z2017 119),(R u119 Z2017 119)⟩,(R u49 Z2911 49)⟩,⟨⟨Z374,Z4854,Z374,Z374⟩,⟨(R (R Z1410 u75 75) u89 89),(R Z7130 u105 105),(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R (R Z2237 u75 75) u105 105),(R Z7779 u105 105),(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,Z3167⟩,⟨⟨(R Z670 u73 73),Z5330,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1582 32),(R (R Z7343 u75 75) u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u48 Z2402 48),Z3467⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z6535,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨Z1847,Z7455,Z1847,Z1847⟩,Z2681,Z3763⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4400,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1209 32),(R Z6983 u89 89),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2061 112),(R (R Z7698 u89 89) u105 105),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R (R Z2997 u114 114) u121 121)⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z5068,(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨(R u96 Z1457 96),Z7171,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2279 112),Z7807,(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R Z3236 u55 55)⟩,⟨⟨Z716,Z5743,Z716,Z716⟩,⟨(R u32 Z1642 32),(R Z7369 u75 75),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u112 Z2434 112),Z3559⟩,⟨⟨(R u82 Z1030 82),Z6751,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z7578 u89 89),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,(R u113 Z2726 113),Z3827⟩⟩,⟨⟨⟨Z281,Z4584,Z281,Z281⟩,⟨Z1258,(R Z7019 u105 105),Z1258,Z1258⟩,⟨(R u9 Z2102 9),(R (R Z7717 u89 89) u105 105),(R u9 Z2102 9),(R u9 Z2102 9)⟩,(R (R Z3051 u115 115) u121 121)⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5167,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1508,Z7226,Z1508,Z1508⟩,Z2318,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z765,Z6064,Z765,Z765⟩,⟨Z1723,(R Z7397 u75 75),Z1723,Z1723⟩,(R u112 Z2480 112),Z3637⟩,⟨⟨(R Z1093 u81 81),Z6813,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1942,(R Z7612 u105 105),Z1942,Z1942⟩,(R Z2782 u114 114),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z4028,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u82 Z1139 82),(R Z6863 u105 105),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z1978,(R Z7653 u105 105),Z1978,Z1978⟩,(R u119 Z2870 119)⟩,⟨⟨Z335,Z4734,Z335,Z335⟩,⟨Z1360,(R Z7107 u89 89),Z1360,Z1360⟩,⟨Z2192,(R Z7752 u105 105),Z2192,Z2192⟩,Z3133⟩,⟨⟨(R u9 Z624 9),Z5266,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1559 96),(R (R Z7325 u75 75) u105 105),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u48 Z2364 48),Z3397⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R Z6306 u89 89),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1815 u115 115),(R Z7439 u89 89),(R Z1815 u115 115),(R Z1815 u115 115)⟩,(R Z2649 u50 50),Z3710⟩⟩,⟨⟨⟨Z184,Z4188,Z184,Z184⟩,⟨(R u119 Z1184 119),(R (R Z6925 u75 75) u105 105),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u119 Z2022 119),Z7677,(R u119 Z2022 119),(R u119 Z2022 119)⟩,(R Z2967 u50 50)⟩,⟨⟨Z382,Z4916,Z382,Z382⟩,⟨(R u32 Z1425 32),(R Z7138 u105 105),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2242,Z7785,Z2242,Z2242⟩,Z3189⟩,⟨⟨Z678,Z5459,Z678,Z678⟩,⟨(R u96 Z1602 96),(R (R Z7347 u75 75) u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u48 Z2406 48),Z3510⟩,⟨⟨Z999,Z6548,Z999,Z999⟩,⟨Z1857,(R Z7468 u105 105),Z1857,Z1857⟩,(R u49 Z2698 49),Z3769⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4464,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u32 Z1221 32),(R Z6987 u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2070 112),(R Z7703 u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3020⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z5104,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨Z1476,(R (R Z7177 u75 75) u89 89),Z1476,Z1476⟩,⟨(R u112 Z2286 112),(R Z7820 u105 105),(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R u119 Z3254 119)⟩,⟨⟨Z721,Z5797,Z721,Z721⟩,⟨(R u96 Z1646 96),(R Z7375 u75 75),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2453,Z3572⟩,⟨⟨Z1042,(R Z6771 u75 75),Z1042,Z1042⟩,⟨Z1905,(R Z7582 u89 89),Z1905,Z1905⟩,Z2754,Z3832⟩⟩,⟨⟨⟨Z293,Z4604,Z293,Z293⟩,⟨(R u9 Z1266 9),(R Z7042 u89 89),(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨Z2145,(R Z7722 u89 89),Z2145,Z2145⟩,Z3075⟩,⟨⟨Z518,Z5184,Z518,Z518⟩,⟨(R Z1515 u89 89),(R Z7242 u89 89),(R Z1515 u89 89),(R Z1515 u89 89)⟩,Z2337,Z3328⟩,⟨⟨(R Z773 u75 75),(R Z6141 u105 105),(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z7414,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R u112 Z2487 112),Z3644⟩,⟨⟨Z1105,Z6828,Z1105,Z1105⟩,⟨Z1954,(R Z7617 u105 105),Z1954,Z1954⟩,(R u119 Z2816 119),Z3871⟩⟩⟩,⟨⟨⟨⟨Z159,Z4088,Z159,Z159⟩,⟨Z1148,Z6873,Z1148,Z1148⟩,⟨(R Z2002 u55 55),Z7659,(R Z2002 u55 55),(R Z2002 u55 55)⟩,(R u49 Z2895 49)⟩,⟨⟨Z348,Z4763,Z348,Z348⟩,⟨Z1376,(R (R Z7121 u89 89) u105 105),Z1376,Z1376⟩,⟨Z2204,Z7760,Z2204,Z2204⟩,(R Z3153 u121 121)⟩,⟨⟨(R u9 Z631 9),Z5280,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u32 Z1573 32),(R Z7330 u75 75),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u112 Z2378 112),Z3436⟩,⟨⟨(R (R Z959 u3 3) u17 17),(R Z6449 u89 89),(R (R Z959 u3 3) u17 17),(R (R Z959 u3 3) u17 17)⟩,⟨Z1822,Z7444,Z1822,Z1822⟩,Z2672,Z3724⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4228,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1188,Z6937,Z1188,Z1188⟩,⟨(R u48 Z2038 48),(R Z7689 u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z2984⟩,⟨⟨Z391,Z4932,Z391,Z391⟩,⟨(R u96 Z1440 96),Z7147,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2253 48),Z7794,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3202⟩,⟨⟨Z694,Z5603,Z694,Z694⟩,⟨(R u96 Z1606 96),(R (R Z7352 u75 75) u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u48 Z2410 48),Z3521⟩,⟨⟨(R u82 Z1017 82),Z6580,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1865,Z7481,Z1865,Z1865⟩,(R u113 Z2712 113),Z3793⟩⟩,⟨⟨⟨Z247,Z4508,Z247,Z247⟩,⟨(R u96 Z1236 96),Z6992,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2076 112),(R Z7707 u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3031⟩,⟨⟨Z459,Z5142,Z459,Z459⟩,⟨Z1484,(R Z7191 u89 89),Z1484,Z1484⟩,⟨Z2303,(R Z7825 u105 105),Z2303,Z2303⟩,Z3260⟩,⟨⟨Z737,Z5869,Z737,Z737⟩,⟨(R u96 Z1652 96),(R (R Z7380 u75 75) u105 105),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u48 Z2461 48),Z3616⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R Z6782 u89 89),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1922,(R Z7587 u89 89),Z1922,Z1922⟩,(R Z2759 u50 50),Z3852⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4632,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1307,(R Z7059 u75 75),Z1307,Z1307⟩,⟨Z2162,(R Z7730 u89 89),Z2162,Z2162⟩,Z3087⟩,⟨⟨Z565,Z5211,Z565,Z565⟩,⟨(R u32 Z1522 32),(R Z7276 u105 105),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R Z2346 u105 105),Z3339⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6234 u75 75),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1762 u66 66) u114 114),Z7418,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),Z3661⟩,⟨⟨(R u82 Z1122 82),(R (R Z6832 u89 89) u105 105),(R u82 Z1122 82),(R u82 Z1122 82)⟩,⟨Z1962,(R Z7635 u89 89),Z1962,Z1962⟩,(R u119 Z2823 119),Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3881,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1129,(R Z6838 u89 89),Z1129,Z1129⟩,⟨Z1970,(R Z7641 u89 89),Z1970,Z1970⟩,(R u119 (R Z2838 u115 115) 119)⟩,⟨⟨Z310,Z4672,Z310,Z310⟩,⟨(R u82 Z1347 82),(R Z7067 u75 75),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2182,Z7738,Z2182,Z2182⟩,Z3105⟩,⟨⟨(R Z614 u75 75),Z5247,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u32 Z1535 32),(R (R Z7300 u75 75) u105 105),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u48 Z2351 48),Z3373⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6255 u75 75),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1788 u3 3) u33 33),(R Z7427 u105 105),(R (R Z1788 u3 3) u33 33),(R (R Z1788 u3 3) u33 33)⟩,(R u49 Z2579 49),Z3670⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4148,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1160,Z6892,Z1160,Z1160⟩,⟨Z2014,Z7666,Z2014,Z2014⟩,(R u49 Z2907 49)⟩,⟨⟨Z353,Z4785,Z353,Z353⟩,⟨Z1404,(R Z7127 u89 89),Z1404,Z1404⟩,⟨Z2214,Z7775,Z2214,Z2214⟩,Z3163⟩,⟨⟨(R Z666 u73 73),Z5304,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1578 32),(R Z7337 u75 75),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2389 112),Z3456⟩,⟨⟨Z970,(R (R Z6507 u89 89) u105 105),Z970,Z970⟩,⟨Z1834,Z7452,Z1834,Z1834⟩,(R (R Z2677 u114 114) u115 115),Z3760⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4344,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u119 Z1193 119),(R Z6964 u105 105),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u48 Z2048 48),(R Z7695 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R (R Z2994 u114 114) u121 121)⟩,⟨⟨Z405,Z5007,Z405,Z405⟩,⟨(R u96 Z1451 96),(R Z7157 u105 105),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2273 112),(R Z7801 u105 105),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3211⟩,⟨⟨Z704,Z5727,Z704,Z704⟩,⟨(R u32 Z1629 32),(R (R Z7363 u75 75) u105 105),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u112 Z2431 112),Z3531⟩,⟨⟨(R u82 Z1027 82),(R Z6737 u89 89),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1870,(R Z7571 u105 105),Z1870,Z1870⟩,(R u119 (R u113 Z2720 113) 119),Z3813⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4556,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1245 96),Z7003,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u9 Z2090 9),(R (R Z7713 u89 89) u105 105),(R u9 Z2090 9),(R u9 Z2090 9)⟩,(R (R Z3047 u115 115) u121 121)⟩,⟨⟨Z498,Z5147,Z498,Z498⟩,⟨Z1502,(R Z7220 u105 105),Z1502,Z1502⟩,⟨Z2313,Z7852,Z2313,Z2313⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z748,Z6008,Z748,Z748⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7391 u75 75),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u112 Z2476 112),Z3632⟩,⟨⟨(R Z1089 u81 81),(R Z6807 u89 89),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1931,Z7603,Z1931,Z1931⟩,Z2776,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4008,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u82 Z1134 82),(R Z6856 u105 105),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1974,Z7647,Z1974,Z1974⟩,(R Z2865 u55 55)⟩,⟨⟨Z332,Z4704,Z332,Z332⟩,⟨(R u82 Z1351 82),Z7079,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R Z2187 u105 105),(R Z7748 u105 105),(R Z2187 u105 105),(R Z2187 u105 105)⟩,Z3121⟩,⟨⟨(R u9 Z619 9),Z5263,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1556 96),(R Z7322 u75 75),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u48 Z2361 48),Z3392⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R Z6268 u75 75) u105 105),(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨Z1798,(R Z7436 u89 89),Z1798,Z1798⟩,Z2628,Z3703⟩⟩,⟨⟨⟨Z174,Z4172,Z174,Z174⟩,⟨(R u119 Z1178 119),(R (R Z6921 u75 75) u89 89),(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R u119 Z2019 119),(R Z7671 u105 105),(R u119 Z2019 119),(R u119 Z2019 119)⟩,(R u49 Z2913 49)⟩,⟨⟨Z377,Z4860,Z377,Z377⟩,⟨(R (R Z1412 u75 75) u89 89),Z7132,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R (R Z2238 u75 75) u105 105),(R Z7780 u105 105),(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,Z3181⟩,⟨⟨Z671,Z5338,Z671,Z671⟩,⟨(R u96 Z1599 96),(R (R Z7344 u75 75) u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u48 Z2403 48),Z3498⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z6536,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨Z1848,Z7458,Z1848,Z1848⟩,(R u49 Z2686 49),Z3764⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4432,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1210 32),(R Z6984 u89 89),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2064 112),(R Z7699 u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z2999⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z5071,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u96 Z1458 96),Z7172,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2280 112),Z7810,(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u119 Z3248 119)⟩,⟨⟨Z718,Z5744,Z718,Z718⟩,⟨(R u96 Z1643 96),(R (R Z7370 u75 75) u105 105),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u112 Z2435 112),Z3561⟩,⟨⟨(R u82 Z1031 82),(R Z6767 u75 75),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z7579 u89 89),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,Z2734,Z3829⟩⟩,⟨⟨⟨Z282,Z4588,Z282,Z282⟩,⟨(R u9 Z1260 9),(R Z7020 u105 105),(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨(R Z2104 u33 33),(R Z7718 u89 89),(R Z2104 u33 33),(R Z2104 u33 33)⟩,Z3052⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5173,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1512,(R Z7231 u105 105),Z1512,Z1512⟩,Z2330,Z3320⟩,⟨⟨Z770,Z6109,Z770,Z770⟩,⟨(R (R Z1733 u33 33) u50 50),Z7411,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R u112 Z2481 112),Z3639⟩,⟨⟨(R Z1094 u81 81),(R Z6818 u89 89),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1943,(R Z7613 u105 105),Z1943,Z1943⟩,(R Z2783 u114 114),Z3868⟩⟩⟩,⟨⟨⟨⟨(R Z139 u75 75),Z4044,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R u82 Z1140 82),(R Z6866 u105 105),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z1988,Z7654,Z1988,Z1988⟩,(R u119 Z2872 119)⟩,⟨⟨Z343,Z4737,Z343,Z343⟩,⟨Z1369,(R Z7118 u89 89),Z1369,Z1369⟩,⟨Z2197,(R Z7753 u105 105),Z2197,Z2197⟩,Z3145⟩,⟨⟨(R u9 Z625 9),Z5267,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1560 96),(R Z7326 u75 75),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2375 112),Z3399⟩,⟨⟨Z936,Z6314,Z936,Z936⟩,⟨(R Z1817 u115 115),(R Z7441 u89 89),(R Z1817 u115 115),(R Z1817 u115 115)⟩,(R Z2650 u50 50),Z3716⟩⟩,⟨⟨⟨Z185,Z4212,Z185,Z185⟩,⟨Z1185,(R Z6927 u75 75),Z1185,Z1185⟩,⟨(R u119 Z2023 119),Z7681,(R u119 Z2023 119),(R u119 Z2023 119)⟩,(R Z2968 u50 50)⟩,⟨⟨Z383,Z4923,Z383,Z383⟩,⟨(R u32 Z1430 32),Z7139,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2243 48),Z7786,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3190⟩,⟨⟨Z679,Z5530,Z679,Z679⟩,⟨(R u96 Z1603 96),(R (R Z7348 u75 75) u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u48 Z2407 48),Z3512⟩,⟨⟨(R Z1010 u18 18),Z6557,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z1858,(R Z7471 u105 105),Z1858,Z1858⟩,(R u49 Z2699 49),Z3771⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4468,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1229 96),(R Z6989 u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2071 112),(R Z7704 u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3021⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z5127,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨Z1480,(R Z7179 u75 75),Z1480,Z1480⟩,⟨(R u112 Z2287 112),(R Z7821 u105 105),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u119 Z3255 119)⟩,⟨⟨Z723,Z5809,Z723,Z723⟩,⟨(R u96 Z1648 96),(R Z7376 u75 75),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u48 Z2456 48),Z3613⟩,⟨⟨Z1044,(R (R Z6772 u75 75) u105 105),Z1044,Z1044⟩,⟨Z1911,(R Z7583 u89 89),Z1911,Z1911⟩,(R Z2755 u50 50),Z3842⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4616,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u9 Z1270 9),(R Z7055 u75 75),(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨Z2146,(R Z7724 u89 89),Z2146,Z2146⟩,Z3077⟩,⟨⟨Z519,Z5185,Z519,Z519⟩,⟨(R Z1517 u89 89),Z7248,(R Z1517 u89 89),(R Z1517 u89 89)⟩,Z2341,Z3333⟩,⟨⟨Z774,Z6193,Z774,Z774⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z7415,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R u49 Z2495 49),Z3645⟩,⟨⟨Z1115,(R Z6829 u89 89),Z1115,Z1115⟩,⟨Z1955,Z7621,Z1955,Z1955⟩,(R u119 Z2817 119),Z3873⟩⟩⟩,⟨⟨⟨⟨Z160,Z4096,Z160,Z160⟩,⟨Z1149,Z6881,Z1149,Z1149⟩,⟨Z2004,(R Z7660 u105 105),Z2004,Z2004⟩,(R u49 Z2898 49)⟩,⟨⟨Z349,Z4768,Z349,Z349⟩,⟨Z1378,(R Z7122 u89 89),Z1378,Z1378⟩,⟨Z2205,(R Z7769 u105 105),Z2205,Z2205⟩,(R Z3154 u121 121)⟩,⟨⟨Z634,Z5287,Z634,Z634⟩,⟨(R u32 Z1574 32),(R Z7331 u75 75),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u112 Z2385 112),Z3437⟩,⟨⟨(R (R Z960 u3 3) u17 17),(R Z6451 u89 89),(R (R Z960 u3 3) u17 17),(R (R Z960 u3 3) u17 17)⟩,⟨Z1826,Z7445,Z1826,Z1826⟩,Z2673,Z3733⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4232,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u119 Z1189 119),(R Z6939 u105 105),(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R u48 Z2039 48),(R (R Z7690 u89 89) u105 105),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2985⟩,⟨⟨Z392,Z4938,Z392,Z392⟩,⟨(R u96 Z1444 96),Z7150,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2255 48),Z7796,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3206⟩,⟨⟨Z695,Z5658,Z695,Z695⟩,⟨(R u96 Z1607 96),(R Z7353 u75 75),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u48 Z2411 48),Z3522⟩,⟨⟨(R u82 Z1018 82),(R Z6630 u105 105),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1866,Z7482,Z1866,Z1866⟩,(R u113 Z2713 113),Z3794⟩⟩,⟨⟨⟨Z261,Z4512,Z261,Z261⟩,⟨(R u96 Z1238 96),(R Z6994 u105 105),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2084,(R Z7709 u89 89),Z2084,Z2084⟩,Z3032⟩,⟨⟨(R u9 Z460 9),Z5143,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨Z1485,Z7196,Z1485,Z1485⟩,⟨Z2305,(R Z7826 u105 105),Z2305,Z2305⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z738,Z5879,Z738,Z738⟩,⟨(R u96 Z1653 96),(R (R Z7381 u75 75) u105 105),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u48 Z2471 48),Z3617⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z6783,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1923,(R Z7590 u105 105),Z1923,Z1923⟩,Z2764,Z3854⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4652,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1317,(R Z7060 u75 75),Z1317,Z1317⟩,⟨Z2177,(R Z7731 u89 89),Z2177,Z2177⟩,Z3100⟩,⟨⟨Z588,Z5217,Z588,Z588⟩,⟨(R u32 Z1523 32),(R Z7294 u75 75),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R Z2347 u105 105),Z3352⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6245 u75 75),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1763 u66 66) u114 114),Z7422,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,(R u113 Z2516 113),Z3663⟩,⟨⟨Z1124,(R Z6833 u89 89),Z1124,Z1124⟩,⟨Z1963,(R (R Z7636 u89 89) u105 105),Z1963,Z1963⟩,(R u119 Z2833 119),Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81),Z3882,(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81),(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81)⟩,⟨Z1130,(R Z6841 u105 105),Z1130,Z1130⟩,⟨Z1971,(R Z7642 u89 89),Z1971,Z1971⟩,(R u119 (R Z2839 u115 115) 119)⟩,⟨⟨Z320,Z4676,Z320,Z320⟩,⟨(R u82 Z1348 82),(R Z7071 u89 89),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R Z2183 u105 105),(R Z7741 u105 105),(R Z2183 u105 105),(R Z2183 u105 105)⟩,Z3108⟩,⟨⟨(R Z616 u75 75),Z5253,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1546 96),(R Z7306 u75 75),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u48 Z2352 48),Z3375⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6258 u75 75),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1789 u3 3) u33 33),Z7429,(R (R Z1789 u3 3) u33 33),(R (R Z1789 u3 3) u33 33)⟩,(R u49 Z2589 49),Z3677⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4152,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1162,(R Z6894 u105 105),Z1162,Z1162⟩,⟨(R u119 Z2015 119),(R Z7667 u105 105),(R u119 Z2015 119),(R u119 Z2015 119)⟩,(R u49 Z2908 49)⟩,⟨⟨Z354,Z4791,Z354,Z354⟩,⟨(R (R Z1407 u75 75) u89 89),Z7128,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2223,(R Z7776 u105 105),Z2223,Z2223⟩,Z3165⟩,⟨⟨(R Z667 u73 73),Z5305,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1580 32),(R Z7341 u75 75),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2390 112),Z3458⟩,⟨⟨Z979,(R (R Z6508 u89 89) u105 105),Z979,Z979⟩,⟨Z1845,Z7453,Z1845,Z1845⟩,(R (R Z2678 u114 114) u115 115),Z3761⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4388,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u119 Z1194 119),(R Z6971 u89 89),(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u48 Z2050 48),(R Z7696 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z2995 u121 121)⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z5058,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R u96 Z1452 96),Z7161,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2274 112),(R Z7802 u105 105),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3234⟩,⟨⟨Z714,Z5733,Z714,Z714⟩,⟨(R u32 Z1631 32),(R Z7364 u75 75),(R u32 Z1631 32),(R u32 Z1631 32)⟩,(R u112 Z2432 112),Z3533⟩,⟨⟨(R u82 Z1028 82),Z6739,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z1871,Z7573,Z1871,Z1871⟩,(R u113 Z2724 113),Z3823⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4564,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1247 96),Z7006,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2095,(R (R Z7715 u89 89) u105 105),Z2095,Z2095⟩,(R Z3048 u121 121)⟩,⟨⟨Z501,Z5158,Z501,Z501⟩,⟨Z1506,Z7222,Z1506,Z1506⟩,Z2314,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z749,Z6042,Z749,Z749⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7395 u75 75),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u112 Z2477 112),Z3633⟩,⟨⟨(R Z1090 u81 81),Z6810,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1932,(R Z7605 u105 105),Z1932,Z1932⟩,Z2780,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4012,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1137,Z6857,Z1137,Z1137⟩,⟨Z1975,Z7651,Z1975,Z1975⟩,Z2866⟩,⟨⟨Z333,Z4708,Z333,Z333⟩,⟨(R u82 Z1353 82),(R Z7096 u89 89),(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2189,(R Z7749 u105 105),Z2189,Z2189⟩,Z3126⟩,⟨⟨Z621,Z5264,Z621,Z621⟩,⟨(R u96 Z1557 96),(R Z7323 u75 75),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u48 Z2362 48),Z3394⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R Z6274 u75 75),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1812 u115 115),(R (R Z7437 u89 89) u105 105),(R Z1812 u115 115),(R Z1812 u115 115)⟩,Z2647,Z3704⟩⟩,⟨⟨⟨Z175,Z4180,Z175,Z175⟩,⟨Z1180,(R Z6923 u75 75),Z1180,Z1180⟩,⟨(R u119 Z2020 119),(R Z7672 u105 105),(R u119 Z2020 119),(R u119 Z2020 119)⟩,Z2946⟩,⟨⟨Z379,Z4896,Z379,Z379⟩,⟨(R u32 Z1414 32),Z7134,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R (R Z2239 u75 75) u105 105),(R Z7781 u105 105),(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,Z3182⟩,⟨⟨Z676,Z5368,Z676,Z676⟩,⟨(R u96 Z1600 96),(R (R Z7345 u75 75) u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u48 Z2404 48),Z3500⟩,⟨⟨(R (R Z988 u81 81) u115 115),(R Z6541 u105 105),(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨Z1854,Z7460,Z1854,Z1854⟩,(R u49 Z2687 49),Z3765⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4436,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u32 Z1215 32),(R (R Z6985 u89 89) u105 105),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2065 112),(R Z7700 u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3007⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z5072,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨Z1466,(R Z7173 u75 75),Z1466,Z1466⟩,⟨(R u112 Z2281 112),Z7811,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3250⟩,⟨⟨Z719,Z5745,Z719,Z719⟩,⟨(R u96 Z1644 96),(R Z7371 u75 75),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u112 Z2436 112),Z3564⟩,⟨⟨Z1035,(R (R Z6768 u75 75) u89 89),Z1035,Z1035⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z7580 u89 89),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,Z2748,Z3830⟩⟩,⟨⟨⟨Z287,Z4596,Z287,Z287⟩,⟨Z1261,(R Z7021 u105 105),Z1261,Z1261⟩,⟨Z2136,(R Z7720 u89 89),Z2136,Z2136⟩,Z3054⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5178,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R Z1513 u89 89),(R Z7239 u89 89),(R Z1513 u89 89),(R Z1513 u89 89)⟩,Z2331,Z3322⟩,⟨⟨(R Z771 u75 75),Z6111,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z7412 u89 89),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,(R u112 Z2483 112),Z3641⟩,⟨⟨Z1095,Z6821,Z1095,Z1095⟩,⟨Z1948,(R Z7615 u105 105),Z1948,Z1948⟩,(R Z2785 u114 114),Z3869⟩⟩⟩,⟨⟨⟨⟨Z141,Z4048,Z141,Z141⟩,⟨Z1141,(R Z6867 u105 105),Z1141,Z1141⟩,⟨Z1990,Z7655,Z1990,Z1990⟩,(R u119 Z2873 119)⟩,⟨⟨Z344,Z4743,Z344,Z344⟩,⟨Z1374,(R Z7119 u89 89),Z1374,Z1374⟩,⟨Z2201,Z7754,Z2201,Z2201⟩,Z3146⟩,⟨⟨Z628,Z5269,Z628,Z628⟩,⟨(R u96 Z1561 96),(R Z7327 u75 75),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2376 112),Z3433⟩,⟨⟨Z945,Z6316,Z945,Z945⟩,⟨Z1818,(R Z7442 u89 89),Z1818,Z1818⟩,(R Z2651 u50 50),Z3719⟩⟩,⟨⟨⟨Z186,Z4216,Z186,Z186⟩,⟨Z1186,(R Z6935 u89 89),Z1186,Z1186⟩,⟨Z2025,Z7687,Z2025,Z2025⟩,(R Z2970 u50 50)⟩,⟨⟨Z385,Z4926,Z385,Z385⟩,⟨(R u32 Z1431 32),Z7140,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2247 48),Z7789,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3191⟩,⟨⟨Z680,Z5537,Z680,Z680⟩,⟨(R u96 Z1604 96),(R (R Z7350 u75 75) u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u48 Z2408 48),Z3517⟩,⟨⟨(R Z1015 u18 18),(R Z6573 u105 105),(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1859,(R Z7472 u105 105),Z1859,Z1859⟩,(R u49 Z2700 49),Z3773⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4480,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u96 Z1232 96),(R Z6990 u89 89),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2073 112),(R (R Z7705 u89 89) u105 105),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3023⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5133,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨Z1482,(R (R Z7181 u75 75) u105 105),Z1482,Z1482⟩,⟨Z2295,(R Z7822 u105 105),Z2295,Z2295⟩,Z3256⟩,⟨⟨Z735,Z5810,Z735,Z735⟩,⟨(R u96 Z1649 96),(R (R Z7377 u75 75) u105 105),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u48 Z2457 48),Z3614⟩,⟨⟨(R (R Z1063 u5 5) u17 17),(R Z6773 u75 75),(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1912,(R Z7585 u89 89),Z1912,Z1912⟩,(R Z2756 u50 50),Z3845⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4620,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u9 Z1273 9),(R Z7056 u75 75),(R u9 Z1273 9),(R u9 Z1273 9)⟩,⟨Z2156,(R Z7725 u89 89),Z2156,Z2156⟩,Z3080⟩,⟨⟨Z522,Z5186,Z522,Z522⟩,⟨(R Z1518 u89 89),(R Z7258 u105 105),(R Z1518 u89 89),(R Z1518 u89 89)⟩,(R Z2342 u105 105),Z3335⟩,⟨⟨(R Z775 u75 75),(R Z6205 u105 105),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1749,(R Z7416 u105 105),Z1749,Z1749⟩,(R u49 Z2496 49),Z3649⟩,⟨⟨Z1119,(R Z6830 u89 89),Z1119,Z1119⟩,⟨Z1956,(R Z7633 u89 89),Z1956,Z1956⟩,(R u119 Z2821 119),Z3874⟩⟩⟩,⟨⟨⟨⟨Z161,Z4100,Z161,Z161⟩,⟨Z1151,Z6882,Z1151,Z1151⟩,⟨(R u119 Z2009 119),Z7661,(R u119 Z2009 119),(R u119 Z2009 119)⟩,(R u49 Z2901 49)⟩,⟨⟨Z350,Z4773,Z350,Z350⟩,⟨Z1380,(R Z7123 u89 89),Z1380,Z1380⟩,⟨Z2206,Z7770,Z2206,Z2206⟩,(R Z3156 u121 121)⟩,⟨⟨(R u9 Z637 9),Z5293,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u32 Z1575 32),(R (R Z7332 u75 75) u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2386 112),Z3439⟩,⟨⟨(R (R Z962 u3 3) u17 17),Z6474,(R (R Z962 u3 3) u17 17),(R (R Z962 u3 3) u17 17)⟩,⟨Z1828,(R Z7446 u105 105),Z1828,Z1828⟩,Z2674,Z3756⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4236,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u119 Z1190 119),Z6940,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R u48 Z2041 48),(R Z7691 u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z2988⟩,⟨⟨Z401,Z4944,Z401,Z401⟩,⟨(R u96 Z1445 96),(R Z7152 u105 105),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2260 48),(R Z7797 u105 105),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3207⟩,⟨⟨Z697,Z5712,Z697,Z697⟩,⟨(R u96 Z1608 96),(R Z7354 u75 75),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u112 Z2428 112),Z3524⟩,⟨⟨(R u82 Z1019 82),(R Z6632 u105 105),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1867,Z7487,Z1867,Z1867⟩,(R u113 Z2714 113),Z3799⟩⟩,⟨⟨⟨Z262,Z4520,Z262,Z262⟩,⟨(R u96 Z1241 96),Z6995,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2086,(R Z7710 u89 89),Z2086,Z2086⟩,Z3035⟩,⟨⟨Z471,Z5144,Z471,Z471⟩,⟨Z1486,(R Z7216 u89 89),Z1486,Z1486⟩,⟨Z2306,(R Z7830 u105 105),Z2306,Z2306⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z739,Z5951,Z739,Z739⟩,⟨(R u96 Z1655 96),(R (R Z7382 u75 75) u105 105),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u112 Z2472 112),Z3618⟩,⟨⟨Z1070,Z6784,Z1070,Z1070⟩,⟨Z1924,Z7594,Z1924,Z1924⟩,Z2769,Z3858⟩⟩,⟨⟨⟨Z300,Z4656,Z300,Z300⟩,⟨(R Z1328 u18 18),(R (R Z7061 u75 75) u105 105),(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨Z2178,(R Z7732 u89 89),Z2178,Z2178⟩,Z3101⟩,⟨⟨Z590,Z5225,Z590,Z590⟩,⟨(R u32 Z1531 32),(R (R Z7296 u75 75) u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z2348,Z3357⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6249 u75 75) u89 89),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1765,(R Z7423 u89 89),Z1765,Z1765⟩,(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u121 121),Z3665⟩,⟨⟨(R u82 Z1126 82),(R Z6834 u89 89),(R u82 Z1126 82),(R u82 Z1126 82)⟩,⟨Z1967,(R Z7637 u89 89),Z1967,Z1967⟩,(R u119 (R Z2834 u115 115) 119),Z3878⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23036 ok23036)
