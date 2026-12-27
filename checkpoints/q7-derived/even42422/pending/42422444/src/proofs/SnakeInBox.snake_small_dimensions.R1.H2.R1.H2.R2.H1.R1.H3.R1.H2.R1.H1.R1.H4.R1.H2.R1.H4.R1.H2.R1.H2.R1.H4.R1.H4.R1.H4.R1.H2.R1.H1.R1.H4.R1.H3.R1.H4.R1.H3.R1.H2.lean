import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1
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
private def s20414 : Store4 := (node (node (node (node (node (node (lf 1122313) (lf 9371864822732938641460) (lf 1122313) (lf 1122313)) (node (lf 12819292327) (lf 747674506507747340) (lf 12819292327) (lf 12819292327)) (node (lf 8389369947) (lf 882795691481907236) (lf 8389369947) (lf 8389369947)) (lf 3195173)) (node (node (lf 97316511015053) (lf 1125988426656464904) (lf 97316511015053) (lf 97316511015053)) (node (lf 499761) (lf 78067070582798) (lf 499761) (lf 499761)) (node (lf 15638257863) (lf 1126010965704917042) (lf 15638257863) (lf 15638257863)) (lf 3342697)) (node (node (lf 122056529404046) (lf 111059332055062) (lf 122056529404046) (lf 122056529404046)) (node (lf 1663051) (lf 127550328356884) (lf 1663051) (lf 1663051)) (lf 131407143362735) (lf 6420223625954293252120)) (node (node (lf 1417261) (lf 1157554862176436328) (lf 1417261) (lf 1417261)) (node (lf 14027448521) (lf 1044942872669356054) (lf 14027448521) (lf 14027448521)) (lf 1144052860663316666) (lf 8043537107742221467678))) (node (node (node (lf 221197) (lf 9150512904345811009594) (lf 221197) (lf 221197)) (node (lf 16711622809) (lf 882782497342177292) (lf 16711622809) (lf 16711622809)) (node (lf 6376087631) (lf 8781541981979301953572) (lf 6376087631) (lf 6376087631)) (lf 3522861)) (node (node (lf 47832447000599) (lf 1125988426924900364) (lf 47832447000599) (lf 47832447000599)) (node (lf 2105521) (lf 6125057700878335901710) (lf 2105521) (lf 2105521)) (lf 1621361843598065704) (lf 3252619)) (node (node (lf 160531650773029) (lf 111061479538714) (lf 160531650773029) (lf 160531650773029)) (node (lf 114912724082885) (lf 108856349179924) (lf 114912724082885) (lf 114912724082885)) (lf 9445818463007429755056) (lf 7379409283991684235292)) (node (node (lf 97318390243469) (lf 909801896485765128) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531274456747122708) (lf 90163309215770) (lf 1531274456747122708) (lf 1531274456747122708)) (lf 14093889002893577404478) (lf 9150422816960100646942))) (node (node (node (lf 112711552966797) (lf 9372062992111659581512) (lf 112711552966797) (lf 112711552966797)) (node (lf 4094009373) (lf 747674507313201164) (lf 4094009373) (lf 4094009373)) (node (lf 778321) (lf 1071947978161668134) (lf 778321) (lf 778321)) (lf 3178821)) (node (node (lf 32437673631771) (lf 909805198712061966) (lf 32437673631771) (lf 32437673631771)) (node (lf 179225630408775) (lf 891790796242960398) (lf 179225630408775) (lf 179225630408775)) (lf 68727060930605) (lf 3539325)) (node (node (lf 126456052383911) (lf 891803996489564198) (lf 126456052383911) (lf 126456052383911)) (node (lf 8707854109071898132620) (lf 1126027458379579412) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 17114800311) (lf 6715425576528734748700)) (node (node (lf 16040583343) (lf 7231871349203642138632) (lf 16040583343) (lf 16040583343)) (node (lf 14967038151) (lf 107756703334426) (lf 14967038151) (lf 14967038151)) (lf 3318163) (lf 7896026211044618059816))) (node (node (node (lf 113811198713999) (lf 10805583894) (lf 113811198713999) (lf 113811198713999)) (node (lf 4228309023) (lf 9224254819355742208012) (lf 4228309023) (lf 4228309023)) (node (lf 2105553) (lf 9224416963235979001894) (lf 2105553) (lf 2105553)) (lf 3424597)) (node (node (lf 85837127663781805736280076) (lf 141302814277652) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57730333745221) (lf 8781559984283183562766) (lf 57730333745221) (lf 57730333745221)) (lf 1135039063399366860) (lf 7379454313390888255504)) (node (node (lf 128104447402121) (lf 891820489163980868) (lf 128104447402121) (lf 128104447402121)) (node (lf 113813078204559) (lf 1071946878649925654) (lf 113813078204559) (lf 113813078204559)) (lf 2040025) (lf 8043681221830785957916)) (node (node (lf 11879686313) (lf 9224254817156718952456) (lf 11879686313) (lf 11879686313)) (node (lf 16711884953) (lf 1062960569982205978) (lf 16711884953) (lf 16711884953)) (lf 3178773) (lf 9298239969427482083368)))) (node (node (node (node (lf 1188989885655154697) (lf 9371846809433940754486) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 3825639449) (lf 909804095509004300) (lf 3825639449) (lf 3825639449)) (node (lf 8389369933) (lf 1062939679261081636) (lf 8389369933) (lf 8389369933)) (lf 3162407)) (node (node (lf 7674638256168252850316) (lf 141296639590412) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1564857) (lf 909805195020648462) (lf 1564857) (lf 1564857)) (node (lf 16040911015) (lf 9224416979728653418564) (lf 16040911015) (lf 16040911015)) (lf 3309933)) (node (node (lf 1318945) (lf 129753177489430) (lf 1318945) (lf 1318945)) (node (lf 13826097355) (lf 747687700647411732) (lf 13826097355) (lf 13826097355)) (lf 1080995317645164718) (lf 7379517368183718068248)) (node (node (lf 11068316686594672459788) (lf 1157562559160598638) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 16174948557) (lf 909835981346619414) (lf 16174948557) (lf 16174948557)) (lf 68727732019261) (lf 6715425577628246376478))) (node (node (node (lf 614427) (lf 9150566947541339553850) (lf 614427) (lf 614427)) (node (lf 67624193450011) (lf 1062926485121351692) (lf 67624193450011) (lf 67624193450011)) (node (lf 8523604055) (lf 8781559996377811468324) (lf 8523604055) (lf 8523604055)) (lf 3309875)) (node (node (lf 1252047979033116695) (lf 88520215707662) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 178125984563269) (lf 7453223274187839537166) (lf 178125984563269) (lf 178125984563269)) (lf 128108474212521) (lf 3449251)) (node (node (lf 125905692598437) (lf 130852689133594) (lf 125905692598437) (lf 125905692598437)) (node (lf 112713566560397) (lf 1044942872669356052) (lf 112713566560397) (lf 112713566560397)) (lf 16980582581) (lf 7895918118056491204636)) (node (node (lf 1433647) (lf 74770146344968) (lf 1433647) (lf 1433647)) (node (lf 14832804037) (lf 1044925280483049498) (lf 14832804037) (lf 14832804037)) (lf 9445881521099197104318) (lf 8043699237328807100446))) (node (node (node (lf 918828892453732493) (lf 9372081008709192351820) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12685107373) (lf 8560036924712169029644) (lf 12685107373) (lf 12685107373)) (node (lf 1827037) (lf 8707745999584586399782) (lf 1827037) (lf 1827037)) (lf 3342661)) (node (node (lf 50031738724379) (lf 1071945231530573838) (lf 50031738724379) (lf 50031738724379)) (node (lf 127007486189767) (lf 1071934784022134798) (lf 127007486189767) (lf 127007486189767)) (lf 1639378441600868396) (lf 3539327)) (node (node (lf 57727112241189) (lf 1062940782329954342) (lf 57727112241189) (lf 57727112241189)) (node (lf 61028331806791) (lf 107756703137814) (lf 61028331806791) (lf 61028331806791)) (lf 17114652887) (lf 6863008536317934354460)) (node (node (lf 3288719405) (lf 8781397851398063046664) (lf 3288719405) (lf 3288719405)) (node (lf 5973385241) (lf 129749620244506) (lf 5973385241) (lf 5973385241)) (lf 3482023) (lf 8043618178033072422952))) (node (node (node (lf 113261375783055) (lf 88519813021704) (lf 113261375783055) (lf 113261375783055)) (node (lf 12819325111) (lf 8560199054298754662412) (lf 12819325111) (lf 12819325111)) (node (lf 1884388) (lf 909834881834975282) (lf 1884388) (lf 1884388)) (lf 3539287)) (node (node (lf 990895282853224588) (lf 137449758998548) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 128106595147913) (lf 9224434964440348983310) (lf 128106595147913) (lf 128106595147913)) (lf 1957999) (lf 7527172381168909221904)) (node (node (lf 128104447385737) (lf 1157554859760517188) (lf 128104447385737) (lf 128104447385737)) (node (lf 131405532684431) (lf 891803990382395414) (lf 131405532684431) (lf 131405532684431)) (lf 8523849851) (lf 9371864809538799108124)) (node (node (lf 16174686377) (lf 639588114377064460) (lf 16174686377) (lf 16174686377)) (node (lf 67626341195803) (lf 1071984262045827098) (lf 67626341195803) (lf 67626341195803)) (lf 3277079) (lf 8043618180232095678508)))) (node (node (node (node (lf 110512261177481) (lf 9371909859828724056118) (lf 110512261177481) (lf 110512261177481)) (node (lf 8120639513) (lf 76967558955020) (lf 8120639513) (lf 8120639513)) (node (lf 14832853197) (lf 7453367401470543560740) (lf 14832853197) (lf 14832853197)) (lf 3309863)) (node (node (lf 46731190542357) (lf 882794047046451212) (lf 46731190542357) (lf 46731190542357)) (node (lf 1548473) (lf 747675606019424270) (lf 1548473) (lf 1548473)) (node (lf 1908841) (lf 9224416980828165046342) (lf 1908841) (lf 1908841)) (lf 3285391)) (node (node (lf 270353) (lf 137449758998550) (lf 270353) (lf 270353)) (node (lf 59928551710789) (lf 882796790993436692) (lf 59928551710789) (lf 59928551710789)) (lf 111225898279995991999184944) (lf 9371864807339775852568)) (node (node (lf 11879686309) (lf 8559928836122088685576) (lf 11879686309) (lf 11879686309)) (node (lf 14698602709) (lf 1126008766681628694) (lf 14698602709) (lf 14698602709)) (lf 114852675792889672121417788) (lf 6863008537417445982238))) (node (node (node (lf 3020136461) (lf 9372026955618059157562) (lf 3020136461) (lf 3020136461)) (node (lf 137451705696443) (lf 738667308058443788) (lf 137451705696443) (lf 137451705696443)) (node (lf 14967070927) (lf 9224416962136467374116) (lf 14967070927) (lf 14967070927)) (lf 3350935)) (node (node (lf 84628054252200188107210772) (lf 88520215904270) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 125907840344261) (lf 747675606824828942) (lf 125907840344261) (lf 125907840344261)) (lf 9150666052579048063176) (lf 3187075)) (node (node (lf 125356406571173) (lf 747687708901818404) (lf 125356406571173) (lf 125356406571173)) (node (lf 130306155323533) (lf 909835981346619412) (lf 130306155323533) (lf 130306155323533)) (lf 138555109966036) (lf 9297870667660967264284)) (node (node (lf 61027123585039) (lf 738665109035188232) (lf 61027123585039) (lf 61027123585039)) (node (lf 1761367) (lf 91262820859930) (lf 1761367) (lf 1761367)) (lf 1056889) (lf 8043744273325080887326))) (node (node (node (lf 2080514063) (lf 9372026969911710318676) (lf 2080514063) (lf 2080514063)) (node (lf 12685058205) (lf 882782497342373900) (lf 12685058205) (lf 12685058205)) (node (lf 1826977) (lf 8560181054193896308774) (lf 1826977) (lf 1826977)) (lf 3260743)) (node (node (lf 6107389979) (lf 10804707348) (lf 6107389979) (lf 6107389979)) (node (lf 126458200129735) (lf 8560172033800502018062) (lf 126458200129735) (lf 126458200129735)) (lf 132507057823917) (lf 6862891436130552741904)) (node (node (lf 57727112224777) (lf 141300532297778) (lf 57727112224777) (lf 57727112224777)) (node (lf 61028197556239) (lf 129749620047894) (lf 61028197556239) (lf 61028197556239)) (lf 139654621479094) (lf 7822257242551085383708)) (node (node (lf 7583703085) (lf 909801896485994504) (lf 7583703085) (lf 7583703085)) (node (lf 14564384981) (lf 909834881834975258) (lf 14564384981) (lf 14564384981)) (lf 3211529) (lf 7600959370658021179432))) (node (node (node (lf 44531361882121) (lf 747686057956655112) (lf 44531361882121) (lf 44531361882121)) (node (lf 12819292335) (lf 9224443970540092112908) (lf 12819292335) (lf 12819292335)) (node (lf 15638241445) (lf 909835981346619442) (lf 15638241445) (lf 15638241445)) (lf 3440993)) (node (node (lf 34636696870935) (lf 141298250317846) (lf 34636696870935) (lf 34636696870935)) (node (lf 128106595131529) (lf 111055640641556) (lf 128106595131529) (lf 128106595131529)) (lf 1648386740367253550) (lf 5829873772398985314328)) (node (node (lf 8560118005452542083208) (lf 1157552660871446598) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7583965263) (lf 1071947978161569814) (lf 7583965263) (lf 7583965263)) (lf 68727731871803) (lf 8855419025868775440412)) (node (node (lf 29140480991253) (lf 639588116256112652) (lf 29140480991253) (lf 29140480991253)) (node (lf 138003542139083) (lf 747687701452734500) (lf 138003542139083) (lf 138003542139083)) (lf 3424537) (lf 9372080991117006307372)))) (node (node (node (node (lf 109962438246537) (lf 8043681238323460374586) (lf 109962438246537) (lf 109962438246537)) (node (lf 16711622839) (lf 1044912086343401484) (lf 16711622839) (lf 16711622839)) (node (lf 16980353237) (lf 9224254832549881741348) (lf 16980353237) (lf 16980353237)) (lf 3457321)) (node (node (lf 1243039680132481045) (lf 1157552656979132428) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 1515697) (lf 909805195020681230) (lf 1515697) (lf 1515697)) (lf 66527500509225) (lf 3441009)) (node (node (lf 1319057) (lf 10804936730) (lf 1319057) (lf 1319057)) (node (lf 59929625468997) (lf 1062940778772611092) (lf 59929625468997) (lf 59929625468997)) (lf 9445818464107210014928) (lf 6420178592157042720796)) (node (node (lf 11611185293) (lf 909801896485748744) (lf 11611185293) (lf 11611185293)) (node (lf 14631485652) (lf 1126010965704917014) (lf 14631485652) (lf 14631485652)) (lf 16980598973) (lf 7822257243650597011486))) (node (node (node (lf 42333143965709) (lf 9150512912042392404040) (lf 42333143965709) (lf 42333143965709)) (node (lf 8389107771) (lf 8560027917512914272268) (lf 8389107771) (lf 8389107771)) (node (lf 14967038111) (lf 891803990382493734) (lf 14967038111) (lf 14967038111)) (lf 3473729)) (node (node (lf 101165808427144) (lf 891801246435426318) (lf 101165808427144) (lf 101165808427144)) (node (lf 125358554284229) (lf 8560036925811680657422) (lf 125358554284229) (lf 125358554284229)) (lf 9150666052579047833768) (lf 3416479)) (node (node (lf 161631833538599) (lf 909817295487451172) (lf 161631833538599) (lf 161631833538599)) (node (lf 130306960629901) (lf 1126008766681628692) (lf 130306960629901) (lf 130306960629901)) (lf 138553767657652) (lf 8043537106642709839900)) (node (node (lf 12819226791) (lf 8707601867903835865096) (lf 12819226791) (lf 12819226791)) (node (lf 1777879) (lf 1044926379994693658) (lf 1777879) (lf 1777879)) (lf 2105593) (lf 9371927861033094037534))) (node (node (node (lf 3154370575) (lf 9372063014101892137072) (lf 3154370575) (lf 3154370575)) (node (lf 4228341815) (lf 1062926485121548300) (lf 4228341815) (lf 4228341815)) (node (lf 1810593) (lf 8560199068592405823526) (lf 1810593) (lf 1810593)) (lf 3342667)) (node (node (lf 51129237069845) (lf 141298384551956) (lf 51129237069845) (lf 51129237069845)) (node (lf 40136939708425) (lf 8707754993589701623822) (lf 40136939708425) (lf 40136939708425)) (lf 139104127590605) (lf 8043492064049366286352)) (node (node (lf 92919941079177) (lf 141302814277682) (lf 92919941079177) (lf 92919941079177)) (node (lf 131405666967755) (lf 891802890870751254) (lf 131405666967755) (lf 131405666967755)) (lf 1693423836756377656) (lf 9150422815860589019164)) (node (node (lf 11879702701) (lf 1125974681821003784) (lf 11879702701) (lf 11879702701)) (node (lf 16711885013) (lf 909835981346619418) (lf 16711885013) (lf 16711885013)) (lf 3440913) (lf 9371864816135868874792))) (node (node (node (lf 82209907429036952849072140) (lf 909815644542287880) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 516157) (lf 891790796242714638) (lf 516157) (lf 516157)) (node (lf 1876133) (lf 1126008766681628722) (lf 1876133) (lf 1876133)) (lf 3539297)) (node (node (lf 52231030431771) (lf 108862456250390) (lf 52231030431771) (lf 52231030431771)) (node (lf 8560226109437932765320) (lf 3355656212) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 140203907735759) (lf 8043483061248158040088)) (node (node (lf 12483674284) (lf 1044946175029739594) (lf 12483674284) (lf 12483674284)) (node (lf 7583965257) (lf 111055640870934) (lf 7583965257) (lf 7583965257)) (lf 139105067032763) (lf 9372026939125384740892)) (node (node (lf 103366442524836) (lf 8559928838321111941132) (lf 103366442524836) (lf 103366442524836)) (node (lf 16846119115) (lf 8560036937906308562980) (lf 16846119115) (lf 16846119115)) (lf 3440925) (lf 9372080992216517935150))))) (node (node (node (node (node (lf 22541666230281) (lf 8855419039062914973748) (lf 22541666230281) (lf 22541666230281)) (node (lf 104465954168998) (lf 76969169551372) (lf 104465954168998) (lf 104465954168998)) (node (lf 6241869853) (lf 891802890870865956) (lf 6241869853) (lf 6241869853)) (lf 3227941)) (node (node (lf 114908697059469) (lf 725157614727577612) (lf 114908697059469) (lf 114908697059469)) (node (lf 1056825) (lf 78068681195534) (lf 1056825) (lf 1056825)) (node (lf 15638257831) (lf 1126027458379579442) (lf 15638257831) (lf 15638257831)) (lf 3178861)) (node (node (lf 122058542678175) (lf 141300800765974) (lf 122058542678175) (lf 122058542678175)) (node (lf 1486237360290627659) (lf 129749620047892) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 140203773255855) (lf 6641584554839210524696)) (node (node (lf 59926672416805) (lf 1126027460996972648) (lf 59926672416805) (lf 59926672416805)) (node (lf 16174948559) (lf 1062957271447273494) (lf 16174948559) (lf 16174948559)) (lf 138555311210682) (lf 6862963501421172195358))) (node (node (node (lf 614413) (lf 8043735281518988918842) (lf 614413) (lf 614413)) (node (lf 1531963) (lf 891789696731136012) (lf 1531963) (lf 1531963)) (node (lf 8523604059) (lf 9224263839749136498724) (lf 8523604059) (lf 8523604059)) (lf 3162419)) (node (node (lf 47832447049751) (lf 88520215658510) (lf 47832447049751) (lf 47832447049751)) (node (lf 2105505) (lf 738668407570071566) (lf 2105505) (lf 2105505)) (lf 136905372803303) (lf 3375481)) (node (node (lf 160532187643941) (lf 127554154201114) (lf 160532187643941) (lf 160532187643941)) (node (lf 114912724082829) (lf 111055640870932) (lf 114912724082829) (lf 114912724082829)) (lf 1007667) (lf 7526983236581629083676)) (node (node (lf 103915460010125) (lf 1125974681820774408) (lf 103915460010125) (lf 103915460010125)) (node (lf 12544200349672429617172) (lf 882795691481792538) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 14093889002893577273406) (lf 9297996769550045495326))) (node (node (node (lf 94568470151309) (lf 8043708269816829296716) (lf 94568470151309) (lf 94568470151309)) (node (lf 8389107757) (lf 7231871351402665394188) (lf 8389107757) (lf 8389107757)) (node (lf 761945) (lf 7305793449980110340134) (lf 761945) (lf 761945)) (lf 3195205)) (node (node (lf 50029859676187) (lf 1157536164438687758) (lf 50029859676187) (lf 50029859676187)) (node (lf 179226167279687) (lf 909805195020877838) (lf 179226167279687) (lf 179226167279687)) (lf 62129722466349) (lf 3359103)) (node (node (lf 126456052433063) (lf 1157533967026012198) (lf 126456052433063) (lf 126456052433063)) (node (lf 8707854107422429315212) (lf 90162369609750) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16711999703) (lf 6862999529118679597084)) (node (node (lf 16040452239) (lf 7305658325498614562824) (lf 16040452239) (lf 16040452239)) (node (lf 8120901719) (lf 108856349179930) (lf 8120901719) (lf 8120901719)) (lf 3350935) (lf 9371765736944066543656))) (node (node (node (lf 113811198828687) (lf 725156514947497992) (lf 113811198828687) (lf 113811198828687)) (node (lf 8523341879) (lf 7453376395475658784780) (lf 8523341879) (lf 8523341879)) (node (lf 1712289) (lf 9224434977634488516646) (lf 1712289) (lf 1712289)) (lf 3539285)) (node (node (lf 85837127663781805736230924) (lf 129753177489428) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 57729259970569) (lf 9224281842053018107918) (lf 57729259970569) (lf 57729259970569)) (lf 1135039063399366828) (lf 7379517363785671557136)) (node (node (lf 97318121808009) (lf 909834887673495620) (lf 97318121808009) (lf 97318121808009)) (node (lf 122609439694991) (lf 1125990074983677974) (lf 122609439694991) (lf 122609439694991)) (lf 2039993) (lf 8855337961075482624028)) (node (node (lf 11879686289) (lf 8560199052099731406856) (lf 11879686289) (lf 11879686289)) (node (lf 9150562459341049888920) (lf 1071967769371164698) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3293461) (lf 9372026945722454507560)))) (node (node (node (node (lf 1188989886728896521) (lf 9371864823832450269238) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 8120639541) (lf 1044912086343385100) (lf 8120639541) (lf 8120639541)) (node (lf 6241755165) (lf 1071946878650040356) (lf 6241755165) (lf 6241755165)) (lf 3211559)) (node (node (lf 7674638256168252850312) (lf 88520081489932) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1564849) (lf 1062927584632946702) (lf 1564849) (lf 1564849)) (node (lf 1892551) (lf 9224444001326417690692) (lf 1892551) (lf 1892551)) (lf 3342701)) (node (node (lf 270367) (lf 141303082745878) (lf 270367) (lf 270367)) (node (lf 14631403723) (lf 909817289648668692) (lf 14631403723) (lf 14631403723)) (lf 1144045712428351662) (lf 9371765728147973521432)) (node (node (lf 11068532865974057410572) (lf 630578717978099720) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 14027432081) (lf 1044943972181000214) (lf 14027432081) (lf 14027432081)) (lf 14020102025499227553884) (lf 6862999530218191224862))) (node (node (node (lf 1155085) (lf 9298140900131284402234) (lf 1155085) (lf 1155085)) (node (lf 67623924949019) (lf 1071933684510310412) (lf 67623924949019) (lf 67623924949019)) (node (lf 6376054815) (lf 9224281854147646013476) (lf 6376054815) (lf 6376054815)) (lf 3326259)) (node (node (lf 1253401) (lf 738678859104550926) (lf 1253401) (lf 1253401)) (node (lf 178126521434181) (lf 8560027918612425900046) (lf 178126521434181) (lf 178126521434181)) (lf 136905372803241) (lf 3473785)) (node (node (lf 1026919682631073957) (lf 141303216979994) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 121509793849485) (lf 1062957271447273492) (lf 121509793849485) (lf 121509793849485)) (lf 16711983317) (lf 8043492070646436053020)) (node (node (lf 61026184060967) (lf 891787497707880456) (lf 61026184060967) (lf 61026184060967)) (node (lf 1810645) (lf 1062939679260966938) (lf 1810645) (lf 1810645)) (lf 2105473) (lf 8043708244528061857822))) (node (node (node (lf 112161730035853) (lf 9298140911126400680014) (lf 112161730035853) (lf 112161730035853)) (node (lf 12685107357) (lf 8707610877302113878028) (lf 12685107357) (lf 12685107357)) (node (lf 1827033) (lf 8781532975879558823974) (lf 1827033) (lf 1827033)) (lf 3162439)) (node (node (lf 3959676955) (lf 1071934785297694734) (lf 3959676955) (lf 3959676955)) (node (lf 127008023109831) (lf 1125977980355887118) (lf 127008023109831) (lf 127008023109831)) (lf 1639371844329504812) (lf 6641512492847125954576)) (node (node (lf 57727649128487) (lf 1071947981584711718) (lf 57727649128487) (lf 57727649128487)) (node (lf 61028197556295) (lf 108856348983318) (lf 61028197556295) (lf 61028197556295)) (lf 17114652855) (lf 8043600157037493141532)) (node (node (lf 3288719377) (lf 9224119709167897591816) (lf 3288719377) (lf 3288719377)) (node (lf 8120901705) (lf 130849266090010) (lf 8120901705) (lf 8120901705)) (lf 3514795) (lf 8855274917277769089064))) (node (node (node (lf 927837191354318991) (lf 141296371154952) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12819325103) (lf 9224281840953506480140) (lf 12819325103) (lf 12819325103)) (node (lf 15906709733) (lf 1044942872669356082) (lf 15906709733) (lf 15906709733)) (lf 3318163)) (node (node (lf 990895282853224588) (lf 10804740118) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 114912455598217) (lf 9224443971639603740686) (lf 114912455598217) (lf 114912455598217)) (lf 69826572574799) (lf 9371864802941729341456)) (node (node (lf 6789194545579406164104) (lf 909835987185123398) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8781650092566125297862) (lf 909818389160312854) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 69827377979483) (lf 8043708243428550230044)) (node (node (lf 16174686353) (lf 639588114645499916) (lf 16174686353) (lf 16174686353)) (node (lf 67626072629275) (lf 1126027458379579418) (lf 67626072629275) (lf 67626072629275)) (lf 3293463) (lf 9371864818334892130348)))) (node (node (node (node (lf 110512261243017) (lf 9372026953419035902006) (lf 110512261243017) (lf 110512261243017)) (node (lf 12416639157) (lf 747674506507763724) (lf 12416639157) (lf 12416639157)) (node (lf 16980353243) (lf 8560172045895129923620) (lf 16980353243) (lf 16980353243)) (lf 3326247)) (node (node (lf 46732801155093) (lf 891801246301208588) (lf 46732801155093) (lf 46732801155093)) (node (lf 1548465) (lf 78068681228302) (lf 1548465) (lf 1548465)) (node (lf 66528037642313) (lf 8707908148962381332554) (lf 66528037642313) (lf 66528037642313)) (lf 3309935)) (node (node (lf 1319071) (lf 90170758299674) (lf 1319071) (lf 1319071)) (node (lf 42336231399437) (lf 891803990382395412) (lf 42336231399437) (lf 42336231399437)) (lf 111225898279995991998988336) (lf 9372026936926361485336)) (node (node (lf 11879686285) (lf 8781289765007005958152) (lf 11879686285) (lf 11879686285)) (node (lf 1761493) (lf 1044946171204288534) (lf 1761493) (lf 1761493)) (lf 14020102025498287898684) (lf 8043600158137004769310))) (node (node (node (lf 5167620109) (lf 9372080998813587701818) (lf 5167620109) (lf 5167620109)) (node (lf 4094124085) (lf 7231862344203410636812) (lf 4094124085) (lf 4094124085)) (node (lf 17114587355) (lf 9224434976534976888868) (lf 17114587355) (lf 17114587355)) (lf 3375425)) (node (node (lf 84628054252200188107210760) (lf 141296774037518) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1026937276964864197) (lf 7231871352502177021966) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 9150666052579048063144) (lf 3219847)) (node (node (lf 1368103) (lf 90170758414372) (lf 1368103) (lf 1368103)) (node (lf 130306960629957) (lf 1044943972181000212) (lf 130306960629957) (lf 130306960629957)) (lf 138555109966004) (lf 9371657643955939688476)) (node (node (lf 11879702695) (lf 7231862342004387381256) (lf 11879702695) (lf 11879702695)) (node (lf 48934106488855) (lf 882796790993436698) (lf 48934106488855) (lf 48934106488855)) (lf 1056881) (lf 8855419026968287068190))) (node (node (node (lf 5301739535) (lf 9372026971011221946454) (lf 5301739535) (lf 5301739535)) (node (lf 16980091061) (lf 891789696731332620) (lf 16980091061) (lf 16980091061)) (node (lf 1810649) (lf 8707755006783841157158) (lf 1810649) (lf 1810649)) (lf 3293511)) (node (node (lf 1286173) (lf 17247158292) (lf 1286173) (lf 1286173)) (node (lf 126458200178887) (lf 9224254820455253835790) (lf 126458200178887) (lf 126458200178887)) (lf 139104396091597) (lf 7379400270195359711248)) (node (node (lf 89464347826477860678565896) (lf 111061479538738) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 61028197523471) (lf 130849265893398) (lf 61028197523471) (lf 61028197523471)) (lf 136354878636214) (lf 7896044218846057807900)) (node (node (lf 3288670225) (lf 1044909887320375304) (lf 3288670225) (lf 3288670225)) (node (lf 14564384969) (lf 1044942872669356058) (lf 14564384969) (lf 14564384969)) (lf 3293449) (lf 8043681228427855724584))) (node (node (node (lf 44533509398537) (lf 88519813251080) (lf 44533509398537) (lf 44533509398537)) (node (lf 17114325175) (lf 78066802130958) (lf 17114325175) (lf 17114325175)) (node (lf 1941733) (lf 1044943972181000242) (lf 1941733) (lf 1941733)) (lf 3473761)) (node (node (lf 52228882915351) (lf 91270269943830) (lf 52228882915351) (lf 52228882915351)) (node (lf 128107132035209) (lf 137447140933652) (lf 128107132035209) (lf 128107132035209)) (lf 1648379043718479918) (lf 6198808653873847435288)) (node (node (lf 8560118009301034123400) (lf 1157554859894734918) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5436465169) (lf 1125991174495322134) (lf 5436465169) (lf 5436465169)) (lf 8523833435) (lf 9150566931048665137180)) (node (node (lf 11363464596172608667668) (lf 7231763265011608305676) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 14967070923) (lf 7231871364596804927524) (lf 14967070923) (lf 14967070923)) (lf 3490073) (lf 8043618181331607306286)))) (node (node (node (node (lf 109962438312073) (lf 8855337977568157040698) (lf 109962438312073) (lf 109962438312073)) (node (lf 12416622761) (lf 738667307118837772) (lf 12416622761) (lf 12416622761)) (node (lf 16980353229) (lf 7453376408669798318116) (lf 16980353229) (lf 16980353229)) (lf 3391789)) (node (node (lf 1243039680132513813) (lf 1062938032141598732) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 1515681) (lf 1044913185855062030) (lf 1515681) (lf 1515681)) (lf 1621361844068098120) (lf 3457393)) (node (node (lf 1351717) (lf 107762944606234) (lf 1351717) (lf 1351717)) (node (lf 59928551661581) (lf 1071947978161569812) (lf 59928551661581) (lf 59928551661581)) (lf 9445818464107210014896) (lf 6641539521041959993372)) (node (node (lf 15906218149) (lf 1062924286098046984) (lf 15906218149) (lf 15906218149)) (node (lf 1744981) (lf 1126027458379579414) (lf 1744981) (lf 1744981)) (lf 16980484285) (lf 7896044219945569435678))) (node (node (node (lf 42334217707533) (lf 9298086864632337252424) (lf 42334217707533) (lf 42334217707533)) (node (lf 4094074925) (lf 8707601870102859120652) (lf 4094074925) (lf 4094074925)) (node (lf 17114587343) (lf 909818389160411174) (lf 17114587343) (lf 17114587343)) (lf 3506497)) (node (node (lf 118759605141657) (lf 1157533965415399438) (lf 118759605141657) (lf 118759605141657)) (node (lf 125358554316997) (lf 8707610878401625505806) (lf 125358554316997) (lf 125358554316997)) (lf 9150666052578913616040) (lf 3441021)) (node (node (lf 100617059377319) (lf 1044925284308811812) (lf 100617059377319) (lf 100617059377319)) (node (lf 8707854109071898132676) (lf 1044946171204288532) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1135043460841767092) (lf 6862963500321660567580)) (node (node (lf 11745419407) (lf 8781388844198808289288) (lf 11745419407) (lf 11745419407)) (node (lf 14564384967) (lf 1062940778772611098) (lf 14564384967) (lf 14564384967)) (lf 2105585) (lf 9372026940224896368670))) (node (node (node (lf 5301854223) (lf 9372081028500401651824) (lf 5301854223) (lf 5301854223)) (node (lf 4228341807) (lf 1071933684510507020) (lf 4228341807) (lf 4228341807)) (node (lf 1777873) (lf 8707773021182350671910) (lf 1777873) (lf 1777873)) (lf 3391821)) (node (node (lf 33537051025421) (lf 10804936724) (lf 33537051025421) (lf 33537051025421)) (node (lf 57729796874311) (lf 9224263827654508593166) (lf 57729796874311) (lf 57729796874311)) (lf 139104127590573) (lf 6420223621556246741008)) (node (node (lf 128104447402149) (lf 129753177489458) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912858300559) (lf 909817289648668694) (lf 114912858300559) (lf 114912858300559)) (lf 13872528070709319761976) (lf 9297996768450533867548)) (node (node (lf 11879702697) (lf 8560172030501967134728) (lf 11879702697) (lf 11879702697)) (node (lf 14564368537) (lf 1044943972181000218) (lf 14564368537) (lf 14564368537)) (lf 3457297) (lf 8855364989270316662824))) (node (node (node (lf 82209907429036952849072136) (lf 1044923633363648520) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 516153) (lf 909805195020632078) (lf 516153) (lf 516153)) (node (lf 15369543845) (lf 1044946171204288562) (lf 15369543845) (lf 15369543845)) (lf 3178857)) (node (node (lf 52231030431767) (lf 141300532297750) (lf 52231030431767) (lf 52231030431767)) (node (lf 8560262138234951729288) (lf 107756703137812) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 140203907735727) (lf 6641539518842936737816)) (node (node (lf 1425580) (lf 1071967772794011722) (lf 1425580) (lf 1425580)) (node (lf 5436416017) (lf 127550328553494) (lf 5436416017) (lf 5436416017)) (lf 140204578660539) (lf 6715371534432717832222)) (node (node (lf 1499191) (lf 8781289767206029213708) (lf 1499191) (lf 1499191)) (node (lf 1126021967399051466) (lf 8707610890496253411364) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3490077) (lf 8043618184630142189620))))) (node (node (node (node (node (lf 40133852274697) (lf 9372026952319524274228) (lf 40133852274697) (lf 40133852274697)) (node (lf 3825655833) (lf 882782497342128140) (lf 3825655833) (lf 3825655833)) (node (lf 8389369941) (lf 909817289648783396) (lf 8389369941) (lf 8389369941)) (lf 3309861)) (node (node (lf 97316511015049) (lf 88520081440780) (lf 97316511015049) (lf 97316511015049)) (node (lf 96718788214909369626001440) (lf 882783596853772302) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1958119) (lf 8560181070686570725444) (lf 1958119) (lf 1958119)) (lf 3195245)) (node (node (lf 999903581619609742) (lf 127554154201110) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 120410416455883) (lf 130849265893396) (lf 120410416455883) (lf 120410416455883)) (lf 1144046262788341966) (lf 6715371531134182948888)) (node (node (lf 59927477723173) (lf 1157562558757945448) (lf 59927477723173) (lf 59927477723173)) (node (lf 14027448465) (lf 1071964470836232214) (lf 14027448465) (lf 14027448465)) (lf 139654822838458) (lf 8043555122140730982430))) (node (node (node (lf 221199) (lf 8043744288718243676218) (lf 221199) (lf 221199)) (node (lf 33539064487963) (lf 909804095509053452) (lf 33539064487963) (lf 33539064487963)) (node (lf 6376087583) (lf 8560199067492894195748) (lf 6376087583) (lf 6376087583)) (lf 3195187)) (node (node (lf 1252030385236410391) (lf 88520215674894) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 9445588753034933305504) (lf 7231862345302922264590) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 128108608430249) (lf 3408249)) (node (node (lf 160532187676709) (lf 141302814277658) (lf 160532187676709) (lf 160532187676709)) (node (lf 121509793849541) (lf 891820483057057812) (lf 121509793849541) (lf 121509793849541)) (lf 16980582629) (lf 7600770212876601507868)) (node (node (lf 130303739076749) (lf 738665108095582216) (lf 130303739076749) (lf 130303739076749)) (node (lf 14564368581) (lf 891802890870751258) (lf 14564368581) (lf 14564368581)) (lf 115457138711704186097745982) (lf 9371783745845017919518))) (node (node (node (lf 112160656195725) (lf 9372026965513663807564) (lf 112160656195725) (lf 112160656195725)) (node (lf 8389107741) (lf 7305658327697637818380) (lf 8389107741) (lf 8389107741)) (node (lf 761937) (lf 7453367402570055188518) (lf 761937) (lf 761937)) (lf 3227973)) (node (node (lf 3959660571) (lf 1044923633766301710) (lf 3959660571) (lf 3959660571)) (node (lf 179226167328839) (lf 1044913185855258638) (lf 179226167328839) (lf 179226167328839)) (lf 68726792233005) (lf 3383707)) (node (node (lf 1384489) (lf 909818394999078950) (lf 1384489) (lf 1384489)) (node (lf 8707854109071898083468) (lf 91262015455254) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16711999671) (lf 8043591149838238384156)) (node (node (lf 105015105872015) (lf 7453232278088559411208) (lf 105015105872015) (lf 105015105872015)) (node (lf 5973401625) (lf 111055640870938) (lf 5973401625) (lf 5973401625)) (lf 3416479) (lf 7379535391378320605224))) (node (node (node (lf 95668115996815) (lf 725157614459142152) (lf 95668115996815) (lf 95668115996815)) (node (lf 4228243487) (lf 8560181039900245147660) (lf 4228243487) (lf 4228243487)) (node (lf 9445732885817342951584) (lf 9224443984833743274022) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3359063)) (node (node (lf 103364831715468) (lf 141303082745876) (lf 103364831715468) (lf 103364831715468)) (node (lf 119310502125765) (lf 8707908115977032499214) (lf 119310502125765) (lf 119310502125765)) (lf 1080994217999302828) (lf 9371765723749927010320)) (node (node (lf 101716168319113) (lf 1044942876494856260) (lf 101716168319113) (lf 101716168319113)) (node (lf 131405532717199) (lf 91262820859926) (lf 131405532717199) (lf 131405532717199)) (lf 16712016089) (lf 8043699236229295472668)) (node (node (lf 16174686381) (lf 9224281838754483224584) (lf 16174686381) (lf 16174686381)) (node (lf 1794139) (lf 1126010965704917018) (lf 1794139) (lf 1794139)) (lf 3326229) (lf 9372062974519473537064)))) (node (node (node (node (lf 1188989886728962057) (lf 9371873831031705026614) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 3825541145) (lf 1062926485121302540) (lf 3825541145) (lf 3825541145)) (node (lf 8389369885) (lf 1125990074983792676) (lf 8389369885) (lf 8389369885)) (lf 3227943)) (node (node (lf 7674638256168252833928) (lf 747686058225090572) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1564833) (lf 1125977980355657742) (lf 1564833) (lf 1564833)) (node (lf 1892519) (lf 8560199086184591867974) (lf 1892519) (lf 1892519)) (lf 3211631)) (node (node (lf 270365) (lf 130852689133590) (lf 270365) (lf 270365)) (node (lf 14631420107) (lf 1125990074983677972) (lf 14631420107) (lf 14631420107)) (lf 1974385) (lf 8043618169236979400728)) (node (node (lf 11068532865973856010252) (lf 7453115184498247565320) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 16174948553) (lf 1062958370958917654) (lf 16174948553) (lf 16174948553)) (lf 14020102025499227553852) (lf 8043591150937750011934))) (node (node (node (lf 1946296333) (lf 9371927876426256826426) (lf 1946296333) (lf 1946296333)) (node (lf 16845873339) (lf 1125976880844062732) (lf 16845873339) (lf 16845873339)) (node (lf 8523603999) (lf 8707908128071660404772) (lf 8523603999) (lf 8523603999)) (lf 3391797)) (node (node (lf 13745439023113) (lf 747686058359308302) (lf 13745439023113) (lf 13745439023113)) (node (lf 178126521466949) (lf 8707601871202370748430) (lf 178126521466949) (lf 178126521466949)) (lf 132506789159081) (lf 3506553)) (node (node (lf 125355869667493) (lf 137449758998554) (lf 125355869667493) (lf 125355869667493)) (node (lf 130305886871693) (lf 1071964470836232212) (lf 130305886871693) (lf 130305886871693)) (lf 16711852213) (lf 8855148809891132719132)) (node (node (lf 61027123585063) (lf 909801896485797896) (lf 61027123585063) (lf 61027123585063)) (node (lf 1745093) (lf 1071946878649925658) (lf 1745093) (lf 1745093)) (lf 1056895) (lf 8855364983772758523934))) (node (node (node (lf 918828892453732493) (lf 9371927887421373104206) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16980091067) (lf 8781397853597086302220) (lf 16980091067) (lf 16980091067)) (node (lf 1827025) (lf 9224254833649393369126) (lf 1827025) (lf 1827025)) (lf 3211591)) (node (node (lf 6107160603) (lf 1125988427059118094) (lf 6107160603) (lf 6107160603)) (node (lf 1035945575865450695) (lf 7305793436785970806798) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 1639378441399271468) (lf 5829873768000938803216)) (node (node (lf 57727112241161) (lf 107762944606258) (lf 57727112241161) (lf 57727112241161)) (node (lf 43435743043599) (lf 111055640674326) (lf 43435743043599) (lf 43435743043599)) (lf 139654621610198) (lf 9371765730346996776988)) (node (node (lf 3288703017) (lf 882780298319118344) (lf 3288703017) (lf 3288703017)) (node (lf 5973286937) (lf 137447141163034) (lf 5973286937) (lf 5973286937)) (lf 3547567) (lf 9150422822457658785832))) (node (node (node (lf 113261375897743) (lf 88519813054472) (lf 113261375897743) (lf 113261375897743)) (node (lf 12819325087) (lf 9224416948942327840780) (lf 12819325087) (lf 12819325087)) (node (lf 1908965) (lf 1062957271447273522) (lf 1908965) (lf 1908965)) (lf 3375457)) (node (node (lf 1302559) (lf 17247191062) (lf 1302559) (lf 1302559)) (node (lf 128107668906181) (lf 1745010708) (lf 128107668906181) (lf 128107668906181)) (lf 62129856700463) (lf 8043708236831480463376)) (node (node (lf 8560118009301034123428) (lf 1157536168196784198) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8781650092566125297806) (lf 1044926379994693654) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 69827377979451) (lf 8043735265026314502172)) (node (node (lf 1378133375436881971) (lf 6051171644292049518604) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14832853195) (lf 1126029657402867738) (lf 14832853195) (lf 14832853195)) (lf 3326231) (lf 8043708252224643252268)))) (node (node (node (node (lf 92369178460297) (lf 9372062982216054931510) (lf 92369178460297) (lf 92369178460297)) (node (lf 12416639145) (lf 882782497342144524) (lf 12416639145) (lf 12416639145)) (node (lf 14832853149) (lf 8707745998485074772004) (lf 14832853149) (lf 14832853149)) (lf 3408169)) (node (node (lf 46732801187861) (lf 909815644810723340) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548449) (lf 882783596853805070) (lf 1548449) (lf 1548449)) (node (lf 66528037642281) (lf 8781695125257353756746) (lf 66528037642281) (lf 66528037642281)) (lf 3342703)) (node (node (lf 1319069) (lf 91270269943834) (lf 1319069) (lf 1319069)) (node (lf 59928551710733) (lf 909818389160312852) (lf 59928551710733) (lf 59928551710733)) (lf 111225898279995991730552880) (lf 6198817663272125448220)) (node (node (lf 15906250925) (lf 74768535683080) (lf 15906250925) (lf 15906250925)) (node (lf 1794261) (lf 1062960569982205974) (lf 1794261) (lf 1794261)) (lf 16980599021) (lf 9371765731446508404766))) (node (node (node (lf 5167751181) (lf 9371864833728054919240) (lf 5167751181) (lf 5167751181)) (node (lf 4094124077) (lf 7305649320498383061004) (lf 4094124077) (lf 4094124077)) (node (lf 14967070879) (lf 9224443983734231646244) (lf 14967070879) (lf 14967070879)) (lf 3408193)) (node (node (lf 84628054252200188107194376) (lf 882794047180668942) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 116561924391109) (lf 7305658328797149446158) (lf 116561924391109) (lf 116561924391109)) (lf 8855486620552901755048) (lf 3375485)) (node (node (lf 161631296618535) (lf 882795697723179044) (lf 161631296618535) (lf 161631296618535)) (node (lf 121509793800333) (lf 1062958370958917652) (lf 121509793800333) (lf 121509793800333)) (lf 138555109834932) (lf 6715371533333206204444)) (node (node (lf 11879702671) (lf 7453223270889304653832) (lf 11879702671) (lf 11879702671)) (node (lf 1540282755513507862) (lf 891803990382395418) (lf 1540282755513507862) (lf 1540282755513507862)) (lf 2105599) (lf 9150566932148176764958))) (node (node (node (lf 43432789811215) (lf 9372026973210245202010) (lf 43432789811215) (lf 43432789811215)) (node (lf 12684992669) (lf 909804095509250060) (lf 12684992669) (lf 12684992669)) (node (lf 1810641) (lf 8781541983078813581350) (lf 1810641) (lf 1810641)) (lf 3342663)) (node (node (lf 15944730714125) (lf 10804740116) (lf 15944730714125) (lf 15944730714125)) (node (lf 1646665) (lf 7453376396575170412558) (lf 1646665) (lf 1646665)) (lf 139104396091565) (lf 8043483056850111528976)) (node (node (lf 97318121824421) (lf 141300800766002) (lf 97318121824421) (lf 97318121824421)) (node (lf 61029271330831) (lf 137447140966422) (lf 61029271330831) (lf 61029271330831)) (lf 139653413519542) (lf 8043618171436002656284)) (node (node (lf 7583703081) (lf 1062924286098292744) (lf 7583703081) (lf 7583703081)) (node (lf 14564384921) (lf 1062957271447273498) (lf 14564384921) (lf 14564384921)) (lf 3326217) (lf 8855337967672552390696))) (node (node (node (lf 82208726765350394861289480) (lf 882794046778015752) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12819226783) (lf 78067070566414) (lf 12819226783) (lf 12819226783)) (node (lf 15906676901) (lf 1062958370958917682) (lf 15906676901) (lf 15906676901)) (lf 3490145)) (node (node (lf 34636696870927) (lf 141298384551958) (lf 34636696870927) (lf 34636696870927)) (node (lf 8560262142083443769540) (lf 90162369609748) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 140203907735783) (lf 6641530511643681980440)) (node (node (lf 8560118009301034107016) (lf 1157555959406379078) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 7583965261) (lf 107756703334422) (lf 7583965261) (lf 7583965261)) (lf 69827243499579) (lf 9298140883638609985564)) (node (node (lf 12416622757) (lf 7305550241306580729868) (lf 12416622757) (lf 12416622757)) (node (lf 16846151899) (lf 7305658340891777351716) (lf 16846151899) (lf 16846151899)) (lf 3522841) (lf 9371864819434403758126)))) (node (node (node (node (lf 900812294652559497) (lf 8043699252721969889338) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16711622837) (lf 747674506507796492) (lf 16711622837) (lf 16711622837)) (node (lf 14832738461) (lf 8560181053094384680996) (lf 14832738461) (lf 14832738461)) (lf 3457325)) (node (node (lf 30238650343447) (lf 1157554856002420748) (lf 30238650343447) (lf 30238650343447)) (node (lf 2105529) (lf 1062927584632979470) (lf 2105529) (lf 2105529)) (lf 1621361844068098088) (lf 3482023)) (node (node (lf 29140078370853) (lf 108862456250394) (lf 29140078370853) (lf 29140078370853)) (node (lf 100344827939109294114947084) (lf 1125991174495322132) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 9445818464107209818288) (lf 6715326497336932417564)) (node (node (lf 12684992653) (lf 1125974681820758024) (lf 12684992653) (lf 12684992653)) (node (lf 48933972254741) (lf 1126030756914511894) (lf 48933972254741) (lf 48933972254741)) (lf 9445872513899808129212) (lf 8043618172535514284062))) (node (node (node (lf 112710479126669) (lf 9298239987019668127816) (lf 112710479126669) (lf 112710479126669)) (node (lf 4094074909) (lf 8781388846397831544844) (lf 4094074909) (lf 4094074909)) (node (lf 14966972575) (lf 1044926379994791974) (lf 14966972575) (lf 14966972575)) (lf 3522881)) (node (node (lf 972878685320454280) (lf 909805195020738574) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1630279) (lf 9224119712466432475150) (lf 1630279) (lf 1630279)) (lf 1941613) (lf 3473789)) (node (node (lf 127005338443943) (lf 1157552658589745188) (lf 127005338443943) (lf 127005338443943)) (node (lf 8117504253868195217548) (lf 1062960569982205972) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 17114800359) (lf 8043555121041219354652)) (node (node (lf 16040452263) (lf 9224110701968642834440) (lf 16040452263) (lf 16040452263)) (node (lf 1827031) (lf 1071947978161569818) (lf 1827031) (lf 1827031)) (lf 3187075) (lf 7379472340983537303592))) (node (node (node (lf 5301985295) (lf 88520082333708) (lf 5301985295) (lf 5301985295)) (node (lf 4228341791) (lf 7453367388276404027404) (lf 4228341791) (lf 4228341791)) (node (lf 2105561) (lf 8781559997477323096102) (lf 2105561) (lf 2105561)) (lf 3457357)) (node (node (lf 51129237069837) (lf 108862456250388) (lf 51129237069837) (lf 51129237069837)) (node (lf 57729259986953) (lf 8560199055398266290190) (lf 57729259986953) (lf 57729259986953)) (lf 130307497500845) (lf 6641584550441164013584)) (node (node (lf 101716168335497) (lf 130852689133618) (lf 101716168335497) (lf 101716168335497)) (node (lf 122609439695047) (lf 1044925280483049494) (lf 122609439695047) (lf 122609439695047)) (lf 13872528070709319761976) (lf 9371783744745506291740)) (node (node (lf 11879702673) (lf 8707745983091911983112) (lf 11879702673) (lf 11879702673)) (node (lf 16711885001) (lf 1126008766681628698) (lf 16711885001) (lf 16711885001)) (lf 3490065) (lf 9150512894450206359592))) (node (node (node (lf 82209907429036952849055752) (lf 1157552656710696968) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 516145) (lf 1062927584632930318) (lf 516145) (lf 516145)) (node (lf 16040927463) (lf 1062960569982206002) (lf 16040927463) (lf 16040927463)) (lf 3211625)) (node (node (lf 86441664369572614550765582) (lf 111055640731670) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8560262142083443769480) (lf 108856348983316) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 132507191861423) (lf 6862900447727854010392)) (node (node (lf 1523884) (lf 1157555959674814538) (lf 1523884) (lf 1523884)) (node (lf 7583965201) (lf 891820483057057814) (lf 7583965201) (lf 7583965201)) (lf 139654890217690) (lf 6862945487022662680606)) (node (node (lf 30239992635415) (lf 9224011624975863758860) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241869909) (lf 8781397866791225835556) (lf 6241869909) (lf 6241869909)) (lf 3490079) (lf 8855274923874838855732))))) (node (node (node (node (node (lf 40134926082057) (lf 8043618185729653817398) (lf 40134926082057) (lf 40134926082057)) (node (lf 8120639543) (lf 891789696731086860) (lf 8120639543) (lf 8120639543)) (node (lf 6241820701) (lf 1044925280483164196) (lf 6241820701) (lf 6241820701)) (lf 3326245)) (node (node (lf 114908697043081) (lf 88520081457164) (lf 114908697043081) (lf 114908697043081)) (node (lf 1564861) (lf 891790796242731022) (lf 1564861) (lf 1564861)) (node (lf 16040911047) (lf 8560199085085080240196) (lf 16040911047) (lf 16040911047)) (lf 3244397)) (node (node (lf 999903581619609742) (lf 141302814277654) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 119860593524939) (lf 137447140966420) (lf 119860593524939) (lf 119860593524939)) (lf 1144046262788341934) (lf 7379454317788934766616)) (node (node (lf 59926403915789) (lf 1126029660020228204) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027432137) (lf 1126007667169984534) (lf 14027432137) (lf 14027432137)) (lf 2072701) (lf 8043564129339985739806))) (node (node (node (lf 614415) (lf 8855419042361449857082) (lf 614415) (lf 614415)) (node (lf 67624059232283) (lf 1044912086343434252) (lf 67624059232283) (lf 67624059232283)) (node (lf 6376054863) (lf 8707773020082839044132) (lf 6376054863) (lf 6376054863)) (lf 3277107)) (node (node (lf 1252047979033067543) (lf 141296773808142) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1613893) (lf 7305649321597894688782) (lf 1613893) (lf 1613893)) (lf 136904835899593) (lf 3424633)) (node (node (lf 99517413531813) (lf 129753177489434) (lf 99517413531813) (lf 99517413531813)) (node (lf 130305886871749) (lf 909834881834975252) (lf 130305886871749) (lf 130305886871749)) (lf 16980582613) (lf 7822131141761518780444)) (node (node (lf 8707709976289488437388) (lf 747672307484540936) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1777877) (lf 909817289648668698) (lf 1777877) (lf 1777877)) (lf 17114816751) (lf 8043681222930297585694))) (node (node (node (lf 112161729937549) (lf 9372062994310682837068) (lf 112161729937549) (lf 112161729937549)) (node (lf 12685107381) (lf 7453232280287582666764) (lf 12685107381) (lf 12685107381)) (node (lf 106390194915959185433296928) (lf 8560172046994641551398) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3293509)) (node (node (lf 6107144219) (lf 1062938032275816462) (lf 6107144219) (lf 6107144219)) (node (lf 118211393167559) (lf 1062927584633176078) (lf 118211393167559) (lf 118211393167559)) (lf 1639378441600868428) (lf 3408255)) (node (node (lf 22542605918217) (lf 1044926383820439590) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 3355656214) (lf 1695823) (lf 1695823)) (lf 16711868599) (lf 8855247889082935050268)) (node (node (lf 8781505959783715618958) (lf 8707610875103090622472) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8120901717) (lf 127550328553498) (lf 8120901717) (lf 8120901717)) (lf 3449251) (lf 7600896320263237877800))) (node (node (node (lf 113260302041231) (lf 88519813005320) (lf 113260302041231) (lf 113260302041231)) (node (lf 8523341855) (lf 9224263826554996965388) (lf 8523341855) (lf 8523341855)) (node (lf 1892581) (lf 891820483057057842) (lf 1892581) (lf 1892581)) (lf 3424599)) (node (node (lf 120958896832669) (lf 141303216979988) (lf 120958896832669) (lf 120958896832669)) (node (lf 119310502125705) (lf 9224416950041839468558) (lf 119310502125705) (lf 119310502125705)) (lf 1135037413527748780) (lf 8043618164838932889616)) (node (node (lf 128105521160357) (lf 1157552660737228868) (lf 128105521160357) (lf 128105521160357)) (node (lf 122609439662223) (lf 882796790993436694) (lf 122609439662223) (lf 122609439662223)) (lf 2056315) (lf 8855355975473992138780)) (node (node (lf 11879653521) (lf 9224416946743304585224) (lf 11879653521) (lf 11879653521)) (node (lf 67626206978075) (lf 1062977062656868378) (lf 67626206978075) (lf 67626206978075)) (lf 3162391) (lf 9371765739143089799212)))) (node (node (node (node (lf 110511187435657) (lf 9371900852629469298742) (lf 110511187435657) (lf 110511187435657)) (node (lf 8120639529) (lf 1125976880844013580) (lf 8120639529) (lf 8120639529)) (node (lf 14832853205) (lf 7305793448880598712356) (lf 14832853205) (lf 14832853205)) (lf 3260711)) (node (node (lf 29139004497941) (lf 88520081686540) (lf 29139004497941) (lf 29139004497941)) (node (lf 2105535) (lf 738668406630465550) (lf 2105535) (lf 2105535)) (node (lf 15503777959) (lf 8707908146763358076998) (lf 15503777959) (lf 15503777959)) (lf 3244399)) (node (node (lf 270361) (lf 141303216979990) (lf 270361) (lf 270361)) (node (lf 1679437) (lf 91262820859924) (lf 1679437) (lf 1679437)) (lf 62129856946281) (lf 8855355973274968883224)) (node (node (lf 90673421238059478307602444) (lf 9224002615577585745928) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027399313) (lf 1071965570347876374) (lf 14027399313) (lf 14027399313)) (lf 14020102025499227422780) (lf 8855247890182446678046))) (node (node (node (lf 5167521805) (lf 9150666026733141884986) (lf 5167521805) (lf 5167521805)) (node (lf 16845889723) (lf 6125057699778824273932) (lf 16845889723) (lf 16845889723)) (node (lf 14967070935) (lf 8781695104366632828964) (lf 14967070935) (lf 14967070935)) (lf 3424565)) (node (node (lf 31337759301653) (lf 1157516373229092878) (lf 31337759301653) (lf 31337759301653)) (node (lf 117111747322053) (lf 9224110705267177717774) (lf 117111747322053) (lf 117111747322053)) (lf 136904835670185) (lf 3539321)) (node (node (lf 125356406538405) (lf 141304022384666) (lf 125356406538405) (lf 125356406538405)) (node (lf 114912724033677) (lf 1126007667169984532) (lf 114912724033677) (lf 114912724033677)) (lf 16980418741) (lf 9150296715071022415900)) (node (node (lf 61026049777679) (lf 1044909887320178696) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832804037) (lf 1125990074983677978) (lf 14832804037) (lf 14832804037)) (lf 1056893) (lf 8043735266125826129950))) (node (node (node (lf 1171471) (lf 9150666037728258162766) (lf 1171471) (lf 1171471)) (node (lf 12685058221) (lf 9224119711366920847372) (lf 12685058221) (lf 12685058221)) (node (lf 2105567) (lf 7453376409769309945894) (lf 2105567) (lf 2105567)) (lf 3227975)) (node (node (lf 50031738740763) (lf 1157562552718147598) (lf 50031738740763) (lf 50031738740763)) (node (lf 126457663258823) (lf 7453367389375915655182) (lf 126457663258823) (lf 126457663258823)) (lf 139104396091621) (lf 6198808649475800924176)) (node (node (lf 57728185999397) (lf 108862456250418) (lf 57728185999397) (lf 57728185999397)) (node (lf 61029271330891) (lf 127550328356886) (lf 61029271330891) (lf 61029271330891)) (lf 139654621610166) (lf 7600896313666168111132)) (node (node (lf 3288702993) (lf 891787497708077064) (lf 3288702993) (lf 3288702993)) (node (lf 8120901657) (lf 891820483057057818) (lf 8120901657) (lf 8120901657)) (lf 3178761) (lf 7527172394363048755240))) (node (node (node (lf 1187857) (lf 738678858701897736) (lf 1187857) (lf 1187857)) (node (lf 17114325179) (lf 9224434963340837355532) (lf 17114325179) (lf 17114325179)) (node (lf 15638241477) (lf 1071964470836232242) (lf 15638241477) (lf 15638241477)) (lf 3408225)) (node (node (lf 17044242358287) (lf 90170758299670) (lf 17044242358287) (lf 17044242358287)) (node (lf 119310502109321) (lf 108856348950548) (lf 119310502109321) (lf 119310502109321)) (lf 1648386740367253582) (lf 9372026932528314974224)) (node (node (lf 8560081976655523119240) (lf 1044943976006484038) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8781650092566125265038) (lf 1062940778772611094) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 8389615707) (lf 8043744272225569259548)) (node (node (lf 1482805) (lf 6124958620587021942796) (lf 1482805) (lf 1482805)) (node (lf 16846135515) (lf 1126030756914511898) (lf 16846135515) (lf 16846135515)) (lf 3408153) (lf 9372026947921477763116)))) (node (node (node (node (lf 109961364504713) (lf 9372080996614564446262) (lf 109961364504713) (lf 109961364504713)) (node (lf 12416639129) (lf 909804095509020684) (lf 12416639129) (lf 12416639129)) (node (lf 14832804045) (lf 8781532974780047196196) (lf 14832804045) (lf 14832804045)) (lf 3424553)) (node (node (lf 1243022086335823893) (lf 1044923633632083980) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 2105533) (lf 891790796242763790) (lf 2105533) (lf 2105533)) (node (lf 62129453998121) (lf 9224416983027188301898) (lf 62129453998121) (lf 62129453998121)) (lf 3408241)) (node (node (lf 1319065) (lf 141298384551962) (lf 1319065) (lf 1319065)) (node (lf 59928820162629) (lf 1044926379994693652) (lf 59928820162629) (lf 59928820162629)) (lf 111225898279994892218925104) (lf 6346391615862070296604)) (node (node (lf 12684992677) (lf 882780298318872584) (lf 12684992677) (lf 12684992677)) (node (lf 1794263) (lf 1071967769371164694) (lf 1794263) (lf 1794263)) (lf 16980599005) (lf 7600896314765679738910))) (node (node (node (lf 24740957921293) (lf 8855365006862502707272) (lf 24740957921293) (lf 24740957921293)) (node (lf 4094124061) (lf 7453223273088327909388) (lf 4094124061) (lf 4094124061)) (node (lf 14967038159) (lf 882796790993535014) (lf 14967038159) (lf 14967038159)) (lf 3440961)) (node (node (lf 119309428007049) (lf 1157532865903755278) (lf 119309428007049) (lf 119309428007049)) (node (lf 125358017413317) (lf 7453232281387094294542) (lf 125358017413317) (lf 125358017413317)) (lf 9150634525732254580904) (lf 3391869)) (node (node (lf 161631833489447) (lf 891802896977936420) (lf 161631833489447) (lf 161631833489447)) (node (lf 130305886822541) (lf 1071965570347876372) (lf 130305886822541) (lf 130305886822541)) (lf 136354744402100) (lf 7379454319987958022172)) (node (node (lf 16040468655) (lf 8560027915313891016712) (lf 16040468655) (lf 16040468655)) (node (lf 14564384967) (lf 909818389160312858) (lf 14564384967) (lf 14564384967)) (lf 2105597) (lf 9298140884738121613342))) (node (node (node (lf 43433863553039) (lf 9298276037806919712880) (lf 43433863553039) (lf 43433863553039)) (node (lf 16980091053) (lf 1044912086343630860) (lf 16980091053) (lf 16980091053)) (node (lf 2105565) (lf 9224263840848648126502) (lf 2105565) (lf 2105565)) (lf 3195211)) (node (node (lf 33537051025429) (lf 91270269943828) (lf 33537051025429) (lf 33537051025429)) (node (lf 57729259987013) (lf 8560181040999756775438) (lf 57729259987013) (lf 57729259987013)) (lf 132507057627309) (lf 6862900443329807499280)) (node (node (lf 101716168335525) (lf 127554154201138) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912858300615) (lf 90163309215766) (lf 114912858300615) (lf 114912858300615)) (lf 2039929) (lf 8855274910680699322396)) (node (node (lf 7583703057) (lf 1071931485487251464) (lf 7583703057) (lf 7583703057)) (node (lf 14564368585) (lf 1126007667169984538) (lf 14564368585) (lf 14564368585)) (lf 3408145) (lf 9371846801737359360040))) (node (node (node (lf 82209907356971112272592904) (lf 891801246032773128) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 17114325167) (lf 882783596853755918) (lf 17114325167) (lf 17114325167)) (node (lf 1876165) (lf 1071965570347876402) (lf 1876165) (lf 1876165)) (lf 3514795)) (node (node (lf 52228882915343) (lf 10804936726) (lf 52228882915343) (lf 52228882915343)) (node (lf 7969930299079227113608) (lf 91262015455252) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 132507192058063) (lf 6862891440528599253016)) (node (node (lf 12550791341) (lf 1157562556476244038) (lf 12550791341) (lf 12550791341)) (node (lf 5436448785) (lf 108856349179926) (lf 5436448785) (lf 5436448785)) (lf 8255135803) (lf 9371927859933582409756)) (node (node (lf 12685058213) (lf 7453124193896525578252) (lf 12685058213) (lf 12685058213)) (node (lf 138003676356811) (lf 7453232293481722200100) (lf 138003676356811) (lf 138003676356811)) (lf 3391773) (lf 9372026949020989390894)))) (node (node (node (node (lf 122893) (lf 8043708259921224646714) (lf 122893) (lf 122893)) (node (lf 12416524441) (lf 76969169600524) (lf 12416524441) (lf 12416524441)) (node (lf 6376087639) (lf 8707755005684329529380) (lf 6376087639) (lf 6376087639)) (lf 3506477)) (node (node (lf 47830836387863) (lf 1071945231396356108) (lf 47830836387863) (lf 47830836387863)) (node (lf 1450145) (lf 1125977980355690510) (lf 1450145) (lf 1450145)) (lf 1621357445551554600) (lf 3506545)) (node (node (lf 1315079681447624741) (lf 141300532297754) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 100344827939109294114897932) (lf 107756703334420) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 9445818464106941382832) (lf 6862900449926877265948)) (node (node (lf 15906218125) (lf 891787497707847688) (lf 15906218125) (lf 15906218125)) (node (lf 51132995510293) (lf 747687700647411738) (lf 51132995510293) (lf 51132995510293)) (lf 2089087) (lf 8855274911780210950174))) (node (node (node (lf 112711552868493) (lf 9372026963314640552008) (lf 112711552868493) (lf 112711552868493)) (node (lf 8389107765) (lf 9224110704167666089996) (lf 8389107765) (lf 8389107765)) (node (lf 778333) (lf 1062940778772709414) (lf 778333) (lf 778333)) (lf 3547567)) (node (node (lf 2080612379) (lf 909815644944941070) (lf 2080612379) (lf 2080612379)) (node (lf 1468220762757857351) (lf 882783596854001678) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 68727060930637) (lf 3506557)) (node (node (lf 126455515512999) (lf 91270270042150) (lf 126455515512999) (lf 126455515512999)) (node (lf 8707800064226900869260) (lf 1126010965704917012) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 17114800343) (lf 8043564128240474112028)) (node (node (lf 12819226767) (lf 747672308289945608) (lf 12819226767) (lf 12819226767)) (node (lf 1761479) (lf 1125991174495322138) (lf 1761479) (lf 1761479)) (lf 3252619) (lf 7379517376979811090472))) (node (node (node (lf 96217938927759) (lf 10805583892) (lf 96217938927759) (lf 96217938927759)) (node (lf 8523341883) (lf 8560172032700990390284) (lf 8523341883) (lf 8523341883)) (node (lf 1777825) (lf 9224281855247157641254) (lf 1777825) (lf 1777825)) (lf 3391829)) (node (node (lf 85837127663781805736280084) (lf 111061479538708) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57729796874309) (lf 8707773007988211138574) (lf 57729796874309) (lf 57729796874309)) (lf 139104127393965) (lf 6715371526736136437776)) (node (node (lf 128105521160359) (lf 141303216980018) (lf 128105521160359) (lf 128105521160359)) (node (lf 131405532717255) (lf 1062939679260966934) (lf 131405532717255) (lf 131405532717255)) (lf 2040041) (lf 7527172387765978988572)) (node (node (lf 16174686383) (lf 8781532959386884407304) (lf 16174686383) (lf 16174686383)) (node (lf 14564270233) (lf 1044946171204288538) (lf 14564270233) (lf 14564270233)) (lf 3522833) (lf 9298086847040151207976))) (node (node (node (lf 79724190736521) (lf 1157554855733985288) (lf 79724190736521) (lf 79724190736521)) (node (lf 499769) (lf 1125977980355641358) (lf 499769) (lf 499769)) (node (lf 1908967) (lf 1071967769371164722) (lf 1908967) (lf 1908967)) (lf 3309929)) (node (node (lf 104464343359630) (lf 111061479538710) (lf 104464343359630) (lf 104464343359630)) (node (lf 8560262142083443753096) (lf 111055640674324) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 140203773452463) (lf 8043492068447412797464)) (node (node (lf 1523886) (lf 1157562556744679498) (lf 1523886) (lf 1523886)) (node (lf 14027448525) (lf 909834881834975254) (lf 14027448525) (lf 14027448525)) (lf 139654890217658) (lf 7379454321087469649950)) (node (node (lf 12416639143) (lf 76967558938636) (lf 12416639143) (lf 12416639143)) (node (lf 6241869901) (lf 9224119724561060380708) (lf 6241869901) (lf 6241869901)) (lf 3178789) (lf 8855337974269622157364))))))
set_option maxRecDepth 524288 in
private def p20414 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3a607d8001023e16d42dd88130b6e205c230845d08ae130468487e719fe1b94074834505fe00ac02084910e9a041407d80010b6a16e440a845d05460a741e78cfa820b16dc2da8817048a10342dd881306fa075c08885b9102a16ac151855d0d4a1a9c2e285c70bee176433880e100f2111c07b804f020a1e52074c5b50b76204c2db881709821f9c68480fb000216e440a85ab08ba115c151829d052e0a9c157880f078e10141a784910aba1a942e2865f074602f4385809101d10d3e2db85b5102e0abc2dc82b10b76204c07d800109821f9c150829d078605d207dc11f0b6a16e440a85bb102616dc40b846108ba0a8414e8371092212543e180fb10fe0bfc0ba84c1097e11ec3f3880b024e0abc29d40fb8b6a16ec40985b9102a0dc424a87c3092216dc40b85ab1a06004c008870b0dca043c1e7837d01f6202c20484bf06ea00ac03e85d70bb617742e285c90b96196c339869f063e0c742238513054e0d3c4068c990aa10dd62da85bb102616dc40b84bf023e227401c896881f716d42dd88130b7220541b884950f86004437280130e161444681811f08c2115c07d8345055e0ac41ba88110fce00dc4b4ccf90e9920462da85bb102616e440a84950f86047c2db82a1052e069c1e1c1270a750dd62db85b5102e16e408f85bb10260a8414b889d098214ec3f38127034d03ee2da85bb10260df42dc8815079e043c2db8817005601f42eb85d90bb617142e385c90c3617c431c8673016603ec3a680410fce1304121818a81f716dc2da88170b56113c151828f081a0914223828501f6040c3ca4371823e16d42dc88150b76204c2db881708c2115c1b884c1097e1f9c4058d0912d234041a2802b007e0104372874d0222075c206824506ea175c2e285f701c2038c67e83c307262042684c5b50b72205422e82a3053a08442888cfb817a1c2a4b4c5b90b6e25a443e846d0a6125a62da85b9102a203c1e385b7102e16ac2ae86ab0b92186435385c70bb216ec4098371097e202c26087e7023e118422b82a1052e340c1ba8345034e0ac408d81530a76049c3e14375805600fc372811119f50dc608f85b50b7220542dd88130b5621fc4c082e905e2340c1b886990b8e1a9c2888375101e0f1c2ae43758b6a16e440a811f10fe14444c082e905e225a44b982d507360dd41e182c31a0f0aac682c6410c95144610782110f86004c3854375823e21fc4c082e905e216d42dd88131a060dc434c85c70d4e16e440a85ab0ab90dc608f85b50b76204c2d5846108ae113c28b851106ea0dc41be84e910162034372834500fe0dba681c1d503ae1f0c00886e49a03047c2da85bb102616dc40b82af101612fc43f82f1130133f608f85b50b7220542dd88130b6e205c2d5846108ae0a8c14b80e70e9a157427080d50d4e130425f85c70fce202c2ec8345007e1b940eb8cfb86fa01f208fc473023d1ae60eb837d0a2d03a6074874c89c30914206855d0b261a94222c6b90d6d047e2dd85b709c2138c67d84bd0b6a16e440a8813102e16ac22b82a3052e047c3e1820f03aa34042ae86a50d4e17142e386b70d32145c222837d0b261b94122803f19f934062da85b9102a0f0c1e388110726203a67fc46105460a8401f808c92cf192465e8124823f16ec2db84e1061e138c0c08cfb0b720514298853308d20e6c1d681ef024e11fc08f45c3999204da08fc93d12ce170c08f46478c0a181e33586468b87181c2e182ac99f716d42dc88150b76204c2db846108ba124424a84930f86202423984e309c214c467d82af05e917d62e685f499fb03ac3a64cfb8b7216dc150829d08d214cc247812702d933e622b82a3052e03aa67bc1490fc533d6242850499e7121c1694cf18016330e30485cf8d62173a309c61319860b0a4afc52312bd33be23985bb0b6e1382676c5b508761192675c1e1024e05aa082c28f089e041226cc4d908d133a622385a30d8619b2128c2510a43045407344a98b760e3429044a5894a12a42344ce78b761482672c40f08220aea31ac6350509338e28784f28d8b168c362828499c3173433c4cdf850a062431a8cdd8d72186a074c04101d1336e35c865e8ceb172c33a84468d8b18cc361c6c50d8518b635c862c99b311bc15c4cd7891a11a246cc0e303e617e4317c6a90c5d02e608b80b881ff044c07f48d791ae23641524cd588ee11a2669c48508d133462d384850aa9333e35c85f68ff30a1434d869d0c711fd635c86968f9b0664021469188f211a2332c6c50cc91a0e35886828c1f183c2f4c6910bd11f2e2dd85b70b6a1fe43fb84bf0fe91f162dd85b90f9a1f1424987ca997f32fc1604ccd8cd6194a665c1350246332665586088b87170c3244cc78b86184a662c613058a330e2e18654998316ec2dc84b109660b540a282c1026a32fe329866b0c2132f62e1860699770ca415d45e18d62178265cc145025932de287814905ae1f5265ac1af027132ce16b82c0996316e42da829d051e080c2a74caf88ce16ec2dc846108ba120417b84ba995b07b409c860b0c49188e3118cab8d6217fa654c5b90b6e0a7414b81f90a6524ae495802912f9189e3488626994f01fc03446418d621902652c5b90b6a0efc2a64ca3875a0aea650c5b90b6e14ca64fc6b30c99182e359860a993b16ec2da81bd0a0d326e246854e9933118422e82c705e9) (ReplayFast.packedGroup 6 0x16ec42c83cb0e2608441e7810f00560a8414e804f001e000403f80b30dde005400b85f105d2171c0b685d9033201d40e787ee801f001c25f800f0902004a007c86b11ea16ec2da82a1053a241c0b9800e802711c42344011800e23d42da85b90b7621641e587130422043c01585b710b616ac3fb8011121e06bc0d681ab114e131425f811b03321fbc1218cde802316ec2da84870a0d003e0a687e2800f16d42dc85bb10b20f2c3898211079e043c2d58007000202cc2f985cb0d5a12ec2da85b90b7621641e5871304220f3c0878007000202cc2f885c70ce217bc2e2861b0bee113c14782a300ee041c3dd88a711f623d4150829d120e003c0b68cf711e1003e2da85b90b7621641e58713079e043c01585b710b616ac08d81990fde090c0c4818d039e052c00986ef0fc6003c008803d107e1de416d840d01c203dc22340078b6a16ec227828f054601dc08387bb114e23ec47a83cb08c20a840458007097e130437784710352071c02a847d198101de47a88fb079614440d48077000e12fc2388199038604b44878145026a18342df868f09e101de02785b50b7216ec42c83cb0e2608441e7810f0056000403f80b30dde005400b85f1028a0b542e381350bb2184403b85c106e6194c16045118b6a16ec3fb84c1098b013c2da85b90b7621641e5871304220f3c087802b000201fc05986ef0be2072c2e385d900e9130625f819902f512fe43588f50b7616d4150829d02d623c40a387e2897712442ad44b9821e02d403e84098be21aa42ec400788c21174150829d02e60bf400343cb88ba0a8c14e80ba86f319dc2f9420f848a038a105c5bb0b6a082c249820e841716ec2da820b107d0dd62e485da823f16f42ff8120802716ec2db85b50026047c42d423f8c8e0aaa107c4990fc5082e24a87d6823f130c3f840138b7616d400940078b7616e408f85b510b21c4c3f1883f0932001c43e4013897e13143f7400f802611b40078ca883ab0a7414b81f881f7191c09140bd837604fa026c5cd0bbd004e2dc85b5108e16ec42280130fb212544ac800f127a0a7414b88e103f202f2009c00f009a0a842da85b9108e16ec422829d02ea004c41a849312b2003c14e829703f2003c150804d053a05d42dc85b5108e16ec4228013106a124c49e880103e2238205ec1f11001004e67782970542003c0d385b5005600042dc88470b7621142d5801100261bac388811103ae0df403e83cf042202f42ec404d801e33bc2da85b9108e16dc42485bb108a0a8414e87eb098226042498495106a1f640ba80110dd601343b4804719f1003e67785b50b72211c2db88490b76211407d87d9092a003c3f5812d098211c44c0400f8332003a0d8c479025d03ee007802b023616d42dc88470b6e21242dd88450b5603ec41a8379092606c43f58127025232820d8c1d10982090c0c785170fea186a07dc5b50362004407d86ea8363003c015811b0b7216d442385b710921174151829d01ce1da4025840d048a049c400820b03aa023c0d841d5821a2362073c2a308ae0a5c07340fb80de03ec0074153850a18dc05ec5c70d4e1562007c11b19de16e42da88470b6e21242dd884508c2117422b82a305420a7414b800f0922124c24a88350fb2054c375811103aa049c400823f01d61da410782fd02e602f42478711193a023c473850f11c9083e105800100261c441e7808f016a07cc31685ee83ab16d42dc88470b7621140078493106a12543ec81530dd633bc2db884908ae0a8c14b87eb0982227401b80eb0ed1054e23082a305420044046400f86ea10242da8471023616e442385bb08ae0a8c14b80eb0ed20f2c3ec811f096611f410785b50b6e212414b8457054603ac3b48245081a043422e829d001e1bac0a98001000606c605e871082a716ec2da884506fa07542db88490b560a8414781530c2a185c2e285c70d6e176431b86990b2601ec1428515009e06c40e387ca801f16ec2da884503aa16e442385ab08c20a8c150808d0002003c0a987110c320f3c2e486ab0ab90f2e2da83cb10020dd467785b7109216ec422846105460a8409381690fd6023402686ea881311c42dd85b90906056c25943cb8b7216dc0f7837508e214ca1bac2970b6a226422b82a301d623841ba876887870aa41d1c64702410d3e2e4869a809b034c0c084c1006e013444e411f8976119c25c410588f214c2074c5b50b76204c2dc881501d2202424983790b6e205c2d58457020a11b4299811f0fce074426082430a2e1a5c2e286b70b261034128874c823f041423685b90b6e16ec074853309760a7414b812703f104162da85bb102616dc40b811f0b72205407488090926260425f880b09821f9c1e5845d05460a741d1802b007e0104372874d069e04121d1c5b50b76204c2dc881501d2202424988e108ae0a8c14b889901d61d341bac0d512490dc623b82b8869f084405d870a81f7066402340e981f6000422e85b50b76204c2db881701d2202c25f811f05460a741b840e981f600042dd85b908c21174074834f055e0bfc657846d09650d3e2da85bb102603a43e180fb000216dc40b845d05460a741a784c10fce33fc372800319f50d3e2da85b9102a16ec40980e90f86125408f898108da0d3a074c0fb0002047c2da845d05460a74074837191ca02f438580ad12150d3e2dc85b70a61)) (q (ReplayFast.packedGroup 6 0x32e2338c10300d919be12781d9054919b624382ce8cd71164231811502320cec022466787b602ea330c1e5092d196e241865a8cbf0b644d7465d87060b3a32dc15b027d041e171810682cf059c329c1f5036102261c580888c9b0bc466c464787320ec415c82d5058518fe2c3859f0af918f623b8ca28c7705b400a463987de0fd42324637999a0b12319c50f093d18c60a381208bd717ac142462d88de11a2315c587098d189616e82c28c4307ec30ec1450281186e17189aa8c3307d40ab81b08c2f11142c74615866a0aea2ffc1ef0a6d17f616c82c28bf7054409045f985aa0aa22fbc5970b0517ce0a281a9027d17be23d82ba8b4b0d3c2a741c9821a0722270c5af09c10bee1e482fa898b16bc262455b8b62156a2d1c5ad0b4516862d685a4822316b42d04075822201d22acc5b10ab116362d7858c80fb044403e4079822201e228bc5b30a2d02d608780b48163043c05840b3821e02ca2c7c5af0b1d164e2d785928b1716bc2c545918b5e1642289c5b30a2517b631f86208bd719dc2fe45e58c6218aa2f1c6310bd9177631885e48bab18c42ea45d38cd617aa2e8c66b0bc5172e33585d28b771a7432e45b98d3a18722dbc6a90ccd16d635086868b571acc33e45a98d6617422cec6b10cf5111e33c84468a9f19cc223451f8ce2111a28ec66f088d146e3368446850b18ec142410b8c720a1203dc11100f503f608580fc81130464044429d82220a7228cc5b30d71141610d8cea811b0464046408b8232022a072c11501c9040e0898102893316ec28f44978b761472230c5bb0a3511762dd85188177045c05d410182260402227c5b50b510e462db859c869b105412842a3850a111c670863c852f18cc142428f850a18fc31e420f890e0da416941ad80fe011a083c3110551038664f8600800f001c07085be800f141407085bb0b6e16d41518461089e0a3c2ee8007128625c4107857d08d20fe448f836b11f606b408388bb069a03bc3d684730931083e00385aa835b0a8c227828f0206083a003c5b90b6a03842a683b10a9e07ec28285b705461184227828f000e06b42be8cb104460fe41c8810306d6083c49585ef058a193435986250bf207b40f78534841f06ec0364007800e083c4c24007889e118428280e1196217dc1b785cb08d216e42da854f052e0a3c2fd8309046211740bf813b000e17cc24b45fb8bf6233c013897e8bf7148c2fcc8b3004e25522fbc297051e08c41e545cb8a0a172a2f9c353119d17c60cf817c8bdf0d341a588c28bbf06ec0a145dd8266038465845c79a0e0b022dfc46d08d114162da80e10b76141428381c303520d1c64e85b90a9e15340fd83b10b7e22bc01289168b7f16fc45d8025123d1176230845d05620bd224cc9750a1e25ca24bc5bb0b8e125c24c8495106d125e2dd85b9109e125c41c420b829a04da003c20b000e13ac2ee45c78b7616e42e345dd841616e42db85dd0ada1f1c24a8820869b177c1a689748bbf0d441a9896c869b0d344be45dd8fbe125c41d45db8b9a193a2ecc30f068e0c222ebccbf02711736350868e8b9305243e945c58c16190a2d5c5c912ed083e291895881c316e42da820f01c21542107c4670b7216dc107420b800e16ec2dc820b0ada1f1441784991035082e2dd85b90b6e16aa003c5b90b6a001c10585c5092e21022e5c95f1311172629189508b8f1f6c3ee84930fa117162dc85b504161f922e0c6b30d1916fe66281388b7b0ec416245ab90ae1f8424c883c8abb15a4415453b81861fa228ac2d70551015e02a80570f0d0bee0868091041a02d2044c1e301110be617c845b05f514461c3841108c913161228590898311242268340897f0f4c21b838108c912ee14a8459054615e42ce40e3821a090401b80e288af184c09b43cb837605fa1d1c3a305550e4e2458ca485b70ca402242a18cee177214ec1d706fa01e2107c3930a610756236814a8393103410785930d7e19dc2fd40e981d21ddc3ae80cf0e6503a607487a5018620b20d6c5b70b6a15fa0d5c361061903ae3fc851681d3032406087b881bf122c23440078b6a16ec14b800708ae0a8c06f80eb0ef1039e1d6834481c30a74147848d0405037e2dd85b70b6a113c151828f02061eec06f8855018603842be892e81c316dc2da85bb10b60a5c14785670ae208c441840df8b6a16ec22e82a3053a039c2da85bb0b7221641e780e90b6e216c122840d021a0384428809101be17e42e38661074103862da85bb051e113c07082a302061eec04f839110a50636238814b88fe11a2074c5b50b760a3c22782a3020602fc3dd40e781761c4a070c0e111a6035447640e1800e2222009c47b0571001e2db85b50b76216c2dc8859000e20141e5871304220f3c01585ab0ab21a942e285f70026039c3bc4013821e1034047820e800f001c14e829703f211e4008c1990259001e2da85bb053a0a5c0fc81270fde00442db85b50b76216c12180130f76001c2dc885907961c4c10883cf021e16ac09d87f704ca07240a940778d5217c2009c28f089e0a8c0814011800e16d42dc8c9a801f18dc14240078b6a16ec1e58713000e003c2dd85b90b6e16d414e828f08f2080c29880e901420e4c429400f83aa16e42db853308ce32c2003c01105420a3c00781c7000e16ec2da84870a0a0d7c4818027114d003e00385b50b72) (ReplayFast.packedGroup 6 0x70c1b2806a894f0464089836100cd0b3617483f9022a046402188e7003a0b34012852311990b3608a8119059a010c0c087cd022e244c2538121028a0052253c68d023204541668045061e045c302860705520b5400b42cd8d1a12d447382e90232045416d83f9059a129c36dc35f077e33ca253c02508be1144231828d089e1b6c456848f077e11a4168854d094e0bfa36dc28d052a0a7c09981c7046205fa166c2e90d1a12d44738119022a21f4166830500890b3648a829b023204543e6829f02d621b44898309061e1b6c16681810085121e1df82d2859b121c46c82d5077e0b3236dc915028e22a408c829f051a045c0e3892902f606bc0c087010db6001446c487d85d21a3408c8115096a0b6c231848f0fde0c142df887c8d1b239c1748119022a0b6c22f845108c6116434688a7804a246a25ac8e711da117c1748119022a0b6c23182f7114e1f3446980251156231c43282d9008a010c1878181055223641e18645115a05140a885b5096a2312469c45f0232045416d846305ee244c49388d310da0114021830f03020aa446c83c30c8a24540a281510b6a248c25ac4cb0906143423684b491db22e4012891c91cf22ec17448e583aa251a470ccc9024123660a383c291770464089811511760112469c91d05b221b2467c119022a010a45dc30500cd0ba617488bb117e009449048bb8052195e01388a885d3046408982e903860192174c4510232044c23182e906d6019a174c6570232044c03287f705d2008c01487ef1115195e08c811300ce019422884630fee070c1b582e91176046401481130fee019c1a3830f07ca0c0c32b860b122a046408980650352045409c8043003a07f447548c390d2051c47748bb80522256011888a85d30ba444a887980422482174c29b0232045414f81170f9a21e400a801705d205b245bc29b02320a7c08b8015002e22ce252816c90f3046408a87cd127225140d48879028e04d43048cab116605dc02148b3823204543e6817d0302251443c8631127122be03b800e914f0464196880e913b09142c746d388fe11b436948998c8232ac155809302451c26048808f01f51b8e08981170efe027438346d38abe12da019c119022e1efc38480030dc500be08c8115005e00cc369487785c60b5c43b421b8436084c0a04889834a04c243fc46b0cf110261a98cb280f708441e780b3081201ea09dc21503b604ec0b943d1842215620d1c3d707a20b420d0c1a103460a9232ec361061112a6254865d19cd21f624787e305a60f4c17f486b86ca0c2242dc14104e2084c003485590aa2b1242cc2ff05a1215e5e48bcb0a1e2f1a209c413072121562878ac69077066441d421984320a92429c5c10d0920ee0bd817d0f4a20ea427c41b109d21460cc819b068909be13b826f02fd0f661ee83d9002520061388800909f1f141c8824d02f9212628581df19cd10be217846507a60f4400948478612210618682cf05a62056217881490770664008883b108204c2422c1a902f520fe0be817b025a04c441f8247108921061238840908b09ac420c1db054920fe098821b025920f60b2812c90770664008821b02610d0e0ac812d049e04ba19fc34308aa0cfa41cc43b089d20de1258042906b0b641544831891e050a417c0ad00191f963f284a0905b12bc0ba480b90160f2a410c17f049205ea40ec1b303ca05ea40dc161027d205e1f68464902b0f4c2884813867a1392408c22d02f9203e0cf8046901b123c0bf880b827e05ec1348215100920260bf817b100b078412482a4900309a40bf47f98232045c0ac80148fef046408987f18376019200ec01d1162009448c401d823204543fb801d0f9a1fc23fbc30f0fde1fc6447802112311fbe08c81150089007608c8113003a0d1c033401d9266046408b87ef035206ec49f87f10c02327c30581350dde05140a3895710e6007416a82e90582253a3f8c1810232044c3f8894f00ce0d843fac953005224623f8c93f0232045c09081450292051c4ab8873003a0b5417882c1129a192c32082a88fdf046408980648fd70e0c27e81df09311f9e16b849f05821f96666867e8fc7123c16747e188ce139c271838909311f7e1c6845c8bc702a416285e30ca91f7621b84648fb712142d3854c8fb309b421a81028fa701fc0d680450f970954290447d88fa16fa3e3ccdd03151f1612b84df07211f0e0a684a10dca04da1f0c3e101751eee1fc830a8f4b05ec135817c8cdf012c02281e30115001e003866e8c73001c31c4511800e144225fc007097d11960038464854b001c1524795893211740ef819502f51e163b487b68eb7030c3ad4783868e0b0207dc0fb055519ce24f867309951d963b287a90182207238bc7170f0a03243c1477980fe005a3bbc2d505811da641580c10ee91d7633a86ad0ab11d362da84ca8c6f0ec431b47338f361e4405086fc8e2715ac3d2471186520c2230bc6170a391c2e36185a28ddf052409a46eb82b204b21c9c19f0679001e1c980068dcb331c34046b9861e0aa235bc96705511ace0a481368d63067c0bd46a988e611a2353c2c10baa1952352c159027d1a8616b83c28d3f0cb4184469d85ae1a6e1548d0505811a6635f85928d1f077c24b468d916a22dc232468783ba023233ec2d505a119ee4838905054919e623e84688cef0e6c1cc46738302))) (q (q (ReplayFast.packedGroup 6 0xa6c084829f03ae0df4026876900f602c411e824101ae036c3fd87e9097214bc00080030f92049c2828175090611a203dc1170e1a046437381130f3a03d4078826504c201ec3f9880703aa0004001813b0f9102c607b837d03ae0a8c14280d901ba0a841bc829d01de02c207bc1d701f203dc079828505420de43da407383a6003c08b870d022a046437381130f3a01cc1128153041a081410487c9100e1fec2f58541104e03a41be842d022e1c3408a875502261e74084852d0a52208c3b484070792185a0e9c00f02260454231829f0b6616b441380e9092e339c27a85be82a7003c113822502a6045c38681150eaa046437381130f3a01cc08482850c6a0de422281f30f92000c17d81d3104507ce0078227044a054c08c86e700e617ac0f9837d104d089e089879d022a099c13080e90a82201a112c115001e1d54089879d047a09143fd85290ed107ce08b870d022a1d54089879d02120a1431a8379088a074c41184070792024415180f3016102ce1bc82a1079a02ca0e9c5270ed210342c7415382321b9c0e981d70f9217ac413413d82260824296878c818b044c360852701890446089811504b2097c3c9854101d1028610681d300060a1408882a1014103162c787b6816700141bd80b50143035403e400f818a1bfc14d81190226042408a829f0e561b5412e80a10eea02cc29485270e8a1db4119820901260f2442f81110e7217ac3b881d7001e01dc31780b503e60004002811b105a1d82088c00303a622bc05a40b3822a02843ba81130e56097437f8463053e1dcc0ea8ce70ee202cc11a8233044a1cf43a2852f08d2044439c849512ad044614d829f024e05b409e817e8167045408c86d503ae0f3c10885b102120a3c35783d081471a440b640a182260454395825d0dfe08e4050877304220f3c2d7811502321b5403981130212118c05184910ab61a8c35786c3051e073c0e581d70e7a1cfc3b8866109f613a408880e8814716bc08a81190daa0424231829f19ce054c3b840a1847216bc2c38113022a1cac12e81190daa1bfc039810908c60a7c050858101d2261c0518ce713061dc428781d702221b1c3648445051e163c10484050e8a14b43b640a380e6045408c86d50146220400280030ec212bc39c40a38232045c05184af0029028e08c8117002d02862c38113022a1cac37f80730a821d2c04e8583122101ce08a855d044e150429f8073016608ac37f80a101821dbc3a580a311ed028608987930f62028447b40b38226045c22c82950ace0e4408c8109022a118c14f879d0dce20ac3aa870d104a201c2d7840d048a0f14215820504c2157c673882703ae0df415140738ace1144146844f08b20a541c881130212045c1f383e90e9e1bdc3ad85af00e6030c37c87330f360f1428f85b7076901ce2d781130232042408a871f0da21d243a9809d040a09841e283b5121219a433285890bea0a5c28d807301651d3e08981150ead089e2ae8459052a159c1c88113022a089c3a78757819e03242b887308e9f159c228828d089e046408a87590eba1be406186d106fa0dcc3ab84f90e9d1d7637b83cf0422116414a856707221d6c2d783e907ce04243ae47978232044c36b81d70f3d1d6608981150f42030c3ac475b822604543ad46f98232044c36b837d06e61e7c27c87968def044c08a81170dee030c37e42278ace116414a83910232044c0848463053e045c0ea8ce70df2089c3ce86e710561c3441488270b5e01361228211079e075c487804d0bea0a3c07a80f10f6b0a7406a80b0844f04640898109044e08a437f80c10f6a1edc36c89170f651be608c8109022a045c3aa87750ee61b5437c8771044e08a448bc5af04220f3c0a9c1d702a5243e357855892171dcc06087b4920f030420687b68dff044c08a81170dfe030437c45eb88c60a7c2558ce68abb044c08a80e908b20a542b383910f4615ac2ae40fd813a08142f580fc8f47044c08a85750ada1e122b5c113022a15ac3adc75b0f45241608c8115052a0a7c02281a6862b24844458315124d240e1fc87bb0732105c0d1c1a308c9025604a82ac91f710543e5485991da216221cc439020523d6193830a91e3070c0bf466d99e6205433648ed85a20e0416948e7849e07e2469c30b06fe0c32466c5950b05220e20883408bf70b8c0a885fb093e21f62d5860089ef13dc1c18498885f10440098387085d1f5e0df81b505491f46298821d0a710c1e19483068eef0604111817c8ebf0e9466c462d88fe18b2374c22f04de1612346c125199204e225ac4b5003e009444544b59106008445442e98b4e33d2166c47319a501ae24481bd0a1100be16682e908be0464089846303aa1a34445801f1152129c3f8806b0eee0bf448e86e9005e0c1414f829b02e6118c24c8451051a0fe42278923122a24a4436814d09691ba649182dd10d900be08c8115005e1ba4016875e8eef046408982e903aa1a34166888b003e22a43f884a708be0a6c231829f022e1c04033816d060a005c17a83950bdd1a3616682e90232044c08b80250042220c25387f111262234275834700ca06a43468701028a04d43088017199a1dda380c119022e0052346c021111a224c44b845f0536044c08a8463053e218c0b982fd029a0b7439b80bf0efd13ae08c811300cd12d63eb87d109d61f52035c1190226) (ReplayFast.packedGroup 6 0xdc0c5861f19ba0a8434b807d0a2e0004001849102761e02050c463053e133c27d814b0931012608c811301f2015406086d9001e04542d985af04ca1edc26984d50f52012401c885c809b046408980f900aa030436c800f08a2045414681cf0396075c38b878704ca1354026809189f601e62c1844e809b046408980f900aa030436c81d704ca003c08a81cf0e2e135c3d4803909aa08342c0804d0be2228202bc11301f2015406082370dfe042408a805708860f141e483cf0f621ebc0f9853f027a03a414780c50a4e1e8a02bc11301f2015406086ff001e12f408a8057040a0844104879303e61e342a080e90a52083448387a3098a1ad436185a30852151c3d840578232044c07c805501821b6411b86ff001e12f422f8109022a118c085828f0c6a0a142dc85bb069e1b04667837901661e9c04880a100f2015c1518907081603642038765016a1ebc2698001055e099417f849101d5015e07c80550182044c3c087a702321b6411b800f097a118c14f843f0162144c13284ad0932035c1068591009a13e427d80570f55035e08c811301f2015406086d9046e1bfc00784bd022a135426987170f5200dc0c780e30e120c7a058c43f009e044c07c80550182046436c800f097a114408a8463051a13a41aa87ab06da0dbc18082c705921ec421480e9089e160c26c87a900720c7203cc10900aa08dc31a8091051e1b04085834f06ea046408980f901821b6400784bd08a2045414680dd00f210fc01b80390e2e1d9426f84d7041a09942c8807b0ace0134274844e8123046408980f900aa030436c8237001e12f408a837706fa1d9413284d70e2e00dc3e3405581f2003c08c81130212045414f81170f3a1c3437380d70122036c0f985b1079e11cc466822501d2099c05888270392124402a881f09ee11a202ac10901f2044c3ce81190dce045c38680db03e616c41e7809101ae04540078473119a089407482670162209c21684bd06e6015406e81cf0fd21354106840d0cea1a6206ec10b05460dd406e8078839316c425e84e10ab620ac35784d5051e073c3f440db81f2089c04880d702321b9c08b870d02261e7400784bd0212045423988cd044a03a42d680db104e075c058828f08860f2436088230b26149c41540db801e11cc12e409181ae046437381170e1a044c3ce80f9001e12f4084811505060814108820903a607cc3fd854101d210b4294852d041a208c20683c90122164c0e486bf006e00e433a87e90eca0df426b882681af03e4007827f0502090406d823d01ae09143f487fb10561354413829702321b9c1be81170e1a12e41e483cf104614b40f942978fd21fec08c86e7022e1c3414d829f0002000c00287c91032049c252817481d7075c1be80ea844b11441468cd3089d024e1be85a50a3101c6089811501f2003c466829700e6030c11280e9084616b408c86d708061bdc08485270a521e643c583c901220824038407381f20a5c37b800f119a12f408c811302120454368871f044a109407485ad053a149c29487510e860ff41e48209012601c647483eb11be0e84039866319b622142fa851d00e202d214ec113022a1c7c13384250eb615ac200829d0b150a5e00788cd01f212f408981150192033c11280e90aea108c12f82970e6208e42c6829d8e161ad214bc113022e045437885270a521c9c38d809311d1099608981150ee203043d9425d88c60a7c2af8cd30931089629e86a883e703e40f98828841b03e408981150f0907ce08981151215074e07c8113022a201c3c880c30e91054e17a801681f3003c46680f902fe070c00785f1096903e6007845f0536118c14f80f902fa066c489815312420c2c47a84dd123611a4246847f0916245449182f502da247416b85c882a724a4228828d089e03e40a9846306020db41e581d282a7044c00785f1111624b408c830d1242054c1a880671151054e0078119022a1bb4426881f0ed615b401b803910961fb426f884281f31144146844f0226046407c88a90796054c03381d388a20a6c231828d06d6122c1df82030aa9054e007817d125a1144146844f0616137c2b785770ae620ca07cc28d02fe003c14f804f038e123435440f786ca0c3203dc1d70a2501ce196830a801f0454007807b1242046403989130f9a225207ac46d0abe12c2068c46d0abe12ca039c11b00e624140be4073822a003c493807b00e60464231845906820cec021818108ee0344496858508d2160c0bf859f09fe161c0ea81a91252133449186850a1e170427840d1801e148c48c407b801e0c34185807b124e24a4187817d030205fc0d4834708a2118c068891503760dbc247846908da248c2878ce310a6132a068c92908c60a7c24b817f03520d1c4938119051a045c09981c7094e2474068846901ee0b5400b886d05ba03d207bc2c10c9e173467180f588fe248a068c91d0266117c14d8463053e11e423b846d122605b448d82f5196e248a03dc30b061e05f40c0817f061a003c280835f037a247448a846908f211dc23689131236248c0a486a080e7046408a830f062a01243e68904809b01342b8856d0f710136389879c801f0134068800e809b003c0898115009a031c38f404d819a003e0078463053e0134413849708fa339a026c117001e1c340398829079e08440e981150eaa046437381130f3a)) (q (ReplayFast.packedGroup 6 0x5fa13dc77900e701cc00c420980fe01940e1827b04121f4a13dc44908aa0daa13cc219002909d63a68644809313cc02486ee84cf1054022426580fe08d421a806684c712fc3bc42378a1e08da12fc0db0995097616e81510fa9096e23385a710920ba2120c50f09de167c120425985ba09160a8882e84830c2c2be830f0c5508f6239846d08ce070c0618ce70a1108e60c0806f008d08de185830f055a190c32285c10b6a13bc31f84c6846b01fc6538067046709d40814229833e06b2113c0291529089616b8cab0c82167409085150986127a06bc2d70292035c06d83a2844306f40a140418a420104110403d8a4200f4110c4150615086605c80bb07be0062108c043008e1074290420d818a11941ab830884130dfc19d420586ba03120f9c5cb0c09074e127824702f9073e0a482d70246038416140878662021c02341cb82fa072c0c7833b0095072e0be818f00960e2c02141c988ce04ec0de80c3028605fc13482a4818b0c8c06241b786460c241c280450f96011a0c9c397061a234c0884171872e0ee4185832b02e1063e125852082e30c3446987dc82bb0a940ff815d028105be21a8100827b0774045413b837a2082095c38506dd044621b836e82171874091410982c2006a07ec35f061a19b418440f9828e003207ac40f082e0c2a075c2d7058503a62ea868081c70d64191830881bb192c16140db8302211206cccd1019208643ed40d785ae1bbc2e282aa81ab00a454740d195120c4454540c9833a2042062c32b08c9030e0c981b702f502d608780fc8167203441840b188fe03d2050c47f01a1024e206889c812305c414c816e80fb0bb43af407b88ea222203cc22107c101de20d87c480eb11ec15b4073843e02ea038c3110d39015e12b84190721015623c81f7025501361d682b880931734306403b87020c22007c48b05a5000e2288113022a0a3400784bd01f2012402a80c9019e01c4074803b000610fc22084210e4a013439882390b221af41a78079022a046408986cd09d213e403d872c809b044c08a80f900e203a40248055019e0324007803b0006107c394854908d2136c0be403b8ace11cc11240038226045407c807101d2000c02480550192045c06786f1079e046436685b1001e12f42288109051a013413c825904b61c7438c807300761cc42c886bf0cea0df4048872c8077003c00185b101f2012402a80c9019e044c08b81150de20f3c026827900e203a412c871d00e6015c2f6827d02321b3425e80750e4602c401d818a80eb137c0be40738226045420083ff0e621c8c2a584d8809b044c08a80f90006012402a80c9022e033c3788211079e046436685b1001e12f422f810908c601340398717046a015c20083ff07fa1cc4391872709a61cb4075849109261c8415784d909160bd202bc6c1097a044c0848115088e164402b873080e7045408c81130d9a0424039844706ee0df439184d70e5901ce089811500e5013600180f9009201540648113022e045406786f10422046436685b1001e042403a8717009a01ce20083ff0e62137c391404d81f20454089804900aa033c08480030b62032408c86cd022e1bc410880750e2e0f3c00784bd05360a7c039873100ae153c1a784d509b61cb40eb8093009a0a8c248871504661c6c0938469091a05b203ac235039e0a3a039c00301f2012402a80c90226045c08a80cf0de208441e781190d9a16c400784bd021208e42c8828f0d7e075c0e786750e5a1c5c1bb84d70e4501c600180f9009201540648113022e045406786f104220f3c08c86cd0b62003c25e81090aea108c12f80710e62100411c85910d7e1b0433a828f06ee0df40e787230e5a135c38b407180aa097c02484230aea000c07c80c90226045c08a80cf0de2084408c86cd0b62003c084807107fe1c8c26984df0e5a1c5c0eb82350d8901c600780f90092015406480cf00ae097c21185750006044c08b81150de20f3c2d8810919d1015e08a811902261b341bb837d0e46134c3964055809203e406380f90092044c08a80cd0e3d013624a85188007000c02480f9009a030c08980c90f42100c00784bd022a118c14f8473119a089403880e90eb6108c2b582450b261ad4361805504fa1e5c2d084ab09d2126202ac04d01f2012406480c302261e84038875b048a100c00784bd0b261ad4361811508e6233411280e90ad6108c02a827b0b45015602680f90092032406181130f4201c43ad82450806003c25e85930d82045423988cd044a03a42d68109051e015413181d280ab15143544003809203e402680c3022603243d081170dfa046436b8403001e12f408a877d000611cc466822500e203a43ad856b048a164c35d807705f61e64296878b011e23a2026c04901f201cc08981150eb2033c3974049822a01243aa80f90226032c395404981f2003c25e81190226015437f80c10db20134024805704f608a408881f3079e01f41068907098a1aec35e807706ea028405a80d5004a01d2050c0f900aa030408981190db21bfc026804900ae09ec00784bd045201f4483820d098a1afc05987a70d7a0d3c12d878704b21e4c00080030f0204ec24884ad0a32099203ec0f900aa1bfc060804d0092015c089811504be03a412d878704b21e4c08c86d9046e003c25e80a104ca01f4058c71709b6152c234407d86fa) (q (ReplayFast.packedGroup 6 0x734121817d0312063c2dc87630d7a024a10acc0b16c22ff44dd821383fa082a0e0c479078a00945d641b788f20474187846d08e630bc6038c2d12762d740db8351047a2fe44db831503fa20d4321812b193e182c16084ed027106de236847903820fe42918c308257190c322860b0b6a097c09c40e3818611e4071811d857a0c2c184823900820fcc027812a81c7038c10980c308e611b423c82bd061e0c8c22e811d06a20dcc04882f9036e0a5c287821504ba273214bcb2b170631240b789dc842b143c10a825d1382052414b8378842b2c444cb8149079506de5968b851896277c0b7c3a30b96096208ec32301c6084c0618479057a0a740ba82bd032611cc08e80ef004a2f52077c35308da11cc22e82bd0a1e148c0db83f902de0c145c38bd701de1eb20dbc467036e0c3208ec2bd0a46322c1fc811081c7030c23c82bd023a0c2c184821507e60fb4071411d8426030c23c82bd061e14543218607193e16a41d1811d06fa0a8c1a88373137e2c3c12c8b6486fb00942048bca823b084c18785150c0e0e8c32285b50c8616ac2d480c308da11cc191845d05ae11e415e846707ce0a8c1a8837305f20fa41f5850f0c66132c24d81510a4604742ab887113961ffc0b880c906fa07e21f5cb1916de09644e343e996362dc412c89c887cf14543218c9f004a102434e8347061a148c1fc8bee878b0d4c34e437983e2048a14bc6010c06182c2da825f0ddd0446186811101b1098e23385610a9908f61958297061a0d8c131421388da11e415e823d009e0d4411c83730426276c1bc8c6b17020f140f881fd07ab051c1cbc5c30245084e23c82bd009e08e4239846707aa0fcc45d83f9072e0e54062884f0ac214d42a981d3042607e21eac479057a013c11c830f061a0d1c1b1831f08da21ec0628171079d0dce14b830d06c60cac23c88b704c703141d3839907aa098a11ec0c308f20af414e81c107f211b41b9846d0a4600945f541c1857a064c233830d11a606de1cc836f0a5610ec2a640e3836e0dba06cc467061a234c1b7843b0afa14942a640c388f20af4061823d0545030e23c80d906b2148c23c80250186244c1f48bae81b30fac06c80e302eb00945e040e381c6148c01281c082a7030c236847908ce07240de81170232117c0a981748383030c239846d12362f5c0e481c11765036616b83e1004a32f466380d9123207241f38bb081b3030c29183fd03e2048c09281490302233c3d281c9177e05c406c43fd91aa2bb40e4837b15ed0fae236837308da148c01280c312462fac1f4c17107f21ba406c43e787461bbc666805d05810f8e1d8839887c30b5c32a864907a30b042ec8514879f0e9c1cc42a1861e0a821e6c37b0292089430443cb85ba1f521e4c5570941012e195830b082a012a1e2c965069e311a12dc46706ca23c40e1830d0af6142a11ec0e304790706673846704b6169c1a385070352070437780d90c6e18421d1c1490c0a18441d0c12101b61bba1c5c46d12c90df6109855286f707f435942fb85f60c321bcc46d08ee2ca21bbc07f0029072623381c9037a0dd60ff814286e700945e34359804a2e821aac1490c650d463fb834f88ce06ec198c80b0bbd0c7e16c869a847b0d9411e431585b20b5c4db42fb91e2070c3ec806c84730a8c184834708da11dc10a82fb04ce1eec020806f00c20c5411c82dd18d6148c6444315939a148c4f042fb98021eec157c52318310856239846d06120d941a382af04ce1eec020806f00c2085416c8238842b0c241a382fb05ae0c541604175827e050c10a8174862b0b5c3258cab0b3a0c5418f8225024607c44cd431f88ce05140a4813f063b148c4e5431588ce275c4ea8633028a052409f89be85f7274c29189e6855f11b423b830906b60d1c18584311176099c17c87bb072e0e541f6804108ca01bc15782d90582192c2e78009015615841f142e9980e05345f842af9362148c4de423988ce0b0432585cf1956002c0048239028a054409f8b17015a2db211cc1470c6208e400542a388ce0a7445c8ac105460cac191852305f62b6a151c29d15821eec2918ada8117005c00a82d5028a0f0a01ec30900820e14045866f052600f214ec29d06460cac23b846705462afc45a852305f62b4a151c30f08da0abc17482a306460cac2368467118a0bee1fc830d02e20e6429583a719da1532174c30f08da119c15885150c9232f42f282e90a4629fc0f88125024606040a28149157a05f40a0822303f607b2174c30f08da0ac4191832b08e6119c45881710d3a0d1c186884f07e60e5423285610aa6153429a8801089e084c0e980c305490ac6562852315cd0abe5518aab0a460b5c55782a907f2190c1868c9f0f050a8e1fc82a1861a0d1c34e429d88ee0a7455f87bb0a462b4a14ec309061610c4020838506de04641a3847308da119c14e83ed08ca1eec1cb82a10a462b9c57482d70ac2153428182c10c9608940a28149027e2af2150c34708e611b42338ac5158e0b5c160864b0ac215341128503028a052409f8ab0853b2a8c3dd8523155d0106023804504aa010214bc30504c9099e03f830b04ce1f4a147c02915f508d611a8449089a112c3e9827b05620bd4235833a84f701fc13d428385b20b02140c2dd0d4e096213fc02916fd09f60148bd2841300a45d14063841210f4081826d00c6) (ReplayFast.packedGroup 6 0xa7641b821080e301c414e831900520d26239847917550c66239829d005201c45a8831906920dcc14e8071004e10021a4c29d00e200a41ff429d88e60d2418c807100562f845ca829d08f2309a14ec3730056009414e434980e200ac068431980e20c64239802916050c66038802b01ad0a7662d835115bd073e2398b94827711cc5f040d788e62cf2068c46d08e6324a038c071005211e423680d100e200ac06b81cf047200ac09d829d0056008450b429d80420f34523413b80560d4418a8607004a04ec4fb4239804228da0e7c0710056053e0108a0881af0344038802b004229a2068c46d053a148c038823905ae12f4153802b057a03445ad80d717ee07f40128aa900c60be404889b5015a053438387bf042e02e206bc02b06a2009455440d185ae00ac0f880d1029e0e8c0a480d7039e33343038225073a0e7c16085150c12109c18b837b076a240447e86650a35053e25e82a700562dac0128ab700c6271412c81510b5218041bc40d183e20b5c25e802b06a20c5466686070a2a0aac18c839b029e0094068414f86a20b5c25e82a70056009445f88c1117a2b8c0e48ae10a1e0b04161842706920ec41d9867507321ab41f781cb0302049430085ab093e126c0a78558862b07c42338605042618841bc423980562c2c038802b15e208e40158351004a29ea14ec071097a0a9c015823517262cec0f8829d18b207f410985cb004a2b7403189e305b203e605680f880c700ac15e8062853b00ac1a8802515b908e61e68b1480e311e40388239143600ac121c023174d08e603882390622090c28a80270c8619243058cbd053a0de40f88149024a061c4f5835114390a76576837b07d1090e11c802308da289a11cc02b144a062418d818705ae0f0c0a4801f036d01c60158071174e0c44236802b174e119c5d482d7004e2a3c28a8643193e0b04291834706962ebc5d685a70386142a11ac46d184901c611a8467047207c41218027062201c428a834b0c92181c65e83a304260de409281fb028a06040a0817b1522070c5de424380562d341e6802b1242119c0db8bb703922f8c204850f06a633343f38621042508e611c80270622145430383a307d108e60158afe846b00ac0c4802700560624188824b039a07c423684bd054e00ac15e8a9b06a22ee40fe82130c0e20d44d7806380c608d2109c6050c5204943bb81ec839b11b458041b795320d445db418988da2f7a071c46d167500ae0718189005606dc0108314836f038c0c484791741038e0718189005606dc0108479053906de0718189025711e412140e388f2062401580e3025600840e6412b81c606242398baa81c706240158523025600840128a3f13da06dc12d80e3147a1a2434980928257148c0c4802b1686286c5d7846d04260c6c00f83f9175207f428a830d0256143c11c429d88ee28ca121c477174506260c48243053a008423b8b48853b062412183cb01c6008400f8a8107460a721e5c18904860084125c46d169d06260158243049628441e8802503120df607183a2849711b450c42438486092c1e5847706f90f2e125824300560f2a1f1c43d0205092e23b824b048600ac291802115f62f5c23981f10f760fe45ea830d11a6061c1a38345024a03d43008399193e16f2125c24b048600ac1f143e786a204744fd43e388ee2884502802513e60d44521837386f605243048cab06f1092e121824b08ee00842368bd28497090c015846d08ee297a121c24b06e6038c1218021003e0faa121c02b04850dce01583e706e5092e29183fd0496333430380e300420f8c2368bea84970ff4302861104960dec010801f07d207c40928187080711cc200ca9d06a22eea125c021049607c4092818707ff11b42398be687fb148c01583fd199a181c07183e308da29b21f1c7bb07f20c3c18682ad068e0e6c1f182c487fb148c01586050c521a2434983fd07fe07c41bc8125028a0604236847308020524012852308ce05f40bd822303da07ec0a08a4b13de293c0e1809314991006012817d13f2088c1a881ed03fa29221ffca0f08da1eec1fc82a114150ff6516846d0f760fe41508a2687d70e8c14b43e994ea0d4457b43e788da0972125c46d0495090e1218a1e87a311dc50a43cb88ee29421e2c14911c21bba1bec02117810dce2368a56862b11e4518424380560e8c0128242853b0d445a2429797620d44549425f96ca0d44541424184822b1212ec021178d09562398b0284970084580424394820d444f8424186a230f211cca8f06ca2eb2072c0e5049609540be411d88ce047210acbb306a22a52109c021003e07965cf8351151d073623c8473147507060f28ce6836f11e42368a38831327a41a88a1282770c6c28a411d837a04ec0bd813f03c2069a015c477005503be132830c81c70b5c666860707a1030e0f881250c4607b2049c3f9061a0d1c120402b81c6030c239846d08f20af408e832308ba00ac6098935182a305c287809306a208f45f982f9012226cc16e814d0fa9024e06180e308f200ac60b8473182a11b46098c01023a0c8c15e829d032603ba015c0c308da11cc23c811d06461174195830f01c600ac15e81b705ae0704151835106e60be428a86430c8a182c2d585b5042a024c60489b105d218ca049c47308f2024c5af8bfb042626e2049c50f0c66132c26385230302))))) (q (q (q (ReplayFast.packedGroup 6 0x8b4057850f013a030c3c780291182026a061c467045502be08d84bd00520f2a025c02915b900f608380d9004a00f40e488ad0a4606cc55e403d81b20724083802503c607c425e811b08ce08ac36d846d07a2083c01e850f00961e3c04ec11301fe06e4059404b819602fc06687fd0e8e200c1f6818e807b0c54303822d040a1b6c01085d1039207c425e811b119623241f3840706ba040404d804b132600f417186b880970724464840706ae0d74059846702221e2c0bb804b06c2119204dc1f1021a032c05f80f101e6025c04d80af013a0e7c061867503060614142420f83920a9c23388c5041e101c0598001077e06e442c820d1072098a115c1d3043607e2088c8c904560444575422d85be0c5c154420f8392119c4628991080e0d741ab81a3077e0d8440b839883c7078c014828e83c70724451852303c329fc0d9c3bf0419069e1a3848681b3041c01480d8832705ec410825f034e0a640f081e304f1036601280d908e600ac629835115b1036608d82a7036612f4012802b091e148c06c894118ae2ad41fc825b061a31541a3823707360e640b881538042291206cc02b02a60d440c98adb07f203620e6c6950d162cc40498b3883670094206418988e612a20aec3c106ce0b4a088c1b308ce05741b0822d0b3211941f88582820f0a9c0888189048212b423981cd178a0c440138a930046287c1d18607020e0aa422089a8839b00ac5e1891908ce03f4214418983120ffc1b98254831300ac10781fd054e12f40c483010622009c01181cd06f60dcc3088a7513fe181c0838443055107360e681f108ce0e7410941898056083c0c4837b06e6182430688d515fe1a0c2e680fd0a462c140498b06831300ac107852308da0622107cafd08da0dcc5ed41118056119c0888af717622ed448a846d08e6148c0f88bb917762efc1df82d105a60b541a3820d176e0c4401382a91522190c324820f0b8232f45de8ce301b60492106c46709990446088820d004e100a106c111004e0a5c18882e104190e76303836d877e19f415442e187d2119c1df831505a2181c2fc420d80561312102c2e1073a0aaa0dbc4670552190c2d585c10c6617cc671411188ce04440db813b095a148c239892709962fb20dbc11108ce06dc5e28919039203f42038a9306ba0d5c05981a30372007c50f820d040a2f32106c9190ace113c1df820c836f0444291836d036e119c0e488a909962a7a1b6c4bd06da11b4267436d809e12f408d82a708ce2bfc08e8be5062a0efc30382d111da0b4c16a836d05560fd433b44cf823601ac26783150c0e007c26987bb07f20c3c156839b077e0e62269c92d145a101c05983bf06ba0d5c0dc81a3089e08361cc826307da0832267c46711aa2c1c265c407077e132a0c4c46703122fac49183bf099b211c265c8ed06ba240a088c02b17862f642918bdd022213161a88a9682230fe4469847302360a9c02781530221081648183b7040912e62398ade874305241d044b388e62ab2258c47314f912be2398c5a895b11cc5e444ab88e6307a254c46d191d12962398b34892b00844fb4493805630e4601846d074631ca247c02b15aa0d44627415d8372057223ec0251749116e447801d119d111e0108a348393119c0e4444580522bd2221c99508830b5421fc06304f510f65d0843b980a119c0e48439804a2a8a038c467127e01c45584435883e31fc28784350352012437783470c120b3c2ce82d506a910d60bd825f030217ec4e8442d86a2009456144298392124425e885712322f2c5498847035e0d1c024442786a200945604205840a0fdc1f8820c884b06a41e24423804a2b121ddc46d16650816186820506150d861dd82e705a107261b084a7108d04760e4866b023910860fe8cb4880f0c34203830880d7119c0e4835f053e12a4035441f86d223c410781c300da09b421c441988da3232207c46d18391036015840d06a211b456b42fb86ca0bea206c46d18a1054e0e4811d08c6054a205c49b09de155c2cf854c8347119c0d144098aa609cc41c4407860a1f8c40a800e880b0eec16841a381ea068a038c65d06c22102006c2dd015a0534006406388a6116c19d87d2805711e4015806308e601c40148bc88057018c0158071080311cc63e40638056018c0388c0500522e82031c47700c50f362e68ce284bf01fc653806502fe10f4136810280c701c40318b75079a0c44038846d16f601c428a80270c0e0e8c12f43cd80e200ac5bc4063879a018c03883eb80522f021e6c063062200a403882410a2a009c30383ea848311b45e3416f88da0902031c3cd097a100401083cd00e200ac52a8b23004a2b0c1a88063187605bc4e8440180e200ac2368c7a87fb11b462c43cd80e200ac5e2407188ee11e4038421580523042104c30f035901c610a807100560824608427f8392169c3ed8cd10a4a158c2bf822f0405085623b8071042a2d2410a8071005609fa1e5c351117e0724570428f962a0d4453d421588ee0a3c1e583cd06e600a4038802704290f36038846d08ee09f21e5c28f00e200ac1e5837308ee01c40158c4517a20d440128ace851f11dc038828f07990f4640e8460879b01c40158477164d07260e4811c879711b423b8c86876b11e42398c26876711e45a1431988f211b45d4423588f208d2087c47316a10436086810f012d) (ReplayFast.packedGroup 6 0x53466180c2845b051c665422b88220c141fd422180ca0f8c03441df84e2077c152421b91a633b41864213902a0c9425f830c841f0ca415b4209890216fa102c1470c62036e06d8134816b098405a41b988e606e2100c42f0bdd068e24681a2832711b40c9415b88ea056a0f4c4890441013623b804c83cb01fc00c40b38fee02ca0f1c5950af906ee24681bb0fee0cc20f0c14902b1038e23880e283b3120c0b08140817b02f40dd81a31011073e2ca84e6839b338c2ed82c0839700a463841c58336165427141b98b2a067c27341b7999a0e8a0d9c2d70292115a0d3c12f0262055c0d041a3840207140a140b1816212dc1c481e9092d038e24180e28327157c298418f998e0e820c4c4550fa506160bd81b50fc1060e0cf832d09c905c62ca853882df02b4053415d807a0a9c0ad819b08b2118c467881282b7066c41f41598b86048208ec5c306f10446204854c821f155c2ff410d8046287207fc7f901fd041e28786728203157c29b40578a6e015c29940ff86861a940ac86eb028204bc0ec827104360a9207ec55f0a9903e62918b9881c7196c0ad812f10b604b206cc41b068902ce0dd80b2813303d41cc4093807a037a007c3bf001d00f6015803d01322bbc015803d01322d2c0158093013200f45bb40d78052306a049c099007a00ac049846d1715024e04c803d0056036406b8099007a00ac23c8b5901262da41a88025150d024e0158149004a0de454386010c060bec2e085b5171e148c0498b9081b311cc5c640d7805600f404c80291711026604c803d168e026401e80d70392009454140d7813200f4065c02916f102be23c8b5a8133026401e824b021e148c04c803d01962d3418880af023612f42338b5511d60efc16882d304fe0b541a38b53055206dc30383a31689032e04c8523007a2d5447581b2815f026401e83b2813300a404c80af007a073a04cc0cb0392026401e802514e5032e04c803d15e1026604c80af807a148c01280ae8133026401e8b6b06a200945444099807a11e4236802508ce148c0578099172502be0e488a503662a3204ccb5b1512052420f83bf06f22e5c16886010a1e0b542d5849e807b11e404c802b007a2e94014802b007a0264255802b013200f460d8c03174a009455382fb184224dc291840f18460fe406c839b073205c42234099813200f41a48029013211e401e8349076a072401284b2813302bc04c803d08f2009c01481e4815f11e401e80af088a02bc1888301097a11e401e8467054e00a40138ba112262a3c20f8bad063211b42878523175e0efc0ae82d111da012c3ef845305ce0f7c19d89a5015a1c3a057c479007a119c0578ba112262e9c42381c901fa0d1c5478bad084206bc30683cd063102be01e8479087607f401285230196035c0e4841f1852143c05740d7955222ac06b40af88ce072449c8c2b077e057416882d311da0b541a3804b015e0b9c663820b1369032e01e82350392032a06cc3f9061a0d1c11b40af88ce1a0434a840a813311e404c803d00562fd45fb8b9f03920094550409988f2026401e843d015e0d4455488ab0a46035e0d98aae815f00f421e802512262e9c29181b3175d026623c803d005624dc5d2834f00e30094553406b83020822024c0ad013100f601e810708ce01ac06c8071015e00a401080491586100421a8a548093116c0a4849108ce072436d8473108e2b24563834710aa01240d4817b0302048430086030b8216d42778093099215a456540af815e072423680d1805231ea057c46d158901c606c806b026600f4083811b0056124c590894f015e2b042e58149005200846388a5300e2273c061c2e3105d01c611e826680d7041c014803d0186034406c806b01ae041a035c4730922046c2338071039201ac45880b3108e06e41ae835703460efc106839910720fb4131846481b3009408340d7885a30ea068c03d020e00ac2138c38818700f4083802502dd02be2368c72807b041c01e80c30052009406c80af06e612c40e480d6815f02bc0e480d081b3041c01e80c30042009401482a708ce12f406c814906f60dcc3048523195604840c080e30392237c5048b3f03960efc0ae845308aa012a071c8a303c229ea06cc107007a030c012802903fa03640e480e303e2084c29185cb08ce11b44bc8c97077e057416888ed00960b5417380f913c50366065846d15b9032e23688c503660ac2061c02b019600a401280210185032e0c483730949030e08d80cb01b20dcc0fe80c30c0e00ac20c852308da00ac4b78c9114ca1eec1fc8171061e0e641cd82ac81b300ac59883bb05f60dec59b8523198e0732065c02b15aa0a8c4fa40c380560e8c10981f1077500f601e810701b2009406180cb039200a425740cb88e62aea061c03d020e03640128351005212e42398523118e06cc57440af88e611b4572409d82a20de443e86328097119431c83ab073100f608380d9004a078c01e804b013a026c057802918ba030c2e58607019603ce1718244818707c406140f182a20de2065c11b097a27140c980cb061e0c6c523807f035a1f4c0228177082a17dc066c52318bd032e233836c8187119c3028693024a06040bd81a9034e338a057c02907f9027620f809b80522ada025c03d020e036401281e303e212f408d82a7062a0d4408e85d10c0e11b41e8804b040a)) (q (ReplayFast.packedGroup 6 0x183c05440038006077a0bbc003043505ae0018212817b000c05e415d8006069a071c00301c5056e001815a8287000c41d404b8006012a08cc0030419031600180c4822f000c0d0411580061f5a089c003102904260018200818f000c40240078006001a05ac0030c71028e0018510812b000c25f4065800633b2028c00308c900e600182a48067076408482170ccd007623b8cd6800b11ec0964003803a11dc0018039003a045408c82db0969000e0198cd7003a334c001845108b20fec316805108c60a7c24c828d000a071c15d8341038a007422c846305760d0414d829503f205ec26f853880a30a7c146845108b20fec00281c70536046408a82950f9a1ac40bf81f9006612ec29c4003803a335c14d8119022a0a7c08b84690c5a122c00187cd02da00cc15c801504a900ce1d6801c80070a3414a8003046200742318cd708b200cc1a083ad003a334c231829f0c5a1264234848b0536046408b82b904aa071431d403399460072017c3950575007604a806500a20c3c2318459005e00740198345096a129c186891d068e1a7404f8922803b0144032801d119e00840178095096a129c186834708b2118c028834500ca0c3c0e8809f88d6052a04ac45908c6014419e80338066019645388b50073001401c405180a200e40328921000a195a045c5430a6101d623981ce80cb00e40028025005222fa028c02f061500e614682950462025201bc1bd02f500ce3f7801d119d001608c8117000a13ac01980370592005a01bc46308be07540028119022e044c3f8829b053e1c040b6801705ea0b54019819108ce01940e181a909d60d1c3dd83f9064e000c1118177026207bc01b894f12ae25740e6895a806f00e44a48037121100e614d8295053e0a3401c88f9121a073433d4039806e25044a581cd128d00de0fe8cac8067046408987f1000a075414d8119053e045c0518014800b00dc1048119022600dc25387f1000a25140148914800b046408987f1048a00dc253805100ca019c1a3803902d60a6c14f8173035201d404587f505360464089828d022e07f410187050ef61b7c04f80050f820b1c019408b85360a5414f828d0cf623bc1e28181119d01d6045816b0536044c08a828d00ea080c44781fd11161dec05f873480eb008c43c403988c60a7c14d81730232045422c87cd0116031c1a0814300720b5403a80b505c6258c0118890828722340118944818f066c0c54039823204543e681a9007202d64bc8023112d00e608c81150f9a118c14f8499029a04d4308860d0b961734417803919c625ec011889e8073046408a87cd08be118c22c80b505fe0cf439b87cf007222440ae889a807300e400540b588f604b40cd88e2811723fc0118886806f091408c81130fe20a6c08a829508c60a7c146824b04aa022c47981d502e619ec12d82dd029a243424c86e10e6e1f542878909016a23bc3e6819b110e00dc3de40b5848a092c14f828d05360a5404581d50cf60b7408c825502261fc40b988f3029a1b84231825b09321f540eb81170e0e1dfc4868861009e0e8c666820305860b040a1842b09da02d4116823b0789022e12582450482022c23f862d05b20b741c5846881170914125824105ba046408987f105360a7c0b9808b047a248c01780bf018e1e02045c08b04aa05ac1d680128483091408c81130fe2075412a829b051a080c14d829f02e6046408a81430dc605ac3e6824103fa05344ab42418482245212dc463053e070c2d3817b19a6121428384d119cd095622f846305fa18b417b424b848a046408987f105360a34101894f123a23e44a081fd02320454014802112d6224c16d81d50116050a0c8c4510232044c231806703220192122c8690232044c3f8887110e6045443681d510ce21ec1b9886f0f9a008443142418042223211ec119022a045c36780050de508de6788136840f184c09c419183860daa0b5c16b040e251a0b5c147029a24ea0a1c45f0536118c14f82fd02e600ca04ac02f0005022e045814312c1022e0a1896505ba21d2028c11902260da4033401d861e118c22c82a710a208f40c0808b054e117c14d8463053e0a3400e816b0406014443788ef126608dc49881fd094e0bdc49b82d90065014614f829b02d6046414a81f900a221a447988c311ee234446c809503e2001436e405185360a5414f828d03f2090443388d711b6236402882d90321090614d828d0406044c08a824110e621c40f881fd10da1e2405f874084830a6c14f816b048202b44728095822a045c0a386310de61c0c30286070129007608c81130fe208dc00e88a5004a23aa00ec11902261fc400e80518536044c08a8295022e014443288a903f2228c05681f10df602fc37a4051853604640898295022e07e4012886d11aa02b40f886cb00a21bea11bc8ab004a244a045c1190226045c00b80150116244c12287f1046d091614d829f116509061718207078508f6153846308b20e4c19d4237804a22aa103c151029a24c20e8c8970d3a224a0c8c4a711b9050e43b887b05b225ba045c119022e022a094c14103b6050a093c127025214e2082c10503f1062e23a812c82c706440b1812c806b052416b869d0fce08dc16085c70c961954655859d198e048c25081370476081c1e3803503161aac2ac418b83a216e40c542378d3a130c3f342358416) (q (ReplayFast.packedGroup 6 0xa9c0278bd9135a0b644d68b4d077200541d8804f043a05141258afe8017004c0ec89ad090600541d8800b17a20eb40a08aff028a2d3412582d519b1005600a847919ae004a00ac01517a22e9c0fd8bc500260ec40278bd908ee0eb457f81f105720b54161864b091a32ac0854053827e07e40804015974e00545ef804f17b207ec5e2801307621234075864b195605040a2837915fd00565d381fb0017004c0ec82a7178a0ec40278bd9077208740a2815f001607c457f400b83b226b416c812301f618041cd8c9f0b5204fc15f800b0252014c54c401383622f441d88bb703aa2f7c0e78bc503662e9c23d804f17b20eb431e81090026191c16a83d3070e194422b820705fa2d342f48145035204b405480a701da02ac00a83bd19a60a5c04441b38292047457f41b1978a073c0ea8bdf009e2f645db83b105ae03ac0d98457040e19445d381450c4e06a40d881ef03da088c0bf41cf976e2f140fe8b4c809f122c0498bd1077e0a9431e804f039e0b4a0b3c48b0d2102962918be480cf07f4105827480b72d340568bb70c2233342e585d3056e0a6c11a80a517be03b40b38bd905b20a0c004834700b601bc0338a9882cf12042af80fd0aa609cc0b38202856f33341d885fd077e2f6214dc1fd178909d60ea8bde849311e40a141af835e0922121c2ef04e904ae5d183b9077a04ac15d829b02e2090c50d4241974203645cf8b4315ea05340fe828d04162e8c308804d0b96090206cc48d053d01ce18588d301b1005e0398016856b0f6c1eb801684ab0dfc12a42b38a46315a149c9cf03fa267a0f5c28b03d6088212bc25708260c2a0e3c293038d079e1ad81e6856332f40f44263872a0dc20e8c41703a1094e13182530a610aa61d2815c84a7094c1c842a5875a0e62151c38705e90a7e0078468807b014413f803d08de0bf214dc27f04ea0ae20efc477075a18f413f81df057100f61d4803c84ff0ea430a424b82de092c417427d8dca055a13bcc93184a061c534427585d60142134c63d04d201320b5c63d02d60132046c069011a1a1c145867082e30c940b8403b80760aca12dc3ad008d091618d81f784ea0aa20aec3f30489030638b80c10a75055e0a6849e82ab05540ab847902ba07dc01c4007836a06fc00381d702f9089e014802713d5021601c8115010a0882070c1e901c218920a8c15105ba1f94312420f8762096a102c3ab00a106760148a2883171814308820481eb06740be4089807e022204dc71106b603d202ec28b0135016602c818b00ba178a02cc0590caa016c1624059998e016409c40f5801e32ec107871101ea0f5c0f3c36300a105d60078174839305ac1cc417599760ca408cc3950615022e045847f1751022e23f8c07001e148c61883f9061a234c0128aab06c602cc028804b0756165c04540b3874e0ee41cc400f88ee003a04dc1e70441026604d8a90809f0b94202403d866a0ad2007c0b3009e089c01e8025004e2f4404c800e8167013c113803d005600945e7404f8232013c01e802b00522f3c0598bb28233013c01e827d023205d40148b4906e60a6a08cc04f007a00a4095404f82ea046413b804f04fe09dc0e4803d04fa2dfc0598373188909fe23c827e84ef00f4015829f02ea00f4015827d05362df41a883731885089e01e802b159a09dc1138ace84ef026413b427f807a09fa14fc479181d05d601e829f02ea2afa150c025157d063e65e818e853f00f40158c6703920fac634429b807a2c7c08cc03d00562c942918b2f077e046457d8029164d09fe55281c9182109f6236803d17a600f413f803d005632140e48c87007a09f213fc02515a109be137844e84ef119c167846705a60c340898308849f084c0be424587da0142115c41109820fea10ec55f08da11fc05084b7071a0bda0f4c151024502661af8098820311b408041dd849a09fa0e7c411048906f6241881a827f157c236853104a60402063cbc703fa2ee201bc48903d206f401b813f06ea031c0bf419583ba1e940e34111886208aa03ac3830a1501961bf824500ca078a023c04700ea11cc2ca8531043a093c0ca8039045e15fc0bf8277000d01d603a84730b2a138c1c485310d52128c66987948133122c1df8469023204440e783ed0131073e1df835d0916073c1684299816a0e6214bc36b00d90a5603f8220851f0b5c319428d83fa08d2142c5950b2e0d02119c7bb07f20a82034c067046601a213fc579082509c61e98387077a064c20d805082e30c84028404788e605c2022c04511f6011a134c3870681098e233853684c30d6c184409783de025a12dc3c90aa5095620b805080c30e14030424b8b9e179a094c48d034604a401c424986a60732122c43106fe014207ec47f01f9090616a882e80670bc4019864c842f121410b423f8d62060c3f5869e827b0c6c41a406180c204f211ec23d05ae197a11ec61b17b508ee00d8015071e0bd2118c31b030e1ada112cccd0c0e0b042ec82a884370efc5c440dd85c6054411280dc842f169c2834213846209ac0bd420d875211dc15d414f8052053a104cafd16962e945ed8bc306e62ed2063c269018d0806124822f0071077e1c3805083af091c135803883a30e9402841cf87ba0e0402841c585d2051c0a88c3c834f05244e94125847e04920d0c3af0575066e1f8830a832300ac234418b8272) (ReplayFast.packedGroup 6 0x30c0ea80c5009604e401a814906f218042d5860b001e0374669806500e204d401081a9142e1ac40a88b9513420b741aa406f818607f40f0818102920dcc062804b02722bfc0a7817d053a0544037899901ba08dc16e8b308187075402580c301a22f1a061c141018a012c01a80c302722c8a061c02902760e8c2e5814902a22744061882f18d20b540264151819201fc04282110512060421282208283012c065c0cb168d048e091827a8277008452a4139809604a601480348203008452e40c58096031401a40eb828e274a062c1d50096009406240dd801e037a062c02914f62a2456e8373158501d62d3848500ea085a038cb9706f63252032cb8906f6323202cc029004a1252025c05907f20194025830b065203140388ba500b62e8a062c0c500c901c61fc806506160ca402c807100b60094552407180960164038406587f20c3400784690616234c032809587f2003c3dd830d02120c941cc80950571024e21b82cb06dd016e119808a80b3016c062805880b701641fc830d06c6234c3dd809301d603740ea805b02022f4a06ec3f9001e11a4469830d0f760a9c032409380b203ac1fc87bb061a234c0d5800f06c6024c5e0805b83a2016a049cbc3068e0c3c34e812880b303ac06e83f90f760c34007830f06520d1c0258059152e2a5434e814b1535016604980dd001e03ac3dd832900b204040a58bd280b3012c09c8093001e11a407583f90f760c341a3830f02661a740ea8b4f018e01641d88399090a0e6c5f482ad0b8a1082025c00f009504e600780eb0266052c104409381ba1eec194800f01d62f040498bc3046604a60a58bc681bb037407583f902522a54186830b02120c941b88095073104a607580dd07f2007c0768a2081bb0a9c06e80eb001e04a4025c04b08d104de0ea8ac48253288c00f8a96823f0b740ab408b81160642075c11f01d6031606280b387f202ca091c07f056903160918309061a0fdc062412386c6079c062819a81d7047c0758123001e0fe4469830d0f7605d40ea802502520af4099837d01fe2644669836f089604ae15180fb802e00fe01f80fa82532b44542837314ed048e08f80eb02ea075409182a107c2108a091c18f0845047e07580dd02170fe407641098642105c19380e681ff0b64112818a81bb0fe406e819081fb00fc03440fb832a05ea042c085022a08bc0bf40eb853e03ac025c3f901f60c3446982cb06ba012a07dc3b7079d03ae1fc80ed01d60c2c195847f061a02cc0f3802515ae2b0453c8373150d03b60b582a481d70fe406ec7bb061a234c032c0b300ca11242cb804b00cf15242be406580ca0d1202dc1c906e1014e0e1817a806b0a7c075848d01ba03ac14f848b00a6000c242805b0696019c0768035014a013416a81b7058103b60ea80a301d70a7c2428003053e075407680eb01f603f4233848d09162ed45de8bb306962bdc1d6825b17762d1414089a705720b5401381cd004602640d4825f143903f6242848d09162ed45de800d00460c3c1888a1d03722eea07dc003053e075407680eb0916121407d846701fa04cc104818f0caa196408083ad0c7a191c18783e506060d2c07f410195f60dcc5a440fd97962f045e1834b15f22d1c0c78027050219540118a9313520b0450f82d503ca1de415c821f0ccd03ee07d80fd006a03fe582837316a503f6099820881f72f2c01a8bc281d70a7c0ea80eb00060a7c0ea80ed08ce03ec5e98b0109162f6c099848517d20d2c5e381f1075a2d3c06383d5135e0ae416a85d7004e008c0d48a9b04be289a07dc0eb054e122c5ed80ed026612145f4834b178e2d3c58080c7023a03ec0a2802700462a6c513837703ca01fc1ef82f50702113403440fb97b608f44d782c1028e1954663813681db2ea40768ba308ce09044d283ad02560e6415c83f507de090a076cba91742122c5d282d7091a12145cf8bad06960b041208655134a331c5a181fd084204e454780230352097c50d40eb891a2ee2071c077049d03862b484ee81bb2efc2918bb0815711dc66940a99792143c5e540a788a6112c1fd80b2814b2f5c2918bc081472fac2918bc680cf019c5d7408997da148c5e440678a462e8201ac14905ae0d2c1608035023e192a02dcbef0a462f2a029cbdd0a462f0a024c023144100361a5869c80072f14024800d00060eb402682ef05d60a64052404f891a11e407f4049809211e40ad8cd317c62f440278bd903aa2f7c16b800d00922f842878163028603942308a25067e0c6c12280310ecd00360068049002b11e466b400d935a2f140278bd9176e014c57f8b4d03fa00545ef800d1986082a00ac0030029014e57f8bb7169a2f445e2804900b6019a024cba7178a2bfc0248bdf169a0dcc06c8bb68093013c5ec803388fe064200ac07d00270a94026863d01fa10cc0514003969a013c5ec8013091a000c00a83b108f203fc4d680e317be189432885e902de2bfa001c013000600745e84003809e2f645a683b900062f7c5d3801507620a9c16b80eb0c96194432085e905560e6c01989ad014e02ac11d814511322bfa019c0dd0276002e0a8810f01c1000e5d3801500260ec400581ff169a2f140018bd1006626b457f81f102de179c2f080490736014a001c00b002607fc2a383bd0772120c0448161037a11b405084b700060bcc102813e8113)))) (q (q (ReplayFast.packedGroup 6 0x66a003c00708f2334c0378039061e0c241a3806d0a46001c0ea8a6d14de298416b850f035e1f9c4fe801b016101ce23c8cd303aa01b42918a6d14de01f4530406d8a4629c201cc47901be075401c8057800e11e40378066807300e45298021178500e6037814f0072015c099819b030209740e482d700e9015e52b8a5914b629440de89f08073053c03780070266015c039801b88f207440b28163032e01dc08a803900f605fc1368095017601b4151801b06c60954093407380aa06040108bc1047a01cc5e3409586120c2c1f681e680f715841d3853080ab05ec12781b500a901d60108bc100e72f24054824480af001c23c8a5714b2296c52882d70a1e089433f8689051e047c24d81451316155c096816500ae065c03b8107020a0c3c08c406f800e025401d403d877a0a92003c15b0492001c01e81ab141100f612480dd000e00f406a800700de008c503406f8046001c08b8a04807b008c506400781ba001a009c03d00250166074811e807b0ef401e40498c7a0eb413f832f01a20ae2003c249000d005e03f807b00c601bc00b4007800e01240d58a628093001c01180291445001e0c68049029a01cc0808479000601640108a6900ea001c4c64075851a285a029c053038601d202ac29102e60152039c04900e60532080c131009204020a6c0830093056c0248023033901260118049022f053c1888029022e0d2c0c6869d144d0126024813182b60352003c16302ca001c0cb814c800f001c098416582ca194a06ac4790c7a0eb415c838711060d04152841b0a62150c23440738006148c0108a6a80cf1eec1fc846911a601cc06a8067073107460b1817b02fa20f40eb813082e30c840e88170839b0fe43dd88d301aa0fe40c8839900e6019a046c1710119072600f8abe826b148c533408383562952022ccbb074a04d419481e7060e0aa4041804483830ef41cc41018202000a08bc003004628aa040c117010200e20b8c2bb05720bbc0b841a1807606820d2c25b034906861d6863d05720e1c0d083410456114c152827105f9068631e83ad05720e1c43f81a101a3034417e41a1866606820d2c3ad0c7a0ae404a838706820a1422985310abe0bf2068c44b07a60fec152405980b203440014161822e04b20a6c201034901d610b80750381001e003817a81cf12140a682dd041e1892058c98f029a29b2042c46f01610146028808481ab105c07340d381a6072406c8aa1009603540b041c981a6076c557408b875a022a069c0dd01b207245fa80d30096308c291835881a7072406e80d28393072402841c785620f820c3c187048906ee0cf879509c904961cd8181024906ce085803a831307a40f980f282df148c59c41578a462e4203ec50f05ae07da01ec0dd00fa00f2040c0810421035e06b8c34827f01fc13c40d789d2035a05ac3ad0c7a0dc417582ef016a0a641de854903be0a142be40d780a20374042c085154e037423e40d3804e306a042c0dd00a202145d281bb17ea012c06b409b81360252042c05101ba0212045c4770c2a064c09f8390810b308c2918c0280a3014404281d9185102160288085009606442468bfc810b07b4028c20501160144042805b180902160c882a7057a036402d81ff16162d6c5fb8025155211fc0b7828d136a02140e3408b840a022c5d080d3037610e2069cc05057a055a045c08b0a460622045c0510376148c0d9800f18562ffc0e683470116124434e823f01a60c3c13341cd96c62c3407789bd051a022a0d9c5230365071e11c803482df022c61240ed86460982028c05101da2e8c0b7821481db03b40858035180a18b423b83ad04b600746128c2717ee2d6c28781fd004228dc13f863d05720cbc16a81c7136a0bbc12183bd053105be00781ee81db042c094405183ca00ec102816e80770eb423b81cd01da11a409a803b00a2098a102c3010251034e6198bff16c626f461881fd040901461f9805107ba034a103c029185506560cf832d0d620654407415782ae124404542058a1e0b740e340b185da11fc2b280b083ff016c01a41ef8096335c5f941ed986a148c60541e5855e30020edc523154507660148bac839f079c18641cd864e18f20abcc0302ae07262428190838f09f410541bd85ae06ba0abcc0502ae300a0dbc347039a06a412f415797e22e8421c8ba11816301c0db8c0105ae0084518800f047e0894604867f0a1e0a3c0ab8145136206e61bb81e500fe03bc10c80b706b60bd20dbc02102ea28c20d9cbaf004228fa0c4c189155d06c60108a2e835b11cc27241a5822a05fa03dc07f034a01ec0d6804306720942024c029009106ae0108002833705ec0be826b038e084a0c5c523170d06260128bae82df30142918c2a82d72b0c2918ae282c32adc0328aa882bf2d6c0328b6a82a3148c527414f88f2334a0a0c00f19a504ee0138301013104e62918c4c80ef01dc12b40d388ce094a060c0d3018101760ed805c82130ca4084403b864200ea05ec48d017904d6192820c81a3008c113402f801e00ba032c11b00c903265588523157903160128ab88187148c6324085819201fc108819f00e3018c13d806f8546062417a4065818a01940ea804b0272030c01a8b93167607f40f8811d028e278c0108a69019201fc04282110512060414a81a90d190196037804b00ca04e4578406580de) (ReplayFast.packedGroup 6 0x12c0ab401d81ba2dda00dc00f0036007466b8b66803b007400d800f0a4603645b98cd3008200cc02d401d8036003c66b8b648037003c003801b16ae2dd41be814b16f5006e003804b0316148c003804b16c6003c1be814b1735004e02c8258801702bc54a400588fe2ee2000c0010ace00ec1d68005013e064c045801c800b0eb400085670076029c026847719a60374002800b077a077c00e87d10a6214e42a185470c7a044c134841d0056177c0178051006a07e4473801b050e091c0818179002606a401c802901ba31c4598821b06e6323201cc477075a191c32a8cc700521bbc13b402f800e014c03b402b81ba00042b3803b009a029c00583bd0c7a0e1c17e83ad08ee00140ef801d0a721f4406c81d303f2001c03b8027009d007631e841b04d1002e00280010ace00ec23b8cd3075a037415282bb02223394017804904ca0364005839103ba03d2005c7d10a720d3401f814311ce010a002c47719a600042b383ad0576056c05980050fa214e447384e2800b166c071400181b20004002800b000605d4037400b800200140148bbe800b000400283ad007900160058005004e024a005c10b003a000a002c00b000a00aa009c0c10e2e1cec067873c800b0eb423b82b90c7a0e1c04d825b01ba334c01c801305fa001403d83d90b3214dc0fa808080270eb423b82b90c7a0e1c0428012800b0a2c144838705fa05cc225800506d603f201cc1a3012900ae23b809b006a335c058400b88ee03740d2400181ba00e406e800118f203740008b3900160754034400b81ba001c611837317210006039803b001600041d6802b13ca1934022cc97167e0dcc640402b875a00044d1802b1731002e003805501a601141038bae800311dc1d680dd0002002c05a8cbb03aa0122005c1d5001500be115802e801700040038477075a01f405d83b1001502ee23b83ad01ba013415282bb08220e1c0d980d080fb051c0008477075a02ec0f8811d03f607f45cd807d05ba195434082c1023e08b427680e7173902ee5a08af305ba07f43e1810f07a902d6000847701ba068402a400b93b2320c0058c0c80fb001c03e899d137a0dcc4d1407d998e32f4003820b03fa2bcc0788b62807b0dc4177847705d600f403e402b80560aec0b883f30381008e011800281670e243ca40b18052000a029c029021901060ad80408007000c058805317ed02c60108249148d026600780b080a730ec291800318be009404c801b03aa0b3402940b199a6006a03bc0b108ee050c6698076816306ac52340af815e00a405440af8042027406c809901a602bc4f88175157e0df409b40af813a036404c80d30157024c0d9852315a607541be8ae68153024c0b5404f800e013c04c409d800e005404cc093019100f631e817102ba00f2049c0d9013a037455a800f01320fe43dd88d308d20c34669809307320424559823302962ae204cc099013b001c03280d2812b11e430c815502c10236303830f0a2a31a419b8082808309240204033811203740194089800e012a03bc01b17ed01d60038b6b023602bc66b4073800e0812038c1490fcd01b60a4814713cd01a60038c1d00ca3242023c0dd16d10106085800f00cd006e06c80dd003600cc0208c3a801b006c6208c39006630ec1a58c37001a26fc141831f0046193c18783111482173461f819f0d6206a4279850d0359003600d800d186d01060148bb0801b006c0198c3b188230e4020809f187a00341878313004e29041148ab08083006c6208033187630e461f8311001a075461e40338366006c0198057148200845d8403383aa006c61b8c3f188230f42878c3905ae061c520811b1762009455880ed006611744df82f9012207143ea403380fe03bc1a3869d061e010200dc0dd006601b400d8c5d008e01d462a40338036011c0368c5d02163154019807318a9011e061801b80da01a4038801b189e096c04f8c4518b20b5c08d8035004a2adc58a81f10b2a011c35481250309006e0388069001e006a03ac19108ce006a038c06900da01d46278c5b00e218b462c8b1500ee271403ec0b519a901de16e809c80e3075408d8b1503e200d40128ab716d631146278c5905ae316c1188a47162a062403889c480eb01a403a81d50216310c62883f90f762c4c5b4800f03e2062403389c3065602cc0e7812a80eb0754034810b00d201ce1fc87bb039a0c34187832b068e01cc34e8b1116ce02cc14081cf054603ec4e0407387f22ee405981cf018901a603680cd00d2015c291806f977e01ae0108a4e80d30acc036806900760332034c06d027203342918c6300d62efc16b8025157a2c740f88231149e01a40e389ca80d306dc077406380fe10fc0318069089a0bd2036c301023604a2035c1d518c1015e358832d0d3e203c0ca807f00c1015600380d6808b003c02280f706ca21ac1ca83f30642023201cc065000e02ac028401f8a1e132403584c6800f09240ad80068037011c2ca83f900f60eac0bb81e2800f059c02b801b000e00e4291802117b9006e00381d500360084051401b800e007c00d806f000e0c6c036401b800e006c00fc0210111006e01c806f08f2334c003852300360754099850f003e01b416b81f70042060454f81d100a901b601080a4803700845f74007807204d40ea847919a601bc01c8133000e01cc0c081d100aa)) (q (ReplayFast.packedGroup 5 0x4c0088015030205ec0be824f053a074c1268061061a0e5429c401582b2078407540138012000c00380dd001e0014669805102960224099819b0302078421180a2802300140ba800f02960374076807f002204fc00c801706ed004600780050296000c00380dd19a601440448133028a01740ac816d03020a44127400d8012037401280af15810016001800701ba003c0028009001a002c00a400d8006002406e800f19a6001c01a801b054e00340148c71164631fc63e80250152008452a81d518f6143c0388013068e018c4e8400d8012000c003800f19a600d406e809f039600240018007006a006c0078029164631ec0a483a305ae02342e58083105e06ec0cf808713a100260018007005e003400d80030a46002403281d500520112004c00f08d211fc006800300120044010801b03fa04740a283730002148c03280dd00da009405581b914d9005e05b82f48023000c004800d0a4601940078001165e00a459f846908fe0df45a0400d8006019400d800f0a462c1c1b9814b01450026291800300ca006c00480dd06e6075464840098006019406e816e8007036404c800315ee2c24007802102862802001c0270132037400780090006001666980508007003400280b100050016006800500820c72002c0050082000409c40058006003c0c6800503a206640108a48800b08cc291800f03a206640354003934e00045d980050046000406e80030022005c09d40118046003c0b48010804728740118001000a2eca004c001004e0264006802b006600dc01c8a1d0012056c5dd400985b2006c056800f027a190c32485a90bba20bc0048145005a025c0974039801e00840ad80290006019c0a8403783622e7a019c249005f03740a08050800b003c2918bbf04660014234402b804e02645f98bb30a4600a462680410005009e04c80d917622fc400780210286290200ac001163d003606e800f001a2fd45da814302a5003606e8037002a0142005c00b00020374007802701b2334c0064027803601941b980270a46027c644402780360dcc03281fd001e04740a28147004e148c64486791915009e03284e9014a148c0128c8915a6278436980a105e6125c34781ea8017037400d800f00022f0463380d9186e009c636814118de0094005814b18d60524287818f00261a043458021139a0d5424e8a51003e0b542ab8587024614c2013c0d91782003c0148c69003a0084528401d8d62060c34f84fd00ad006e00e800700562d1400d8619004e02f404e402b8052006e00e801b00e9007606c801d003600ac00d81288057057c07c401d8196006e000801b01b2007402380dd000e) (q (ReplayFast.packedGroup 4 0x22400d81330002004c0068c73018e009405780ef068e0d8c13780150c9619546558cc701b6048200ac2c505820ec416a855100f21de2006c005002605d4005800f0012000c00380dd19a60144099801d0112063c345869506fa2f0c63c8c7718ea003428780ef003e0d1c070400b8006001c06e800f19a60144004800b163d004e001800701ba003c0028cd300a2052c004801314a6280c00a8a568027000c00380dd001e001466980510012004c0108bc315f200561be800a80030044001800701ba003c66980510296002400d81330292031c00a8003000e0374007800519a601440a48009029604cc008801b018e00945628001028a06e2009c003001e052c09980110036008406340118006002406e800f19a6001c028814b0022004c0a48bc7002b008452b40138026001400880e50006001c0078cd30012052c0448133002e06040bd819b049e06fc0da829102da09e4101805f0e6a1dec01880bf143d004e001800701ba003c0028cd300a2052c04480090266004c00b8181002a066a00bc003000e03740078cd302b2014200ac0030012003c002814b000e03746698051002604cc048801101ca02240bd824f037e0a4405c8203002a0e5c39a87050062023c5014013828e069a008c00300120374007800519a6001c028814b0112) (ReplayFast.packedGroup 2 0x1b001e03740018007001200146698051002200040098175001600341d1837d0b962c840798292801b00140018009001e052c00380dd19a60144000801302ea002c63980ff13a5000600881fb0006002406e800f000a334c00380510296))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20414 : (runProg 6 (evenMask 217) (s20414,get4 s20414 0) p20414).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6263 := (m.poolC false [10, 36] [63] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h73 h85 h105 h117 h122 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u74 := (R u105 (R u73 (R u65 Z441 65) 73) 105)
  have u75 := (R u105 (R u73 (R u65 Z447 65) 73) 105)
  have u77 := (R u105 (R u73 (R u65 Z450 65) 73) 105)
  have u89 := (R u105 (R u73 (R u65 Z452 65) 73) 105)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s20414 := ⟨⟨⟨⟨⟨⟨Z141,Z5624,Z141,Z141⟩,⟨(R u123 Z1404 123),(R Z6904 u74 74),(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R u48 Z2351 48),(R Z7512 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3489⟩,⟨⟨Z382,Z6026,Z382,Z382⟩,⟨(R u32 Z1633 32),(R (R Z7053 u75 75) u77 77),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u113 Z2604 113),(R Z7711 u89 89),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3800⟩,⟨⟨(R (R Z772 u75 75) u77 77),(R Z6263 u75 75),(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨Z1871,(R (R Z7196 u74 74) u77 77),Z1871,Z1871⟩,Z2832,Z4938⟩,⟨⟨Z1095,Z6656,Z1095,Z1095⟩,⟨(R u112 Z2061 112),(R Z7356 u75 75),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R Z3154 u121 121),Z5203⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z5729,(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨(R u96 Z1458 96),(R Z6936 u77 77),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2403 48),Z7535,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3534⟩,⟨⟨Z522,Z6098,Z522,Z522⟩,⟨(R u96 Z1656 96),Z7082,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R (R Z2652 u50 50) u51 51),Z3854⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z6318 u77 77),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1951,(R (R Z7239 u74 74) u89 89),Z1951,Z1951⟩,Z2892,Z5063⟩,⟨⟨Z1133,(R Z6771 u75 75),Z1133,Z1133⟩,⟨(R (R Z2159 u41 41) u58 58),(R (R Z7400 u77 77) u89 89),(R (R Z2159 u41 41) u58 58),(R (R Z2159 u41 41) u58 58)⟩,(R Z3233 u59 59),Z5265⟩⟩,⟨⟨⟨Z293,Z5787,Z293,Z293⟩,⟨(R u32 Z1533 32),(R Z6960 u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2458 48),(R Z7584 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3632⟩,⟨⟨Z621,Z6139,Z621,Z621⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7119 u89 89),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z2749,Z3879⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z6414,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1974,(R Z7282 u74 74),Z1974,Z1974⟩,(R u123 Z3032 123),Z5115⟩,⟨⟨(R u85 Z1189 85),Z6808,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u123 Z2232 123),(R (R Z7434 u77 77) u89 89),(R u123 Z2232 123),(R u123 Z2232 123)⟩,Z3326,Z5357⟩⟩,⟨⟨⟨Z336,(R Z5891 u75 75),Z336,Z336⟩,⟨(R u32 Z1578 32),Z7000,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2484 112),Z7622,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3710⟩,⟨⟨Z695,(R Z6212 u74 74),Z695,Z695⟩,⟨Z1832,Z7148,Z1832,Z1832⟩,(R Z2781 u117 117),Z4789⟩,⟨⟨Z1025,Z6534,Z1025,Z1025⟩,⟨Z2016,(R Z7316 u75 75),Z2016,Z2016⟩,(R u123 (R u122 Z3081 122) 123),Z5152⟩,⟨⟨(R u96 Z1238 96),Z6847,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2287 112),(R Z7463 u77 77),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3412,Z5413⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z5671,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u32 Z1425 32),(R Z6909 u74 74),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2362 48),(R Z7517 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3498⟩,⟨⟨Z403,(R Z6040 u75 75),Z403,Z403⟩,⟨(R u96 Z1644 96),(R Z7060 u75 75),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2614 113),Z7758,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3816⟩,⟨⟨Z777,(R Z6274 u75 75),Z777,Z777⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R Z7202 u74 74),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,(R Z2836 u117 117),Z4992⟩,⟨⟨(R Z1116 u21 21),Z6700,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u112 Z2070 112),(R Z7362 u75 75),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3167,Z5235⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z5744,(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨Z1482,(R Z6941 u77 77),Z1482,Z1482⟩,⟨(R u48 Z2407 48),Z7542,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3560⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z6110 u77 77),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z7087,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,Z2670,Z3861⟩,⟨⟨Z922,(R Z6334 u77 77),Z922,Z922⟩,⟨Z1957,(R Z7251 u74 74),Z1957,Z1957⟩,(R u122 Z2985 122),Z5067⟩,⟨⟨Z1148,(R (R Z6782 u77 77) u89 89),Z1148,Z1148⟩,⟨(R u105 Z2167 105),(R Z7405 u77 77),(R u105 Z2167 105),(R u105 Z2167 105)⟩,Z3261,Z5280⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5816,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1547 96),Z6965,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2472 112),Z7592,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3641⟩,⟨⟨Z628,Z6154,Z628,Z628⟩,⟨Z1797,(R Z7124 u89 89),Z1797,Z1797⟩,(R (R Z2756 u50 50) u53 53),Z3886⟩,⟨⟨Z993,Z6430,Z993,Z993⟩,⟨Z1983,(R (R Z7297 u75 75) u77 77),Z1983,Z1983⟩,(R u123 Z3042 123),Z5127⟩,⟨⟨(R u32 Z1203 32),Z6814,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2255 48),(R (R Z7439 u77 77) u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3335,Z5368⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R Z5966 u75 75),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1599 96),Z7010,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),(R Z7689 u89 89),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121)⟩,Z3724⟩,⟨⟨(R Z721 u77 77),(R Z6230 u74 74),(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1854,Z7166,Z1854,Z1854⟩,Z2787,Z4859⟩,⟨⟨Z1031,Z6552,Z1031,Z1031⟩,⟨Z2022,(R Z7323 u75 75),Z2022,Z2022⟩,(R u57 Z3106 57),Z5164⟩,⟨⟨(R u96 Z1245 96),(R Z6885 u75 75),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2311,(R Z7475 u77 77),Z2311,Z2311⟩,Z3427,Z5459⟩⟩⟩,⟨⟨⟨⟨Z186,Z5697,Z186,Z186⟩,⟨(R u32 Z1432 32),(R (R Z6917 u75 75) u77 77),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2376 112),Z7523,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3505⟩,⟨⟨Z472,Z6062,Z472,Z472⟩,⟨(R u96 Z1648 96),(R Z7069 u77 77),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2628,Z7786,Z2628,Z2628⟩,Z3823⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6290 u75 75),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1930,(R Z7217 u74 74),Z1930,Z1930⟩,Z2862,Z5028⟩,⟨⟨(R u85 Z1122 85),Z6742,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u105 Z2110 105),(R Z7369 u75 75),(R u105 Z2110 105),(R u105 Z2110 105)⟩,Z3182,Z5247⟩⟩,⟨⟨⟨(R u5 Z255 5),Z5749,(R u5 Z255 5),(R u5 Z255 5)⟩,⟨(R (R Z1515 u77 77) u89 89),(R Z6948 u89 89),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u112 Z2429 112),Z7556,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3613⟩,⟨⟨Z588,(R Z6126 u89 89),Z588,Z588⟩,⟨Z1750,(R Z7096 u89 89),Z1750,Z1750⟩,Z2675,Z3866⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z6350,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1966,(R Z7257 u74 74),Z1966,Z1966⟩,(R u122 (R Z2993 u121 121) 122),Z5071⟩,⟨⟨Z1168,(R Z6795 u89 89),Z1168,Z1168⟩,⟨Z2189,(R (R Z7412 u77 77) u89 89),Z2189,Z2189⟩,(R u48 (R u32 Z3283 32) 48),Z5298⟩⟩,⟨⟨⟨(R u5 Z302 5),Z5849,(R u5 Z302 5),(R u5 Z302 5)⟩,⟨(R u96 Z1557 96),(R Z6982 u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2476 112),Z7599,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3647⟩,⟨⟨(R u5 Z638 5),(R (R Z6170 u74 74) u75 75),(R u5 Z638 5),(R u5 Z638 5)⟩,⟨(R (R Z1815 u67 67) u97 97),Z7131,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,Z2773,Z4757⟩,⟨⟨Z1005,(R Z6500 u89 89),Z1005,Z1005⟩,⟨Z1993,(R (R Z7302 u75 75) u77 77),Z1993,Z1993⟩,(R u123 (R Z3048 u121 121) 123),Z5141⟩,⟨⟨(R u32 Z1216 32),(R Z6831 u89 89),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2269 112),(R Z7445 u77 77),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3352,Z5374⟩⟩,⟨⟨⟨Z366,Z5978,Z366,Z366⟩,⟨(R u96 Z1603 96),Z7033,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u113 Z2552 113),(R Z7697 u89 89),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3760⟩,⟨⟨Z736,(R Z6240 u75 75),Z736,Z736⟩,⟨Z1860,(R (R Z7180 u74 74) u75 75),Z1860,Z1860⟩,(R (R Z2809 u51 51) u53 53),Z4904⟩,⟨⟨Z1039,Z6580,Z1039,Z1039⟩,⟨(R u48 Z2038 48),(R Z7328 u75 75),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3115,Z5183⟩,⟨⟨Z1315,(R Z6890 u89 89),Z1315,Z1315⟩,⟨Z2329,(R Z7490 u89 89),Z2329,Z2329⟩,Z3434,Z5508⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5712,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1446 96),(R Z6926 u75 75),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2386 112),Z7530,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3512⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z6080,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1652 96),(R Z7074 u77 77),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2648,Z3828⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z6306 u77 77) u89 89),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1941,(R Z7222 u74 74),Z1941,Z1941⟩,Z2887,Z5059⟩,⟨⟨(R u85 Z1127 85),(R Z6756 u74 74),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),(R Z7376 u75 75),(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,(R u122 Z3191 122),Z5261⟩⟩,⟨⟨⟨Z262,Z5765,Z262,Z262⟩,⟨(R u32 Z1523 32),Z6953,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2434 112),(R Z7579 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3617⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z6134,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R (R Z1762 u66 66) u97 97),Z7101,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,Z2679,Z3875⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z6370,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1970,(R Z7264 u74 74),Z1970,Z1970⟩,(R u122 (R Z2997 u121 121) 122),Z5083⟩,⟨⟨(R u85 Z1185 85),Z6801,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u123 (R u105 Z2218 105) 123),(R Z7417 u77 77),(R u123 (R u105 Z2218 105) 123),(R u123 (R u105 Z2218 105) 123)⟩,(R u112 (R u96 Z3309 96) 112),Z5306⟩⟩,⟨⟨⟨(R u5 Z314 5),Z5870,(R u5 Z314 5),(R u5 Z314 5)⟩,⟨(R u32 Z1573 32),(R Z6987 u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2480 112),Z7606,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3670⟩,⟨⟨Z678,(R Z6184 u74 74),Z678,Z678⟩,⟨Z1822,Z7140,Z1822,Z1822⟩,Z2777,Z4779⟩,⟨⟨Z1018,(R Z6512 u89 89),Z1018,Z1018⟩,⟨Z2006,(R Z7311 u75 75),Z2006,Z2006⟩,(R (R Z3075 u58 58) u59 59),Z5145⟩,⟨⟨(R u96 Z1229 96),(R Z6838 u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2280 112),(R Z7453 u77 77),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3394,Z5389⟩⟩,⟨⟨⟨Z377,Z5998,Z377,Z377⟩,⟨(R u32 Z1627 32),(R Z7044 u74 74),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u122 (R u113 Z2557 113) 122),(R Z7704 u89 89),(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩,Z3764⟩,⟨⟨Z740,(R Z6258 u75 75),Z740,Z740⟩,⟨Z1867,(R (R (R Z7191 u74 74) u77 77) u89 89),Z1867,Z1867⟩,Z2821,Z4916⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z6606,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u48 Z2047 48),(R (R Z7345 u75 75) u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3141,Z5189⟩,⟨⟨(R (R Z1354 u74 74) u89 89),Z6895,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u105 Z2338 105),Z7495,(R u105 Z2338 105),(R u105 Z2338 105)⟩,Z3454,Z5586⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z5643,Z158,Z158⟩,⟨(R (R Z1407 u75 75) u89 89),(R (R Z6906 u74 74) u89 89),(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u48 Z2352 48),(R Z7513 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3491⟩,⟨⟨Z383,Z6030,Z383,Z383⟩,⟨(R u32 Z1638 32),(R (R Z7057 u75 75) u89 89),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u113 Z2605 113),(R Z7722 u89 89),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3810⟩,⟨⟨(R (R Z773 u75 75) u77 77),(R Z6264 u75 75),(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨(R (R Z1892 u33 33) u53 53),(R (R Z7197 u74 74) u77 77),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,Z2833,Z4939⟩,⟨⟨Z1108,Z6670,Z1108,Z1108⟩,⟨(R u112 Z2064 112),(R Z7357 u75 75),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R (R Z3156 u117 117) u121 121),Z5211⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z5733,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨Z1466,(R Z6937 u77 77),Z1466,Z1466⟩,⟨(R u48 Z2404 48),Z7538,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3553⟩,⟨⟨Z531,(R Z6102 u74 74),Z531,Z531⟩,⟨(R u96 Z1657 96),(R Z7084 u89 89),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2659,Z3858⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z6326 u77 77),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1954,(R (R Z7240 u74 74) u89 89),Z1954,Z1954⟩,(R u57 (R u49 Z2911 49) 57),Z5064⟩,⟨⟨Z1138,(R Z6778 u75 75),Z1138,Z1138⟩,⟨(R Z2162 u58 58),(R Z7401 u77 77),(R Z2162 u58 58),(R Z2162 u58 58)⟩,(R Z3234 u59 59),Z5266⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5791,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1534 32),Z6961,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2461 48),Z7588,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3633⟩,⟨⟨Z622,Z6140,Z622,Z622⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7120 u89 89),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z2750,Z3880⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z6416,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1975,(R (R Z7293 u75 75) u77 77),Z1975,Z1975⟩,(R u123 Z3033 123),Z5116⟩,⟨⟨(R u85 Z1190 85),Z6809,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u48 Z2248 48),(R (R Z7435 u77 77) u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3328,Z5362⟩⟩,⟨⟨⟨Z346,Z5954,Z346,Z346⟩,⟨(R u32 Z1579 32),Z7001,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2485 112),Z7626,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3715⟩,⟨⟨Z697,(R Z6214 u74 74),Z697,Z697⟩,⟨Z1834,Z7151,Z1834,Z1834⟩,(R Z2782 u117 117),Z4839⟩,⟨⟨Z1027,Z6538,Z1027,Z1027⟩,⟨Z2018,(R Z7319 u75 75),Z2018,Z2018⟩,(R u123 (R u122 Z3082 122) 123),Z5153⟩,⟨⟨(R u96 Z1241 96),Z6857,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2292,(R Z7464 u77 77),Z2292,Z2292⟩,Z3418,Z5414⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5679,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1426 32),(R Z6911 u74 74),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2363 48),(R Z7518 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3500⟩,⟨⟨Z404,(R Z6042 u77 77),Z404,Z404⟩,⟨(R u96 Z1645 96),(R Z7063 u75 75),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u123 (R u113 Z2615 113) 123),Z7765,(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩,Z3817⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6276 u75 75),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R Z7207 u74 74),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,(R Z2839 u117 117),Z5001⟩,⟨⟨(R Z1119 u21 21),(R Z6720 u89 89),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u112 Z2071 112),(R Z7364 u75 75),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R Z3179 u58 58),Z5236⟩⟩,⟨⟨⟨Z247,Z5745,Z247,Z247⟩,⟨Z1485,(R Z6942 u77 77),Z1485,Z1485⟩,⟨(R u48 Z2408 48),Z7545,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3561⟩,⟨⟨Z565,Z6114,Z565,Z565⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z7089,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,Z2672,Z3862⟩,⟨⟨(R Z931 u81 81),(R Z6336 u77 77),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1959,(R Z7252 u74 74),Z1959,Z1959⟩,(R u122 Z2986 122),Z5068⟩,⟨⟨Z1155,(R Z6784 u77 77),Z1155,Z1155⟩,⟨(R u122 (R u105 Z2168 105) 122),(R Z7406 u77 77),(R u122 (R u105 Z2168 105) 122),(R u122 (R u105 Z2168 105) 122)⟩,Z3264,Z5287⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5830,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1548 96),Z6966,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2473 112),Z7593,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3642⟩,⟨⟨(R u5 Z632 5),Z6155,(R u5 Z632 5),(R u5 Z632 5)⟩,⟨Z1808,(R Z7127 u89 89),Z1808,Z1808⟩,(R (R Z2757 u50 50) u53 53),Z4738⟩,⟨⟨Z996,Z6434,Z996,Z996⟩,⟨Z1989,(R (R Z7298 u75 75) u77 77),Z1989,Z1989⟩,(R u123 Z3043 123),Z5133⟩,⟨⟨(R u32 Z1209 32),Z6817,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2259 48),(R (R Z7440 u77 77) u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3337,Z5369⟩⟩,⟨⟨⟨(R Z350 u69 69),(R Z5968 u75 75),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1600 96),Z7015,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u113 Z2549 113),(R Z7691 u89 89),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3756⟩,⟨⟨(R Z723 u74 74),(R (R Z6234 u75 75) u77 77),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1857,Z7169,Z1857,Z1857⟩,Z2795,Z4875⟩,⟨⟨Z1036,Z6570,Z1036,Z1036⟩,⟨Z2024,(R Z7324 u75 75),Z2024,Z2024⟩,Z3108,Z5167⟩,⟨⟨(R u96 Z1247 96),(R Z6886 u77 77),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2315,(R Z7478 u77 77),Z2315,Z2315⟩,Z3428,Z5480⟩⟩⟩,⟨⟨⟨⟨Z187,Z5704,Z187,Z187⟩,⟨(R u96 Z1440 96),(R Z6919 u75 75),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2377 112),Z7525,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3506⟩,⟨⟨Z475,Z6066,Z475,Z475⟩,⟨(R u96 Z1649 96),(R (R Z7071 u77 77) u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2645,Z7803,Z2645,Z2645⟩,Z3824⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6294 u77 77),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1931,(R Z7218 u74 74),Z1931,Z1931⟩,Z2864,Z5053⟩,⟨⟨(R u85 Z1124 85),Z6744,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u105 (R u73 Z2113 73) 105),(R Z7371 u75 75),(R u105 (R u73 Z2113 73) 105),(R u105 (R u73 Z2113 73) 105)⟩,(R Z3184 u58 58),Z5253⟩⟩,⟨⟨⟨(R u5 Z256 5),Z5752,(R u5 Z256 5),(R u5 Z256 5)⟩,⟨(R u32 Z1520 32),Z6949,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2430 112),Z7560,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3614⟩,⟨⟨Z590,(R Z6128 u89 89),Z590,Z590⟩,⟨(R Z1759 u97 97),Z7097,(R Z1759 u97 97),(R Z1759 u97 97)⟩,Z2676,Z3868⟩,⟨⟨Z936,(R Z6358 u89 89),Z936,Z936⟩,⟨Z1967,(R Z7259 u74 74),Z1967,Z1967⟩,(R u122 (R Z2994 u121 121) 122),Z5072⟩,⟨⟨(R u85 Z1175 85),Z6796,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2198,(R Z7413 u77 77),Z2198,Z2198⟩,(R u48 (R u32 Z3284 32) 48),Z5303⟩⟩,⟨⟨⟨(R u5 Z304 5),Z5859,(R u5 Z304 5),(R u5 Z304 5)⟩,⟨(R u96 Z1558 96),(R Z6983 u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2477 112),Z7600,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3649⟩,⟨⟨Z671,(R (R Z6172 u74 74) u75 75),Z671,Z671⟩,⟨(R (R Z1817 u67 67) u97 97),Z7136,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,Z2774,Z4758⟩,⟨⟨Z1015,(R Z6502 u89 89),Z1015,Z1015⟩,⟨Z1996,(R (R Z7303 u75 75) u77 77),Z1996,Z1996⟩,(R u123 (R Z3049 u121 121) 123),Z5142⟩,⟨⟨(R u32 Z1218 32),(R Z6833 u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2273 112),(R Z7447 u77 77),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3357,Z5377⟩⟩,⟨⟨⟨Z372,(R Z5986 u89 89),Z372,Z372⟩,⟨(R u96 Z1605 96),(R (R Z7037 u74 74) u75 75),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u122 (R u113 Z2553 113) 122),(R Z7699 u89 89),(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩,Z3761⟩,⟨⟨Z737,(R Z6242 u75 75),Z737,Z737⟩,⟨Z1863,(R (R Z7187 u74 74) u75 75),Z1863,Z1863⟩,(R (R Z2810 u51 51) u53 53),Z4905⟩,⟨⟨Z1040,Z6584,Z1040,Z1040⟩,⟨(R u48 Z2039 48),(R Z7331 u75 75),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u57 Z3117 57),Z5184⟩,⟨⟨(R Z1333 u58 58),Z6891,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u105 Z2332 105),Z7491,(R u105 Z2332 105),(R u105 Z2332 105)⟩,Z3437,Z5537⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5713,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1450 96),(R Z6932 u77 77),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2388 112),Z7531,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3528⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z6082,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1653 96),(R Z7076 u77 77),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R (R Z2649 u50 50) u51 51),Z3829⟩,⟨⟨Z883,(R Z6310 u77 77),Z883,Z883⟩,⟨Z1943,(R Z7223 u74 74),Z1943,Z1943⟩,Z2888,Z5060⟩,⟨⟨(R u85 Z1128 85),(R Z6759 u74 74),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z2136,(R Z7387 u75 75),Z2136,Z2136⟩,(R u122 Z3202 122),Z5262⟩⟩,⟨⟨⟨Z263,Z5766,Z263,Z263⟩,⟨(R u32 Z1530 32),Z6954,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2435 112),(R Z7580 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3618⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z6136,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R (R Z1763 u66 66) u97 97),Z7102,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,Z2680,Z3876⟩,⟨⟨Z967,Z6378,Z967,Z967⟩,⟨Z1971,(R Z7266 u74 74),Z1971,Z1971⟩,(R u122 Z2998 122),Z5091⟩,⟨⟨(R u85 Z1186 85),Z6802,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u123 Z2223 123),(R Z7418 u77 77),(R u123 Z2223 123),(R u123 Z2223 123)⟩,(R u112 (R u96 Z3310 96) 112),Z5309⟩⟩,⟨⟨⟨(R u5 Z315 5),Z5871,(R u5 Z315 5),(R u5 Z315 5)⟩,⟨(R u32 Z1574 32),(R Z6988 u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2481 112),Z7607,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3672⟩,⟨⟨Z679,(R (R Z6190 u74 74) u89 89),Z679,Z679⟩,⟨Z1824,Z7144,Z1824,Z1824⟩,Z2778,Z4785⟩,⟨⟨Z1019,(R Z6514 u89 89),Z1019,Z1019⟩,⟨Z2007,(R Z7312 u75 75),Z2007,Z2007⟩,(R Z3077 u59 59),Z5146⟩,⟨⟨(R u96 Z1232 96),Z6842,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2281 112),(R Z7455 u77 77),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3395,Z5393⟩⟩,⟨⟨⟨Z378,Z6006,Z378,Z378⟩,⟨(R u32 Z1628 32),(R Z7045 u74 74),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u113 Z2558 113),(R Z7706 u89 89),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3793⟩,⟨⟨Z743,(R Z6260 u75 75),Z743,Z743⟩,⟨Z1868,(R (R Z7192 u74 74) u77 77),Z1868,Z1868⟩,Z2822,Z4924⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z6614,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u48 Z2048 48),(R (R Z7347 u75 75) u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3147,Z5196⟩,⟨⟨Z1360,Z6897,Z1360,Z1360⟩,⟨(R Z2345 u77 77),Z7496,(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3456,Z5603⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z5649,Z159,Z159⟩,⟨(R u32 Z1419 32),(R Z6907 u74 74),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2360 48),(R Z7514 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3495⟩,⟨⟨Z385,(R Z6034 u74 74),Z385,Z385⟩,⟨(R u32 Z1642 32),(R Z7058 u75 75),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u123 (R u113 Z2612 113) 123),Z7735,(R u123 (R u113 Z2612 113) 123),(R u123 (R u113 Z2612 113) 123)⟩,Z3811⟩,⟨⟨(R Z774 u77 77),(R Z6270 u75 75),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1899,(R (R Z7198 u74 74) u77 77),Z1899,Z1899⟩,(R Z2834 u117 117),Z4940⟩,⟨⟨Z1113,Z6672,Z1113,Z1113⟩,⟨(R u112 Z2065 112),(R Z7358 u75 75),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R (R Z3157 u117 117) u121 121),Z5217⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z5738,(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨Z1472,(R Z6938 u77 77),Z1472,Z1472⟩,⟨(R u48 Z2405 48),Z7540,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3555⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R Z6106 u75 75),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1658 96),Z7085,(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2664,Z3859⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z6328 u77 77),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1955,(R Z7248 u74 74),Z1955,Z1955⟩,(R u122 Z2983 122),Z5065⟩,⟨⟨Z1140,(R Z6779 u77 77),Z1140,Z1140⟩,⟨(R u105 Z2164 105),(R Z7402 u77 77),(R u105 Z2164 105),(R u105 Z2164 105)⟩,Z3235,Z5267⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5813,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1535 32),Z6962,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2462 48),Z7589,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3635⟩,⟨⟨(R u5 Z626 5),Z6146,(R u5 Z626 5),(R u5 Z626 5)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z7122 u89 89),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z2754,Z3881⟩,⟨⟨Z989,Z6418,Z989,Z989⟩,⟨Z1976,(R (R Z7294 u75 75) u77 77),Z1976,Z1976⟩,(R u123 Z3034 123),Z5122⟩,⟨⟨Z1191,Z6810,Z1191,Z1191⟩,⟨(R u48 Z2249 48),(R (R Z7436 u77 77) u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3331,Z5363⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5958,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1580 32),Z7003,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2487 112),Z7629,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3716⟩,⟨⟨(R (R Z718 u74 74) u77 77),(R Z6216 u74 74),(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨Z1846,Z7158,Z1846,Z1846⟩,(R Z2783 u117 117),Z4848⟩,⟨⟨Z1029,Z6546,Z1029,Z1029⟩,⟨Z2019,(R (R Z7321 u75 75) u89 89),Z2019,Z2019⟩,(R u123 Z3086 123),Z5160⟩,⟨⟨(R u96 Z1242 96),Z6862,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2295,(R Z7467 u77 77),Z2295,Z2295⟩,Z3420,Z5416⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5686,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1430 32),(R Z6912 u74 74),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2364 48),(R Z7521 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3501⟩,⟨⟨Z405,Z6050,Z405,Z405⟩,⟨(R u96 Z1646 96),(R Z7067 u75 75),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u123 (R u113 Z2616 113) 123),Z7770,(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩,Z3820⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6278 u75 75),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R Z7214 u74 74),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,Z2840,Z5007⟩,⟨⟨(R Z1120 u21 21),Z6723,(R Z1120 u21 21),(R Z1120 u21 21)⟩,⟨(R u112 Z2073 112),(R Z7365 u75 75),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R Z3180 u58 58),Z5242⟩⟩,⟨⟨⟨(R u5 Z249 5),Z5746,(R u5 Z249 5),(R u5 Z249 5)⟩,⟨(R u85 Z1501 85),(R Z6945 u77 77),(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2411 48),Z7552,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3564⟩,⟨⟨Z567,Z6118,Z567,Z567⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z7090,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,Z2673,Z3863⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R Z6346 u77 77),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1960,(R Z7253 u74 74),Z1960,Z1960⟩,(R u122 Z2988 122),Z5069⟩,⟨⟨Z1166,(R Z6785 u77 77),Z1166,Z1166⟩,⟨(R u122 (R u105 Z2170 105) 122),(R Z7407 u77 77),(R u122 (R u105 Z2170 105) 122),(R u122 (R u105 Z2170 105) 122)⟩,(R u48 (R u32 Z3274 32) 48),Z5288⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5831,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1549 96),Z6967,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2474 112),Z7596,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3644⟩,⟨⟨(R u5 Z633 5),Z6166,(R u5 Z633 5),(R u5 Z633 5)⟩,⟨(R Z1812 u97 97),Z7128,(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R (R Z2759 u50 50) u53 53),Z4751⟩,⟨⟨Z999,(R Z6494 u89 89),Z999,Z999⟩,⟨Z1990,(R (R Z7299 u75 75) u77 77),Z1990,Z1990⟩,(R u123 (R Z3046 u121 121) 123),Z5137⟩,⟨⟨(R u32 Z1212 32),(R Z6829 u89 89),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2260 48),(R (R Z7443 u77 77) u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3339,Z5370⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z5970 u77 77),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1601 96),Z7026,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u122 (R u113 Z2550 113) 122),(R Z7692 u89 89),(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩,Z3758⟩,⟨⟨Z724,(R (R Z6236 u75 75) u77 77),Z724,Z724⟩,⟨Z1858,(R (R (R Z7173 u74 74) u75 75) u77 77),Z1858,Z1858⟩,Z2797,Z4878⟩,⟨⟨Z1037,Z6572,Z1037,Z1037⟩,⟨Z2027,(R Z7326 u75 75),Z2027,Z2027⟩,Z3109,Z5173⟩,⟨⟨(R (R Z1275 u9 9) u17 17),Z6887,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u105 Z2326 105),(R Z7482 u77 77),(R u105 Z2326 105),(R u105 Z2326 105)⟩,Z3430,Z5483⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5706,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1444 96),(R Z6922 u75 75),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2378 112),Z7526,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3509⟩,⟨⟨Z478,Z6070,Z478,Z478⟩,⟨(R u96 Z1650 96),(R Z7072 u77 77),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2646,Z7804,Z2646,Z2646⟩,Z3825⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6298 u77 77),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1934,(R Z7219 u74 74),Z1934,Z1934⟩,Z2865,Z5057⟩,⟨⟨(R u85 Z1125 85),(R (R Z6749 u74 74) u77 77),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u105 (R u73 Z2116 73) 105),(R Z7372 u75 75),(R u105 (R u73 Z2116 73) 105),(R u105 (R u73 Z2116 73) 105)⟩,(R u122 Z3189 122),Z5257⟩⟩,⟨⟨⟨(R u5 Z257 5),Z5760,(R u5 Z257 5),(R u5 Z257 5)⟩,⟨(R u32 Z1521 32),Z6950,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2431 112),Z7563,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3615⟩,⟨⟨Z591,Z6130,Z591,Z591⟩,⟨(R (R Z1760 u66 66) u97 97),Z7098,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,Z2677,Z3873⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z6362,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1968,(R Z7260 u74 74),Z1968,Z1968⟩,(R u122 (R Z2995 u121 121) 122),Z5076⟩,⟨⟨(R u85 Z1177 85),Z6798,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R (R Z2212 u41 41) u59 59),(R Z7414 u77 77),(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,(R u112 (R u96 Z3300 96) 112),Z5304⟩⟩,⟨⟨⟨Z309,Z5865,Z309,Z309⟩,⟨(R u96 Z1559 96),(R Z6984 u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2478 112),Z7601,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3651⟩,⟨⟨Z676,(R (R Z6174 u74 74) u77 77),Z676,Z676⟩,⟨Z1818,Z7137,Z1818,Z1818⟩,Z2775,Z4763⟩,⟨⟨Z1016,(R Z6504 u89 89),Z1016,Z1016⟩,⟨Z1997,(R (R Z7306 u75 75) u77 77),Z1997,Z1997⟩,(R u123 (R Z3051 u121 121) 123),Z5143⟩,⟨⟨(R u32 Z1219 32),(R Z6834 u89 89),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2275 112),(R Z7448 u77 77),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3359,Z5378⟩⟩,⟨⟨⟨Z374,Z5990,Z374,Z374⟩,⟨(R u96 Z1606 96),(R (R Z7038 u74 74) u77 77),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u113 Z2555 113),(R Z7700 u89 89),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3762⟩,⟨⟨Z738,(R Z6244 u75 75),Z738,Z738⟩,⟨Z1865,(R (R Z7188 u74 74) u77 77),Z1865,Z1865⟩,Z2818,Z4908⟩,⟨⟨Z1041,Z6588,Z1041,Z1041⟩,⟨(R u48 Z2044 48),(R (R Z7343 u75 75) u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3121,Z5185⟩,⟨⟨(R u122 Z1348 122),Z6892,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u105 Z2333 105),Z7492,(R u105 Z2333 105),(R u105 Z2333 105)⟩,Z3439,Z5558⟩⟩⟩,⟨⟨⟨⟨(R Z193 u66 66),Z5720,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u96 Z1452 96),(R Z6933 u77 77),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2389 112),Z7533,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3531⟩,⟨⟨Z518,Z6084,Z518,Z518⟩,⟨(R u96 Z1654 96),(R Z7077 u77 77),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R (R Z2650 u50 50) u51 51),Z3830⟩,⟨⟨Z894,(R Z6314 u77 77),Z894,Z894⟩,⟨Z1948,(R Z7226 u74 74),Z1948,Z1948⟩,Z2890,Z5061⟩,⟨⟨(R u85 Z1129 85),(R Z6763 u74 74),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2151,(R Z7394 u75 75),Z2151,Z2151⟩,Z3208,Z5263⟩⟩,⟨⟨⟨Z288,Z5784,Z288,Z288⟩,⟨(R u32 Z1531 32),Z6955,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2436 112),(R Z7582 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3619⟩,⟨⟨(R Z617 u74 74),Z6137,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1765,Z7106,Z1765,Z1765⟩,Z2734,Z3877⟩,⟨⟨Z969,Z6380,Z969,Z969⟩,⟨Z1972,(R Z7267 u74 74),Z1972,Z1972⟩,(R u123 Z3030 123),Z5097⟩,⟨⟨(R u85 Z1187 85),Z6805,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u123 (R u105 Z2227 105) 123),(R Z7419 u77 77),(R u123 (R u105 Z2227 105) 123),(R u123 (R u105 Z2227 105) 123)⟩,Z3318,Z5317⟩⟩,⟨⟨⟨(R u5 Z316 5),Z5879,(R u5 Z316 5),(R u5 Z316 5)⟩,⟨(R u32 Z1575 32),Z6993,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2482 112),Z7608,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3675⟩,⟨⟨Z680,(R Z6198 u74 74),Z680,Z680⟩,⟨Z1828,Z7146,Z1828,Z1828⟩,Z2779,Z4786⟩,⟨⟨Z1023,(R Z6518 u89 89),Z1023,Z1023⟩,⟨Z2014,(R Z7314 u75 75),Z2014,Z2014⟩,(R Z3078 u58 58),Z5147⟩,⟨⟨(R u96 Z1235 96),Z6843,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2285 112),(R Z7460 u77 77),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3397,Z5394⟩⟩,⟨⟨⟨Z379,Z6008,Z379,Z379⟩,⟨(R u32 Z1629 32),(R Z7048 u74 74),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 Z2602 113),(R Z7707 u89 89),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3794⟩,⟨⟨Z749,(R Z6261 u75 75),Z749,Z749⟩,⟨Z1869,(R (R Z7193 u74 74) u77 77),Z1869,Z1869⟩,Z2823,Z4926⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z6616,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u48 Z2050 48),(R Z7353 u75 75),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R (R Z3152 u117 117) u121 121),Z5197⟩,⟨⟨Z1374,Z6900,Z1374,Z1374⟩,⟨(R u48 Z2349 48),Z7497,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3465,Z5604⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z5658,Z161,Z161⟩,⟨(R u32 Z1420 32),(R Z6908 u74 74),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2361 48),(R Z7516 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3496⟩,⟨⟨Z392,(R Z6038 u75 75),Z392,Z392⟩,⟨(R u96 Z1643 96),(R Z7059 u75 75),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2613 113),Z7742,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3813⟩,⟨⟨(R Z775 u75 75),(R Z6272 u75 75),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z7201 u74 74) u77 77),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R Z2835 u117 117),Z4942⟩,⟨⟨Z1114,Z6686,Z1114,Z1114⟩,⟨(R u112 Z2067 112),(R Z7361 u75 75),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3158,Z5230⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z5743,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨Z1476,(R Z6940 u77 77),Z1476,Z1476⟩,⟨(R u48 Z2406 48),Z7541,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3559⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z6108 u75 75),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1712,Z7086,Z1712,Z1712⟩,Z2668,Z3860⟩,⟨⟨Z920,(R Z6330 u77 77),Z920,Z920⟩,⟨Z1956,(R Z7249 u74 74),Z1956,Z1956⟩,(R u122 Z2984 122),Z5066⟩,⟨⟨Z1147,(R Z6780 u77 77),Z1147,Z1147⟩,⟨(R u122 (R u105 Z2165 105) 122),(R Z7403 u77 77),(R u122 (R u105 Z2165 105) 122),(R u122 (R u105 Z2165 105) 122)⟩,(R u123 Z3248 123),Z5272⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5815,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1546 96),Z6963,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2471 48),Z7591,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3639⟩,⟨⟨(R u5 Z627 5),Z6150,(R u5 Z627 5),(R u5 Z627 5)⟩,⟨Z1796,(R Z7123 u89 89),Z1796,Z1796⟩,(R (R Z2755 u50 50) u53 53),Z3882⟩,⟨⟨Z992,Z6426,Z992,Z992⟩,⟨Z1977,(R (R (R Z7296 u75 75) u77 77) u89 89),Z1977,Z1977⟩,(R u123 Z3035 123),Z5123⟩,⟨⟨Z1199,Z6813,Z1199,Z1199⟩,⟨(R u48 Z2254 48),(R (R Z7438 u77 77) u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3333,Z5365⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R Z5962 u74 74),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1582 32),Z7008,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u113 Z2506 113),(R Z7688 u89 89),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3719⟩,⟨⟨(R (R Z720 u74 74) u77 77),(R Z6220 u74 74),(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨Z1853,Z7162,Z1853,Z1853⟩,(R Z2785 u117 117),Z4854⟩,⟨⟨Z1030,Z6548,Z1030,Z1030⟩,⟨Z2021,(R Z7322 u75 75),Z2021,Z2021⟩,Z3105,Z5161⟩,⟨⟨(R u96 Z1244 96),Z6873,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2305,(R Z7474 u77 77),Z2305,Z2305⟩,Z3422,Z5453⟩⟩⟩,⟨⟨⟨⟨Z185,Z5692,Z185,Z185⟩,⟨(R u32 Z1431 32),(R Z6916 u74 74),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2375 112),Z7522,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3503⟩,⟨⟨Z471,(R Z6058 u89 89),Z471,Z471⟩,⟨(R u96 Z1647 96),(R Z7068 u77 77),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2617 113),Z7782,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3821⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6280 u75 75),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1924,(R (R Z7216 u74 74) u89 89),Z1924,Z1924⟩,Z2841,Z5025⟩,⟨⟨Z1121,Z6730,Z1121,Z1121⟩,⟨(R u112 Z2074 112),(R Z7366 u75 75),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R Z3181 u58 58),Z5243⟩⟩,⟨⟨⟨(R u5 Z251 5),Z5747,(R u5 Z251 5),(R u5 Z251 5)⟩,⟨(R u85 Z1507 85),Z6946,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2428 112),Z7553,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3566⟩,⟨⟨Z568,Z6120,Z568,Z568⟩,⟨Z1749,Z7094,Z1749,Z1749⟩,Z2674,Z3864⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R Z6348 u77 77),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1963,(R Z7256 u74 74),Z1963,Z1963⟩,(R u122 Z2990 122),Z5070⟩,⟨⟨Z1167,(R Z6787 u77 77),Z1167,Z1167⟩,⟨(R u122 Z2179 122),(R Z7410 u77 77),(R u122 Z2179 122),(R u122 Z2179 122)⟩,(R u48 (R u32 Z3280 32) 48),Z5293⟩⟩,⟨⟨⟨Z300,Z5832,Z300,Z300⟩,⟨(R u96 Z1556 96),Z6970,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2475 112),Z7597,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3645⟩,⟨⟨Z634,Z6168,Z634,Z634⟩,⟨(R (R Z1814 u67 67) u97 97),Z7129,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,Z2771,Z4752⟩,⟨⟨Z1004,(R Z6498 u89 89),Z1004,Z1004⟩,⟨Z1991,(R (R Z7301 u75 75) u77 77),Z1991,Z1991⟩,(R u123 (R Z3047 u121 121) 123),Z5140⟩,⟨⟨(R u32 Z1215 32),(R Z6830 u89 89),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2261 48),(R Z7444 u77 77),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3351,Z5373⟩⟩,⟨⟨⟨Z353,Z5974,Z353,Z353⟩,⟨(R u96 Z1602 96),Z7030,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u113 Z2551 113),(R Z7693 u89 89),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3759⟩,⟨⟨Z735,(R Z6238 u75 75),Z735,Z735⟩,⟨Z1859,(R (R Z7179 u74 74) u75 75),Z1859,Z1859⟩,(R (R Z2808 u51 51) u53 53),Z4900⟩,⟨⟨Z1038,Z6578,Z1038,Z1038⟩,⟨Z2028,(R Z7327 u75 75),Z2028,Z2028⟩,(R u57 Z3111 57),Z5178⟩,⟨⟨Z1307,Z6888,Z1307,Z1307⟩,⟨(R u105 Z2327 105),(R Z7485 u77 77),(R u105 Z2327 105),(R u105 Z2327 105)⟩,Z3433,Z5505⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5707,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1445 96),(R Z6924 u75 75),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2385 112),Z7527,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3510⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z6078,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1651 96),(R Z7073 u77 77),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2647,Z7807,Z2647,Z2647⟩,Z3827⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6300 u77 77),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1936,(R Z7221 u74 74),Z1936,Z1936⟩,Z2866,Z5058⟩,⟨⟨(R u85 Z1126 85),(R Z6754 u74 74),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u105 (R u73 Z2122 73) 105),(R Z7373 u75 75),(R u105 (R u73 Z2122 73) 105),(R u105 (R u73 Z2122 73) 105)⟩,(R u122 Z3190 122),Z5260⟩⟩,⟨⟨⟨Z261,Z5764,Z261,Z261⟩,⟨(R u32 Z1522 32),Z6951,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2432 112),(R Z7578 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3616⟩,⟨⟨Z611,Z6132,Z611,Z611⟩,⟨(R (R Z1761 u66 66) u97 97),Z7099,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,Z2678,Z3874⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6366,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1969,(R Z7261 u74 74),Z1969,Z1969⟩,(R u122 (R Z2996 u121 121) 122),Z5078⟩,⟨⟨(R u85 Z1178 85),Z6800,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u105 Z2217 105),(R Z7415 u77 77),(R u105 Z2217 105),(R u105 Z2217 105)⟩,(R u112 (R u96 Z3306 96) 112),Z5305⟩⟩,⟨⟨⟨Z310,Z5869,Z310,Z310⟩,⟨(R u96 Z1560 96),(R Z6986 u89 89),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2479 112),Z7604,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3663⟩,⟨⟨Z677,(R Z6182 u74 74),Z677,Z677⟩,⟨Z1821,Z7139,Z1821,Z1821⟩,Z2776,Z4773⟩,⟨⟨Z1017,(R Z6510 u89 89),Z1017,Z1017⟩,⟨Z2004,(R (R Z7309 u75 75) u89 89),Z2004,Z2004⟩,Z3052,Z5144⟩,⟨⟨(R u32 Z1221 32),(R Z6835 u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2279 112),(R Z7452 u77 77),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3393,Z5381⟩⟩,⟨⟨⟨Z375,Z5994,Z375,Z375⟩,⟨(R u96 Z1607 96),(R Z7043 u74 74),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u122 (R u113 Z2556 113) 122),(R Z7701 u89 89),(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩,Z3763⟩,⟨⟨Z739,(R (R Z6250 u75 75) u89 89),Z739,Z739⟩,⟨Z1866,(R (R Z7189 u74 74) u77 77),Z1866,Z1866⟩,Z2819,Z4910⟩,⟨⟨(R u85 Z1070 85),Z6600,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u48 Z2045 48),(R (R Z7344 u75 75) u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u57 Z3124 57),Z5186⟩,⟨⟨(R u122 Z1351 122),Z6893,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨Z2335,Z7493,Z2335,Z2335⟩,Z3452,Z5583⟩⟩⟩,⟨⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z5727,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨(R u96 Z1456 96),(R (R Z6935 u77 77) u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2402 48),Z7534,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3533⟩,⟨⟨Z519,Z6086,Z519,Z519⟩,⟨(R u96 Z1655 96),(R Z7081 u77 77),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R (R Z2651 u50 50) u51 51),Z3831⟩,⟨⟨(R (R Z904 u2 2) u17 17),(R Z6316 u77 77),(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1950,(R (R Z7238 u74 74) u89 89),Z1950,Z1950⟩,Z2891,Z5062⟩,⟨⟨(R u85 Z1131 85),(R Z6770 u75 75),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z2154,(R Z7398 u77 77),Z2154,Z2154⟩,Z3211,Z5264⟩⟩,⟨⟨⟨Z289,Z5785,Z289,Z289⟩,⟨(R u32 Z1532 32),Z6958,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2456 48),(R Z7583 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3620⟩,⟨⟨(R u5 Z620 5),Z6138,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z7118 u89 89),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,Z2748,Z3878⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R Z6406 u89 89),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1973,(R Z7271 u74 74),Z1973,Z1973⟩,(R u123 Z3031 123),Z5110⟩,⟨⟨(R u85 Z1188 85),(R Z6807 u89 89),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u123 (R u105 Z2229 105) 123),(R Z7422 u77 77),(R u123 (R u105 Z2229 105) 123),(R u123 (R u105 Z2229 105) 123)⟩,Z3322,Z5353⟩⟩,⟨⟨⟨Z334,(R Z5887 u74 74),Z334,Z334⟩,⟨(R u32 Z1576 32),Z6995,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2483 112),Z7611,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3708⟩,⟨⟨Z694,(R Z6202 u74 74),Z694,Z694⟩,⟨Z1830,Z7147,Z1830,Z1830⟩,Z2780,Z4787⟩,⟨⟨Z1024,(R Z6520 u89 89),Z1024,Z1024⟩,⟨Z2015,(R Z7315 u75 75),Z2015,Z2015⟩,(R u123 (R u122 Z3080 122) 123),Z5148⟩,⟨⟨(R u96 Z1236 96),Z6844,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2286 112),(R Z7462 u77 77),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3399,Z5395⟩⟩,⟨⟨⟨Z380,Z6012,Z380,Z380⟩,⟨(R u32 Z1632 32),(R Z7052 u74 74),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u123 (R u113 Z2603 113) 123),(R Z7708 u89 89),(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩,Z3799⟩,⟨⟨(R (R Z771 u75 75) u77 77),(R Z6262 u75 75),(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨Z1870,(R (R Z7194 u74 74) u77 77),Z1870,Z1870⟩,Z2831,Z4932⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z6628,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u112 Z2058 112),(R Z7354 u75 75),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R (R Z3153 u117 117) u121 121),Z5198⟩,⟨⟨(R u123 Z1395 123),(R (R Z6902 u74 74) u77 77),(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R u48 Z2350 48),Z7500,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3488,Z5613⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20414 ok20414)
