import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s14180 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 5503336490) (lf 1138821) (lf 1138821)) (lf 1663051) (lf 3195149) (lf 88520216051726)) (node (node (lf 14362591384) (lf 1071965570347974726) (lf 14362591384) (lf 14362591384)) (lf 46734814781461) (lf 3178857) (lf 141303216980018)) (node (lf 61026049810447) (lf 1827037) (lf 7600959370658021179432) (lf 74773770682376)) (node (lf 67623924949035) (lf 68727597867061) (lf 8043708259921224646714) (lf 4563812372))) (node (node (node (lf 900812294115631236) (lf 130849266352170) (lf 900812294115631236) (lf 900812294115631236)) (lf 14027432139) (lf 3211559) (lf 10805198868)) (node (lf 990895282853224602) (lf 16577650887) (lf 3252619) (lf 141300532674630)) (node (lf 7583703081) (lf 1621361844068098088) (lf 8855220876281263800364) (lf 909804095509250060)) (node (lf 12685107357) (lf 113643749955257345633878072) (lf 9150539933640156676168) (lf 1126008766681628692))) (node (node (node (lf 7526974222789667537028) (lf 108858631045170) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 122609439695047) (lf 3178821) (lf 141300532297764)) (node (lf 161631833489447) (lf 67626072694811) (lf 6641584550441164013584) (lf 141303753916520)) (node (lf 64324987412517) (lf 69826572574767) (lf 7822347324439237607470) (lf 693632413443768334)) (node (lf 2105535) (lf 139654890217658) (lf 9372081009808703979598) (lf 91262820859940))) (node (node (node (lf 82209907429036952849055752) (lf 7785480242) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 14027448521) (lf 3162451) (lf 1157562554328760358)) (node (lf 101166882300040) (lf 14832853205) (lf 6862963500321660567580) (lf 74770146426888)) (node (lf 16577388711) (lf 16175194289) (lf 7527109350565335220276) (lf 4563697684)) (node (lf 179226167328839) (lf 2105593) (lf 1157533965012746248) (lf 135247849734180)))) (node (node (node (node (lf 1122313) (lf 135247849472042) (lf 1122313) (lf 1122313)) (lf 1486246157188972619) (lf 3457297) (lf 1157555955648282638)) (node (node (lf 10330573028833030774804) (lf 111058459705418) (lf 10330573028833030774804) (lf 10330573028833030774804)) (lf 102762974726248130400632852) (lf 3244399) (lf 141300532297796)) (node (lf 131403519221903) (lf 1810641) (lf 7822338313941447966760) (lf 76969169551372)) (node (lf 138001394393243) (lf 2023543) (lf 9150566947541339553850) (lf 6979731476))) (node (node (node (lf 10403045515) (lf 137447141605418) (lf 10403045515) (lf 10403045515)) (lf 13758980237) (lf 3162411) (lf 17247928340)) (node (lf 270365) (lf 8120901717) (lf 3449251) (lf 1157555959674814538)) (node (lf 11879702673) (lf 7449960523) (lf 9371873825534146887724) (lf 76973598982156)) (node (lf 9298010295745849426076) (lf 69827377979507) (lf 9298239987019668127816) (lf 130849266352148))) (node (node (node (lf 1171471) (lf 111056177938482) (lf 1171471) (lf 1171471)) (lf 131405532717199) (lf 3293509) (lf 17247928356)) (node (lf 12215189671) (lf 121510733373595) (lf 6862963493724590800912) (lf 1157562559160598638)) (node (lf 12617973941) (lf 69826438094895) (lf 9298086850338686091310) (lf 909805195020877838)) (node (lf 2105529) (lf 16980598973) (lf 9298239996915272777818) (lf 108856349179940))) (node (node (node (lf 7674638256168252850312) (lf 1126030756914511922) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 14027432081) (lf 3539285) (lf 141300532297770)) (node (lf 1342130966965370923) (lf 14832738461) (lf 7527082316872943042590) (lf 74772293959688)) (node (lf 3825639449) (lf 7852679251) (lf 9371864822732938641460) (lf 91262820859924)) (node (lf 14362984647) (lf 3252619) (lf 88520081833996) (lf 91264028917798)))) (node (node (node (node (lf 84122371432581) (lf 137447141310506) (lf 84122371432581) (lf 84122371432581)) (lf 113263389532298) (lf 3490073) (lf 10804871188)) (node (node (lf 50031738740763) (lf 7785480274) (lf 50031738740763) (lf 50031738740763)) (lf 1802453) (lf 3457393) (lf 17247830084)) (node (lf 855780697969049742) (lf 2105553) (lf 8855392010868080934952) (lf 693631313932140556)) (node (lf 1126004373065261210) (lf 139654621749462) (lf 9372062984415078187066) (lf 137447141163028))) (node (node (node (lf 42333143965709) (lf 5503483954) (lf 42333143965709) (lf 42333143965709)) (lf 61028197556295) (lf 3326251) (lf 1157536165243994138)) (node (lf 1319069) (lf 16711885015) (lf 3244411) (lf 17247830098)) (node (lf 16174686353) (lf 7181262891) (lf 8043618181331607306286) (lf 76972793937932)) (node (lf 12819325103) (lf 68727732002875) (lf 9372026965513663807564) (lf 137447141605396))) (node (node (node (lf 113811198828687) (lf 1107996566926999602) (lf 113811198828687) (lf 113811198828687)) (lf 8191291231262545068174) (lf 3293511) (lf 91270269976614)) (node (lf 57727112241189) (lf 1126021967399051466) (lf 8855391997673941401616) (lf 630578717978099720)) (node (lf 12617973941) (lf 139654084813006) (lf 9298113871936450363438) (lf 78073110609934)) (node (lf 46734412161093) (lf 140204578889967) (lf 9372063014101892137072) (lf 5503483940))) (node (node (node (lf 679957) (lf 111056177938500) (lf 679957) (lf 679957)) (lf 5839167571) (lf 3440993) (lf 141303216980010)) (node (lf 11879686285) (lf 14967070927) (lf 7379481348182792060968) (lf 909801896485994504)) (node (lf 12416639145) (lf 7986896947) (lf 9297996782744185028662) (lf 3355787284)) (node (lf 57729259986953) (lf 3449251) (lf 141296640081932) (lf 1071947978161668134)))) (node (node (node (node (lf 110512261111941) (lf 111056177938474) (lf 110512261111941) (lf 110512261111941)) (lf 44535388921925) (lf 3227941) (lf 8657453076)) (node (node (lf 981871590655615114) (lf 137447141703762) (lf 981871590655615114) (lf 981871590655615114)) (lf 14564384967) (lf 3178869) (lf 141304022384708)) (node (lf 1071961176664227982) (lf 66528037642313) (lf 9372026945722454507560) (lf 76969169731596)) (node (lf 4094124085) (lf 139654554370230) (lf 9150512912042392404040) (lf 108857154650132))) (node (node (node (lf 112709673787525) (lf 135247849619506) (lf 112709673787525) (lf 112709673787525)) (lf 61028197523471) (lf 3359035) (lf 141298384551972)) (node (lf 160532187643941) (lf 16711884953) (lf 3473789) (lf 141303753916498)) (node (lf 7717969971) (lf 1957999) (lf 8855337970971087274030) (lf 78068681179150)) (node (lf 96718788214909369626001440) (lf 114248139087094465260372026) (lf 9371927887421373104206) (lf 84667898609690))) (node (node (node (lf 927837191354318991) (lf 7785300018) (lf 927837191354318991) (lf 927837191354318991)) (lf 7583965261) (lf 3244363) (lf 141298384797734)) (node (lf 97318121824393) (lf 6241869901) (lf 9371864807339775852568) (lf 74772293779464)) (node (lf 135802102669479) (lf 1974385) (lf 9298276001523035996206) (lf 84665750994964)) (node (lf 1630279) (lf 1056889) (lf 141296371269640) (lf 111056177938468))) (node (node (node (lf 5704687637) (lf 137447141425220) (lf 5704687637) (lf 5704687637)) (lf 7718264915) (lf 3228003) (lf 17247535154)) (node (lf 26941189349391) (lf 14967038111) (lf 7527082322370501181480) (lf 1107960283043086344)) (node (lf 16711622809) (lf 68727597867123) (lf 8043681238323460374586) (lf 130849266024468)) (node (lf 118761216090310) (lf 3178761) (lf 1157562552583929868) (lf 91267250405414))))) (node (node (node (node (node (lf 1130628) (lf 6979731498) (lf 1130628) (lf 1130628)) (lf 58829174317131) (lf 3244301) (lf 141296774184974)) (node (node (lf 14362787992) (lf 108859436449862) (lf 14362787992) (lf 14362787992)) (lf 64327135158293) (lf 3211625) (lf 17247928370)) (node (lf 61026049777679) (lf 1827033) (lf 8855337967672552390696) (lf 1071931485487513608)) (node (lf 67623924949019) (lf 66528305913909) (lf 9298086856935755857978) (lf 108856349179924))) (node (node (node (lf 9597722763) (lf 7785300010) (lf 9597722763) (lf 9597722763)) (lf 114912724082829) (lf 3309863) (lf 17247830036)) (node (lf 990895282853224588) (lf 1108007568621101254) (lf 3277175) (lf 1157562556476244038)) (node (lf 7583703057) (lf 1621357445551554600) (lf 9371729710346070769708) (lf 76971317280780)) (node (lf 12685058221) (lf 140754200477912) (lf 8855419050058031251528) (lf 111056177938452))) (node (node (node (lf 7527046280383705464964) (lf 1071965570347876402) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 131405532717255) (lf 3195205) (lf 17247649828)) (node (lf 161631833538599) (lf 67626072629275) (lf 7379454313390888255504) (lf 141304022384744)) (node (lf 64324987412501) (lf 62129856700463) (lf 8043708253324154880046) (lf 747675606824828942)) (node (lf 1548473) (lf 138555311210682) (lf 9150666041026793046100) (lf 3355787300))) (node (node (node (lf 79724190736521) (lf 137447141605426) (lf 79724190736521) (lf 79724190736521)) (lf 16174948559) (lf 3277139) (lf 10804936746)) (node (lf 32438747504683) (lf 14832853197) (lf 7822230220953321111580) (lf 74774575611912)) (node (lf 1107989974287311014) (lf 1153054011731607728) (lf 7822320306140008218676) (lf 108856349065236)) (node (lf 118211393167559) (lf 2105585) (lf 74772293885960) (lf 137447141425188)))) (node (node (node (node (lf 22541666230281) (lf 137447141163050) (lf 22541666230281) (lf 22541666230281)) (lf 120410416455883) (lf 3490065) (lf 141296774578190)) (node (node (lf 14563877001) (lf 1107996566927065162) (lf 14563877001) (lf 14563877001)) (lf 14765719765) (lf 3285391) (lf 141300800766020)) (node (lf 105015105872015) (lf 2105565) (lf 9371864816135868874792) (lf 76971317035020)) (node (lf 138001528610971) (lf 66528440377431) (lf 9371927876426256826426) (lf 130849266090004))) (node (node (node (lf 13624270987) (lf 137447141703722) (lf 13624270987) (lf 13624270987)) (lf 990906280989769868) (lf 3195179) (lf 141297579278362)) (node (lf 270361) (lf 5973385241) (lf 3506553) (lf 141300801110090)) (node (lf 16174686383) (lf 7449960491) (lf 7822230230848925761582) (lf 1107962482066341900)) (node (lf 4228341791) (lf 69827377979499) (lf 9372026963314640552008) (lf 7785299988))) (node (node (node (lf 43433863667727) (lf 111057654333490) (lf 43433863667727) (lf 43433863667727)) (lf 131406606491847) (lf 3342661) (lf 141303753916452)) (node (lf 12215238823) (lf 138003676356811) (lf 7822257235954015617040) (lf 141303753916532)) (node (lf 12617973941) (lf 13503521126143666798638) (lf 9371873826633658515502) (lf 78070828908558)) (node (lf 2105521) (lf 1153060609606779068) (lf 9298276025712291807322) (lf 111055640870948))) (node (node (node (lf 7674638256168252833928) (lf 135247850012722) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16174948553) (lf 3359067) (lf 141300800765994)) (node (lf 1417261) (lf 16980353181) (lf 8043618172535514284062) (lf 1125974681820938248)) (node (lf 8120639541) (lf 7852679219) (lf 9372026952319524274228) (lf 891803990382395412)) (node (lf 1646665) (lf 3318163) (lf 141296639967244) (lf 891803990382493734)))) (node (node (node (node (lf 92918464454789) (lf 909835981346619434) (lf 92918464454789) (lf 92918464454789)) (lf 119860459298954) (lf 3522841) (lf 17247322132)) (node (node (lf 102814874558603) (lf 130849669234770) (lf 102814874558603) (lf 102814874558603)) (lf 14765719765) (lf 3482023) (lf 141303216980036)) (node (lf 1071961176731410598) (lf 9445732885817342951584) (lf 9298140890235679752232) (lf 9224065668171392303116)) (node (lf 137451571470490) (lf 139654621749430) (lf 8855355999663247949896) (lf 5503483924))) (node (node (node (lf 1207006484530069517) (lf 6979878962) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 43435743043599) (lf 3457325) (lf 141297579606042)) (node (lf 1319065) (lf 14564368585) (lf 3277179) (lf 141303216980050)) (node (lf 3691421747) (lf 1974477) (lf 8855274920576303972398) (lf 1071933684510769164)) (node (lf 17114325179) (lf 68727731871803) (lf 9372062994310682837068) (lf 1126030756914511892))) (node (node (node (lf 783713206245908618) (lf 1126010965704917042) (lf 783713206245908618) (lf 783713206245908618)) (lf 8781650092566125297806) (lf 3342663) (lf 141298384584742)) (node (lf 57727112241161) (lf 999920078253801626) (lf 9150539902853831098384) (lf 630578720125583368)) (node (lf 1499191) (lf 139654084812974) (lf 9371900848231422787630) (lf 1125977980355887118)) (node (lf 178125984563269) (lf 140204578824415) (lf 9372081028500401651824) (lf 7785185316))) (node (node (node (lf 417819) (lf 6979993668) (lf 417819) (lf 417819)) (lf 7718215763) (lf 3514795) (lf 17247928362)) (node (lf 12684992653) (lf 17114587355) (lf 7527055300772736909352) (lf 74772294025224)) (node (lf 12416639129) (lf 8255332435) (lf 9298140897932261146678) (lf 4563746836)) (node (lf 57729259970569) (lf 3482023) (lf 141296640262156) (lf 1125991174495420454)))) (node (node (node (node (lf 92919001391241) (lf 1071967769371164714) (lf 92919001391241) (lf 92919001391241)) (lf 51132458688581) (lf 3309861) (lf 17247387668)) (node (node (lf 981886983952621706) (lf 1126035154961088594) (lf 981886983952621706) (lf 981886983952621706)) (lf 16577667287) (lf 3309941) (lf 1157536168196784198)) (node (lf 7583703087) (lf 66528037642281) (lf 9372062974519473537064) (lf 76971317215244)) (node (lf 4094074925) (lf 66528440393833) (lf 9298086864632337252424) (lf 1071965570347876372))) (node (node (node (lf 95118293082253) (lf 137447141310514) (lf 95118293082253) (lf 95118293082253)) (lf 114912858300615) (lf 3350935) (lf 17247322148)) (node (lf 160532187676709) (lf 1794139) (lf 3383707) (lf 141304022384722)) (node (lf 7718002739) (lf 62129856929871) (lf 9150485876150976970798) (lf 78070828662798)) (node (lf 1564861) (lf 140204713140443) (lf 9150666037728258162766) (lf 84667898675226))) (node (node (node (lf 927837191354310794) (lf 135247849734194) (lf 927837191354310794) (lf 927837191354310794)) (lf 5436448785) (lf 3293515) (lf 1157533967026012198)) (node (lf 101716168335497) (lf 6241820749) (lf 9372080980121890029592) (lf 74774575480840)) (node (lf 16577405111) (lf 13577380161132323012656) (lf 9372062977818008420398) (lf 84667898478612)) (node (lf 1468220762757857351) (lf 1056881) (lf 1157516372826439688) (lf 6979993636))) (node (node (node (lf 46732801155093) (lf 909835981883523142) (lf 46732801155093) (lf 46732801155093)) (lf 12470512453668972429395) (lf 3260771) (lf 141300800766002)) (node (lf 25841409253391) (lf 14966972575) (lf 8043618178033072422952) (lf 74772294172680)) (node (lf 1531963) (lf 66528306159669) (lf 9298059835337991585850) (lf 7784972308)) (node (lf 114362699792520) (lf 3211529) (lf 141296773922830) (lf 4563812394))))) (node (node (node (node (node (lf 9463472261) (lf 130849266090026) (lf 9463472261) (lf 9463472261)) (lf 1486246156383649867) (lf 3293455) (lf 1157533965415399438)) (node (node (lf 14362787998) (lf 9224480031222948347974) (lf 14362787998) (lf 14362787998)) (lf 64327403610181) (lf 3309929) (lf 141303753916466)) (node (lf 97318524477583) (lf 2105567) (lf 9298059825442386935848) (lf 1107960283043348488)) (node (lf 67623924883483) (lf 68727329169461) (lf 9371873833230728282170) (lf 111055640870932))) (node (node (node (lf 10403029131) (lf 135247849734186) (lf 10403029131) (lf 10403029131)) (lf 14832738507) (lf 3326247) (lf 141303216979988)) (node (lf 10671579279) (lf 5973401685) (lf 3408249) (lf 141300800831562)) (node (lf 11879702701) (lf 1621361843598065704) (lf 7527109346167288709164) (lf 76972793675788)) (node (lf 12684992669) (lf 140754200232120) (lf 9298140907827865796680) (lf 1126010965704917012))) (node (node (node (lf 7527046286980976582794) (lf 108859436351538) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 113813078204559) (lf 3227973) (lf 17247830052)) (node (lf 100617059377319) (lf 104576584825608357357961242) (lf 7527028265980833103888) (lf 141303217029230)) (node (lf 64324987297813) (lf 69826438324303) (lf 8855364992568851546158) (lf 78068681359374)) (node (lf 1548465) (lf 14020102025499227619388) (lf 9372062998708729348180) (lf 5503270948))) (node (node (node (lf 97316511015053) (lf 130849669234738) (lf 97316511015053) (lf 97316511015053)) (lf 14027448465) (lf 3293523) (lf 17247387690)) (node (lf 1342130966160048171) (lf 16980353243) (lf 9371864809538799108124) (lf 747672310437429256)) (node (lf 8120639543) (lf 7986913395) (lf 8855355988668131672116) (lf 5503221780)) (node (lf 13826064583) (lf 3187075) (lf 74775448403976) (lf 91262820892710)))) (node (node (node (node (lf 1188989886728896521) (lf 5503483946) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 120410282221707) (lf 3424537) (lf 141297579147284)) (node (node (lf 972878685320454280) (lf 9224444004624952574026) (lf 972878685320454280) (lf 972878685320454280)) (lf 14765719765) (lf 3342703) (lf 5503483937)) (node (lf 131404458746023) (lf 1777873) (lf 8855364989270316662824) (lf 1125976880844013580)) (node (lf 104466222637210) (lf 13798732086666477846582) (lf 9298239979323086733370) (lf 7785037844))) (node (node (node (lf 13624369291) (lf 108856349327410) (lf 13624369291) (lf 13624369291)) (lf 1695823) (lf 3244331) (lf 141297579343898)) (node (lf 270353) (lf 8120901657) (lf 3187075) (lf 1157560357721391178)) (node (lf 11879653521) (lf 8255266891) (lf 9150395804158429397038) (lf 1125976880844259340)) (node (lf 4228309039) (lf 69827377979483) (lf 9372062992111659581512) (lf 137447141425172))) (node (node (node (lf 1216014783430656015) (lf 1071967769371164722) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 131405532684431) (lf 3162439) (lf 137449758998564)) (node (lf 1384489) (lf 122610245001371) (lf 7822338300747308433424) (lf 141304022384756)) (node (lf 1507509) (lf 13503584176538449985582) (lf 8855392014166615818286) (lf 78072305303566)) (node (lf 2105505) (lf 2089087) (lf 9372063002007264231514) (lf 5503336484))) (node (node (node (lf 221205) (lf 137447141703730) (lf 221205) (lf 221205)) (lf 14027399313) (lf 3318163) (lf 17247649834)) (node (lf 24741897609229) (lf 6376087639) (lf 8855364983772758523934) (lf 74771354501128)) (node (lf 8120639529) (lf 8255365235) (lf 9372080995515052818484) (lf 91264968343572)) (node (lf 57729259987013) (lf 3350935) (lf 1157533965281181708) (lf 909818389160411174)))) (node (node (node (node (lf 110510650499205) (lf 108857154650154) (lf 110510650499205) (lf 110510650499205)) (lf 119860593516682) (lf 3178789) (lf 3355713556)) (node (node (lf 120409073901723) (lf 1126030756914511954) (lf 120409073901723) (lf 120409073901723)) (lf 1761367) (lf 3506545) (lf 7785185313)) (node (lf 1071953480082833550) (lf 942187) (lf 9371927866530652176424) (lf 76971317166092)) (node (lf 137451705688218) (lf 1144050661371592886) (lf 9371864833728054919240) (lf 137447141310484))) (node (node (node (lf 86321394720901) (lf 130849266237490) (lf 86321394720901) (lf 86321394720901)) (lf 52232104534031) (lf 3473717) (lf 1157555956453589018)) (node (lf 1319057) (lf 16711885001) (lf 3391869) (lf 7785300001)) (node (lf 3959857203) (lf 1974445) (lf 9371783754641110941742) (lf 76973599244300)) (node (lf 12819226783) (lf 69827243630651) (lf 9372081008709192351820) (lf 84667898560538))) (node (node (node (lf 927828394321764490) (lf 6979993650) (lf 927828394321764490) (lf 927828394321764490)) (lf 8781650092566125265038) (lf 3162443) (lf 91262820859937)) (node (lf 57727112224777) (lf 1126021967399051418) (lf 7822122132363240767512) (lf 74769206771720)) (node (lf 65424633258023) (lf 131957436039342) (lf 9371927869829187059758) (lf 1071934784022396942)) (node (lf 178126521434181) (lf 9445881521099733975230) (lf 9372081032898448162936) (lf 108857154650148))) (node (node (node (lf 679963) (lf 7785300036) (lf 679963) (lf 679963)) (lf 6107619411) (lf 3162467) (lf 141303753916458)) (node (lf 103365905588364) (lf 14967038159) (lf 8855220874082240544808) (lf 1071931485487251464)) (node (lf 12416524441) (lf 8255332403) (lf 9372062982216054931510) (lf 111055640805396)) (node (lf 114912455614601) (lf 3514795) (lf 1157555955514064908) (lf 91264968589350)))) (node (node (node (node (lf 110512261177481) (lf 1126010965704917034) (lf 110512261177481) (lf 110512261177481)) (lf 42336231399437) (lf 3326245) (lf 4563673108)) (node (lf 103914386186381) (lf 14967038151) (lf 3342709) (lf 141300532576326)) (node (lf 3288702993) (lf 62129453998121) (lf 9372080988917983051816) (lf 76970377756684)) (node (lf 8389107765) (lf 66528306077753) (lf 9371873840927309676616) (lf 108859436351508))) (node (node (node (lf 95118293049477) (lf 909835981346619442) (lf 95118293049477) (lf 95118293049477)) (lf 114912858300559) (lf 3375425) (lf 10805084196)) (node (lf 1368103) (lf 67626072694859) (lf 7822122127965194256400) (lf 141303216980072)) (node (lf 1482805) (lf 62129856929839) (lf 9371846805035894243374) (lf 78073110364174)) (node (lf 1564857) (lf 140204578660539) (lf 9298239990318203011150) (lf 1071941381092163610))) (node (node (node (lf 9346855575561) (lf 137447141425202) (lf 9346855575561) (lf 9346855575561)) (lf 7583965201) (lf 3342667) (lf 141298385092646)) (node (lf 828759099802173576) (lf 8389369933) (lf 6641584557038233780252) (lf 1125974681820758024)) (node (lf 12819292327) (lf 13577380161131920359472) (lf 9372080992216517935150) (lf 2818867220)) (node (lf 179225630408775) (lf 2105599) (lf 141296371318792) (lf 130849266352164))) (node (node (node (lf 14429905055) (lf 9224281872839343685702) (lf 14429905055) (lf 14429905055)) (lf 51132995625029) (lf 3309923) (lf 10805198898)) (node (lf 61026049810471) (lf 729169) (lf 9297996775047603634216) (lf 891787498513547272)) (node (lf 67624193450027) (lf 64329148440629) (lf 9371846811632964010042) (lf 135247849406484)) (node (lf 118760746303624) (lf 3293449) (lf 1157516373229092878) (lf 108856349179946))))) (node (node (node (node (node (lf 9396355205) (lf 7785037866) (lf 9396355205) (lf 9396355205)) (lf 1486246157188956235) (lf 3408145) (lf 141296774479886)) (node (node (lf 1253401) (lf 1071967769371230282) (lf 1253401) (lf 1253401)) (lf 64327135043605) (lf 3211631) (lf 141304022384690)) (node (lf 131403519221927) (lf 1810649) (lf 9371846801737359360040) (lf 1125974681821265928)) (node (lf 94905178124558541550665754) (lf 13724918087124272185396) (lf 8855419042361449857082) (lf 5503336468))) (node (node (node (lf 13624254603) (lf 137447141425194) (lf 13624254603) (lf 13624254603)) (lf 121509793849485) (lf 3522857) (lf 7784898580)) (node (lf 8191210140627843104910) (lf 8120901719) (lf 3424633) (lf 141300801011786)) (node (lf 11879702697) (lf 8255299691) (lf 8855364991469339918380) (lf 1071933684510507020)) (node (lf 16980091037) (lf 2056315) (lf 9371927884122838220872) (lf 6979993620))) (node (node (node (lf 7527046286980976582788) (lf 1126008766681628722) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 122609439694991) (lf 3260741) (lf 141303216980004)) (node (lf 11678318759) (lf 138003542139083) (lf 7822176171160722800656) (lf 1157560360137310318)) (node (lf 93091568025198314593337364) (lf 69826438324271) (lf 9150512897748741242926) (lf 891790796242960398)) (node (lf 2105533) (lf 14020102025498824769596) (lf 9372081013107238862932) (lf 4563812388))) (node (node (node (lf 7674638256168252850316) (lf 1108016358136594482) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 14027432137) (lf 3490133) (lf 17247535146)) (node (lf 1342130966965354539) (lf 14832853149) (lf 7600842271570151194654) (lf 74770146476040)) (node (lf 3825639465) (lf 8255348851) (lf 9150503893848021368884) (lf 7784923156)) (node (lf 14362935495) (lf 3219847) (lf 141296371826696) (lf 91264968376358)))) (node (node (node (node (lf 1188989886728962057) (lf 7785185322) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 119860593524939) (lf 3473689) (lf 17247272980)) (node (node (lf 1269787) (lf 130849266532434) (lf 1269787) (lf 1269787)) (lf 1769685) (lf 3441009) (lf 17247649860)) (node (lf 131403384938639) (lf 2105561) (lf 9150512894450206359592) (lf 693631311784656908)) (node (lf 137451705696443) (lf 13798732086116386258998) (lf 9298276008120105762874) (lf 135247849472020))) (node (node (node (lf 1155085) (lf 111055641018418) (lf 1155085) (lf 1155085)) (lf 44535523139599) (lf 3309867) (lf 141297579491354)) (node (lf 1319071) (lf 14564384969) (lf 3219847) (lf 1157562556744679498)) (node (lf 16174686377) (lf 8255266859) (lf 7600896323561772761134) (lf 909804096046317580)) (node (lf 12819325111) (lf 69827377979451) (lf 9372081006510169096264) (lf 7785480212))) (node (node (node (lf 113811198713999) (lf 111058459639858) (lf 113811198713999) (lf 113811198713999)) (lf 8781650092566125297862) (lf 3211591) (lf 141304022384676)) (node (lf 22542605918217) (lf 138003407790235) (lf 9371864802941729341456) (lf 1157562559697469558)) (node (lf 1540277) (lf 132507191861423) (lf 9150539919346505515054) (lf 1071934784022134798)) (node (lf 9445588753034933305504) (lf 69827243729007) (lf 9298276037806919712880) (lf 7785037860))) (node (node (node (lf 417813) (lf 1126035154961088562) (lf 417813) (lf 417813)) (lf 16174948497) (lf 3375457) (lf 17247830058)) (node (lf 11068316686594672508940) (lf 14967070935) (lf 9371873817837565493278) (lf 891787497708077064)) (node (lf 8120639513) (lf 7986896979) (lf 8043618185729653817398) (lf 1071947978161569812)) (node (lf 40136939708425) (lf 3416479) (lf 88520081948684) (lf 91264968441894)))) (node (node (node (node (lf 92919001325701) (lf 1126008766681628714) (lf 92919001325701) (lf 92919001325701)) (lf 1679437) (lf 3195173) (lf 10804936724)) (node (node (lf 837756402579759242) (lf 135247850012754) (lf 837756402579759242) (lf 837756402579759242)) (lf 65426781003847) (lf 3539313) (lf 17247928388)) (node (lf 1071961176731410574) (lf 23757471850) (lf 9298239969427482083368) (lf 747674507313201164)) (node (lf 1548349) (lf 136356019486902) (lf 8855365006862502707272) (lf 909835981346619412))) (node (node (node (lf 95117487743109) (lf 7785185330) (lf 95117487743109) (lf 95117487743109)) (lf 61028197556239) (lf 3506485) (lf 1157562553523453978)) (node (lf 160531650773029) (lf 14564270233) (lf 3416479) (lf 17247928402)) (node (lf 7717953587) (lf 138554572898476) (lf 7600959373956556062766) (lf 1125976880844521484)) (node (lf 17114325167) (lf 69827243499579) (lf 9298140911126400680014) (lf 84665751126042))) (node (node (node (lf 927837190414786698) (lf 130849266352178) (lf 927837190414786698) (lf 927837190414786698)) (lf 1712209) (lf 3195211) (lf 91268122558502)) (node (lf 89464347826477860678582280) (lf 9224371956933029609626) (lf 7822338305145354944536) (lf 74770146295816)) (node (lf 12416639143) (lf 139654017433774) (lf 9150666020136072118318) (lf 78073110872078)) (node (lf 178126521466949) (lf 2105473) (lf 17247928353) (lf 108859436351524))) (node (node (node (lf 679987) (lf 135247849734212) (lf 679987) (lf 679987)) (lf 7718232147) (lf 3195235) (lf 141304022384682)) (node (lf 1433647) (lf 17114587351) (lf 9150368779262130241576) (lf 74774575726600)) (node (lf 16711622825) (lf 7718199347) (lf 9372080996614564446262) (lf 5503270932)) (node (lf 119310502125705) (lf 3547567) (lf 141296640360460) (lf 909818389697478694)))) (node (node (node (node (lf 110512261243017) (lf 6979993642) (lf 110512261243017) (lf 110512261243017)) (lf 12249052440094493458444) (lf 3162407) (lf 5503197204)) (node (lf 990879889489084556) (lf 16577716439) (lf 3211639) (lf 1157555959406379078)) (node (lf 7583703085) (lf 66527500509225) (lf 7600842279266732589100) (lf 891789696731332620)) (node (lf 8389107741) (lf 113643749955258445950812216) (lf 8855392028460266979400) (lf 1107994367903711252))) (node (node (node (lf 112710479093893) (lf 108857154650162) (lf 112710479093893) (lf 112710479093893)) (lf 131405666967751) (lf 3473729) (lf 17247535140)) (node (lf 161631296618535) (lf 50033349713947) (lf 7822131135164449013776) (lf 17247928424)) (node (lf 29140480991253) (lf 69826572574799) (lf 8855355985369596788782) (lf 1125977980355641358)) (node (lf 1564849) (lf 139654890217690) (lf 9372062995410194464846) (lf 1125984577425915930))) (node (node (node (lf 82209907429036952849072140) (lf 130849266532402) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 14027448525) (lf 3391821) (lf 1157555957258895398)) (node (lf 101166882300070) (lf 8389369885) (lf 7822176177757792567324) (lf 693629114908885000)) (node (lf 135802505322663) (lf 16175194321) (lf 9371765743541136310324) (lf 3355738132)) (node (lf 179226167279687) (lf 2105597) (lf 141296371531784) (lf 7785300004))) (node (node (node (lf 12215107736) (lf 108858631143494) (lf 12215107736) (lf 12215107736)) (lf 64327135158341) (lf 3342691) (lf 17247649842)) (node (lf 34637770743823) (lf 106390194915959185433296928) (lf 9371783751342576058408) (lf 909801897023062024)) (node (lf 32439015923739) (lf 68727597867093) (lf 9371864826031473524794) (lf 137447141097492)) (node (lf 118761216090248) (lf 3326217) (lf 141296773971982) (lf 111055640870954))))))
set_option maxRecDepth 524288 in
private def p14180 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x22c2270c3e307c20f7c27043d787c20f740a483d709da0c742d6450b86360c7429d44f58aae13d418f8538876b029404243b187620ed40a8447b88f60c5a283c6870a0301dc35d44ff86620f7c1ee854b0a920ebc1d6889e89df143428783190a0113b61f083dd07ae146a275c3e307c2151c2a283190a6d139e052805a890f12bc24340c39196030a23fc47f062d11de23b831689cb0a540f044e18b9e145c18f85a889b70db41ba868489b30f7c2af856f075a15c21dbc3b707660542267c1cd0b720ebc2db44c9842e081a0e6c3df07ba16042c283ad0b050646290833f0a3d024629284e100621322025c1cb0092070408b820106160c140e3819105ae0244025852f0b02040426d404b84020c2c18282d7039a012446a823709b613ac025853081230804185830505ae073402488d507be0f7426c8101046e133c2a585490a860ebc048434983da074a1a1c3490686052226dc63505861b2226cc635030a1b22267c3e307ba13bc276834109cd12e60388612896b0c5c45981dc83fb14dc2ce83410b2d07ee0fd830d03f9099e13382e30625046e08d835a814702c40514495828205143c1440d82de0ab417f840d011111ce35e80fd0cb900f601e81d4852703d4115833682a312d41ef83dd07c217540a4830f0616072c0e481c702a211cc2b6831b0a3a038400f84950526136c03d85c6896b0f7c1ee83e10baa05242d7831908e71afc32283df07ba07240e38472892b0f7c1ee81c9038e18a40a8860f0ada050430d44738c4605440a2856c88171254239840a86bb048c12e805e83070d7425a8183030a199225ac67702fe1a1a048c0910c6d0d763158637030218b20b6c31b02da17041ae44ab82920f841ee8591063613fa1fac3e307ba0d420a4c3e307ba0f7c2e983e10ba207240e3814911ca15aa1e2c0ab09560fd41e2446787ea119a254c1010cbd129e24f84a503da227432e44a58cb619a407e869e893f199c34980fd0cb111c60158002884f0f8c1ee810f06a50fbe34e86a704621af21e3c3c7084e1a240f8869087af0f8c1ee83d706320fba1ebc3e307ba0f5c2d5440d881a12a42384491895e127a208c3e107ba1042247c3e107ba0e4a208c2a107210f1e21381f3078d1026013800287e701dc34743ef863e14621ebc31b0a0d0f1e0f7869c878b104404443a18d0601dc35b42fd83a60b7e2ba80b8833f0724070800500050676459831682fb22dc08b416b862207340e5801d00d5024e18b88c1040900ee01d83df07c6178419b406183a600f62ba80b6807700f41ef83e307ba0f842d985b50b620f5c18581cd038e00bc01d8009033e177c2b4819d02d619cc35f85d706320c6c2ca850b003a133c091825d00c2101c20483ef07e612d421f83c7078a06e416f817d09ca0284049857e833f0f841ee85b307be067c2da403b87c20f742d983df0b6a00ec0cfc3810bbe15a201dc3dd03960724070850b07be0f8c19b83e107ba16cc2da85b107ae05b4090831b074200ec27282df033e12941e382fd09720d741f8c3f309210e861f083dd0b660f8c2d8831b024205b41eb830f039a0724267825d06ba123c1f884a707420ab404684d8807b0f7c1f1833707ba07240e385e111ea001401e81510ad123d61f083dd0b660f8c2d8831911b6165201ec3e107ba16cc0b583df0b6a0e041eb830f039a07242f0803d09ca023425282ad09b117860e581c701e9177e0e481c702a1109e2f085df03da179a1fbc3f7084d23ce016800291e30754477c681089923b616186a4919b048c12e835c894b067c16f83a1078e129425b84b48aef10c40604575883611262368448883b107446681d68abf0f741f0857507be15dc0e481c70abd104e1fb841291d71b3433981810d05157e0a8855f11cb0e0432488e50c5123a60e98441862e1104473c4ad08e9239609f868291c700a404d48e1831e026a46fc0a501312376012800291b70c44187800503fd0fe625683f891b300a400148d7828a02ea46ac1c1060a029a049c09300050ace05881a1035e073a146c2b3051917a62f485eb039d22a618b88a901c918f631f863d039d1936326864f039d198e3328663039d19463288653039d06360d7818c8c23184430981ce88430c5c21080be87330f441cc4439897610e22e0c1b90922124c21f45bd87c60f7c1ee85c1068216f22ffc0fd020617fa228c46d08a1234e07d80e891a302fc467c0b90863230c20f43ed87da10c2466c3ed0895227e104889f01d110961f68424919710940f083ed08a50fa61f4831688b3128422c48c987da1072463c8c308511196236846488c7122c23148c581fa0392210c421095e11da306c60d0c5a01b430d48c3895a10521f5c3eb040d2306453845888f3018c011805687d311f422d820887cb115422c83e507d2105422084790172075c1be8316917322e40e9489f885e116e236845a87d7116c18b83eb08f90f9e07e83e7113d22fe11888bd8412078422bc44f08ad22ee0eb88b988aa1a06256844082ab1b1c0aa868087cf10ac1f38421017d22de0118002916b0c5c0f088b388ee113e257844e91630c5c45480e8885b128421648af87d222b623c831691570c5c454c42d114f128423c48a58856228e2578420914322841bb83690d05228635b836b0cfd227e07e832b01d1227633780fd0d79183603780730c19) (q (ReplayFast.packedGroup 6 0xa4c10b833701d60ecc0ea827f0d650ece1ef83dd088a1124216831701ce0d9c0bd83c10d910a4e19883df07ba074c222844908b20c5c059836705760efc364406187c60f7c188830b0396071c1494049843e0f8c1ef81cb038e012412a80f5066e085c16e86bd0c8e01841c5c0d1019a031c32f42dd838e072c07a830f062207e41f183dd03b613bc18e835d01da064616e81910a450d760e581c9038e0704322863d03da190218ec1cb0392071c0e085f30bda07b42f442dd86860f8c1ee8527068214a2030c6710d261a7c35e86470bea03b40f6806084ab009c114821083fb13c41a1831c83b70f8c1ee81fd068614e419f853c833f22b418b842d0892039433384ef03a501261828311043e095411683e307be0f740e581c700920b74066835d033e03d419b820b077e076c2f686410cd21a841c586a283b7076c361866f0be619141c586be86a703b423a41db839607240e381c106a60ecc0ed85e88767076c33386970d320e2e19580ed06ce11d21a9c1cb0392071c0e081db0c79067e015819e83b707b41f083dd03a6110c227847d03b60c9414a839107660e6c1c583530ce50ece0e9844b119219d432586cb06a60dec05c435d87c20f74349869f0d7a1b140f681d30886113c23e81db064a0a541cd83910d8d0b76024821f045a031c16e848d06ba127c337869d08e60ecc279449f861e0c440fc83e309e20f5c25383410a050b76024821f045a0b74246c6930d3e1af4203c1ed080d117e47781dc85bb0c14188821f04aa0c3c0fc82dd0092031c116835d08be19bc34e847307650b7610f83e307be072c0e3833705ba03d21d9c66f065608b41ef83dd04160efc06186c30d820f3c1a6855d0aaa12341d983ed01d1117e187831103f2087c27884a7093e1294203c55f03b90d76063830f062207e402483e307be0f7432c865d0cb613c41eb81ed0a420d0410585a309c20eb42984353865623a2024c3050622087c12a802b07c60f7c18781cb038e085c19b80f503f201240cf82dd86ba031c20382dd06a5101e31c86450c8e18ec07e84f086bb018c06383530bb218e4069864486a70d4c2f380d10bb50d4e06780d50cb9087e1f183dd06a501261f183df042e0cdc0e581c7040200ac07a819f009200dc0014049805e0c3c18881f90092087c1e382dd800a00820cfc1cb033d087e1f183df0a061414261825905ba0d7410f845f080d014602885e0822b045408b8127019117860da80a68bbf1804301831286430e6c19045d7825201aa14bc29703c1175611882048ba71fac037876a8ba31e64037883e8b9f17c42f781ce8b9b01bc3d345c987360c922e3c0770b8301c43c145bf8f7a01b43d445bd81d6039a2ddc29703bd16e613181e4808f07ac14a81e6808b011c00080448b6f01bc38545b5852a077a1edc1eb07b516ce0f581e4813b027404b45b180e21e02202c405085d16be06780b68b5b040407245ab8462076a2d4c0770b3b01c43b4459780e21c222cac1410175164e06784208b2307b40ef458780e21e2a25dc39b070d12de0528052831706240c581ce87a70f4c1a843db87b60792257c077095b01c43af44a181aa02da24cc10f018d124e06580c901ee03340728483918e02da240c10f09cd11b61f680b708770394066840d81ee031a1edc22d040905b611981e0824304840b640ab8156103208dc3db02350e7e1ec839e80bf02b402f4089815602221adc3db06b50ffe21d83fe87fb11b41fe4433892610ca22fc4b708bd11ae25d846a88071284201447d895e120a1fdc4af07f511be2568498887f12b4240431788fa0c5a17fc46f05fd06e621f81b8869b0f3c193834c86bb02b41ae458587b62332058c3430b7901ae05a806a80d302d403440a181620282033c0b500cd027e058809e86c70f8c1b140b38662081a046c0b301190e961f083a487470f841d140a7815e029a1eac3dd07a90f2e1ef83ca887b10f40dc4583814a01522c0c24d03d115fe0118063008515d606880c089cf00a427341bf837e15d44378377113515d61b9837510b512261968297057a22f20dfc36f06e20db442e4119862e229c2444115822a06fc08c457383ba15c622784168adf0f7c1ee83be88eb105405b434588ea0c5a0a4c345067605222b6c32907d115ae15d83e886330f841ee81490b7e0c642ce445788ae08222b4c8f103b9157e47781d28a970c9c19686a8899f0f7c1ee83c0839b07341db84ce8a8b01dc33d44cf87be0f742674543814a238a29dc00511b9142e1ef83dd0a1514de13f81d48a630efc33040c387c20f741c9839102a60a54061440588da1012277c6690cde07b4333431d87c613bc18e831f0636165a18ec3e307c216ec18e85988947034c060448b8916128a259c48b096514be167860c89e30f8427844ef87c60f84277450b859e0efa27bc69d0d820a5c35844f59156234a278c4f50a1613dc18c84f0895312a407d81030ce112a625486528a4b113c215452187c600ec1a085928a3f02ec20ac31711ce1052160c2c111da18ca160c2c1057a18c228ac3e107ba05242e6831b0a29136626c83b707be157c26c83af0ae514761f183df029217241d7858683fb0f8c1ee81fc8a3712842444519864e0db41e784b08a2f228c221450f8882075a258c3b9115e12c227ac3e307c213d2286c5bf0a8e0d042dd44ed8656) (ReplayFast.packedGroup 6 0x22b4216851b027a091404a849f091a1b3209ec0490ce600dc324821f0d8a072c0e3825501ea058c2fb4095845a091424f834c80fb0dbc35b40498076087c024807d08221b1a03ec049006e0f7c1ee81c7012a01f419583270cea19dc24783c10a16063204ac03b00921044360407d8076012404a807d082219d204ac36b06d219fa03ec09507e60d14461868102aa147c05b813d02820334187830b051619fc13f807d03aa07ac1eb4155812a00dc1f983e307be072c0e481c7038203ac0768337042e08a40eb827f0b9d012601b803b043e0f841ef83dd06220c3c185830506ca012434986670d220cac1cd84f3048a177c080855b079e11fc34c83ed091901261b28095006e087c1f183df009219c40aa816b08fe232405b80eb01da0cdc11485f482d70f7c1ee832f0d92037629783be80930f841ee830f06160124195866f07360a2c336827f0b8a0d1c2a7404986ca00dc01d834508f610fc245804901ba0e6c27982450526032c0638153019a0e341a0832081bb00dc01d821f0cde04042398607018e091412a84a680930d9404a88ad0a3611fc1f680370396071c024866f01ba095407a85f302c703b40c840dd87be0f74116834d091a1b0a024c365012a22b428d847f07da0e2401b83e307c20f7c1ee839b009213cc2ad834d01ba11e407280eb01da0cdc11485f881bb0f7c1f08559012a00dc1f183dd061e0c2c1df820b05160cdc2a780eb070a147a04ac03b006e087c1ef83dd039607240e381c10c8e18ec19585050c960d9423f88ad07da146c322839b009213cc12285fb020203a41a6817b0782193203ec3e107be1292023c465089209fc025804703a9012e1b4827f04f500de10f8311061e0c2c18281cb039201f40b1816b01ba07fc145803704a60a4c0fe833f09c21a4201bc3dd07be012c1e083bf06160c14169809500c20094029803711b905ae1ee83df00960efc185830505a614ec030416387ba0f7c02583c100c2072c0e481c70196031c070800511ba0632025c04b0a0d052e07e80be81670f8c1ef842d08b208240598343030501f6025821f07be0f7435486710d921a4c1e083bf02f60aec3238331043e055403e80eb0906039a03ec3e307be0cdc10b86c507ca081a025c21f0a96052c35486710d26012c116864702aa058c075807d0c49058e05b841b09d610620aac21f07161af203ec3e307be0cdc10b820508aa1a040eb82870d89012e030821f074e052c33886a902c61824025803b02aa07a4185830505a2009406583a7038e070403e88e082c700ec0aa81e903ca031c0658059006e22dc0b541558296087c0e684a90c120e9c185830502aa139c16b41558296087c1d381c9038e07040c781550a0a058c26c41cd843e052c338821f0d52152c01d84110d8e0db40e683e307be0c5c23f845b07da02cc0c1c18301c90736363836d076e22c20c1c0eb03b500de03083e307be00dc01c833682a311040ea414b8382071c0e481cb0296198c03b866c82970e9c0e381c1031e052c282821f0a961a1435684db030213fc23a414b838e087c0e483cf0a06052c0a883a7038e07040c783e107ba0c44187830b060a0a2c168837f06860734129854303060b042c54503879e0db41d381c70382063c10f854b07ba1aac475850288eb11d42784505882200ea281c53509ff0d0c27844f380920f8c1f083dd0a1913c618b845b08fe0fb41f183df0126082410b83b70b7a0cda275c45b085a08241db80e687030ca42a586ae86ff0dfc1c0854e86ff0dfc1c2852c87e70fcc33c43d787c60f841eb83410b86144418f859e89c31ac413f86be867f0f8c1ee85530a9a0cfc2a044c3854207a223ac3e307ba11d429a44a78056091402b816b03c912962a7855107030e042954293839607240e381c10bfe0a4c328449f8ce6040430544798cee0f3c33a4475867e14ca0aac65f02a60f841ee839302a90ece1988092863311dc23e832480b301f402c42dd8cee19cc1b384b48527040407e85fc83230f8c1ee8190845703f445441db842e0cda024c34307c60f841ee8557067e156a01dc311043e0c14024824f061e07e414981db00761a9c34d81ed0d1500ee149830f062207e410f83050092093c0ed84ef06560f1c1f183e107be00ec10b833701d608ac11883190d22087418e847905ba03942a485470d7e10b41bc88ac86330c3c18881f9043e0c14024824f0526076c1e384eb06320b72115c30f062207e410f83050092093c14981db078e1a7434483b309d6087411b831d08f2181201dc30f062207e410f83050092093c14981db09de0cac1e383df07ba00ec058822b08f20b7423a848d81d205ec1e0447587be0f74217845b01660ea615d83be85bb0c3c18881f9043e0c14024824f0526076c277830b02020ecc2ef81ed0c0d08ae1498311043e0c14024824f05b902c6351869903da1b0a01dc30f062207e410f83050092093c14981db09de0f1c1f1830b01620ea41d984ff046e181423c822b00760cfc29f43b3861e0c440fc821f060a0124127829303b613bc1e38101063218121d4c30f062207e410f83050092093c14981db09de0f1c11881ed09fe0404303831988f20182058c30f062207e40ed84ef06561a24348823109d60c6410280b108b20ea44564293843e1af410f86930d3e07b433880490d520cc41f183df0d8a))) (q (ReplayFast.packedGroup 6 0x112424241fd8056091410841c183fa16e41b1412b825607040fe81e485630924108429385620e8a145c15d0195099e0ff81e684c7098c11bc267046e08e441e4267909a08cc42142638e9e1d1c118874884a70bcc1de83d483070bbc0c14251843a074a10fc2f90bc1082e17480a2841307cc0e9420780ba00320fec26b06c507e615a83a483c7043c06541db908207bc41941cf8542020a0e6c1ef03a5072e0ba807e83070abc0c141c9846e08220e3c28703a90706131834f02560d8a0cfc1ed064607742288484832b0bd40b1419387a20e420c8c44f07f6228c0ef800f01820a5404381530105063615782b70105062e15c83a4804b00940c54183804a099a0bec0250565058e0128312829f00940e7414d832606ec0ca4149829e070c0a6413d8a4a077208cc217022708b410841118892126a06fc2df03a9037615e83ea8187034c05f40b18052160a03ec36d062d0186002857e8093105405c4047843a024a01bc34d06da0462012c0490162030c0128677065a00dc023822d07c60f7c0e581c9038e070431d867300fa11fc04988c9042e0cdc07588d70c21009601280c301ba01241ef83dd06160c1409e8061000a0efc46e82d281bb19bc061c037008e08b4061407d86ce01f2062c0d1017d030e450818280c3199c0f985dc806f009401b81cb03820f1c09e800500c20fd40be4061804a07ac024803706220c140e581c904a2013c03080df004101860248311060a093c21382508097051405c403b81da235a012c03b004a08b4023c3f503ca064400180370396070408b804900460182012c049004a1a9c33786bf03060da4358403b804a19bc02486a7006e03dc18883050d3a011c35f803b049e0944087865d01861b041b281828077009402386bf0d3a0c3c18881f90cde0f841ef83f50b32166c35e83790075011e024822d07ea0fba012c025008e012403b86a4808f009402384cf0a020dd403b804b0cd9011e02481c70382063c03b88a1033e1a92012c1c7038200940c78049039607240e381c10cf6198c450818c804b009401b83e107ba072c0e084cf0d0e011c06e8113018a0e4a06ec025099e1a1c0238049006e0f841ee830b060a0fd40a48111018a0b4433f83950cf60af40f180dc82930fd42678687008e012401b8311060a072c0e48251021e037a023c4cf00920c2c18282d1008d00960a48163004a12e40e686cb06d206320e6c36f031902ce06880b7086202fa012c0b307ea08b40b180250d9e0dbc0a48677030700dc07b83e307be0cc423f809307da060a059c163004a1b3c1b7830b00920c141688149006e03dc0e581c10d920e0433b811708fe22b41f680b301d20afc0bd85430c6d058e01286bb0292058c0cfc66d031b00dc07b83df07ba0cc4456842d0919058e35c83710cfd052602480b18d4a01242a2402582920094058404782c60632012c30f062207e401b819100060cbc02480f707c60f740e581c1027a008c012811706a208b426d82c1008e10bc074818509e218c2023c45b04121aac34580470d49044601b83e307ba072c0e08113022209341a841918092236c030418d89560edc28a416387c60f841ef8163076e0eb42c6858f063613f20b1c3df0a3a058c18d8513075e13ea0b1c3e107be172c1d78588829319d4339836d009219ac19683e307ba05241e7867106a208b4024866b065a22b422c8209057a19b20a4c39b006e0f8c1ee81cb038211ec18b84770916114423e838d064a054c066814906a208b40648111049a07743344149839607040648112827b012403040b1874e01241858305038e070416880b1031e0372058c3a7038e07040c783b707be0f7405840dd87be0f742bc85a7075e1692058c57d075a15ea025c32f062e11fc22d83ed065e00dc07b83e307be039407480eb076e132419b4049827a037402580b100920fd40c8818d02921b22058c4ef065e02c2024c13d038e070406e818f00960c3c18881f907be0f7402483b10afa0eac2bd4049845a04f406e81630d0e1a8c0ee844d11861a0402483a107c60f7c19b80eb0b2a193a0c6c13d009603740c880b103190646193832f0ce1063609e804b062a0374351867700761b22025c18d01ba0e8409e816300960c3c18881f901621a1c1b5819107361b3c18b84510d460f841ee85b5072106461f0830f06160a2c35d827f0b4103761ef83dd01b9012e1ef83dd0d861ac41b4847b08c606441d4804a83230f841ee8295072213da0c6c3a106ce058c09e803701ee0f8c1ef818d066e085c1148191068a1a040e9831d06ba03b40cf419189de23a20c6c3a106ce0e9c09e80370396071c07a8255045a063433484ef05b9063607580f7115105ae0f684b482c70e8401b80f707c60f7c0e581c70cce063419b80eb01ea009c109816302d61a641b388a882c7199c19781630d31063631f813d0cce0e8401b80f7042e08a42f580ed031a05ac34c418d8cce0d9c197819e827b04f41f9416b8ade058e167862f00ea1a3a09ec3a1006e04f407b81cb0382045c015824504aa07940f48211042a07ac14a82170576074c2228447085a118c02581cb0392071c0e086b30c86173c33680ed02ab0cac072413d87c60f741218350812b11440ee407d86ea1a0a024c21703a500ee19584b4806f0f7c1ee821f007600dc02486c50ce60cac20886cb00fa) (q (ReplayFast.packedGroup 6 0x44e199846f005a01bc03b81ed08ea106c24183b7054e044a241c063042a08b410b840688f3085c10a42a78eca0a9c36c853b0e1602ec076877688eb114422481dd023304640e9440f83da103a089c477077a113c0894473912605043ee446f80de01dc3d581410ec9103e0f986fc87e302e41538414867701bc03b87a2854f03540f880b9082e113c1fd847d03be0774007800d06460c94153816f01120cec12983d587e2103a199c06f00ee1e4a06bc0d70b0906ee0dd81c5022d06de0db83d48497090c107822504420ccc0f481e50496119e1578162886b0da41bb86f68827104c04440018002236206ec37301b90ee61b9843481d30ee407483cd01ee0d5a22fc6d700e21bca22ec6ed03da1bba0edc1db08af07c40f9882c80bf03ec07e805e888f12b43e6430b86161f443ef82870ec9110613f885c87bf05143b843bf87be2034141877285d70efc40742b5856a04fc0a28860856b1ebc0a0878883cf0a0442c41a7834e1cb40bf8712834f06140c0870e8103029404040db81da02ea00cc1610542079c06480030032099c15a839681b3036406d814e81430bac0d380a0828710dc37086e302861b5221bc4370dee051436b4437828204fc36d4435857a0fa2219c0770ffd0b6e3df81810f7502d6130826b0169065616d819482cb0b6c0b241fd85b607f20e5c2db03950be616d82f8804b0b6c012416385b6058a0a7c2db029d0c6e015831a883b02941da8173810205cc04642b180560ac21e9c17b0a310e0e22e818a867b033c05c42db85b619f4038861685b701dc037862085530cc4072426f865616b2059c0fb0165096646b82870839067e07d80be82cb049c06581b5029d049e06481270195051e06c8105018d019e1378066823f047c346861f050e1ad208fc11f0c3a0a0c34a411f84fe0a04313411b81a207b4203819f03ba15a412c844d08a6113c16d88c3087e109405c8325018202fc0cd816505520e0c0998079028e10d421b83f108ce046c144833d04e611da077c11f08660fc407780fd02350436086828a8263033c46840678262019a160c3f9019e0b04007424b84960f4a21dc299011a01fa101c1ed04050f7e13f83de820703ec081880483fb00b40fe43b786ee0eea10ac02d0429018e01683b6804300140318020886307cc06a8206884f090c0f440af805609140574411848a07a2190c32b0641042e0af810b0195102e205887d0662205a205c32f065a204a1fbc331065220121fac3310fed0fce19483311041060e193818284830904413832710410906197832b112908ee40e8327103507f611d824102c608941648212815f079405781e8830711ec2458310815f02bc122818303f90fbe1b887e087cb216c1b2885887c7050c3eb43e1854216020abc2a1072d010e0ab8042878f03b410e83af083610bc1e343df850e1dda1eec0bb07b7106c1d7c44908b60f6c0e94389859e0c3a169c329062d085616782128397085416582c70395016606880fd05a500762c0824d021e078c24c801d075e016200ec581049a043c0f1849900b200740f24215842a0e2410941f783ee079a0b6c23308ae05b21ecc22d00b50f5e11684e48797034417442d385a603121dec3bd06890efe14083be878f10ec17440d781ae0fdc24b43c1828204fc3bd43bf84fe1dea1dec68106910eee1b5837511310ede1678214839b07bc0e64113842e044c0ee43b183da114c22581dd02320d220b8c0cb02e2031a1d7c12d07550eb61bb836910c1073622f81cc8757031c065817101c10d3606a834c87530ddc1b78838874b07bc0ee403d84fe00f21d1c36906ee1f3a1d0c36906ee1d421cfc1ef038d0e56464804a87270c04184824e8723034406a86e4871b0cc41a2438b83d608b40f2438780be0c8a0e5c0270396058c11d82108223075c0888386871309040e542df83e60b7a1afc44106850b7e06a80de847f07b41978150844f08fc1af835107760cda111c32b08fd072e1118226832b085416f8194834b055c0e580c88087036c064404180820694021438582c20322094c12900d10d3e1a7873d027e1d421c0c74906621d1218fc8c30d0211bc05c81d5063e0e1a0bbc16107a20e640648393053605dc1d2437f87360f3c1c6437983de0752043c087001d0d8e0ea88ef0b750d760f685c886b703dc05f434f8282051439c42f98486084417c821485230a840f3428f85220c1c147434d81720e0c192434b83da05421a3c24309850cfe0388738844f089c0b1418383060852189c24304a90ade19f833682430f64090425d86ca12ea055c3d90155017e091805e84a709741894205855a0ada0c5c331040902be01580ae82f305e40c541b38366094a1a1c1f303a9017e12e805f08160c4a188c36d06210d060b080ca867f0b941e5432181da147a115c32b04550c76260803109b900de19380368637092410a431382460d6a188c3cf071d0c3e013822904250c2e185876705021f4a185c27f05061d82174c0ed016d099e1748266860b0404195834a85f307a40c181e485e705840f142e983ce09840f442df8426097c10a40018002237a16ec32b062d080e0e9820303b90b5e00288b6816b0f441a840af816a02bc122805485a710c405b42c18d02230c0ea807b01710afe0b980c8856707cc1cd81d505660c9215cc3290ba90ade0b7839e8567) (ReplayFast.packedGroup 6 0xcac07681430175068e0da883e832f01cc41f40b381da02ca0cac2310ad9038636f80e10e81064e198831708a20d1421f83f901aa07c4006825306a607741c340e185ae1c4204ac0ed045501461a081610986025417d80508183035420d848501c20b8a05fc8a3089e0f4406080bf02a603dc1cc83d706ad05ce20a834882c7230c19e415b84e6075208ec2a1052204740c9815b03f1057e0a0804882b308c4203412582be04920a6c2310911050e46388c4824b099c3dd408781060334043412183de055a08fc0cd070903d61a18517018503861bd8324816b1fc4037876e81530bbc23340a780de1d7204fc0710f1d011e1188046813b06041ba83b8812b0a84042406b847a091a01cc1730109004e09682690072004c0354091805a024401681fd04210246112822102b20652046c2f9005a0d8c005406d86ee0dfa005c2430016079421382af041e0a74018406780e6009e036878680170be4013802d041a109c177800b05aa0b9c184824303ca0abc0ff809f012a0d1c046836100ce03d41048091021a036406380a70699024604e814d0122207c1758823104a1ddc12e87e6813f002c17c802d084e0bbc16a82e505ce027c0a681490351024617880ed0122061416d409f866a0d1c046409d836a1f32046c00b04860d541a88287036d00c6112822102c5002e12181e5084e0abc14a82f903d60c4c031809504960824165820d051a0b1c136809f02c602a412b826b03ea02d4113835506a20a4c075809d01ee087c09283cd0366065c0e181a306660234070815303560a24005831d0286047c18584df0062131a08fc2e9082e0fec103834e801702a4005830b023e02ec20b8419092210b40728315071e0064102886a80170484018800b0286138a090c4cb09a212fc09084d2801700c400584d483570db40d58143023e0c2c26b800b099906ae2b284e90ace1584090c1ab0241047e08f843686db142427c84c5061610dc02e834e86c701c403b80750eb10d3608381a5029d0c8e069832285eb0bd44004289851201dc17ac0730f710a1e143842685e31eb4037885c856703b4464846c84b70bd402a42098032165c39141b9887e230c0f980d5069a0aca0d6c29d05e207a20cdc36d065a11fa0bcc0d5056505a606880fb0841055e13f8362823b073c0bc815681df07cc06a842108fe11dc18b83ff1192109423e8449001a003c2d784a30646082408e825b02d2066c07781ad03710a2e08d828a87730cbc27a439d86e20d121cbc1ef0a6d0e5606380f705510e46198821d07b60ba2002c00508110e3611482b0857f03640634247848e058a026c405009905d60ba82be86ff0da41b9886c86cb06ec1d541bd837a0382010c0cd00410d260a082e2866710ec04242f782c20212171c0d501710aae19488be80f70aac03d40dd865a0372170c45708b90a36170828c854f0ddc153424d849a0792105c2e30415060e1b68182855b088c1f6826e825704ac063428785ea0bdc1a84283803601fa136c2af04da058a102c31905060a1c418416f855a05ba089c113108a12543e4416f82de0f14102414b81da052a15ac571016d044e15a813f02250ad61f187628513200403a87b682bf01dc038875882b30b8c177816282ab057c0ac814e812b00ac17c407d83e2025403e414b829622940aa411f81aa0ad203dc07b02d20a242098468815b01dc18c40a9815a02a408f84bc85d70efc175882286331e1c3c6827f0f010bf615e84b084bb051412e80d1072a12720e3c1ed038d01a61b98344809f01a4027812d018d0986130826d00a9028e0d080a285370cb41dc404f84ca013a0e4c07f05360232084c32903910276092825501e9019601180a500ca053c012809c80cb008c084806500a5072e01381ca84170bc412f816283bb08cc0ee413d813602640d0820a825309bc11c813c809f013c09442d386ca0e6c18c42a981da0aa20aac0fd02a90a9e1b8836b112d02ae00780ab06490a2e0f8857309410a1614580c5026e233a09cc139026e0a12145c0d1026711dc1a288a3118604cc060426780de1d6a0c6c18d04cd006600c81b580de01dc039875a82bb0a2c0ae81b500fd04ce09980b8850b15dc05c411382821e7200cc06f00ee120c089807709060a1400c806f0f4e035405c88c300de01dc3d5877706d60e3200cc2850032120c199806f00ee1b6429d870b0eee087419880ed07b9006600c806f00ee1e8c037807701be1e64199806f00ee0b4c1a484070886112c11682330462228c46482fd0f560dac15383bc85fb120c03b8133028215d43ab889309021fe2169c48300de01dc0898333090601bc03b848d043a0b4c36c853b0e150b4e06a83f0853301bc03b8798850b006419d42538462025416941f7854205840418179072d044e0a087aa8033006406fc06f00ee1e9a00cc02d066601bc03b846f0226120c24782fd09160062044c29903ed00660448497064e0d1423b88c3092202e406680d5072203243d5801902a60dfc38240898dfa220c20780d50172037c20b88c3050a0fec23e8345001a003c1928323064e0e7412983d50111125e3cc82f90f51123e0378077091b0dac3d542fd805a0bf4245c53b0f321c2c17c87a906421dda17ec2fd042a1eb217ec02d042e08a417e86fd0da60be438183210dd10bf60f980d505f9120e03780770ec9)))) (q (q (ReplayFast.packedGroup 6 0x5f404c415d806a0b44181841c81470294014854301460262097c16b0f4e01dc3c4403986020c1c1518038825704ac09781c0824f02940b082f7034a0722054c029014a000413082c90151045e0b184e6810b07bc0c3408385ee020c0ba8164806b0bbc16883070545008e15d814e8003236400380a50046150c00081a1006a063c0d8805280ff029403f80850116004412d82a2802f05841a0838503e2049c00b815d014a045a0f8c161070a005c03f4087852a021a0e9c47903a5021e0b08087070907360318215045a085c0e641c584d2082c05841bd82c20ed20d6c37707dd06662418446832f08e4182418d83e212d20c3c475062d058e2eb80b0806300ac0358031042103fe14882a102c2063204bc543014a06b416882e7012d01ee007807b05c503e600c81c301a3006400f81f5024a03e406880ff043a0374061c0c3022301c43c840ff8b62034207cc20701a314ec41887cd0e462004068885480f316743f7401f83ea049400f81110a7607142d4801900f2165c0cb81bd074501e600c8331001201e43e380e501cf0da441b401f82220cc40fa81250a76071400c801f0fd2195c32a87430f821c5c0768391043a0ebc20d842f01760aa4073816701f203fc0cc843d087203740c3401f8a76058c00f81ff040f14ec2cb4163803e058a0ffc0f5032d058e19887c70e3a058c072411183ea04940e280190f861fec3f2801f0a76006438c821d1012200c1b7880704fe0e6c1ef8110838b00643f78831003207d43dd81c5039f14ec39141c580321f3440081bd86620f1a068c0d1072106ce03787ac832f087419883170766112411685b304a1064603b818b80de1db20c2c0ed055905fe07680e681cb11fc1a983ed019a0e5200fc291070a058400f81ce80b30d1446188ad085a02dc02c80e5019a10343f7410381ea040a0b1c3a910ee0dc4418414f91620fa407b83d882970cc41978852822b0cc408a823b0656223209fc06f0f49031619780c4822b0cbc11d40c9824e03240de8114826307141b24107829e041c15f4123865a1dfa049c3450d02024c1c581d281d308b407440fd86620cb440540d78246035a027c265009d03d61bb819681d30cbc07440d38586061428c40c5856611fa061c0270959017e06981f30186017c19140bf9172062a01ec1b30f99009e05f8027007a173205fc03d0016031405f87a281df05fc09240c5817e009c01e877701a20cc409940bf80de009a03cc71d05ae1bb2013c079007a031442a80d1100202fc391883103da009c16b86f30f0e0a2c160822d083e0d6c2734027807a009a05fc03d00162124198885501a20f2c0a58353082e215c05f83e4804f009c092407980f203bc01e80c510aa20fc42b80d107c2093442d81eb10020cc4169885880f300f4062813f01fa215402c80ed04961bcc4188787026201e407a413f807a2002077c03d0016212201ec077007901d609f828105bd00f62d88247007a03bc06281ed00ea04940ff833102b6113c451859104ce15d20adc44302b611da01ec0ef018a002c3ff884b105e03440f6803d0e420b5c378827303220a042218378807b20bc076803d109d03be038878104e6031407787890f061dc406883e107221e2c10380fd0dae079c07a40ef84e609d406787890ee2186430a878f06620dbc1a9834501de058a13ac273018a1e243b8878f0dae0344198836f06a6081a139c00b0f0909b6118825683cf0c6410281e68273161c42b4133827204ca135c06f0db1099e14a81530769097603886d684af11dc1f4844f04ea0782106c20d0275094e037880084970b5c391420785ae1c220d4c7a302d301bc424411b88a20e92081c2a707c903ee1b1806780ce049201fc03f0249037e03b81a8818b03ec06280df035103ee03b80c481bf046c00580c506760cc407d80c50206037a08ec06f0f45046e06280770285040e0688284818b002c062874b0e9a03441c083a1068a230c1a780b8818b040c42a80d1100203ec062841f1186216402587868207081c125824702060cc40b48369021301c43c64103820604743fd811b0ff9040e06883f70206108406283690846116c13c810910c9092e103824703fe0cc40cb8168848f01c43c4423d867e1d2a115c5c1107d083e45d818a840f002c0e1c849036f01c43c2411b81a208cc0f6811b056a07720cbc36f06d221aa01fc075032d002e01f800b040e06ce0378764807f002c10387cc8017002c0d9803f03660b3c10a820f001506ce0da800b040e08f44188063042a091441f8217045a101c42a400b840e07d40058389036a0e243dd400b840e002c09bc83100de1e4a005c207001604dc0318215045a085c20385cd036d04ee0a18800826f08f40fa820704cd002e103822b036e091c005813701a206cc0e1813b07cd04de3988137111d091e10381b7048701bc3cc422b836e050e0378776826f03b40a18137045508f60fa82070f7500fe10a82cf11b200fc0004207840e089e1c48362840f12bc1038362844b0b3c1078214844301dc421421f80ee1ff2103c215040e0b3c107c02b014a04f2106c07100ee1dc2103c07703fe01c439c870901661e220ffc0710ee107e60f7847480bf017c00641f580ea019a0e1c0fd065610820dbc8550e461d2c059880083671ccc41080b30ea906ae19580fd0b2506a6037873a8287) (q (ReplayFast.packedGroup 6 0x2bc00d803d01f2007408181a900320fcc42d86f310b20d1409b81b910a9006e0008013000200740cc801501ea006c00c83f7021202bc07c834500e21e3c36b81b90f11006e05780f900ee2144378884f04fe05e44254015803216c2009c051054206f2001c27f02f1000600980290006000441f8015100221241988499019a216c4188859020611dc23e835d10a9000600180290026000440a82f310321f1424c80cd104a203441181410172105c20d88c3089e11241ce8203103d000600182f3000100561798002800300540018499019a00a401c81030042006c00040218662057c1a98734803701cc00d8124802b000c01480130faa0bcc3ec8331000206b43e8801500e6006c3da40158e2a08741de87da800700a40098199006a000c4008857107e2124194823110620104391803f002a2164010821700c2215437982e102360302010c2310572083c05f845506fa07ac0f788c301720084379401584620b741d98451042e0e9403086f2800700a400a800306d6220a001c029033200540098035110221ec194888310fe01cc0b9812500061bf200ac029028600d4014819900720fcc00a836b10ea224c11880410e6a00fc4488159042e018409381b480830acc10e8382807f03ac07880f302aa124a00ac3f3002a11cc1c280cd009100561a0800101ee0414458801501dd00e60098029023900d60148013006a20fc081884910ae08c41948831008e0c5c3918451074a0b5c37940358052090c0148013006a208440c8825065208c41b8880d008e0c5c38d8451074a0b5c3744035805206640098001006a0fcc081847f119201040da8317041200e401f80531126223c0b982d70e05014e047831708a222b422c83a70462065415c83a505b208640e885ab054a0bb4162846b05ae178c2f282fe802b065415d8014808303b405d814108e6011c43a403f88920d2c1bc82d70e0100e6439819305ae1bea01ac88711160dc443882dd089222240a083210e5e0b5c37f839f0f4500a60098077006a0bcc0818039107a00a43fe4039820600e43fd88071012055c0f68802807300e4014c3630662043c0b8849903c600a4052805300b604b4116856b013500e64178851109e055c0f6884a806b01dc01a83f700722114416827f06d2143c0a8821d0e3e0b5c0ed86ee807301dc01a858707ee008c136403580ee004c3ff883d109a0cac4278369105e09fc1a5884a80570fec22781ef004b021c0ef402384ee09e415540038052005c0014015814a00542a1401b821e05c408680648027006c23880130332008c400883f10aa20c40f6885910ae0cac3c38149051e08140a281c70ac6112c0fd82d702c9008e0008023071206d2011c001044a06d200dc001044e006a00fc83506561fea00dc22506c500560d28024802320c4391816508960942003c0fd02961ffa000c007003a005400085bf05ea000400380510002001c00a80af024a06a400c885d01a6216a000c015000200643c34001802a094c00380290006007401580bd00220804003801f002a00740148241037e029404b800102f6008a008c015002205a200ac363000e00740148003005601c400380150052007403b878b0f1e1e143c882bd07a6025a00ac3630023001c12281e508e202c400a824503ca02a42084007803617441b18007006a006c2e8801b043e006c01f8039000e006c2058011008201c43cd879f0f061e5c1e7818105f9010603a801b8082006c033404186c6006e003801b006b0bcc020401b806a001c00d813b086601c43bc877f029a1df201ac03505e600d401cc007003500d601a8007022a00a40528041037e00e40d4806b057606540a7805703020152035c0a50052150c04c81a1031e06bc03f800280ab065444a4035800e00d4020c10b005202940938161070a00ac17b80d905060a7c02a824f0726097c1688041014500d600381bf00e201dc02b80350f1d00e605280070072057400040358f2205343c2401b821e05c424c81e300d6051c01480a50136014c01a801b010101ae24c810f00520eac09684b6800f001c03e806b034501f6003806b015a11c40098241036a058a03ac0710f4101ae0038362806303541a9401186de0dcc442400788e2004c003801108e200ac00381bf0062015e42b88690f16201441a885f050208fa018c00700ee01bc3d4402b802e049a009c02b0492043c00982b0802308844404007800e0b5c093800705ae095411680110b8e1742008c19900220ce4120832706561bac405877f102201d44144011837e0044018885510ba1bcc03e885a806301bc0978792802311dc2278077052e1be41d28838800f00c40cc8339005611c4052813d05760b240038017037e0044035808b00ad004601580a5067211c40038017037e0664018813d057602c4008805781020a540898209018e0c8402b881482eb079c2b441658e460acc40040ad876e21741b388588063066419c802b08e2029409e82bb059a0b240038017037e00c40458081052a02b411680c700ae090445a416390aa20c40f3834a818f1184231846508f60b7419382eb10160f044088829063e20aa056c3390056084410b80ad00ae090400c8855077a20c2056c46108c61194340847b05ba0c9c17581d71021001e003847080af09ec03880ac8027015c00980c6827b04f4109409b8136) (ReplayFast.packedGroup 6 0xcbc0148013003a0cbc002802b0062003401982410e6e1f8c15880ed042e096444c4033801a0cbc3d64031800a00340cc832f00621cfc38680b30f6100c6037832f10b900ae3ca807110f1004e00a8012805300cc38340138b52004a012c32b0169008e01380a6803701c4120401383161fba008c02b002602340118011088e01c400d8025035604e2012c709000a1b5a00dc0130056023422380230061004e223802308fe232400880270056006c06781ab0b5e108403880e303861e44009878a804700441b980c28023111c01580250022212404688570356025401486f28023111c0088025068a10fc23f8425062e0ff401581d90046033c1a9805f10a900ce03886dc805700cc01585c0806700ac41f4031812a04e2015c011004a079c1a58048804b111c013804c804720fc06886f2802f0924158831b002e045a010c0770b6d007e197832b0f65007619783310039003e037800e803b04fc003400d80e201dc00640198ffa1ffc0468804802f0c340e240158002000a009c2bd065e0dcc23f847b05360fb425980e8801f048c3ba40038332000c11e800301bd00363c8832f0ee1000e00c800f000603ec009883110020054424800d046601040e74015906200b400280150762215200ac8010e461e1c464803b10b1004e00a800301f600640078071002e00443c481ed003a1134227868102b607540098331003d00760f681dd0385005e038802d000a1dc40088709021a010c083801707621e2200bc2b3065e1e44167818907920f0a00ac019001e000c00480bd01f6005c00a801d004614ec0104023862a01c413c827702da1e1200ac019001e076400b8263002a008c42b8849065205ac42a402383b2098c0388785007a1e2a00ac00f03b2098c00a8830803b20bc00e8830802f03ec00c80030012003c05e8023000a23cc0088021002e01c4022877106561e2a011c1d9017a008c026803f0712079c2b4802103da0eb2011c0e71061008642b88010e4603b41378021025210ac21481ed090e230c0cb80bb016e059c06b401d804620d200ac82f007a20d2006c80106622122001c019047a0054007800304660064006801c803f200413f8806803b08cc37986e7066210d412b401580320042006c1ef02e9000e00780fb0032005422f801f0006212442780370242110c01588508007003c07d801900060734026802d03de007404283ff006200940f7805d023e0032012c72d065e1c62001c1cd009a00b40f7801d010a0ffc01284310062000c391403184aa08b40ba402590c60cbc401401f905e007c418883706d20c5c23f8451089223240188385019a012c3c0401f803e20ec19787fa803f20c410a83890ff6085c38e805d01da00cc200840302ee113c2228030802b006407d800f009e007c0128051009a00e400a8052804b007c0078831106a08e441b8369031a20ca00fc00f003e07bc0288047005a00741ff805510ae219402983970886113c012405584720c9c2b4844110d9014e42b88650242219a028c1ef03b200fc1d2844d0d02074c01b404f801e1bcc02784350dea08e418b8451052e078437c829502c20d040dd8082809f1bd419586e6809b01b40564049848e2152023c84d064e214a022c31708a201c402282390f15011614b809e807f08b40318236807b0ca412b403983de0c5c22883fd004900560ce8014806f213c4248397105d00c60ec803103b616ea018c839072e21aa010c23902020134137401d83de114c22581190749005611c83a4801f0664007822b0532003e00c800f047900462d88830801f083400c801d00720cbc007801101f2005442a88490de6035441881f301fe216c0df82d301260c5c23f835f04360ff4464807a802b007400c820d0072003c008832f002a006c12380f901aa07cc038878501fe1e3c0cd8069053603741ff843f045e08d410d80aa803703e412e4011865e0234095801110ae0404002813104520954187822d006e216c01f82b6802302342d880050036054c12e824706e60cbc038878b01fe1e3c1af82710305003e1068039065e0064018800f01f2008442a8849002207cc3794021865e0dcc0108071018a1c9439080d503e60af40a8815b07d60a6c13e83fb08fa086411a80aa801f007400c820d00720cbc046800f10aa1c8c42b80ed015a0162007c08d003a0064106803900620cbc1b980450012006c0a9803d0e4a1c9c06a81f305ba01a423b835f07fa10fc248827f050209c40078325062205ba022c373011a00f43688727020213b40d3808903fa02440f4403d86e60312018c03d106201c4384832f06e6008401880e51095008607c80210de100f6418808d06e61c740c288348073007400c811110b900d603b81b2803b066400c801d045500a60028722803b007410680190052216442a8201026e03e4379833101aa07cc16980ff10b500a600e820101f203fc00e801900e21e3c014878103ce1e240bc878c8053080407c86d68043080407c833101ca1b4200ec019041a007442481f70e96023442b832b0206088c45683ed0a3609bc07580ed0e46072c12a8229071208b41828359066e022402780a10089007600c801d011a06da00ec019036e083400c81f7020601c4113878b065611fc159870880071c94394872b00061b4200dc0c90195004e4278537105d000600080130002))) (q (q (ReplayFast.packedGroup 3 0x8340008003011a0054002800b005601dc3fa400580020cbc01a40038006002c00a80248007000403b8240800300040018005000e006c12040078002000c00680058002005c0cc808d0672000c0168201000a005400380cf003208341978753033e108c0fc883a803300641978846802f0014004838d002d001e3f2832f0fe5000e002800b002a1fa43f281cd004a02343f54001800e000c00f8027000200c200fc7c306621f2a001c007000606640138030803701c400f400d80360032015c02b000900c63f683310fc900ae0e685d280530fd43f340058026001400ec02703310016002820c801b1de4193877e800b) (ReplayFast.packedGroup 2 0x4c000820c800f23241f680db026a001a006c53b104e0034092400f813a0002006c0730001002e00e801500f2005400e8190800b033c002400180020042003c00102fd00160008132800711fc000c0fb00060054002802900ee0002002c01d000a000400380230006005403b8028800f000c00780008007)) (q (ReplayFast.packedGroup 1 0x4c106800100120044001802f000e003c29d807301c1001e005800d0025000e000800b0022001c1dd8002800f00040cc820d000e0082008c0770003) (ReplayFast.packedGroup 0 0xcc801300020014000801104d6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14180 : (runProg 6 (evenMask 217) (s14180,get4 s14180 0) p14180).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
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
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h67 h74 h75 h85 h89 h105 h114 h118 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u116 := (R u118 (R u114 (R u113 Z2549 113) 114) 118)
  have u122 := (R u118 (R u114 (R u113 Z2553 113) 114) 118)
  have u98 := (R u118 (R u114 (R u113 Z2554 113) 114) 118)
  have u82 := (R u118 (R u114 (R u113 Z2555 113) 114) 118)
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s14180 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z7636 u85 85) u89 89) u105 105),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1871,Z3373,(R Z6130 u98 98)⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),(R Z7778 u105 105),(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,Z2145,Z3793,(R Z6520 u89 89)⟩,⟨Z1164,(R u112 Z2472 112),Z5374,(R (R Z6863 u105 105) u116 116)⟩,⟨Z1484,Z2959,Z5727,(R (R (R Z7238 u74 74) u89 89) u98 98)⟩⟩,⟨⟨⟨(R Z190 u67 67),(R (R Z7669 u85 85) u105 105),(R Z190 u67 67),(R Z190 u67 67)⟩,(R u118 Z1953 118),Z3500,(R (R Z6206 u74 74) u105 105)⟩,⟨(R Z720 u74 74),(R u75 Z2235 75),Z3854,(R Z6592 u122 122)⟩,⟨(R u32 Z1219 32),(R (R Z2650 u50 50) u51 51),Z5427,(R Z6984 u89 89)⟩,⟨(R u96 Z1548 96),Z3078,Z5771,(R Z7264 u74 74)⟩⟩,⟨⟨⟨Z295,(R (R Z7699 u89 89) u116 116),Z295,Z295⟩,Z2014,Z3632,(R Z6368 u82 82)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z2314,Z4786,(R Z6668 u116 116)⟩,⟨Z1316,Z2796,Z5559,(R Z7075 u105 105)⟩,⟨(R u96 Z1647 96),(R (R Z3153 u117 117) u121 121),Z5837,(R (R Z7490 u82 82) u89 89)⟩⟩,⟨⟨⟨Z379,(R (R (R Z7720 u89 89) u116 116) u122 122),Z379,Z379⟩,(R u112 Z2061 112),Z3697,Z6448⟩,⟨(R (R Z1041 u82 82) u116 116),(R u112 Z2375 112),Z5091,(R (R Z6795 u82 82) u89 89)⟩,⟨(R u75 Z1406 75),(R u118 Z2870 118),Z5599,(R (R (R Z7205 u74 74) u82 82) u98 98)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R u112 (R u96 Z3309 96) 112),Z5996,(R (R Z7550 u82 82) u105 105)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z7641 u85 85) u89 89),Z141,Z141⟩,(R (R Z1897 u5 5) u33 33),Z3395,Z6156⟩,⟨⟨(R Z588 u11 11),(R (R Z7800 u105 105) u122 122),(R Z588 u11 11),(R Z588 u11 11)⟩,Z2159,Z3821,(R Z6536 u98 98)⟩,⟨Z1184,(R u112 Z2478 112),Z5383,(R (R Z6906 u74 74) u89 89)⟩,⟨Z1502,Z2999,Z5744,(R (R (R Z7242 u74 74) u89 89) u116 116)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z7677 u85 85) u116 116),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u118 Z1960 118),Z3517,(R (R Z6224 u74 74) u122 122)⟩,⟨(R u48 (R u32 Z793 32) 48),(R u48 Z2254 48),Z3861,Z6616⟩,⟨(R u96 Z1235 96),(R u49 Z2693 49),Z5487,(R (R Z6989 u89 89) u122 122)⟩,⟨Z1570,Z3106,Z5784,(R (R Z7274 u74 74) u105 105)⟩⟩,⟨⟨⟨Z300,(R (R Z7705 u89 89) u105 105),Z300,Z300⟩,Z2019,Z3639,(R (R Z6392 u82 82) u122 122)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z2330,Z4802,Z6700⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z2807,Z5564,(R Z7120 u89 89)⟩,⟨(R u96 Z1654 96),(R u118 Z3193 118),Z5864,(R (R Z7513 u82 82) u89 89)⟩⟩,⟨⟨⟨Z404,(R Z7729 u89 89),Z404,Z404⟩,(R u112 Z2071 112),Z3715,(R Z6460 u85 85)⟩,⟨(R (R Z1068 u5 5) u17 17),(R u112 Z2389 112),Z5238,(R (R Z6822 u85 85) u105 105)⟩,⟨(R u32 Z1425 32),(R u49 Z2901 49),Z5624,(R (R Z7216 u74 74) u89 89)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z3322,(R Z6062 u98 98),(R (R Z7578 u89 89) u98 98)⟩⟩⟩,⟨⟨⟨⟨Z178,(R (R Z7651 u85 85) u98 98),Z178,Z178⟩,(R (R Z1920 u97 97) u117 117),Z3437,(R (R Z6186 u74 74) u85 85)⟩,⟨⟨Z634,(R (R (R Z7820 u105 105) u116 116) u122 122),Z634,Z634⟩,(R (R (R (R Z2187 u74 74) u98 98) u105 105) u122 122),Z3829,(R (R Z6548 u98 98) u116 116)⟩,⟨(R Z1195 u85 85),(R u112 Z2484 112),Z5399,(R Z6939 u105 105)⟩,⟨(R Z1516 u85 85),(R (R Z3046 u115 115) u121 121),Z5751,(R (R Z7247 u74 74) u89 89)⟩⟩,⟨⟨⟨Z262,(R (R (R Z7690 u89 89) u98 98) u105 105),Z262,Z262⟩,Z1989,Z3525,Z6320⟩,⟨(R u112 (R u96 Z819 96) 112),(R u112 Z2274 112),Z3869,(R (R Z6632 u105 105) u116 116)⟩,⟨(R u96 Z1247 96),(R u49 Z2700 49),Z5537,(R (R Z7016 u105 105) u116 116)⟩,⟨(R u96 Z1600 96),Z3114,Z5813,(R (R Z7282 u74 74) u116 116)⟩⟩,⟨⟨⟨Z346,(R Z7710 u89 89),Z346,Z346⟩,Z2025,Z3649,(R Z6402 u85 85)⟩,⟨Z993,(R Z2342 u105 105),Z4885,(R Z6720 u89 89)⟩,⟨(R (R (R Z1359 u74 74) u82 82) u122 122),(R (R Z2834 u115 115) u117 117),Z5570,(R (R Z7125 u89 89) u122 122)⟩,⟨Z1723,Z3248,Z5870,(R (R (R Z7524 u82 82) u98 98) u105 105)⟩⟩,⟨⟨⟨(R u9 (R u1 Z415 1) 9),(R (R Z7741 u98 98) u105 105),(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,(R u9 Z2087 9),Z3760,(R Z6480 u85 85)⟩,⟨(R u118 Z1137 118),(R u112 Z2429 112),Z5330,(R Z6831 u89 89)⟩,⟨(R u96 Z1444 96),(R u49 Z2908 49),Z5661,(R (R (R Z7227 u74 74) u85 85) u89 89)⟩,⟨Z1828,Z3333,(R Z6076 u105 105),(R Z7584 u89 89)⟩⟩⟩,⟨⟨⟨⟨Z183,(R (R Z7660 u85 85) u105 105),Z183,Z183⟩,Z1925,Z3491,(R (R Z6191 u74 74) u89 89)⟩,⟨⟨(R Z666 u73 73),(R (R Z7831 u105 105) u122 122),(R Z666 u73 73),(R Z666 u73 73)⟩,(R u75 Z2224 75),Z3842,(R Z6568 u98 98)⟩,⟨(R Z1200 u85 85),Z2645,Z5414,(R (R Z6971 u85 85) u89 89)⟩,⟨(R u32 Z1520 32),(R (R Z3051 u115 115) u121 121),Z5765,(R (R Z7258 u74 74) u105 105)⟩⟩,⟨⟨⟨Z286,(R (R Z7695 u89 89) u98 98),Z286,Z286⟩,Z1996,Z3589,(R Z6352 u82 82)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R u112 Z2287 112),Z3877,(R Z6648 u105 105)⟩,⟨(R u9 Z1270 9),Z2787,Z5547,(R (R Z7042 u74 74) u89 89)⟩,⟨(R u32 Z1642 32),Z3131,Z5831,(R (R Z7427 u85 85) u105 105)⟩⟩,⟨⟨⟨(R Z351 u67 67),(R (R (R Z7715 u89 89) u105 105) u122 122),(R Z351 u67 67),(R Z351 u67 67)⟩,(R u48 Z2044 48),Z3665,(R Z6412 u98 98)⟩,⟨Z1021,(R u48 Z2350 48),Z5028,(R (R Z6757 u74 74) u105 105)⟩,⟨Z1395,Z2840,Z5584,(R (R Z7191 u74 74) u89 89)⟩,⟨Z1765,(R u48 (R u32 Z3283 32) 48),(R Z5976 u82 82),(R (R Z7539 u82 82) u105 105)⟩⟩,⟨⟨⟨(R u9 Z469 9),(R (R Z7753 u98 98) u105 105),(R u9 Z469 9),(R u9 Z469 9)⟩,(R u9 Z2102 9),Z3769,(R (R Z6496 u89 89) u98 98)⟩,⟨Z1151,(R u112 Z2434 112),Z5343,(R Z6837 u89 89)⟩,⟨(R u96 Z1458 96),Z2947,Z5712,(R (R Z7234 u74 74) u85 85)⟩,⟨(R (R Z1865 u98 98) u116 116),Z3351,Z6100,(R (R Z7615 u105 105) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),(R (R (R Z7637 u85 85) u89 89) u116 116),(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97)⟩,Z1874,Z3375,(R Z6132 u98 98)⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),(R (R Z7779 u105 105) u122 122),(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,Z2146,Z3794,(R (R Z6524 u89 89) u122 122)⟩,⟨Z1167,(R u112 Z2473 112),Z5378,(R Z6865 u105 105)⟩,⟨Z1485,Z2962,Z5730,(R (R Z7239 u74 74) u89 89)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z7670 u85 85) u105 105) u122 122),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1954,Z3505,(R (R Z6212 u74 74) u116 116)⟩,⟨(R Z723 u74 74),(R Z2236 u105 105),Z3855,Z6600⟩,⟨(R u32 Z1221 32),(R (R Z2651 u50 50) u51 51),Z5430,(R (R Z6985 u89 89) u105 105)⟩,⟨(R u96 Z1556 96),(R (R Z3099 u116 116) u122 122),Z5779,(R (R Z7265 u74 74) u105 105)⟩⟩,⟨⟨⟨Z296,(R Z7701 u89 89),Z296,Z296⟩,Z2015,Z3633,(R (R Z6376 u82 82) u105 105)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z2315,Z4789,(R Z6672 u116 116)⟩,⟨Z1317,Z2797,Z5561,(R Z7096 u89 89)⟩,⟨(R u96 Z1648 96),(R (R Z3156 u117 117) u121 121),Z5847,(R (R (R Z7501 u82 82) u85 85) u89 89)⟩⟩,⟨⟨⟨Z380,(R (R Z7722 u89 89) u116 116),Z380,Z380⟩,(R u112 Z2064 112),Z3703,(R (R Z6450 u85 85) u89 89)⟩,⟨Z1044,(R u112 Z2376 112),Z5120,(R (R Z6803 u82 82) u122 122)⟩,⟨(R Z1408 u89 89),(R Z2891 u116 116),Z5610,(R (R Z7206 u74 74) u82 82)⟩,⟨Z1796,(R u112 (R u96 Z3310 96) 112),(R Z6001 u105 105),(R (R Z7551 u82 82) u105 105)⟩⟩⟩,⟨⟨⟨⟨Z158,(R (R Z7642 u85 85) u89 89),Z158,Z158⟩,Z1899,Z3397,(R Z6160 u122 122)⟩,⟨⟨(R u75 Z600 75),(R Z7801 u105 105),(R u75 Z600 75),(R u75 Z600 75)⟩,(R (R (R Z2183 u98 98) u105 105) u122 122),Z3823,(R Z6540 u98 98)⟩,⟨Z1191,(R u112 Z2479 112),Z5389,(R (R Z6910 u74 74) u105 105)⟩,⟨Z1508,Z3002,Z5746,(R (R Z7244 u74 74) u89 89)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z7686 u85 85) u122 122),(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1972 u98 98),Z3519,(R Z6304 u85 85)⟩,⟨(R u48 (R u32 Z796 32) 48),(R u48 Z2255 48),Z3863,(R Z6620 u122 122)⟩,⟨(R u96 Z1236 96),(R u49 Z2694 49),Z5514,(R Z6990 u89 89)⟩,⟨(R u32 Z1575 32),Z3107,Z5785,(R (R (R Z7275 u74 74) u105 105) u122 122)⟩⟩,⟨⟨⟨Z320,(R (R Z7706 u89 89) u116 116),Z320,Z320⟩,Z2020,Z3641,(R Z6396 u82 82)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z2335,Z4852,(R Z6704 u122 122)⟩,⟨(R (R (R Z1355 u82 82) u89 89) u122 122),(R Z2810 u51 51),Z5565,(R (R Z7121 u89 89) u105 105)⟩,⟨(R u96 Z1656 96),(R Z3207 u122 122),Z5866,(R (R Z7514 u82 82) u89 89)⟩⟩,⟨⟨⟨Z405,(R (R Z7730 u89 89) u122 122),Z405,Z405⟩,(R u112 Z2073 112),Z3733,(R Z6464 u85 85)⟩,⟨Z1095,(R u112 Z2390 112),Z5263,(R Z6828 u85 85)⟩,⟨(R u32 Z1426 32),(R u49 Z2902 49),Z5649,(R Z7218 u74 74)⟩,⟨Z1818,Z3326,(R Z6064 u98 98),(R Z7579 u89 89)⟩⟩⟩,⟨⟨⟨⟨Z179,(R Z7652 u85 85),Z179,Z179⟩,(R (R Z1922 u97 97) u117 117),Z3439,(R (R Z6188 u74 74) u85 85)⟩,⟨⟨Z652,(R (R Z7827 u105 105) u122 122),Z652,Z652⟩,(R (R (R Z2188 u74 74) u98 98) u122 122),Z3830,(R Z6556 u98 98)⟩,⟨(R Z1196 u85 85),(R u112 Z2487 112),Z5410,Z6945⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R Z3047 u115 115) u121 121),Z5757,(R (R (R Z7250 u74 74) u98 98) u105 105)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R (R (R Z7691 u89 89) u98 98) u116 116),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,Z1990,Z3531,(R Z6324 u105 105)⟩,⟨(R u112 (R u96 Z822 96) 112),(R u112 Z2279 112),Z3870,(R Z6640 u105 105)⟩,⟨(R u9 Z1257 9),(R u118 (R u114 Z2772 114) 118),Z5538,(R Z7018 u105 105)⟩,⟨(R u96 Z1602 96),Z3115,Z5815,(R Z7289 u74 74)⟩⟩,⟨⟨⟨(R Z347 u67 67),(R Z7711 u89 89),(R Z347 u67 67),(R Z347 u67 67)⟩,Z2027,Z3651,(R Z6404 u85 85)⟩,⟨Z999,(R Z2343 u105 105),Z4886,(R Z6724 u105 105)⟩,⟨Z1360,(R (R Z2835 u115 115) u117 117),Z5571,(R Z7127 u89 89)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z3251,Z5871,(R (R (R Z7528 u82 82) u98 98) u122 122)⟩⟩,⟨⟨⟨(R u9 (R u1 Z423 1) 9),(R (R (R Z7748 u98 98) u105 105) u116 116),(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,(R u9 Z2093 9),Z3763,(R (R Z6484 u85 85) u122 122)⟩,⟨(R u118 Z1141 118),(R u112 Z2430 112),Z5331,(R (R Z6832 u89 89) u105 105)⟩,⟨(R u96 Z1445 96),(R u49 Z2910 49),Z5700,(R (R (R Z7228 u74 74) u85 85) u98 98)⟩,⟨Z1834,Z3335,(R Z6080 u116 116),(R Z7587 u89 89)⟩⟩⟩,⟨⟨⟨⟨Z184,(R Z7663 u85 85),Z184,Z184⟩,Z1929,Z3495,(R (R Z6192 u74 74) u89 89)⟩,⟨⟨(R Z670 u73 73),(R Z7832 u105 105),(R Z670 u73 73),(R Z670 u73 73)⟩,(R u75 Z2225 75),Z3848,Z6572⟩,⟨(R u32 Z1210 32),Z2646,Z5416,(R (R Z6975 u85 85) u105 105)⟩,⟨(R u32 Z1530 32),Z3054,Z5766,(R Z7261 u74 74)⟩⟩,⟨⟨⟨Z287,(R (R Z7696 u89 89) u98 98),Z287,Z287⟩,Z2004,Z3613,(R (R Z6356 u82 82) u85 85)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z2295,Z3881,(R Z6652 u105 105)⟩,⟨(R u9 Z1273 9),Z2790,Z5548,(R (R Z7046 u74 74) u105 105)⟩,⟨(R u96 Z1643 96),Z3134,Z5832,(R (R Z7437 u89 89) u105 105)⟩⟩,⟨⟨⟨(R Z352 u67 67),(R (R Z7716 u89 89) u105 105),(R Z352 u67 67),(R Z352 u67 67)⟩,(R u48 Z2045 48),Z3668,Z6416⟩,⟨Z1023,(R u48 Z2359 48),Z5056,(R (R Z6761 u74 74) u122 122)⟩,⟨(R u75 Z1396 75),(R Z2864 u54 54),Z5585,(R (R Z7195 u74 74) u105 105)⟩,⟨(R (R Z1786 u33 33) u51 51),(R u48 (R u32 Z3284 32) 48),Z5980,(R (R (R Z7546 u82 82) u105 105) u116 116)⟩⟩,⟨⟨⟨Z475,(R Z7769 u105 105),Z475,Z475⟩,(R Z2104 u33 33),Z3771,(R Z6504 u89 89)⟩,⟨Z1160,(R u112 Z2436 112),Z5368,(R (R Z6841 u98 98) u105 105)⟩,⟨Z1466,Z2950,Z5715,(R (R (R Z7235 u74 74) u85 85) u122 122)⟩,⟨(R (R Z1867 u98 98) u116 116),Z3352,(R Z6116 u82 82),(R (R (R Z7633 u85 85) u89 89) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),(R (R Z7639 u85 85) u89 89),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1894 u5 5) u33 33),Z3388,Z6136⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z7796,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,Z2150,Z3799,(R Z6528 u89 89)⟩,⟨Z1180,(R u112 Z2475 112),Z5380,(R Z6867 u105 105)⟩,⟨Z1486,Z2965,Z5731,(R (R Z7240 u74 74) u89 89)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z7671 u85 85) u105 105),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u118 Z1958 118),Z3506,(R Z6220 u74 74)⟩,⟨(R u75 Z761 75),(R u48 Z2243 48),Z3859,(R Z6604 u105 105)⟩,⟨(R u96 Z1229 96),(R (R Z2652 u50 50) u51 51),Z5455,(R (R Z6986 u89 89) u116 116)⟩,⟨(R u96 Z1559 96),(R (R Z3104 u116 116) u122 122),Z5781,(R Z7271 u74 74)⟩⟩,⟨⟨⟨Z297,(R (R Z7702 u89 89) u122 122),Z297,Z297⟩,Z2016,Z3635,(R (R Z6380 u82 82) u116 116)⟩,⟨Z967,Z2318,Z4790,(R Z6692 u122 122)⟩,⟨Z1327,Z2801,Z5562,(R (R Z7107 u85 85) u89 89)⟩,⟨(R u96 Z1649 96),(R Z3180 u54 54),Z5851,(R (R (R Z7505 u82 82) u85 85) u105 105)⟩⟩,⟨⟨⟨Z382,(R (R Z7727 u89 89) u122 122),Z382,Z382⟩,(R u112 Z2065 112),Z3704,(R (R Z6452 u85 85) u89 89)⟩,⟨(R (R Z1065 u5 5) u17 17),(R u112 Z2377 112),Z5164,(R Z6811 u105 105)⟩,⟨(R u32 Z1420 32),(R u49 Z2895 49),Z5621,(R (R (R Z7208 u74 74) u82 82) u105 105)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z3318,(R Z6003 u105 105),(R (R Z7567 u85 85) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R (R (R Z7645 u85 85) u98 98) u105 105),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,Z1906,Z3434,(R Z6176 u74 74)⟩,⟨⟨(R Z617 u74 74),Z7814,(R Z617 u74 74),(R Z617 u74 74)⟩,(R (R (R Z2185 u74 74) u105 105) u122 122),Z3825,(R (R Z6541 u98 98) u105 105)⟩,⟨Z1192,(R u112 Z2481 112),Z5393,(R Z6916 u74 74)⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z3021 u51 51),Z5748,(R (R (R Z7245 u74 74) u89 89) u122 122)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z7688 u89 89) u98 98),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1977,Z3521,(R Z6308 u89 89)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u48 Z2261 48),Z3866,Z6624⟩,⟨(R u96 Z1244 96),(R u49 Z2698 49),Z5518,(R Z6991 u89 89)⟩,⟨(R u32 Z1577 32),Z3108,Z5787,(R (R Z7277 u74 74) u105 105)⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),(R Z7708 u89 89),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,Z2022,Z3642,(R Z6398 u82 82)⟩,⟨Z989,Z2336,Z4869,(R Z6708 u122 122)⟩,⟨(R (R (R (R Z1357 u74 74) u82 82) u89 89) u122 122),(R Z2813 u51 51),Z5568,(R (R Z7122 u89 89) u116 116)⟩,⟨(R u96 Z1657 96),Z3211,Z5867,(R (R (R Z7515 u82 82) u89 89) u105 105)⟩⟩,⟨⟨⟨(R u9 (R u1 Z411 1) 9),(R (R Z7731 u89 89) u122 122),(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,(R u112 Z2074 112),Z3756,(R (R Z6468 u85 85) u105 105)⟩,⟨Z1101,(R u48 Z2402 48),Z5288,(R (R Z6829 u89 89) u98 98)⟩,⟨(R u32 Z1431 32),(R u49 Z2904 49),Z5652,(R (R Z7220 u74 74) u105 105)⟩,⟨Z1821,Z3328,Z6068,(R Z7580 u89 89)⟩⟩⟩,⟨⟨⟨⟨Z180,(R (R Z7653 u85 85) u105 105),Z180,Z180⟩,(R (R Z1923 u97 97) u117 117),Z3488,(R (R Z6189 u74 74) u89 89)⟩,⟨⟨Z660,(R Z7829 u105 105),Z660,Z660⟩,Z2189,Z3831,(R (R Z6557 u98 98) u122 122)⟩,⟨(R Z1197 u85 85),(R u49 Z2499 49),Z5411,(R (R Z6952 u82 82) u105 105)⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z3048 u121 121),Z5760,(R (R Z7256 u74 74) u98 98)⟩⟩,⟨⟨⟨Z284,(R (R Z7693 u89 89) u98 98),Z284,Z284⟩,Z1992,Z3568,Z6336⟩,⟨(R u112 (R u96 Z823 96) 112),(R u112 Z2285 112),Z3874,(R (R Z6641 u105 105) u122 122)⟩,⟨(R u9 Z1260 9),(R u118 (R u114 Z2773 114) 118),Z5541,(R (R Z7019 u105 105) u122 122)⟩,⟨(R u96 Z1606 96),Z3120,Z5816,(R (R Z7404 u82 82) u105 105)⟩⟩,⟨⟨⟨(R Z348 u67 67),(R (R (R Z7712 u89 89) u105 105) u116 116),(R Z348 u67 67),(R Z348 u67 67)⟩,Z2028,Z3661,(R Z6405 u89 89)⟩,⟨Z1005,(R Z2344 u105 105),Z4914,(R (R Z6750 u74 74) u82 82)⟩,⟨Z1375,(R (R Z2836 u115 115) u117 117),Z5580,(R Z7154 u105 105)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z3260,Z5872,(R (R Z7532 u82 82) u105 105)⟩⟩,⟨⟨⟨(R u9 (R u1 Z424 1) 9),(R (R (R Z7751 u98 98) u105 105) u122 122),(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,(R u9 Z2096 9),Z3765,(R Z6488 u85 85)⟩,⟨(R (R Z1142 u82 82) u85 85),(R u112 Z2432 112),Z5336,(R Z6835 u89 89)⟩,⟨(R u96 Z1456 96),(R u49 Z2911 49),Z5706,(R (R Z7230 u74 74) u85 85)⟩,⟨Z1851,Z3337,Z6088,(R (R Z7590 u98 98) u105 105)⟩⟩⟩,⟨⟨⟨⟨Z186,(R Z7666 u85 85),Z186,Z186⟩,Z1931,Z3496,(R (R Z6193 u74 74) u98 98)⟩,⟨Z705,(R u75 Z2233 75),Z3849,(R Z6580 u116 116)⟩,⟨(R u32 Z1215 32),Z2647,Z5417,(R (R Z6982 u89 89) u98 98)⟩,⟨(R u32 Z1532 32),Z3067,Z5767,(R (R Z7262 u74 74) u122 122)⟩⟩,⟨⟨⟨Z290,(R Z7697 u89 89),Z290,Z290⟩,Z2007,Z3614,(R (R Z6362 u82 82) u98 98)⟩,⟨Z936,Z2312,Z4761,(R Z6660 u116 116)⟩,⟨Z1307,Z2791,Z5550,(R (R Z7050 u74 74) u122 122)⟩,⟨(R u96 Z1644 96),Z3147,Z5833,(R Z7470 u105 105)⟩⟩,⟨⟨⟨Z354,(R (R Z7717 u89 89) u105 105),Z354,Z354⟩,(R u48 Z2050 48),Z3670,(R Z6428 u116 116)⟩,⟨(R Z1036 u82 82),(R u48 Z2362 48),Z5075,(R Z6763 u74 74)⟩,⟨(R u75 Z1403 75),(R Z2866 u54 54),Z5586,(R (R (R Z7203 u74 74) u82 82) u85 85)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R u112 (R u96 Z3300 96) 112),(R Z5984 u85 85),(R (R Z7548 u82 82) u105 105)⟩⟩,⟨⟨⟨(R u75 Z557 75),Z7775,(R u75 Z557 75),(R u75 Z557 75)⟩,Z2141,Z3773,(R (R Z6506 u89 89) u105 105)⟩,⟨Z1161,(R u48 Z2465 48),Z5371,(R Z6849 u105 105)⟩,⟨Z1481,Z2956,Z5716,(R (R Z7236 u74 74) u85 85)⟩,⟨(R (R Z1868 u98 98) u116 116),Z3357,Z6120,(R (R Z7634 u85 85) u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),(R (R (R Z7640 u85 85) u89 89) u122 122),(R (R (R Z87 u74 74) u82 82) u98 98),(R (R (R Z87 u74 74) u82 82) u98 98)⟩,(R (R Z1896 u5 5) u33 33),Z3393,(R Z6148 u116 116)⟩,⟨⟨Z565,(R Z7799 u105 105),Z565,Z565⟩,Z2156,Z3820,(R Z6532 u89 89)⟩,⟨Z1181,(R u112 Z2477 112),Z5381,(R Z6868 u105 105)⟩,⟨Z1489,(R Z2970 u50 50),Z5743,(R (R (R Z7241 u74 74) u89 89) u105 105)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z7672 u85 85) u105 105),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1959,Z3515,(R (R Z6221 u74 74) u122 122)⟩,⟨Z774,(R u48 Z2248 48),Z3860,(R Z6608 u116 116)⟩,⟨(R u96 Z1232 96),(R u49 Z2692 49),Z5484,(R Z6988 u89 89)⟩,⟨(R u96 Z1561 96),Z3105,Z5782,(R (R (R Z7272 u74 74) u105 105) u116 116)⟩⟩,⟨⟨⟨Z299,(R Z7704 u89 89),Z299,Z299⟩,Z2018,Z3637,(R Z6388 u82 82)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z2329,Z4792,Z6696⟩,⟨Z1330,Z2802,Z5563,(R Z7119 u89 89)⟩,⟨(R u96 Z1651 96),(R Z3184 u54 54),Z5852,(R (R (R Z7512 u82 82) u89 89) u98 98)⟩⟩,⟨⟨⟨Z403,(R Z7728 u89 89),Z403,Z403⟩,(R u112 Z2067 112),Z3713,(R (R Z6456 u85 85) u98 98)⟩,⟨(R (R Z1067 u5 5) u17 17),(R u112 Z2378 112),Z5227,(R (R Z6818 u85 85) u89 89)⟩,⟨(R u32 Z1424 32),(R u49 Z2898 49),Z5622,(R (R (R Z7212 u74 74) u82 82) u122 122)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z3320,(R Z6008 u116 116),(R (R Z7571 u85 85) u105 105)⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R (R (R Z7649 u85 85) u98 98) u122 122),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,(R (R Z1918 u97 97) u117 117),Z3436,(R (R Z6180 u74 74) u82 82)⟩,⟨⟨Z618,(R (R Z7819 u105 105) u116 116),Z618,Z618⟩,(R (R (R (R Z2186 u74 74) u98 98) u105 105) u122 122),Z3828,(R (R Z6544 u98 98) u105 105)⟩,⟨Z1193,(R u112 Z2482 112),Z5394,(R Z6935 u89 89)⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z3025 u51 51),Z5750,(R (R Z7246 u74 74) u89 89)⟩⟩,⟨⟨⟨Z247,(R (R Z7689 u89 89) u98 98),Z247,Z247⟩,Z1981,Z3524,(R Z6312 u98 98)⟩,⟨(R u112 (R u96 Z813 96) 112),(R u112 Z2273 112),Z3868,Z6628⟩,⟨(R u96 Z1245 96),(R u49 Z2699 49),Z5534,(R Z7009 u105 105)⟩,⟨(R u96 Z1599 96),Z3109,Z5788,(R (R (R Z7280 u74 74) u116 116) u122 122)⟩⟩,⟨⟨⟨Z336,(R (R Z7709 u89 89) u122 122),Z336,Z336⟩,Z2024,Z3644,(R Z6400 u82 82)⟩,⟨Z992,Z2341,Z4875,Z6712⟩,⟨(R (R (R (R Z1358 u74 74) u82 82) u89 89) u122 122),Z2823,Z5569,(R Z7124 u89 89)⟩,⟨(R u96 Z1658 96),Z3222,Z5869,(R (R (R Z7519 u82 82) u89 89) u122 122)⟩⟩,⟨⟨⟨(R u9 (R u1 Z414 1) 9),(R Z7732 u89 89),(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,(R u112 Z2076 112),Z3758,(R (R Z6472 u85 85) u116 116)⟩,⟨(R Z1119 u54 54),(R u112 Z2428 112),Z5291,(R Z6830 u89 89)⟩,⟨(R u32 Z1432 32),(R u49 Z2907 49),Z5658,(R Z7223 u74 74)⟩,⟨Z1822,Z3331,(R Z6074 u105 105),(R (R Z7581 u89 89) u105 105)⟩⟩⟩,⟨⟨⟨⟨Z181,(R Z7659 u85 85),Z181,Z181⟩,Z1924,Z3489,(R (R Z6190 u74 74) u89 89)⟩,⟨⟨(R Z665 u73 73),(R (R Z7830 u105 105) u122 122),(R Z665 u73 73),(R Z665 u73 73)⟩,Z2203,Z3832,(R (R Z6560 u98 98) u122 122)⟩,⟨(R Z1198 u85 85),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z5413,(R Z6960 u89 89)⟩,⟨Z1519,(R (R Z3049 u115 115) u121 121),Z5764,(R Z7257 u74 74)⟩⟩,⟨⟨⟨Z285,(R (R (R Z7694 u89 89) u98 98) u122 122),Z285,Z285⟩,Z1993,Z3569,Z6348⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R u112 Z2286 112),Z3875,(R (R Z6644 u105 105) u122 122)⟩,⟨(R u9 Z1264 9),(R u118 (R Z2784 u117 117) 118),Z5543,(R Z7021 u105 105)⟩,⟨(R u96 Z1607 96),Z3121,Z5830,(R (R Z7423 u85 85) u89 89)⟩⟩,⟨⟨⟨(R Z349 u67 67),(R (R Z7714 u89 89) u105 105),(R Z349 u67 67),(R Z349 u67 67)⟩,Z2030,Z3663,(R Z6407 u89 89)⟩,⟨Z1014,Z2345,Z5022,(R (R Z6753 u74 74) u89 89)⟩,⟨(R u75 Z1394 75),(R (R Z2839 u115 115) u117 117),Z5581,(R (R Z7155 u105 105) u122 122)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z3264,(R Z5942 u122 122),(R (R Z7536 u82 82) u122 122)⟩⟩,⟨⟨⟨(R u9 (R u1 Z426 1) 9),(R (R Z7752 u98 98) u105 105),(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,(R u9 Z2099 9),Z3767,(R Z6492 u85 85)⟩,⟨Z1148,(R u112 Z2433 112),Z5337,(R (R Z6836 u89 89) u122 122)⟩,⟨(R u96 Z1457 96),(R u49 Z2913 49),Z5707,(R (R (R Z7231 u74 74) u85 85) u105 105)⟩,⟨Z1853,Z3339,(R Z6092 u122 122),(R Z7605 u105 105)⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R (R Z7667 u85 85) u105 105) u116 116),Z187,Z187⟩,(R Z1948 u54 54),Z3498,(R (R Z6205 u74 74) u105 105)⟩,⟨(R Z719 u74 74),(R u75 Z2234 75),Z3852,Z6588⟩,⟨(R u32 Z1216 32),Z2648,Z5423,(R Z6983 u89 89)⟩,⟨(R u32 Z1535 32),Z3075,Z5770,(R Z7263 u74 74)⟩⟩,⟨⟨⟨Z291,(R (R Z7698 u89 89) u105 105),Z291,Z291⟩,Z2009,Z3617,(R (R Z6364 u82 82) u98 98)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z2313,Z4777,(R (R Z6664 u116 116) u122 122)⟩,⟨Z1315,Z2795,Z5555,(R Z7052 u74 74)⟩,⟨(R u96 Z1645 96),(R (R Z3152 u117 117) u121 121),Z5836,(R Z7473 u105 105)⟩⟩,⟨⟨⟨Z377,(R (R Z7719 u89 89) u116 116),Z377,Z377⟩,(R u112 Z2058 112),Z3672,Z6436⟩,⟨(R (R Z1037 u82 82) u116 116),(R u48 Z2364 48),Z5081,(R Z6786 u105 105)⟩,⟨Z1404,(R u118 Z2869 118),Z5597,(R (R (R Z7204 u74 74) u82 82) u89 89)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R u112 (R u96 Z3306 96) 112),(R Z5992 u98 98),(R (R (R Z7549 u82 82) u105 105) u122 122)⟩⟩,⟨⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),(R (R Z7776 u105 105) u116 116),(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,Z2144,Z3774,(R (R Z6508 u89 89) u105 105)⟩,⟨Z1162,(R u48 Z2471 48),Z5372,(R Z6856 u105 105)⟩,⟨Z1483,Z2958,Z5724,(R (R Z7237 u74 74) u85 85)⟩,⟨(R (R Z1870 u98 98) u116 116),Z3359,(R Z6124 u85 85),(R (R Z7635 u85 85) u89 89)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14180 ok14180)
