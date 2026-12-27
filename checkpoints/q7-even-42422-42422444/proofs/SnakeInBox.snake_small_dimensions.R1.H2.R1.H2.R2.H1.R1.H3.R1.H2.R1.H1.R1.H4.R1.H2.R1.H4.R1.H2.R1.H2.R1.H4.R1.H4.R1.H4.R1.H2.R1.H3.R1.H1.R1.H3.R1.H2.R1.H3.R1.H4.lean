import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s29308 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6715398548333900709904) (lf 57349) (lf 57349)) (node (lf 101716168335525) (lf 9372062977818008420398) (lf 101716168335525) (lf 101716168335525)) (node (lf 131405666967695) (lf 630578717978099720) (lf 131405666967695) (lf 131405666967695)) (node (lf 1135043461982863540) (lf 1071967769371164722) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1171595) (lf 8043618169236979400728) (lf 1171595) (lf 1171595)) (node (lf 11879653521) (lf 9150548944137946316878) (lf 11879653521) (lf 11879653521)) (node (lf 16443416725) (lf 738671712144621580) (lf 16443416725) (lf 16443416725)) (lf 1153060609606779068)) (node (node (lf 14161191059) (lf 9372026939125384740892) (lf 14161191059) (lf 14161191059)) (node (lf 4094124061) (lf 141303619878924) (lf 4094124061) (lf 4094124061)) (node (lf 1810525) (lf 1125990076326559758) (lf 1810525) (lf 1810525)) (lf 3408153)) (node (node (lf 1946329101) (lf 9371909846634584522782) (lf 1946329101) (lf 1946329101)) (node (lf 1630279) (lf 1107976778603741222) (lf 1630279) (lf 1630279)) (node (lf 16242262246) (lf 91270471368742) (lf 16242262246) (lf 16242262246)) (lf 3539285))) (node (node (node (lf 122887) (lf 8043744265628499492880) (lf 122887) (lf 122887)) (node (lf 15772000395) (lf 8855364996966898057270) (lf 15772000395) (lf 15772000395)) (node (lf 8781650092016033906830) (lf 8781289765007005958152) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140204310421719) (lf 9076707920249398837318) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 112710479093899) (lf 6715326497336932417564) (lf 112710479093899) (lf 112710479093899)) (node (lf 846777897163456660) (lf 9298239996915272777818) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 135804653068487) (lf 11007000588) (lf 135804653068487) (lf 135804653068487)) (lf 9445881518900173848766)) (node (node (lf 99516071190675) (lf 6715398556030482104350) (lf 99516071190675) (lf 99516071190675)) (node (lf 16980091053) (lf 10805690382) (lf 16980091053) (lf 16980091053)) (node (lf 14832803997) (lf 7748542316153569624078) (lf 14832803997) (lf 14832803997)) (lf 3309863)) (node (node (lf 4228112399) (lf 8855256902879259574312) (lf 4228112399) (lf 4228112399)) (node (lf 1035941177416278150) (lf 141304022384690) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7583899689) (lf 137449960325170) (lf 7583899689) (lf 7583899689)) (lf 3252619))) (node (node (node (lf 22541129293829) (lf 6862900447727854010392) (lf 22541129293829) (lf 22541129293829)) (node (lf 97318390243469) (lf 8855337977568157040698) (lf 97318390243469) (lf 97318390243469)) (node (lf 50033618231379) (lf 891802895300214792) (lf 50033618231379) (lf 50033618231379)) (node (lf 9445854497302812229816) (lf 16376217674) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 43433863536651) (lf 9371720694350722990108) (lf 43433863536651) (lf 43433863536651)) (node (lf 135252682399910) (lf 747686057956655112) (lf 135252682399910) (lf 135252682399910)) (node (lf 14564384969) (lf 1107962482066341900) (lf 14564384969) (lf 14564384969)) (lf 3285391)) (node (node (lf 5838725145) (lf 8855256897381701435422) (lf 5838725145) (lf 5838725145)) (node (lf 17114325179) (lf 909815645347594260) (lf 17114325179) (lf 17114325179)) (node (lf 14967070879) (lf 90169885999124) (lf 14967070879) (lf 14967070879)) (lf 3424565)) (node (node (lf 1319057) (lf 8855401018067335692328) (lf 1319057) (lf 1319057)) (node (lf 129207314784459) (lf 1157540566511796298) (lf 129207314784459) (lf 129207314784459)) (node (lf 140203907735759) (lf 1126015366570393682) (lf 140203907735759) (lf 140203907735759)) (lf 3441021))) (node (node (node (lf 110512261243017) (lf 6641611576436974796824) (lf 110512261243017) (lf 110512261243017)) (node (lf 131404458746023) (lf 9372062984415078187066) (lf 131404458746023) (lf 131404458746023)) (node (lf 1744981) (lf 1071931485487251464) (lf 1744981) (lf 1744981)) (lf 140204578791643)) (node (node (lf 1187857) (lf 8855274910680699322396) (lf 1187857) (lf 1187857)) (node (lf 12416622745) (lf 666609719321985036) (lf 12416622745) (lf 12416622745)) (node (lf 6107586635) (lf 666610813532012558) (lf 6107586635) (lf 6107586635)) (lf 3211535)) (node (node (lf 972878685320454280) (lf 7896107270340352737310) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1548473) (lf 16375906465) (lf 1548473) (lf 1548473)) (node (lf 1827025) (lf 9932521492) (lf 1827025) (lf 1827025)) (lf 3244363)) (node (node (lf 100616656707719) (lf 8043618181331607306286) (lf 100616656707719) (lf 100616656707719)) (node (lf 990906280989769868) (lf 2105588) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1153054011731607728) (lf 9224263840848648126502) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 9150269686876188377104)))) (node (node (node (node (lf 1138823) (lf 8855220860888101011472) (lf 1138823) (lf 1138823)) (node (lf 101716168319113) (lf 7896044233139708969014) (lf 101716168319113) (lf 101716168319113)) (node (lf 131406606491851) (lf 76974940848136) (lf 131406606491851) (lf 131406606491851)) (node (lf 2023543) (lf 1071972167417741362) (lf 2023543) (lf 2023543))) (node (node (lf 15944059559947) (lf 9298059816646293913624) (lf 15944059559947) (lf 15944059559947)) (node (lf 168228903354419) (lf 9298140911126400680014) (lf 168228903354419) (lf 168228903354419)) (node (lf 6376054867) (lf 7453151215494289850380) (lf 6376054867) (lf 6376054867)) (lf 115457138711704186634616894)) (node (node (lf 46731190542357) (lf 6641584558137745408030) (lf 46731190542357) (lf 46731190542357)) (node (lf 8389107765) (lf 90170759168014) (lf 8389107765) (lf 8389107765)) (node (lf 6241820749) (lf 8781397854696597929998) (lf 6241820749) (lf 6241820749)) (lf 3195163)) (node (node (lf 85837127663781805736230924) (lf 9371927861033094037534) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1468220762355195910) (lf 108862456250418) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 16577781959) (lf 11141414950) (lf 16577781959) (lf 16577781959)) (lf 3473761))) (node (node (node (lf 581639) (lf 6420169582758764707864) (lf 581639) (lf 581639)) (node (lf 128655344124076) (lf 8043744286519220420662) (lf 128655344124076) (lf 128655344124076)) (node (lf 5436416017) (lf 738671711876186120) (lf 5436416017) (lf 5436416017)) (node (lf 140204310192311) (lf 9076743949046417866822) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 112711552966797) (lf 7600770212876601507868) (lf 112711552966797) (lf 112711552966797)) (node (lf 3691405351) (lf 9372081028500401651824) (lf 3691405351) (lf 3691405351)) (node (lf 1108004270019068102) (lf 1125990076192342028) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 1056889)) (node (node (lf 117110136283283) (lf 8043564129339985739806) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228341807) (lf 141303619895310) (lf 4228341807) (lf 4228341807)) (node (lf 1826911) (lf 115458251046926) (lf 1826911) (lf 1826911)) (lf 3440941)) (node (node (lf 104464343359630) (lf 7600896320263237877800) (lf 104464343359630) (lf 104464343359630)) (node (lf 4899528713) (lf 1157540566243360838) (lf 4899528713) (lf 4899528713)) (node (lf 1958123) (lf 1071965573972082758) (lf 1958123) (lf 1958123)) (lf 3408249))) (node (node (node (lf 40134925950981) (lf 7822131139562495524888) (lf 40134925950981) (lf 40134925950981)) (node (lf 61026049777679) (lf 9298086856935755857978) (lf 61026049777679) (lf 61026049777679)) (node (lf 185823505596499) (lf 1071946880395362312) (lf 185823505596499) (lf 185823505596499)) (node (lf 69827377979483) (lf 16376283218) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 81605370723237347941498886) (lf 6862999529118679597084) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8120639543) (lf 909815644542287880) (lf 8120639543) (lf 8120639543)) (node (lf 16711885013) (lf 9076707888363561631756) (lf 16711885013) (lf 16711885013)) (lf 3350935)) (node (node (lf 1252030385236410374) (lf 7379535385880762466334) (lf 1252030385236410374) (lf 1252030385236410374)) (node (lf 12819226783) (lf 17248190484) (lf 12819226783) (lf 12819226783)) (node (lf 17114587343) (lf 11007066132) (lf 17114587343) (lf 17114587343)) (lf 3408193)) (node (node (lf 12080971941) (lf 9372026945722454507560) (lf 12080971941) (lf 12080971941)) (node (lf 981897982156300426) (lf 134153975898186) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 140203773485231) (lf 16778559610) (lf 140203773485231) (lf 140203773485231)) (lf 3359103))) (node (node (node (lf 900812294652502150) (lf 7600842268271616311320) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 3288719377) (lf 8855401035659521736776) (lf 3288719377) (lf 3288719377)) (node (lf 1531274456747122708) (lf 111059801817096) (lf 1531274456747122708) (lf 1531274456747122708)) (lf 9372081034555501134042)) (node (node (lf 82209907429036952849072140) (lf 9371846795140289593372) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16711622809) (lf 747686058225090572) (lf 16711622809) (lf 16711622809)) (node (lf 138003542139091) (lf 1098959682468478990) (lf 138003542139091) (lf 138003542139091)) (lf 3440913)) (node (node (lf 6107160605) (lf 7896125284738862252062) (lf 6107160605) (lf 6107160605)) (node (lf 1515697) (lf 141298384650278) (lf 1515697) (lf 1515697)) (node (lf 1810641) (lf 7453376399873705295892) (lf 1810641) (lf 1810641)) (lf 3391821)) (node (node (lf 127005875364007) (lf 8855337970971087274030) (lf 127005875364007) (lf 127005875364007)) (node (lf 61028197556295) (lf 141303620681838) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662547) (lf 130853024677926) (lf 16443662547) (lf 16443662547)) (lf 9371648630159615164432)))) (node (node (node (node (lf 872488965) (lf 9150404794865009737744) (lf 872488965) (lf 872488965)) (node (lf 828755251310133384) (lf 9297996782744185028662) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 122609439662223) (lf 9224002615577585745928) (lf 122609439662223) (lf 122609439662223)) (node (lf 69826975031351) (lf 1998898) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 42333143965709) (lf 9371873814539030609944) (lf 42333143965709) (lf 42333143965709)) (node (lf 11363464596172608782356) (lf 9372062995410194464846) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 7986733143) (lf 1098959682334261260) (lf 7986733143) (lf 7986733143)) (lf 140204578889951)) (node (node (lf 29139004465157) (lf 7527028273677414498334) (lf 29139004465157) (lf 29139004465157)) (node (lf 12685107381) (lf 88520215904270) (lf 12685107381) (lf 12685107381)) (node (lf 6241755165) (lf 945833992576712718) (lf 6241755165) (lf 6241755165)) (lf 3326235)) (node (node (lf 990879889489035404) (lf 7600842277067709333544) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 113812943986823) (lf 141301337702450) (lf 113812943986823) (lf 113812943986823)) (node (lf 991345) (lf 1125991177314582566) (lf 991345) (lf 991345)) (lf 3211631))) (node (node (node (lf 13355786375) (lf 7600761203478323494936) (lf 13355786375) (lf 13355786375)) (node (lf 1417261) (lf 9371909859828724056118) (lf 1417261) (lf 1417261)) (node (lf 16174948559) (lf 7748299118475156291592) (lf 16174948559) (lf 16174948559)) (node (lf 9372063017957968232630) (lf 135253218738246) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 918828892453707914) (lf 8855148809891132719132) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 7986405415) (lf 2105377) (lf 7986405415) (lf 7986405415)) (node (lf 5973401685) (lf 1098969577939058700) (lf 5973401685) (lf 5973401685)) (lf 2105593)) (node (node (lf 117110136348821) (lf 7379508364282998194206) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228309023) (lf 90169885859860) (lf 4228309023) (lf 4228309023)) (node (lf 6376087583) (lf 9224317870850037137422) (lf 6376087583) (lf 6376087583)) (lf 3506479)) (node (node (lf 999903581619609742) (lf 7600959370658021179432) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 14027399305) (lf 1157555959406379078) (lf 14027399305) (lf 14027399305)) (node (lf 1957999) (lf 13557334090) (lf 1957999) (lf 1957999)) (lf 3539321))) (node (node (node (lf 79791760605864921497911300) (lf 9150296712871999160344) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040468655) (lf 9298122885732774887482) (lf 16040468655) (lf 16040468655)) (node (lf 120410819158163) (lf 747672308289945608) (lf 120410819158163) (lf 120410819158163)) (node (lf 1702428837122097210) (lf 16376512622) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 113811198713999) (lf 8043600157037493141532) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825541145) (lf 1071945231127920648) (lf 3825541145) (lf 3825541145)) (node (lf 16711884953) (lf 16375709708) (lf 16711884953) (lf 16711884953)) (lf 3514795)) (node (node (lf 1253401) (lf 7896044219945569435678) (lf 1253401) (lf 1253401)) (node (lf 516153) (lf 91270472278054) (lf 516153) (lf 516153)) (node (lf 778321) (lf 1125990076729212948) (lf 778321) (lf 778321)) (lf 3522881)) (node (node (lf 30239321546759) (lf 8043618180232095678508) (lf 30239321546759) (lf 30239321546759)) (node (lf 1679437) (lf 14094180434) (lf 1679437) (lf 1679437)) (node (lf 140203773255855) (lf 135256306122870) (lf 140203773255855) (lf 140203773255855)) (lf 3539327))) (node (node (node (lf 106507) (lf 7600869289869380583448) (lf 106507) (lf 106507)) (node (lf 7583703057) (lf 9372026963314640552008) (lf 7583703057) (lf 7583703057)) (node (lf 121510330785941) (lf 137448081276936) (lf 121510330785941) (lf 121510330785941)) (lf 9298289549712696230074)) (node (node (lf 97316511015053) (lf 8043735265026314502172) (lf 97316511015053) (lf 97316511015053)) (node (lf 8254906427) (lf 909815644810723340) (lf 8254906427) (lf 8254906427)) (node (lf 138003676356811) (lf 90169483345934) (lf 138003676356811) (lf 138003676356811)) (lf 3178773)) (node (node (lf 6107160587) (lf 8043708244528061857822) (lf 6107160587) (lf 6107160587)) (node (lf 2105521) (lf 1157536166049300518) (lf 2105521) (lf 2105521)) (node (lf 2105561) (lf 9076707892761608142868) (lf 2105561) (lf 2105561)) (lf 3162451)) (node (node (lf 1035923583082487942) (lf 8855364992568851546158) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 61029271330887) (lf 141303754948726) (lf 61029271330887) (lf 61029271330887)) (node (lf 1126035163149394130) (lf 9224443984833743274022) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 7379409277394614468624)))) (node (node (node (node (lf 1006706695) (lf 9371864802941729341456) (lf 1006706695) (lf 1006706695)) (node (lf 11745468555) (lf 9150485880549023481910) (lf 11745468555) (lf 11745468555)) (node (lf 8191291231262545068174) (lf 639585917232857096) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140204444672215) (lf 135256305745970) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 81000833945388945089052676) (lf 9372026936926361485336) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 134702591025317) (lf 9150666042126304673878) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415303) (lf 90169349128204) (lf 135804250415303) (lf 135804250415303)) (lf 140204310388927)) (node (node (lf 10182836931263069331460) (lf 8043537107742221467678) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12685058221) (lf 909815644944941070) (lf 12685058221) (lf 12685058221)) (node (lf 16980353243) (lf 7453376396575170412558) (lf 16980353243) (lf 16980353243)) (lf 3490077)) (node (node (lf 1302559) (lf 9371729708147047514152) (lf 1302559) (lf 1302559)) (node (lf 127008023109831) (lf 16375881778) (lf 127008023109831) (lf 127008023109831)) (node (lf 991273) (lf 1343538) (lf 991273) (lf 991273)) (lf 3309935))) (node (node (node (lf 891803995215036551) (lf 6346391613663047041048) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 11879686285) (lf 9372026953419035902006) (lf 11879686285) (lf 11879686285)) (node (lf 14027432081) (lf 9076464691784659927048) (lf 14027432081) (lf 14027432081)) (node (lf 2039929) (lf 1098993771355979850) (lf 2039929) (lf 2039929))) (node (node (lf 25840603766799) (lf 7379454319987958022172) (lf 25840603766799) (lf 25840603766799)) (node (lf 1107989974287311014) (lf 725157614459142152) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 5973385241) (lf 945832893065084940) (lf 5973385241) (lf 5973385241)) (lf 3219847)) (node (node (lf 954862087519248530) (lf 7527091324072197799966) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8523341855) (lf 747686058761961492) (lf 8523341855) (lf 8523341855)) (node (lf 8523603999) (lf 9224443971639603740686) (lf 8523603999) (lf 8523603999)) (lf 3277107)) (node (node (lf 270353) (lf 9371864816135868874792) (lf 270353) (lf 270353)) (node (lf 1486230763086635018) (lf 1157560357452955718) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 69826438094895) (lf 1126010968523882570) (lf 69826438094895) (lf 69826438094895)) (lf 3309947))) (node (node (node (lf 92919001325703) (lf 6715371531134182948888) (lf 92919001325703) (lf 92919001325703)) (node (lf 12819226767) (lf 9298140900131284402234) (lf 12819226767) (lf 12819226767)) (node (lf 981902380739747986) (lf 9076545756577952743432) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 139105067163867) (lf 137455463252086) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 7600842263877932630150) (lf 7600896313666168111132) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12416639145) (lf 1157560353292206088) (lf 12416639145) (lf 12416639145)) (node (lf 6376087635) (lf 9076870017950147264524) (lf 6376087635) (lf 6376087635)) (lf 3260681)) (node (node (lf 119309428007049) (lf 9297996769550045495326) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564857) (lf 141301338374226) (lf 1564857) (lf 1564857)) (node (lf 729121) (lf 8781397857995132813332) (lf 729121) (lf 729121)) (lf 3260743)) (node (node (lf 1324087980348203014) (lf 7600878309163263246382) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 14832738507) (lf 1108000967859552338) (lf 14832738507) (lf 14832738507)) (node (lf 9372026984762365821102) (lf 11140481062) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 7379382255796850196496))) (node (node (node (lf 614411) (lf 8855256894083166552088) (lf 614411) (lf 614411)) (node (lf 16174686383) (lf 9372062994310682837068) (lf 16174686383) (lf 16174686383)) (node (lf 16443449557) (lf 738668413609689100) (lf 16443449557) (lf 16443449557)) (lf 14020102025499227422780)) (node (node (lf 7674566190327676371080) (lf 8855419025868775440412) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16845889723) (lf 17248124940) (lf 16845889723) (lf 16845889723)) (node (lf 1126021967399051474) (lf 11007016974) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3277079)) (node (node (lf 1270064574955225098) (lf 8043744273325080887326) (lf 1270064574955225098) (lf 1270064574955225098)) (node (lf 14228750536) (lf 17248337958) (lf 14228750536) (lf 14228750536)) (node (lf 9445732885817342951584) (lf 16375775252) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3293523)) (node (node (lf 3288670247) (lf 9371909855430677545006) (lf 3288670247) (lf 3288670247)) (node (lf 131405666967755) (lf 1157562559697469558) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104933028021) (lf 1071965570347876402) (lf 139104933028021) (lf 139104933028021)) (lf 8043492064049366286352))))) (node (node (node (node (node (lf 90117) (lf 7600842263873569800208) (lf 90117) (lf 90117)) (node (lf 92919941079177) (lf 8043618184630142189620) (lf 92919941079177) (lf 92919941079177)) (node (lf 122609439695047) (lf 7305541231908302716936) (lf 122609439695047) (lf 122609439695047)) (node (lf 1117027414004367540) (lf 1107996566926999602) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 13624270987) (lf 7600959361861928157208) (lf 13624270987) (lf 13624270987)) (node (lf 16174686377) (lf 9298122896727891165262) (lf 16174686377) (lf 16174686377)) (node (lf 9003002018649834406036) (lf 6124985642184786214924) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1153060609204125884)) (node (node (lf 14094074003) (lf 9372062967922403770396) (lf 14094074003) (lf 14094074003)) (node (lf 8389107771) (lf 1107974028415385612) (lf 8389107771) (lf 8389107771)) (node (lf 6241869909) (lf 7305658328797149446158) (lf 6241869909) (lf 6241869909)) (lf 3424537)) (node (node (lf 4093878293) (lf 8855419026968287068190) (lf 4093878293) (lf 4093878293)) (node (lf 47834058006599) (lf 1157560355305472038) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577847527) (lf 891803996690890790) (lf 16577847527) (lf 16577847527)) (lf 3318163))) (node (node (node (lf 2617368583) (lf 9150548910053085855760) (lf 2617368583) (lf 2617368583)) (node (lf 12550791307) (lf 9150512902146787754038) (lf 12550791307) (lf 12550791307)) (node (lf 5436465169) (lf 1098956383530893320) (lf 5436465169) (lf 5436465169)) (node (lf 135805995245751) (lf 9224281872839343685702) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 112711552835723) (lf 6862900449926877265948) (lf 112711552835723) (lf 112711552835723)) (node (lf 1098981675520925860) (lf 9372026973210245202010) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 9076798002144061571270) (lf 1071946880663797772) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2105473)) (node (node (lf 117108257235091) (lf 7379481342685233922078) (lf 117108257235091) (lf 117108257235091)) (node (lf 16980091037) (lf 17248141326) (lf 16980091037) (lf 16980091037)) (node (lf 16980353229) (lf 111060204470286) (lf 16980353229) (lf 16980353229)) (lf 3326247)) (node (node (lf 4228112399) (lf 9150404808059149271080) (lf 4228112399) (lf 4228112399)) (node (lf 1035945575462789254) (lf 909835987185123398) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 8120770601) (lf 909835987386449990) (lf 8120770601) (lf 8120770601)) (lf 3277175))) (node (node (node (lf 40133315338245) (lf 7379409281792660979736) (lf 40133315338245) (lf 40133315338245)) (node (lf 103915460010125) (lf 9150485882748046737466) (lf 103915460010125) (lf 103915460010125)) (node (lf 1522266157846528083) (lf 909817293809729544) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1153058410315055288) (lf 135253487173706) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 43432789794823) (lf 6862972507520915324956) (lf 43432789794823) (lf 43432789794823)) (node (lf 1515577) (lf 88519813251080) (lf 1515577) (lf 1515577)) (node (lf 16711885015) (lf 108861046964236) (lf 16711885015) (lf 16711885015)) (lf 3293443)) (node (node (lf 5838921753) (lf 9150404802561591132190) (lf 5838921753) (lf 5838921753)) (node (lf 12819292335) (lf 945844442366623764) (lf 12819292335) (lf 12819292335)) (node (lf 14967038159) (lf 891802896105521172) (lf 14967038159) (lf 14967038159)) (lf 3359035)) (node (node (lf 99517413531813) (lf 9150548923247225389096) (lf 99517413531813) (lf 99517413531813)) (node (lf 129207314800843) (lf 17248632906) (lf 129207314800843) (lf 129207314800843)) (node (lf 140203907735727) (lf 15973253230) (lf 140203907735727) (lf 140203907735727)) (lf 3473789))) (node (node (node (lf 756688309946753158) (lf 6715398552731947221016) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 131403384938639) (lf 9371864833728054919240) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544200349672429731860) (lf 134149545803784) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 140204578660539)) (node (node (lf 9346855575561) (lf 9150422815860589019164) (lf 9346855575561) (lf 9346855575561)) (node (lf 16711622837) (lf 1157506477490077708) (lf 16711622837) (lf 16711622837)) (node (lf 8255135827) (lf 7453151216593801478158) (lf 8255135827) (lf 8255135827)) (lf 3244303)) (node (node (lf 7969822190145161560200) (lf 8043681222930297585694) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1548465) (lf 17248977060) (lf 1548465) (lf 1548465)) (node (lf 2105567) (lf 1071938082557018132) (lf 2105567) (lf 2105567)) (lf 3260747)) (node (node (lf 127005875314855) (lf 9297996778346138517550) (lf 127005875314855) (lf 127005875314855)) (node (lf 1695823) (lf 17248993398) (lf 1695823) (lf 1695823)) (node (lf 140753663295664) (lf 111061815083046) (lf 140753663295664) (lf 140753663295664)) (lf 5829873768000938803216)))) (node (node (node (node (lf 1204359) (lf 9371729694952907980816) (lf 1204359) (lf 1204359)) (node (lf 6789194545579406164104) (lf 8043618185729653817398) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 122609439694991) (lf 8781280757807751200776) (lf 122609439694991) (lf 122609439694991)) (node (lf 69827109511255) (lf 1108000964973576242) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 15944059559941) (lf 9371864807339775852568) (lf 15944059559941) (lf 15944059559941)) (node (lf 168229171789875) (lf 9371927887421373104206) (lf 168229171789875) (lf 168229171789875)) (node (lf 65426781003847) (lf 7748299120674179547148) (lf 65426781003847) (lf 65426781003847)) (lf 115457138711704186097745982)) (node (node (lf 29138736029701) (lf 6715371534432717832222) (lf 29138736029701) (lf 29138736029701)) (node (lf 4094009373) (lf 141298251186190) (lf 4094009373) (lf 4094009373)) (node (lf 8389369941) (lf 9076545759876487626766) (lf 8389369941) (lf 8389369941)) (lf 3244315)) (node (node (lf 103914386137229) (lf 9372026940224896368670) (lf 103914386137229) (lf 103914386137229)) (node (lf 1468220762757849094) (lf 141300532297778) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 16577781927) (lf 1071947981786038310) (lf 16577781927) (lf 16577781927)) (lf 3490145))) (node (node (node (lf 4765048839) (lf 6715317487938654404632) (lf 4765048839) (lf 4765048839)) (node (lf 128654538801290) (lf 8855401025763917086774) (lf 128654538801290) (lf 128654538801290)) (node (lf 7583965201) (lf 6124985639985762959368) (lf 7583965201) (lf 7583965201)) (node (lf 135805189939383) (lf 9224317901636362715206) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 774704907479523466) (lf 7822131141761518780444) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 65424633258023) (lf 9372081032898448162936) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108007568621101254) (lf 747674507313201164) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 1056881)) (node (node (lf 99516339658901) (lf 8855220868584682405918) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228341791) (lf 1107974028549603342) (lf 4228341791) (lf 4228341791)) (node (lf 6376087639) (lf 8781596013080202592270) (lf 6376087639) (lf 6376087639)) (lf 3457325)) (node (node (lf 122056529404046) (lf 8043618178033072422952) (lf 122056529404046) (lf 122056529404046)) (node (lf 14027399367) (lf 13288874054) (lf 14027399367) (lf 14027399367)) (node (lf 16846250187) (lf 1107994370991112262) (lf 16846250187) (lf 16846250187)) (lf 3424633))) (node (node (node (lf 22541666230281) (lf 7895918115857467949080) (lf 22541666230281) (lf 22541666230281)) (node (lf 11142328850567662002214) (lf 9371873833230728282170) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 120410953392339) (lf 134151425556488) (lf 120410953392339) (lf 120410953392339)) (node (lf 69827377979451) (lf 135254024044626) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 81605370723245044522893318) (lf 8043591149838238384156) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 3825639465) (lf 945844441561317384) (lf 3825639465) (lf 3825639465)) (node (lf 14564368537) (lf 115458116829196) (lf 14564368537) (lf 14564368537)) (lf 3416479)) (node (node (lf 1252047977422454790) (lf 7527109338470707314718) (lf 1252047977422454790) (lf 1252047977422454790)) (node (lf 17114325167) (lf 1071945231933227028) (lf 17114325167) (lf 17114325167)) (node (lf 14966972575) (lf 1071946881200668692) (lf 14966972575) (lf 14966972575)) (lf 3440961)) (node (node (lf 12081004709) (lf 9298275998224501112872) (lf 12081004709) (lf 12081004709)) (node (lf 1053955576194228362) (lf 1107996569813041226) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 140203773452495) (lf 134156391841902) (lf 140203773452495) (lf 140203773452495)) (lf 3383707))) (node (node (node (lf 900812294652559497) (lf 7895990173451506008088) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 3288702993) (lf 8855419050058031251528) (lf 3288702993) (lf 3288702993)) (node (lf 14564368595) (lf 115457848393736) (lf 14564368595) (lf 14564368595)) (lf 9372081034555501134010)) (node (node (lf 82209907429036952849072136) (lf 8043699236229295472668) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1531963) (lf 88520081686540) (lf 1531963) (lf 1531963)) (node (lf 138003542139083) (lf 9076464695083194810382) (lf 138003542139083) (lf 138003542139083)) (lf 3457297)) (node (node (lf 3959660555) (lf 8043699237328807100446) (lf 3959660555) (lf 3959660555)) (node (lf 1515681) (lf 891803996489564198) (lf 1515681) (lf 1515681)) (node (lf 2105565) (lf 7748524305053594992660) (lf 2105565) (lf 2105565)) (lf 3457357)) (node (node (lf 127005338427527) (lf 9150485876150976970798) (lf 127005338427527) (lf 127005338427527)) (node (lf 43435743043599) (lf 1108016361022341230) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846348531) (lf 16375922726) (lf 16846348531) (lf 16846348531)) (lf 6198817656675055681552)))) (node (node (node (node (lf 1409359877) (lf 9371765723749927010320) (lf 1409359877) (lf 1409359877)) (node (lf 828759099802173576) (lf 9371783759039157452854) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 131405532684431) (lf 5460875831733246869512) (lf 131405532684431) (lf 131405532684431)) (node (lf 1684415537923153974) (lf 16509747250) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 42334217707533) (lf 8043744270026546003992) (lf 42334217707533) (lf 42334217707533)) (node (lf 11363464596172608782356) (lf 9372026969911710318676) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 7986667591) (lf 9076464693983683182604) (lf 7986667591) (lf 7986667591)) (lf 140204578889919)) (node (node (lf 46731190509573) (lf 7600815249972386922526) (lf 46731190509573) (lf 46731190509573)) (node (lf 12685107373) (lf 141296774037518) (lf 12685107373) (lf 12685107373)) (node (lf 8389369885) (lf 9529868302) (lf 8389369885) (lf 8389369885)) (lf 3391773)) (node (node (lf 990895282853224596) (lf 7895990182247599030312) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 127008023060679) (lf 1318962) (lf 127008023060679) (lf 127008023060679)) (node (lf 925769) (lf 108862657577010) (lf 925769) (lf 925769)) (lf 3244399))) (node (node (node (lf 11208351879) (lf 7895909108658213191704) (lf 11208351879) (lf 11208351879)) (node (lf 1351112876781576204) (lf 9298140897932261146678) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 14027448465) (lf 81372987424776) (lf 14027448465) (lf 14027448465)) (node (lf 9150697582724241866934) (lf 137452242026566) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 918828892453732493) (lf 9150296715071022415900) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 135802102669479) (lf 17248976929) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901719) (lf 9076545758776975998988) (lf 8120901719) (lf 8120901719)) (lf 2105585)) (node (node (lf 810733705035423890) (lf 8043591150937750011934) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 8523341879) (lf 90170759217172) (lf 8523341879) (lf 8523341879)) (node (lf 8523604055) (lf 16375726094) (lf 8523604055) (lf 8523604055)) (lf 3162419)) (node (node (lf 1318945) (lf 8855337967672552390696) (lf 1318945) (lf 1318945)) (node (lf 14564270217) (lf 134153707462726) (lf 14564270217) (lf 14564270217)) (node (lf 69826572574799) (lf 1071967772995338314) (lf 69826572574799) (lf 69826572574799)) (lf 3187075))) (node (node (node (lf 79791760605869319544422404) (lf 9297870665461944008728) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12819226791) (lf 9371909862027747311674) (lf 12819226791) (lf 12819226791)) (node (lf 120410953375891) (lf 7305658325498614562824) (lf 120410953375891) (lf 120410953375891)) (node (lf 1702429936633724986) (lf 135255903092846) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 113811198697607) (lf 9150404801462079504412) (lf 113811198697607) (lf 113811198697607)) (node (lf 8120639529) (lf 1157555955245629448) (lf 8120639529) (lf 8120639529)) (node (lf 1794139) (lf 135249326424076) (lf 1794139) (lf 1794139)) (lf 3547567)) (node (node (lf 1677893641) (lf 8043618172535514284062) (lf 1677893641) (lf 1677893641)) (node (lf 1056829) (lf 11007172658) (lf 1056829) (lf 1056829)) (node (lf 761945) (lf 747678905359712276) (lf 761945) (lf 761945)) (lf 3547567)) (node (node (lf 1324087980348211239) (lf 9371864818334892130348) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 12249052440094493458444) (lf 17248698450) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 9372026984762366017742) (lf 137455329378426) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 5829855753602429288464))) (node (node (node (lf 5033271307) (lf 7379517368183718068248) (lf 5033271307) (lf 5033271307)) (node (lf 11879702701) (lf 9372062992111659581512) (lf 11879702701) (lf 11879702701)) (node (lf 16443416787) (lf 1126034056389017608) (lf 16443416787) (lf 16443416787)) (lf 9372076526007534436538)) (node (node (lf 114908697059469) (lf 8043744272225569259548) (lf 114908697059469) (lf 114908697059469)) (node (lf 8254873651) (lf 945844441829752844) (lf 8254873651) (lf 8254873651)) (node (lf 138003407855819) (lf 891802895702867982) (lf 138003407855819) (lf 138003407855819)) (lf 3277077)) (node (node (lf 6107389983) (lf 8855364983772758523934) (lf 6107389983) (lf 6107389983)) (node (lf 2105505) (lf 945847192018108454) (lf 2105505) (lf 2105505)) (node (lf 1777825) (lf 115458653700116) (lf 1777825) (lf 1777825)) (lf 3195219)) (node (node (lf 1035927981128999046) (lf 9150512897748741242926) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 61028197523471) (lf 137455329353850) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104664576213) (lf 909835981346619442) (lf 139104664576213) (lf 139104664576213)) (lf 7526983229984559317008)))) (node (node (node (node (lf 73735) (lf 7896134284241535614992) (lf 73735) (lf 73735)) (node (lf 15772016813) (lf 9371846809433940754486) (lf 15772016813) (lf 15772016813)) (node (lf 8781587041621250719886) (lf 7305550239107557474312) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 140204444672183) (lf 1126035154961088562) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 81000834017446539126980612) (lf 6198817663272125448220) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915996881045) (lf 9372026971011221946454) (lf 103915996881045) (lf 103915996881045)) (node (lf 122609976631495) (lf 891802895568650252) (lf 122609976631495) (lf 122609976631495)) (lf 9445881521099734106302)) (node (node (lf 10182981059645284720644) (lf 9150341752166807830558) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12685058205) (lf 1157536164438687758) (lf 12685058205) (lf 12685058205)) (node (lf 14832853149) (lf 7748524301755060109326) (lf 14832853149) (lf 14832853149)) (lf 3211559)) (node (node (lf 253967) (lf 7379517376979811090472) (lf 253967) (lf 253967)) (node (lf 118211393151111) (lf 17248976946) (lf 118211393151111) (lf 118211393151111)) (node (lf 598057) (lf 130852890460210) (lf 598057) (lf 598057)) (lf 3457393))) (node (node (node (lf 1122313) (lf 6420178589958019465240) (lf 1122313) (lf 1122313)) (node (lf 12684992677) (lf 9372062982216054931510) (lf 12684992677) (lf 12684992677)) (node (lf 16174948553) (lf 9224038644374604775432) (lf 16174948553) (lf 16174948553)) (node (lf 13872528070710259286072) (lf 9076743951245441122378) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 43432789811215) (lf 7600815248872875294748) (lf 43432789811215) (lf 43432789811215)) (node (lf 135252682408119) (lf 1157503178686709768) (lf 135252682408119) (lf 135252682408119)) (node (lf 5973286937) (lf 9395650572) (lf 5973286937) (lf 5973286937)) (lf 3227907)) (node (node (lf 954862087519273109) (lf 7600878300367170224158) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12819325111) (lf 88520618557460) (lf 12819325111) (lf 12819325111)) (node (lf 14967070935) (lf 1108019658282156046) (lf 14967070935) (lf 14967070935)) (lf 3309875)) (node (node (lf 1319071) (lf 7896134297435675148328) (lf 1319071) (lf 1319071)) (node (lf 1486237360156401674) (lf 1126008769299300422) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1648379043718479918) (lf 14094205010) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3342715))) (node (node (node (lf 110511187370119) (lf 7379454317788934766616) (lf 110511187370119) (lf 110511187370119)) (node (lf 16040583343) (lf 9371927876426256826426) (lf 16040583343) (lf 16040583343)) (node (lf 1089988771796639890) (lf 909801896485994504) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 139105067032763) (lf 9224480053213180903534) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 7600842271574581174410) (lf 7822257242551085383708) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12416639129) (lf 725157614727577612) (lf 12416639129) (lf 12416639129)) (node (lf 6376087627) (lf 1108019658147938316) (lf 6376087627) (lf 6376087627)) (lf 3293449)) (node (node (lf 828750302635262088) (lf 9371783745845017919518) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1564849) (lf 1343649) (lf 1564849) (lf 1564849)) (node (lf 106390194915959185433296928) (lf 9076545763175022510100) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3293511)) (node (node (lf 100617059377319) (lf 7896026214343152943150) (lf 100617059377319) (lf 100617059377319)) (node (lf 13758980237) (lf 1157560358258262098) (lf 13758980237) (lf 13758980237)) (node (lf 9372026984762097385646) (lf 7453376409769309945894) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 7600743184681767469072))) (node (node (node (lf 9597722763) (lf 9150404799263056248856) (lf 9597722763) (lf 9597722763)) (node (lf 11879686313) (lf 9372081008709192351820) (lf 11879686313) (lf 11879686313)) (node (lf 14564368533) (lf 6124958620587021942796) (lf 14564368533) (lf 14564368533)) (lf 1711438235534327868)) (node (node (lf 7674638256168252850316) (lf 9150566931048665137180) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 137451705696443) (lf 1071945231396356108) (lf 137451705696443) (lf 137451705696443)) (node (lf 1126021967399051466) (lf 1071946880798015502) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3293463)) (node (node (lf 1270064576834273290) (lf 8855401012569777553438) (lf 1270064576834273290) (lf 1270064576834273290)) (node (lf 1671368) (lf 1157555957258895398) (lf 1671368) (lf 1671368)) (node (lf 1925351) (lf 135249863294996) (lf 1925351) (lf 1925351)) (lf 3342675)) (node (node (lf 3825541159) (lf 9371927869829187059758) (lf 3825541159) (lf 3825541159)) (node (lf 114912858300559) (lf 5239505895649074839560) (lf 114912858300559) (lf 114912858300559)) (node (lf 136905641074869) (lf 1126008766681628722) (lf 136905641074869) (lf 136905641074869)) (lf 8855148803294062952464))))) (node (node (node (node (node (lf 90119) (lf 7895990169053459496976) (lf 90119) (lf 90119)) (node (lf 97318121824393) (lf 9371864822732938641460) (lf 97318121824393) (lf 97318121824393)) (node (lf 131405532717255) (lf 7453115184498247565320) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135041812513849524) (lf 1126010965704917042) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1663115) (lf 7896107267041817853976) (lf 1663115) (lf 1663115)) (node (lf 32439284441139) (lf 9371909873022863589454) (lf 32439284441139) (lf 32439284441139)) (node (lf 1761367) (lf 666609714020384780) (lf 1761367) (lf 1761367)) (lf 2089087)) (node (node (lf 1220629) (lf 6346436652957855711262) (lf 1220629) (lf 1220629)) (node (lf 4094074925) (lf 725160913396727822) (lf 4094074925) (lf 4094074925)) (node (lf 8389369947) (lf 7453232281387094294542) (lf 8389369947) (lf 8389369947)) (lf 3490073)) (node (node (lf 4093878285) (lf 9150566932148176764958) (lf 4093878285) (lf 4093878285)) (node (lf 1468220762757857351) (lf 1125991177113255974) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16040911047) (lf 909818395200405542) (lf 16040911047) (lf 16040911047)) (lf 3375457))) (node (node (node (lf 4764852231) (lf 9372026932528314974224) (lf 4764852231) (lf 4764852231)) (node (lf 15772016779) (lf 9371873831031705026614) (lf 15772016779) (lf 15772016779)) (node (lf 7583965261) (lf 9076437670186895654920) (lf 7583965261) (lf 7583965261)) (node (lf 140204310323415) (lf 115462009143366) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 95118293082253) (lf 7379409283991684235292) (lf 95118293082253) (lf 95118293082253)) (node (lf 1098981675520925844) (lf 9298276037806919712880) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 999917878962176198) (lf 134151425589260) (lf 999917878962176198) (lf 999917878962176198)) (lf 1056895)) (node (node (lf 99516339626131) (lf 7600842271570151194654) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564735) (lf 1157555955648282638) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 1098989369282871310) (lf 14832738461) (lf 14832738461)) (lf 3375405)) (node (node (lf 6375858207) (lf 9371765736944066543656) (lf 6375858207) (lf 6375858207)) (node (lf 1035945575865442438) (lf 1157536168196784198) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16846282987) (lf 945864784405479494) (lf 16846282987) (lf 16846282987)) (lf 3309943))) (node (node (node (lf 22541666164741) (lf 7526983234382605828120) (lf 22541666164741) (lf 22541666164741)) (node (lf 846773498580074636) (lf 8043699252721969889338) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 185823237144659) (lf 945846090828759048) (lf 185823237144659) (lf 185823237144659)) (node (lf 1153058410180837560) (lf 1108019662308687946) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 43433863667727) (lf 7600842270470639566876) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825655861) (lf 141296371384328) (lf 3825655861) (lf 3825655861)) (node (lf 14564384921) (lf 1098987170125365260) (lf 14564384921) (lf 14564384921)) (lf 3318163)) (node (node (lf 3691241479) (lf 9297978755151535980574) (lf 3691241479) (lf 3691241479)) (node (lf 12819292319) (lf 1157540562887917588) (lf 12819292319) (lf 12819292319)) (node (lf 17114587351) (lf 909817294615035924) (lf 17114587351) (lf 17114587351)) (lf 3350935)) (node (node (lf 98967590600869) (lf 9371909852132142661672) (lf 98967590600869) (lf 98967590600869)) (node (lf 120410416439435) (lf 1071967772794011722) (lf 120410416439435) (lf 120410416439435)) (node (lf 132507191861423) (lf 1999012) (lf 132507191861423) (lf 132507191861423)) (lf 3506557))) (node (node (node (lf 900803498022609030) (lf 6862972505321892069400) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 8781505959783715618958) (lf 8855365006862502707272) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12544200349672429731860) (lf 7453376393276635529224) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 138005018534075)) (node (node (lf 26939175854089) (lf 9297996768450533867548) (lf 26939175854089) (lf 26939175854089)) (node (lf 12416524441) (lf 90170759151628) (lf 12416524441) (lf 12416524441)) (node (lf 8255135819) (lf 7748299121773691174926) (lf 8255135819) (lf 8255135819)) (lf 3293455)) (node (node (lf 2080612363) (lf 9150485867354883948574) (lf 2080612363) (lf 2080612363)) (node (lf 1548449) (lf 137449960325153) (lf 1548449) (lf 1548449)) (node (lf 1826977) (lf 134150351110164) (lf 1826977) (lf 1826977)) (lf 3293515)) (node (node (lf 127004935774343) (lf 9371783754641110941742) (lf 127004935774343) (lf 127004935774343)) (node (lf 61028331806795) (lf 16778535034) (lf 61028331806795) (lf 61028331806795)) (node (lf 16577896691) (lf 8781559997477323096102) (lf 16577896691) (lf 16577896691)) (lf 6862891436130552741904)))) (node (node (node (node (lf 1204363) (lf 7379517363785671557136) (lf 1204363) (lf 1204363)) (node (lf 828759099802173604) (lf 8855274924974350483510) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 131405532717199) (lf 1098955284019249160) (lf 131405532717199) (lf 131405532717199)) (node (lf 69827109511223) (lf 1126015363751493682) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 42332338626565) (lf 7896134288639582126104) (lf 42332338626565) (lf 42332338626565)) (node (lf 168229171806259) (lf 9150666037728258162766) (lf 168229171806259) (lf 168229171806259)) (node (lf 5839151175) (lf 81373255860236) (lf 5839151175) (lf 5839151175)) (lf 115457138711701987074490430)) (node (node (lf 46730922074117) (lf 6862945487022662680606) (lf 46730922074117) (lf 46730922074117)) (node (lf 8389107757) (lf 747686058359308302) (lf 8389107757) (lf 8389107757)) (node (lf 6241820701) (lf 891790796242960398) (lf 6241820701) (lf 6241820701)) (lf 3277083)) (node (node (lf 121506572181645) (lf 9372062969021915398174) (lf 121506572181645) (lf 121506572181645)) (node (lf 118211393167559) (lf 141300800766002) (lf 118211393167559) (lf 118211393167559)) (node (lf 15503777959) (lf 134151560003622) (lf 15503777959) (lf 15503777959)) (lf 3514795))) (node (node (node (lf 9597689991) (lf 6862891440528599253016) (lf 9597689991) (lf 9597689991)) (node (lf 128655344107658) (lf 9150548930943806783542) (lf 128655344107658) (lf 128655344107658)) (node (lf 14027448525) (lf 666607514997129224) (lf 14027448525) (lf 14027448525)) (node (lf 9372063017957968363734) (lf 130855172161606) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 918820095555379338) (lf 7895918118056491204636) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 7986405427) (lf 88520216551438) (lf 7986405427) (lf 7986405427)) (node (lf 1108007568553951430) (lf 91268860657676) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2105599)) (node (node (lf 117108525703317) (lf 9371729702649489375262) (lf 117108525703317) (lf 117108525703317)) (node (lf 8523341883) (lf 1157560353694859278) (lf 8523341883) (lf 8523341883)) (node (lf 6376087631) (lf 1098993767329447950) (lf 6376087631) (lf 6376087631)) (lf 3506477)) (node (node (lf 122058542678175) (lf 8855274917277769089064) (lf 122058542678175) (lf 122058542678175)) (node (lf 14564270279) (lf 17248600134) (lf 14564270279) (lf 14564270279)) (node (lf 2056427) (lf 1126008769500627014) (lf 2056427) (lf 2056427)) (lf 3449251))) (node (node (node (lf 40133852274697) (lf 8043492068447412797464) (lf 40133852274697) (lf 40133852274697)) (node (lf 91277957943850287122137102) (lf 8043735281518988918842) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 118211795902611) (lf 1107975677414391816) (lf 118211795902611) (lf 118211795902611)) (node (lf 68727731871803) (lf 9076870056433054236754) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 113809185431687) (lf 6863008536317934354460) (lf 113809185431687) (lf 113809185431687)) (node (lf 3825639449) (lf 10805641224) (lf 3825639449) (lf 3825639449)) (node (lf 16711885001) (lf 9076743917160580661260) (lf 16711885001) (lf 16711885001)) (lf 3449251)) (node (node (lf 1252047979033067526) (lf 7600896314765679738910) (lf 1252047979033067526) (lf 1252047979033067526)) (node (lf 17114325151) (lf 141303619944468) (lf 17114325151) (lf 17114325151)) (node (lf 17114587295) (lf 134151425654804) (lf 17114587295) (lf 17114587295)) (lf 3473729)) (node (node (lf 1368103) (lf 9372062974519473537064) (lf 1368103) (lf 1368103)) (node (lf 1053962173263995018) (lf 1157560357721391178) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 140203773452463) (lf 1108016361223667822) (lf 140203773452463) (lf 140203773452463)) (lf 3408255))) (node (node (node (lf 1138699) (lf 8043564126041450856472) (lf 1138699) (lf 1138699)) (node (lf 3288670225) (lf 9150566955237920948296) (lf 3288670225) (lf 3288670225)) (node (lf 134704738771155) (lf 16375676936) (lf 134704738771155) (lf 134704738771155)) (lf 9372081034555501002938)) (node (node (lf 82209907429036952849055752) (lf 9371864809538799108124) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094124083) (lf 141296639819788) (lf 4094124083) (lf 4094124083)) (node (lf 122610245066955) (lf 9224038647673139658766) (lf 122610245066955) (lf 122610245066955)) (lf 3490065)) (node (node (lf 6107389981) (lf 9371864810638310735902) (lf 6107389981) (lf 6107389981)) (node (lf 2105529) (lf 1157533967026012198) (lf 2105529) (lf 2105529)) (node (lf 1810593) (lf 108861583835156) (lf 1810593) (lf 1810593)) (lf 3490125)) (node (node (lf 819750800968704134) (lf 7896134300734210031662) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 61029271330891) (lf 1157560360137310318) (lf 61029271330891) (lf 61029271330891)) (node (lf 16577880275) (lf 135251071254566) (lf 16577880275) (lf 16577880275)) (lf 6715326490739862650896)))) (node (node (node (node (lf 1409392645) (lf 8043618164838932889616) (lf 1409392645) (lf 1409392645)) (node (lf 828759099802157192) (lf 7896107283534492270646) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 131406606491791) (lf 738668413341253640) (lf 131406606491791) (lf 131406606491791)) (node (lf 1684412239320891446) (lf 16778215474) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 42333143932933) (lf 8855401009271242670104) (lf 42333143932933) (lf 42333143932933)) (node (lf 1387141674337476628) (lf 9298140915524447191126) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 119311441748167) (lf 9224038646573628030988) (lf 119311441748167) (lf 119311441748167)) (lf 140204578824415)) (node (node (lf 46732801187861) (lf 7822176178857304195102) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685107357) (lf 891801246435426318) (lf 12685107357) (lf 12685107357)) (node (lf 14832853205) (lf 1071934784022134798) (lf 14832853205) (lf 14832853205)) (lf 3440925)) (node (node (lf 990895282853224588) (lf 8855220874082240544808) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 118210990497927) (lf 2105394) (lf 118210990497927) (lf 118210990497927)) (node (lf 925737) (lf 111061680865330) (lf 925737) (lf 925737)) (lf 3260783))) (node (node (node (lf 13355835527) (lf 8043483061248158040088) (lf 13355835527) (lf 13355835527)) (node (lf 1351112876781576204) (lf 9150666024534118629430) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 14027432137) (lf 8781316786604770230280) (lf 14027432137) (lf 14027432137)) (node (lf 9372063017957162926262) (lf 9224480031222948347974) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1171471) (lf 9297870667660967264284) (lf 1171471) (lf 1171471)) (node (lf 135802505322663) (lf 137449759055994) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973401625) (lf 9224119711366920847372) (lf 5973401625) (lf 5973401625)) (lf 3187075)) (node (node (lf 954848893111279762) (lf 6863008537417445982238) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 4228243487) (lf 90169886646292) (lf 4228243487) (lf 4228243487)) (node (lf 6376054815) (lf 135249460641806) (lf 6376054815) (lf 6376054815)) (lf 3195187)) (node (node (lf 270365) (lf 9150485872852442087464) (lf 270365) (lf 270365)) (node (lf 972891882211819656) (lf 141303620354118) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 69826572574767) (lf 134153975922762) (lf 69826572574767) (lf 69826572574767)) (lf 3219847))) (node (node (node (lf 92918464454791) (lf 9371657641756916432920) (lf 92918464454791) (lf 92918464454791)) (node (lf 11745419407) (lf 8855419042361449857082) (lf 11745419407) (lf 11745419407)) (node (lf 133605361344659) (lf 91268592222216) (lf 133605361344659) (lf 133605361344659)) (node (lf 140204713140459) (lf 16510779510) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 6420178585566483398790) (lf 9371765730346996776988) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8120639513) (lf 134151224229896) (lf 8120639513) (lf 8120639513)) (node (lf 6241869907) (lf 137448349712396) (lf 6241869907) (lf 6241869907)) (lf 3383707)) (node (node (lf 3825410057) (lf 8855274911780210950174) (lf 3825410057) (lf 3825410057)) (node (lf 96718788214909369626001440) (lf 108862658322502) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1056861) (lf 7305658332095684329492) (lf 1056861) (lf 1056861)) (lf 3211591)) (node (node (lf 1324083581899038726) (lf 8043708252224643252268) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 1495245659191222284) (lf 1157555960211685458) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 9372026984762366017710) (lf 1126035157779693686) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 6420151563962208682000))) (node (node (node (lf 122891) (lf 7600878297068635340824) (lf 122891) (lf 122891)) (node (lf 11879702697) (lf 8043708269816829296716) (lf 11879702697) (lf 11879702697)) (node (lf 14295916693) (lf 9224479997138087886856) (lf 14295916693) (lf 14295916693)) (lf 2072701)) (node (node (lf 114908697059465) (lf 9298122869240100470812) (lf 114908697059465) (lf 114908697059465)) (node (lf 11585104751533025091634) (lf 1157540562351046668) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9224371956933029675210) (lf 909817294212382734) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3326229)) (node (node (lf 6107389963) (lf 9371873817837565493278) (lf 6107389963) (lf 6107389963)) (node (lf 9445588753034933305504) (lf 1157540564095877158) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105553) (lf 9076743921558627172372) (lf 2105553) (lf 2105553)) (lf 3227987)) (node (node (lf 1035927981531652230) (lf 8855401021365870575662) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 100949364644900102929432590) (lf 141304023384186) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104664576181) (lf 945864778902454322) (lf 139104664576181) (lf 139104664576181)) (lf 7600770206279531741200)))) (node (node (node (node (lf 2617319431) (lf 8043708236831480463376) (lf 2617319431) (lf 2617319431)) (node (lf 12550774923) (lf 9371864823832450269238) (lf 12550774923) (lf 12550774923)) (node (lf 8781650092566125297806) (lf 7748272096877392019464) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 136905775440087) (lf 7748542346939895201862) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 81000834017453136196747268) (lf 6420178592157042720796) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 134702859460773) (lf 9372062999808240975958) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804653068499) (lf 909817294078165004) (lf 135804653068499) (lf 135804653068499)) (lf 9445881521099733975230)) (node (node (lf 10182981059645553156100) (lf 7379472335485979164702) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 16980091061) (lf 945844441963970574) (lf 16980091061) (lf 16980091061)) (node (lf 14832804045) (lf 108861181181966) (lf 14832804045) (lf 14832804045)) (lf 3227943)) (node (node (lf 516127) (lf 7600878305864728363048) (lf 516127) (lf 516127)) (node (lf 1035945575865450695) (lf 135250735710258) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 8121098313) (lf 16375906354) (lf 8121098313) (lf 8121098313)) (lf 3482023))) (node (node (node (lf 13745036271623) (lf 6641539518842936737816) (lf 13745036271623) (lf 13745036271623)) (node (lf 11611185293) (lf 9372080996614564446262) (lf 11611185293) (lf 11611185293)) (node (lf 14027399313) (lf 747687707224096776) (lf 14027399313) (lf 14027399313)) (node (lf 136905775554777) (lf 9224317903835385970762) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 43433863553039) (lf 8043537106642709839900) (lf 43433863553039) (lf 43433863553039)) (node (lf 135252279746726) (lf 725160912994074632) (lf 135252279746726) (lf 135252279746726)) (node (lf 8120901657) (lf 1071933684510507020) (lf 8120901657) (lf 8120901657)) (lf 3252619)) (node (node (lf 2080579591) (lf 7896026205547059920926) (lf 2080579591) (lf 2080579591)) (node (lf 12819325103) (lf 141297176690708) (lf 12819325103) (lf 12819325103)) (node (lf 14967070927) (lf 9224480000436622770190) (lf 14967070927) (lf 14967070927)) (lf 3326259)) (node (node (lf 1319069) (lf 8855364989270316662824) (lf 1319069) (lf 1319069)) (node (lf 1486237360290619402) (lf 1157562556476244038) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1648386740299874350) (lf 134154512793682) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3391869))) (node (node (node (lf 110512261111943) (lf 7600815246673852039192) (lf 110512261111943) (lf 110512261111943)) (node (lf 16040452239) (lf 9150666026733141884986) (lf 16040452239) (lf 16040452239)) (node (lf 1089990970819895442) (lf 945830694041829384) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 140204578857179)) (node (node (lf 7600842271574581174406) (lf 7896044218846057807900) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 16711622839) (lf 1157503178955145228) (lf 16711622839) (lf 16711622839)) (node (lf 8255168603) (lf 1126034056657453068) (lf 8255168603) (lf 8255168603)) (lf 3244301)) (node (node (lf 972865490711117960) (lf 7527172388865490616350) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1564833) (lf 2105508) (lf 1564833) (lf 1564833)) (node (lf 1827037) (lf 9224119715764967358484) (lf 1827037) (lf 1827037)) (lf 3342663)) (node (node (lf 96218610196615) (lf 9150404811357684154414) (lf 96218610196615) (lf 96218610196615)) (node (lf 14027432077) (lf 1157562557281550418) (lf 14027432077) (lf 14027432077)) (node (lf 9372022478413690945710) (lf 108862791794726) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 7895891089861657165840))) (node (node (node (lf 1155211) (lf 9371765728147973521432) (lf 1155211) (lf 1155211)) (node (lf 11879686289) (lf 8043744299713359953998) (lf 11879686289) (lf 11879686289)) (node (lf 16443482325) (lf 7453124193896525578252) (lf 16443482325) (lf 16443482325)) (lf 139105067245789)) (node (node (lf 7674638256168252850312) (lf 9298140883638609985564) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4094124085) (lf 1157555955514064908) (lf 4094124085) (lf 4094124085)) (node (lf 1126020867820241098) (lf 134151425605646) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3326231)) (node (node (lf 1270064576834289674) (lf 9150548917749667250206) (lf 1270064576834289674) (lf 1270064576834289674)) (node (lf 1736904) (lf 134151559979046) (lf 1736904) (lf 1736904)) (node (lf 1990887) (lf 137448886583316) (lf 1990887) (lf 1990887)) (lf 3391829)) (node (node (lf 2751782921) (lf 9150666020136072118318) (lf 2751782921) (lf 2751782921)) (node (lf 131405666967751) (lf 738667313829609480) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104664330421) (lf 945866977925742642) (lf 139104664330421) (lf 139104664330421)) (lf 6715371526736136437776))))) (node (node (node (node (node (lf 141837671120900) (lf 8043564121643404345360) (lf 141837671120900) (lf 141837671120900)) (node (lf 97318121808009) (lf 9372026952319524274228) (lf 97318121808009) (lf 97318121808009)) (node (lf 113813078204559) (lf 7748263089678137262088) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135043461982617780) (lf 14093533234) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1155085) (lf 8855337958876459368472) (lf 1155085) (lf 1155085)) (node (lf 1378133375436881971) (lf 8855419053356566134862) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 5973401683) (lf 7305577262904345001996) (lf 5973401683) (lf 5973401683)) (lf 69827243729007)) (node (node (lf 29139004497941) (lf 6420223629252828135454) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094074909) (lf 1157506477624295438) (lf 4094074909) (lf 4094074909)) (node (lf 6241869853) (lf 91268994875406) (lf 6241869853) (lf 6241869853)) (lf 3162395)) (node (node (lf 6241361933) (lf 9298140884738121613342) (lf 6241361933) (lf 6241361933)) (node (lf 1468216364308684806) (lf 1157562554328760358) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 16040911015) (lf 945847192219435046) (lf 16040911015) (lf 16040911015)) (lf 3408225))) (node (node (node (lf 319495) (lf 5829873772398985314328) (lf 319495) (lf 319495)) (node (lf 102266259734666) (lf 9371900852629469298742) (lf 102266259734666) (lf 102266259734666)) (node (lf 5436448785) (lf 9224011622776840503304) (lf 5436448785) (lf 5436448785)) (node (lf 140204310323383) (lf 8781596043866528170054) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 112711552868493) (lf 7526983236581629083676) (lf 112711552868493) (lf 112711552868493)) (node (lf 1499191) (lf 9372063014101892137072) (lf 1499191) (lf 1499191)) (node (lf 1108007568621101266) (lf 1107975677682827276) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 1056893)) (node (node (lf 117108525670547) (lf 7895990176750040891422) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228341815) (lf 134151224279054) (lf 4228341815) (lf 4228341815)) (node (lf 16980353181) (lf 9224281842053018107918) (lf 16980353181) (lf 16980353181)) (lf 3391789)) (node (node (lf 122608365592719) (lf 7379535391378320605224) (lf 122608365592719) (lf 122608365592719)) (node (lf 1646665) (lf 945864784204152902) (lf 1646665) (lf 1646665)) (node (lf 16040943819) (lf 13288898630) (lf 16040943819) (lf 16040943819)) (lf 3342711))) (node (node (node (lf 40133852209157) (lf 7600770210677578252312) (lf 40133852209157) (lf 40133852209157)) (node (lf 1433647) (lf 8043708259921224646714) (lf 1433647) (lf 1433647)) (node (lf 185823505580115) (lf 11006967816) (lf 185823505580115) (lf 185823505580115)) (node (lf 2056315) (lf 130855977467986) (lf 2056315) (lf 2056315))) (node (node (lf 81605370651179753903570950) (lf 9371729701549977747484) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 3825655833) (lf 891801246032773128) (lf 3825655833) (lf 3825655833)) (node (lf 14564368585) (lf 111060070252556) (lf 14564368585) (lf 14564368585)) (lf 3326211)) (node (node (lf 5838921759) (lf 9371765731446508404766) (lf 5838921759) (lf 5838921759)) (node (lf 17114325175) (lf 10805739540) (lf 17114325175) (lf 17114325175)) (node (lf 14967038111) (lf 945846091634065428) (lf 14967038111) (lf 14967038111)) (lf 3375425)) (node (node (lf 11544101029) (lf 9298239969427482083368) (lf 11544101029) (lf 11544101029)) (node (lf 1053962173398221003) (lf 1157555959674814538) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 140203773485263) (lf 16510124150) (lf 140203773485263) (lf 140203773485263)) (lf 3539325))) (node (node (node (lf 900812294115631238) (lf 7379481339386699038744) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 3288719405) (lf 9150512912042392404040) (lf 3288719405) (lf 3288719405)) (node (lf 1531274456545771540) (lf 108860778528776) (lf 1531274456545771540) (lf 1531274456545771540)) (lf 138004481663163)) (node (node (lf 44531361898505) (lf 9371783744745506291740) (lf 44531361898505) (lf 44531361898505)) (node (lf 16711622825) (lf 141298251169804) (lf 16711622825) (lf 16711622825)) (node (lf 121510733439179) (lf 81373390077966) (lf 121510733439179) (lf 121510733439179)) (lf 3408145)) (node (node (lf 3959676957) (lf 9298059819944828796958) (lf 3959676957) (lf 3959676957)) (node (lf 2105533) (lf 91270270042150) (lf 2105533) (lf 2105533)) (node (lf 1810649) (lf 1107966880112853012) (lf 1810649) (lf 1810649)) (lf 3342667)) (node (node (lf 100617059360903) (lf 7896107279136445759534) (lf 100617059360903) (lf 100617059360903)) (node (lf 52232104534087) (lf 17249026170) (lf 52232104534087) (lf 52232104534087)) (node (lf 16846332147) (lf 115459861659686) (lf 16846332147) (lf 16846332147)) (lf 8043483056850111528976)))) (node (node (node (node (lf 9799024774) (lf 7896026197850478526480) (lf 9799024774) (lf 9799024774)) (node (lf 792726454291169416) (lf 9150422830154240180278) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 131406606491847) (lf 9076428662987640897544) (lf 131406606491847) (lf 131406606491847)) (node (lf 66528440148023) (lf 15972810802) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 24740957921293) (lf 8043708241229526974488) (lf 24740957921293) (lf 24740957921293)) (node (lf 1482805) (lf 9372026966613175435342) (lf 1482805) (lf 1482805)) (node (lf 7986667603) (lf 8781316788803793485836) (lf 7986667603) (lf 7986667603)) (lf 140204578889967)) (node (node (lf 46732801155093) (lf 7379454321087469649950) (lf 46732801155093) (lf 46732801155093)) (node (lf 8389107741) (lf 1157516373229092878) (lf 8389107741) (lf 8389107741)) (node (lf 8389369933) (lf 909805195020877838) (lf 8389369933) (lf 8389369933)) (lf 3293467)) (node (node (lf 846764701413179532) (lf 7379481348182792060968) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 127007486189767) (lf 115459526115378) (lf 127007486189767) (lf 127007486189767)) (node (lf 1108016365720617126) (lf 1107976778805067814) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3539297))) (node (node (node (lf 11208302727) (lf 7379400274593406222360) (lf 11208302727) (lf 11208302727)) (node (lf 128655344124042) (lf 9298122883533751631926) (lf 128655344124042) (lf 128655344124042)) (node (lf 14027448521) (lf 7305577260705321746440) (lf 14027448521) (lf 14027448521)) (node (lf 9372063017957968363702) (lf 16376184902) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 918828891648401546) (lf 8043492070646436053020) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7986470967) (lf 88520619204628) (lf 7986470967) (lf 7986470967)) (node (lf 1777753) (lf 8781397853597086302220) (lf 1777753) (lf 1777753)) (lf 2105597)) (node (node (lf 117110136316053) (lf 6862999530218191224862) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228309039) (lf 1157562552718147598) (lf 4228309039) (lf 4228309039)) (node (lf 8523604059) (lf 9076743918260092289038) (lf 8523604059) (lf 8523604059)) (lf 3359023)) (node (node (lf 999903581619609742) (lf 9150422822457658785832) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 13490512009) (lf 1071965573770756166) (lf 13490512009) (lf 13490512009)) (node (lf 1925323) (lf 945866983428735050) (lf 1925323) (lf 1925323)) (lf 3506553))) (node (node (node (lf 40134926082057) (lf 8855148807692109463576) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702671) (lf 8043744288718243676218) (lf 11879702671) (lf 11879702671)) (node (lf 133605361361107) (lf 1125990075923906568) (lf 133605361361107) (lf 133605361361107)) (node (lf 69827243499579) (lf 9224480037820018114642) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 96217938927759) (lf 7896026204447548293148) (lf 96217938927759) (lf 96217938927759)) (node (lf 8120639541) (lf 17248092168) (lf 8120639541) (lf 8120639541)) (node (lf 14564270233) (lf 130851279847436) (lf 14564270233) (lf 14564270233)) (lf 3482023)) (node (node (lf 1252047979033116678) (lf 7822257243650597011486) (lf 1252047979033116678) (lf 1252047979033116678)) (node (lf 9371806279240076607646) (lf 1107974028952256532) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 778329) (lf 1107975678219698196) (lf 778329) (lf 778329)) (lf 3506497)) (node (node (lf 30239724216359) (lf 9371765739143089799212) (lf 30239724216359) (lf 30239724216359)) (node (lf 1053962173398212746) (lf 1157562556744679498) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 131407143362735) (lf 1126030759733182574) (lf 131407143362735) (lf 131407143362735)) (lf 3506559))) (node (node (node (lf 1006739467) (lf 9371729699350954491928) (lf 1006739467) (lf 1006739467)) (node (lf 7583703081) (lf 9298239987019668127816) (lf 7583703081) (lf 7583703081)) (node (lf 14832804051) (lf 135249057988616) (lf 14832804051) (lf 14832804051)) (lf 9372081034554964132026)) (node (node (lf 79724190736521) (lf 8043708243428550230044) (lf 79724190736521) (lf 79724190736521)) (node (lf 8254890043) (lf 891801246301208588) (lf 8254890043) (lf 8254890043)) (node (lf 138003676356819) (lf 747687707626749966) (lf 138003676356819) (lf 138003676356819)) (lf 3522833)) (node (node (lf 3959676939) (lf 7896134291938117009438) (lf 3959676939) (lf 3959676939)) (node (lf 1450145) (lf 909818394999078950) (lf 1450145) (lf 1450145)) (node (lf 1777873) (lf 111060607123476) (lf 1777873) (lf 1777873)) (lf 3359055)) (node (node (lf 1035927981531660455) (lf 8043708253324154880046) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 61028197556239) (lf 1157562559160598638) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846315731) (lf 137450094542886) (lf 16846315731) (lf 16846315731)) (lf 6862900443329807499280)))) (node (node (node (node (lf 1105927) (lf 9150485859658302554128) (lf 1105927) (lf 1105927)) (node (lf 12550791341) (lf 8855337975369133785142) (lf 12550791341) (lf 12550791341)) (node (lf 8781650092566125297862) (lf 6124958618387998687240) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1684415537855774774) (lf 1126030756914511922) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 42334217805837) (lf 9371909843336049639448) (lf 42334217805837) (lf 42334217805837)) (node (lf 101716973625493) (lf 9371927891819419615318) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415315) (lf 747687707492532236) (lf 135804250415315) (lf 135804250415315)) (lf 140204578693311)) (node (node (lf 46732801122309) (lf 7895963155152276619294) (lf 46732801122309) (lf 46732801122309)) (node (lf 16980091067) (lf 1157533965415399438) (lf 16980091067) (lf 16980091067)) (node (lf 14832853197) (lf 134149948456974) (lf 14832853197) (lf 14832853197)) (lf 3473693)) (node (node (lf 8117414157133615890572) (lf 9150368779262130241576) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 127007083520135) (lf 141303216980018) (lf 127007083520135) (lf 127007083520135)) (node (lf 991305) (lf 115459727441970) (lf 991305) (lf 991305)) (lf 3285391))) (node (node (node (lf 13356032135) (lf 6198817661073102192664) (lf 13356032135) (lf 13356032135)) (node (lf 11879686309) (lf 9298239977124063477814) (lf 11879686309) (lf 11879686309)) (node (lf 16174948557) (lf 1098959682065825800) (lf 16174948557) (lf 16174948557)) (node (lf 9372058511608756486326) (lf 115462277578826) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 25839664226315) (lf 9371657643955939688476) (lf 25839664226315) (lf 25839664226315)) (node (lf 104465954168998) (lf 725156514947497992) (lf 104465954168998) (lf 104465954168998)) (node (lf 8120901717) (lf 909804095509250060) (lf 8120901717) (lf 8120901717)) (lf 3195139)) (node (node (lf 954862087250813074) (lf 7379517371482252951582) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8523341871) (lf 141298251235348) (lf 8523341871) (lf 8523341871)) (node (lf 6375989279) (lf 1099009160492466190) (lf 6375989279) (lf 6375989279)) (lf 3227955)) (node (node (lf 270361) (lf 9371846801737359360040) (lf 270361) (lf 270361)) (node (lf 1663051) (lf 1107994370789785670) (lf 1663051) (lf 1663051)) (node (lf 62129856700463) (lf 1107996570014367818) (lf 62129856700463) (lf 62129856700463)) (lf 3277179))) (node (node (node (lf 110510650499207) (lf 6420223625954293252120) (lf 110510650499207) (lf 110510650499207)) (node (lf 16040452263) (lf 9150566947541339553850) (lf 16040452263) (lf 16040452263)) (node (lf 1089990970954121427) (lf 8781397851398063046664) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 140204713140443) (lf 16779214970) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 7600770206283894702214) (lf 7379535384781250838556) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12416639157) (lf 1107974028146950152) (lf 12416639157) (lf 12416639157)) (node (lf 8255152219) (lf 1099009160358248460) (lf 8255152219) (lf 8255152219)) (lf 3211529)) (node (node (lf 84628054252200188107194376) (lf 9150422816960100646942) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1564861) (lf 111061681578058) (lf 1564861) (lf 1564861)) (node (lf 1056857) (lf 91269397528596) (lf 1056857) (lf 1056857)) (lf 3227975)) (node (node (lf 1324087979945549830) (lf 9372026947921477763116) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 14027432139) (lf 141303620452434) (lf 14027432139) (lf 14027432139)) (node (lf 8855513644349823500462) (lf 891803990382493734) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 6715299469142098378768))) (node (node (node (lf 5033287691) (lf 8043600154838469885976) (lf 5033287691) (lf 5033287691)) (node (lf 11879702673) (lf 9372026965513663807564) (lf 11879702673) (lf 11879702673)) (node (lf 134704470319253) (lf 5460875833932270125068) (lf 134704470319253) (lf 134704470319253)) (lf 14020102025499227422780)) (node (node (lf 6493974569610265067656) (lf 9371909845535072895004) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16845873339) (lf 10805673996) (lf 16845873339) (lf 16845873339)) (node (lf 999920078253867210) (lf 945846091231412238) (lf 999920078253867210) (lf 999920078253867210)) (lf 3211543)) (node (node (lf 1270046982769180682) (lf 8043735266125826129950) (lf 1270046982769180682) (lf 1270046982769180682)) (node (lf 14295867593) (lf 11141390374) (lf 14295867593) (lf 14295867593)) (node (lf 1712289) (lf 130851816718356) (lf 1712289) (lf 1712289)) (lf 3277139)) (node (node (lf 1384489) (lf 9150548926545760272430) (lf 1384489) (lf 1384489)) (node (lf 114912858300615) (lf 1126035157578367094) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104933028053) (lf 13288128562) (lf 139104933028053) (lf 139104933028053)) (lf 7895918111459421437968)))) (node (node (node (node (lf 4764803079) (lf 9371873810140984098832) (lf 4764803079) (lf 4764803079)) (node (lf 15772115117) (lf 7896134305132256542774) (lf 15772115117) (lf 15772115117)) (node (lf 8781650092566125265038) (lf 78074452492296) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 136905775308983) (lf 111063962566726) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 95118293049483) (lf 6641539521041959993372) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702322458773) (lf 9150666044325327929434) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116164807) (lf 945846091097194508) (lf 135804116164807) (lf 135804116164807)) (lf 9445881521099197104318)) (node (node (lf 86321931657363) (lf 7895981169550786134046) (lf 86321931657363) (lf 86321931657363)) (node (lf 12684992669) (lf 1157540562485264398) (lf 12684992669) (lf 12684992669)) (node (lf 16980353237) (lf 1098987170259582990) (lf 16980353237) (lf 16980353237)) (lf 3260711)) (node (node (lf 778271) (lf 7896026211044618059816) (lf 778271) (lf 778271)) (node (lf 963883583378350214) (lf 141303753916466) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 8121098281) (lf 135250937036850) (lf 8121098281) (lf 8121098281)) (lf 3211639))) (node (node (node (lf 13745036271621) (lf 6715326495137909162008) (lf 13745036271621) (lf 13745036271621)) (node (lf 12684992653) (lf 8043681238323460374586) (lf 12684992653) (lf 12684992653)) (node (lf 1728595) (lf 90169080692744) (lf 1728595) (lf 1728595)) (node (lf 136905775554745) (lf 130855440597066) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 25840603750411) (lf 9371702679952213475356) (lf 25840603750411) (lf 25840603750411)) (node (lf 1107989974287311014) (lf 90170759118856) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564384981) (lf 134149814239244) (lf 14564384981) (lf 14564384981)) (lf 3260675)) (node (node (lf 3691241497) (lf 8043600158137004769310) (lf 3691241497) (lf 3691241497)) (node (lf 12819325087) (lf 891801246838079508) (lf 12819325087) (lf 12819325087)) (node (lf 17114587355) (lf 747687708029403156) (lf 17114587355) (lf 17114587355)) (lf 3391797)) (node (node (lf 1319065) (lf 9150512894450206359592) (lf 1319065) (lf 1319065)) (node (lf 120410416455883) (lf 945866983227408458) (lf 120410416455883) (lf 120410416455883)) (node (lf 140203907735783) (lf 1108000968060878930) (lf 140203907735783) (lf 140203907735783)) (lf 3416479))) (node (node (node (lf 110512261177481) (lf 7895963151853741735960) (lf 110512261177481) (lf 110512261177481)) (node (lf 105015105872015) (lf 9372026955618059157562) (lf 105015105872015) (lf 105015105872015)) (node (lf 1089990970954113170) (lf 9127215112) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 140204578857147)) (node (node (lf 7600842271574514024582) (lf 8043618171436002656284) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12416622761) (lf 725160913262510092) (lf 12416622761) (lf 12416622761)) (node (lf 67626072694859) (lf 738671712278839310) (lf 67626072694859) (lf 67626072694859)) (lf 3260685)) (node (node (lf 972878685320454292) (lf 7822320294045380313118) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 2105535) (lf 141303217422446) (lf 2105535) (lf 2105535)) (node (lf 1827033) (lf 945837291111596052) (lf 1827033) (lf 1827033)) (lf 3195211)) (node (node (lf 127005338443943) (lf 9371765740242601426990) (lf 127005338443943) (lf 127005338443943)) (node (lf 14832738445) (lf 17248927854) (lf 14832738445) (lf 14832738445)) (node (lf 13577380161132323012656) (lf 8781541983078813581350) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 8855121781696298680336))) (node (node (node (lf 13624254603) (lf 7600896311467144855576) (lf 13624254603) (lf 13624254603)) (node (lf 16174686381) (lf 8855401038958056620110) (lf 16174686381) (lf 16174686381)) (node (lf 14832803989) (lf 78074720927756) (lf 14832803989) (lf 14832803989)) (lf 9445872513900345000124)) (node (node (lf 7674638256168252833928) (lf 9371927859933582409756) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4094124077) (lf 134151224262668) (lf 4094124077) (lf 4094124077)) (node (lf 1126021967331868874) (lf 1107975677817045006) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3375385)) (node (node (lf 1286173) (lf 9298122870339612098590) (lf 1286173) (lf 1286173)) (node (lf 1736908) (lf 141303620091942) (lf 1736908) (lf 1736908)) (node (lf 1990891) (lf 1126034057194323988) (lf 1990891) (lf 1990891)) (lf 3424597)) (node (node (lf 97318121824421) (lf 9372026949020989390894) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912858267791) (lf 6124949611188743929864) (lf 114912858267791) (lf 114912858267791)) (node (lf 1135043461982863572) (lf 13556596786) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 7895963147455695224848))))))
set_option maxRecDepth 524288 in
private def p29308 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x399c3af4f278b0a1602792c5af0b013c8e1878f0a9e4316a478b4f1f81963c7638e8f1b8f421b8a78cc5af079d12262d583ce890f1224243855a9e2f160c2c04f158eaa1ae43af83b89e271a3c2c186369e23127c22f47438f961d0a37cc00105621be2787c1011e0d3c363ce87168d1b1a943464f0b8d4e144c1aa81890e921efc3894f01833600fc02080011e023c2615486f89e0305fc0708f009e0f11d422e4f05800605f438686c10ec60ef2780cf011e0701f40554f01847a3662660c07d047a02aa37cc1490df21b0438f81d68edf1f2c3b74cbf99822bac65f8c8519321794240829f0c0604ec31e863f02c13bfe03f83db01593bf614f81ca9df7162431945558e7e1d0436586cd0e921c541aa855503113be638f8ef78f2e1be277ac56306e60d7c0d64ef389c63aaa4d6c57506e60dc405380fa934f1acc35889af134e16744d64eaf8bda3aba778cecf070d3bbe3c1875a8d931c8c22486c90ef53bb601680d69dd70054774c733000e3b9e748870a9dcb003c01682129dab1acc3588ed48d8b001c361c6c50d8539f673e83869dc71b243914ee18e460e2c35ec6c90eb9046e08d81cd0d7a17ac2c18eae9dbf066c0be80cb0e123af63da86e08d7b046c2d286b30d5e1ab475e86bd0ba617642be8585048e19ac1758bad00563aa41558be29d533aa40ec46bd9d7a046c2d286b30d5e1ab435e866f0cd20bac2be85e70baa091c12e8bf105562b1439a86b90e3607640118b289d9f1d6c3c187208d7b0f8c75e81cd06be0db415c811b09a61af42798405077e2eb40158ecf17b63b7c35c87551db53b7e3b984471dbb11841bf4ecf8056169435986af0d5a0aac76786b90e6a0a34175866b0afa175412381d90e421b143ad8edb870e3b461d3837a9d9f00ac38d875503ae28d41c346bd89a60f8c75e811b0b4a1abc35685750ad6158c27b85ef0cd60bac2c08585083202047678bb9174a01e456287370d7a1d841de4ecf8ad6158c27b802b09a63b3c5e680791da20e1c76cc7551da71ae43af83bc9da30e9c1d48ad9005a3ab41be4ecf80562b147678734946b1acc35885a10b4628d275ec11b0b4a1abc3568b9f1736179c33484d31da63af45c680790b0216145c5802b1da13af61f184d309e610342028ebd17213b5e72e838a9da7046c2d286af0d5a2e6c2f3866909a61ac42ff8b9f0d6615c42b185d30bb216141238b8b00563b4c2798b910946122c22487730d721c6c3aa81d507123b562d085a315313b4e2b5856308e613da768cb8b171a0f8c1de875f1d9f1ae43aa8ecd89260e2a75ecb131716008c755c48b1d4b0e2c74dc4491cbb1d545acc7b50ee52cf63d0876082371abc35685ad02362bb675f8668958b0aac14641d3835a251a08dc5ad03a6046c2c085e717351ece1ed837e8237074c08d8b9a8e0f01c4378c181002a027208dc56b0ac63a6c27b85ad0d5e15f40e984d30d6217fc240857d0d5e1ac4300828f0bfe1184356866b06ce02145c882eb06da2cf4150811b048e08ac11e8aed00e2060400a817b023a1c1c35ac7b30de1046e2be86af0d6217fc23084470afa1abc3588601051e17fc23087710d6a1bc45ac8001002e0074011802b023604745628b13171605440c083af00ca03bc5764b598eee1b0435f87730d721c6c2be86af0d62180472e81d5168b07dc0e341d38ad6158c74d84f709a616b435786ad1d8215f433582eb1d9a3a945eb82a903a51cce0c0817a83a715f435786b10c020a3c2ff8085039a1acc2b8856306da0d7c14387330e6a1ad435c86f10e361e7c5a282b917b63af424284a30c2e18541cc839316b2074c2cf85a3142d2d662dc85b514412d162be86af0d62180414785ff08c216245d4802b03b2091c1158b59047a0a7c57a8eab16893af67598b1f039a163c01a840707960ddc1cf4ea58afa073435886af0d5a0db41af8ecf0892111c24284610bfe3b4414687350d721c6c7598b291d4a073435986ad06da0d7c15c8bf109162ed42038ebd0c16164451c4ed18d621ab415382ab0c622fc2767c7790d8a1cec154828c9d9b1ac43578bd517d217fc3008461051e3b22765c48b1d6d3b261458eb5088d3b1e3c187789d8b0efc1bf4ec38f2e1dda760ceb91d7f179c5f04ebd8d661ac43568a3b146a16cc5114ebb8056075a75cc5ad0b013ade224828d1d6b1de43c1873a9d67008c12481d89d631ed439a4eaf8d621ab41b6835f056e18ba74dce9b17293ab6228800e9d57060400a811c9d531c6c35c873505193a9e1b6835f056d3a6e2d685ef09e61abc356866b09a63a6a752c2b70c613a8e14381d91d43399c39a4e9f804600ac58b4e9d804e075a74cc1011d313a6e5e182eb00f23a6c1e8837f08e62f8274dc6b10d5e0eec3b086bd0e6e2f84300828f05153a6623a81389d2f1e5c39c4e9587763a4e00387611d231e8435d4e8f80ae03f2746c0ef005a01ec06c4e8b9cce0752744c61114012a463078a908ecb1e0c3b24e8780f20ef2742c035001d3a0e1f48e81877a39fe1c58e7d9cde1d7a73dc2b117c539e623985fe9cef0ac401381d89ceb060404e4e73805a003a738c07b001d39be3da87549cdb2f1c2708bd49cd72a2c2da8a869cd312943164e678f6a1c6a732c3e90715398e35986ad04ae1752730c389074e0df272fc02b03b1397614f823d167a2bb400a8071000d) (q (ReplayFast.packedGroup 6 0xed211cc861017a21c20adc829017a20c2095c0b5037e056c78484af0abe159c2b884cb099e134426281ab121e25844af8965114a1aa40958931059e08e419785090a1625744b3832306ea065419280a9123a0c1433fc29506aa155639f87bf0e910cbe35484690efa1b2c3c387a90ab6124431d423984f6247418282950e821b343948232838b066c01f804101ca06e405a801300220714323823905860d641b08f47065e20dc16f82d9107a20fc48382fb1e850cbe1b0835905ca3d4417d890c8473071437c819b008600fc02080e501ce06e40098011007621b47a98837108608e41978ae319022b8456f8c8303fe15541ba867f107a070c41c830b15c919fe19283070cfe212428681890e261b2c3a48355058a0b3c41f8851056a322626686428cff0c1c19284c706ee211428881890e261b2c3a48355058a0b3c41f8851056a190a2aac23b03960c4464282f310810cbe4218013002200ec197835b042a19fc323817f038620e47868555026919fe323817f0aaa04ea197c01300220cbc2438f3e865f05fc0098011000604cc09d810108c20cbc33f8c99193e0bcc2718775888e1c5e0be87158eea1c2e3d0870a8cff08ec0e5432f82fe1c5479f4239807600fc436819b038a3d4c11c803b007e010441b835b042a0384197455586be0d5c23f84810e2e19fc1878852847300ec01f886d0086210c0bf80e1002608e41978d4902fe155418c8f028aab191c0bf8c89026a1ecc1bf810107be0bec2aa4c8982fe0ddc573c07d0159155627e884102da2132197c17f198108e601f8043108603840098cc11a9204cc09d800d06ee02b20e2c6f902fe066c021803f0082039407381b9016a004c008803b04720cbc1ac8f471da6071441b884305be20f41838555040232246404555907a0c1c0bf8c891905071600582e105ca0b6c7a8890d12162b9c0e28c97193215540f94ed382fe3b4c41b82df026632041008c829da70dac0bf82e105ca0b6c7a8890d121e242c267815d02722b9c0e2848119492b9e0e48c97042e32640f78555855a162c653432f84721be40cd8043007e010407280e70372004c008803b10da0cbc1ad8ae70aaa20dc76988391e923c346464f4b887e040a786c30b025221242868f0c9da7003476981c319523d2c64b4ed383361554421800d1da632546418f4b8b5a0be4129822e9da720f4183817f191304ec38bc377108a14440c487170d9e1dac1ea4aff8876178a573c03b0022004c0dc80e5007e010c11c886d03363d4c4218aff191a05fc09a883906162b9a57fc03f007621b40cd80410022004c11c8f53106e05fc57f81c3190204d42408f5495ff00ec01f886d0336004400981b901ce0104021823901ca1be41978f5302fe000c0008133107a32546418c8504a616b417c8923045e210405e808502da0a147698c88865f066c1978555106e2bfc79fcf3f10713d260e582149e7f0c2c4218ae584661cac3678717031214342888ae510912bfe2aa817f090e20f418387150642214c353851303121c6436887c50ced1c56243871504f60dd456f813b09022bfa38acae3027612045804555837e3cfa197c17f065e20dc2aa883906161c547a48ae319022b7c64181ff06ea0c7442985131e1b08cc0c48f0d0e553d26185884302fe04d4573c2330e561b3c38b81890a222b961bb88448e2b04cc0e58c808aab09ec243813315c6320456f823b06e9121e13d831903862b9c5728374865f05fc7848f49095e132c26784d1098a24744b0895f12ca0c2c28686a903121c4c38a86cb0d9a1e1c3bf848708c508e60bf819b008600fc02080e50372038405a8013002200ec7a5800d015608e416183591e8e155441b82df05b220f441f8307120e3d0c10b832f1075241e1838f4e8aab0b0c17082e505b63d44486890b1212085c1838907065f0cbc2aa8294847303840bf800d015606e405a886d04720d6c1ae8f3f106e08f410a4f3f82b63c247ad8121099e0c1c4984239847208fc11e8f3e9ebf06fc784857106e93d760e182149eb706fc0ad8f090242048c26784d11262257c4b282cf0a1a3d5e0c482950e2a1eb43a04f4b8df205fc0cd8043007e010407080b5002600ec03e80ab015a08f47a583591e8e3d5c41b800f05be0b64099883f1a82354469f82ad0b5a07946a78f598bd616027abc36b02fe0b84172890f099e05741bb81389e9705fc070807d015608f411c886d1ea63d2a79fc2151e7d3d260df8f4902b521b605a81bb035221940b6886c9eab070c18c82a29ea73c24265887e9ea30c0416182e105ca0b6c484890b1e9f0a14193855505213d3624082a29e97085441b4f49837e3c242b884cb099e04e4487831904f60dd2447c1bf02b521b61ae80b503560d242af85410a963c2443680bd111d3d1e0dd81a89e8b3c2443fc4cf06f921961ae80b503560cfc1a4855f0a963c2443f80bd10c93d0e48682e510813d0629186829e7f3cf40d48375106e15c47844f3d837606fc41b4f3b852e3ce610081c89e6f04cc79981389247248c798883a96b32d6437b4ed382923b4c37b4f3587a20eea799c4cb1e113cc60df84cf02c13c260df81609e0306ec19f81a88dc31b843da875e997f2d6438d46f99e02010401f819b00223c2437c803b002605fc65f4f2f967a1dd2796c70f0f061ee2795cf1b0ead3c260008f089e53) (ReplayFast.packedGroup 6 0x65435c809f0dee052c259815d10921424197415d898e049c0078217066e20ea096c36b06c20b0c009803b0006000417082e505b60ba444d890f1216242448d84cf02ba04b448a84b702b60c1417e890502ee02a438489110d72142437b832f0295056e35482950e7e1b2c3a487a906aa0abc31d412b838a066c021803f0082039407381b90026004401d812b02b6209c0de823906ae07840c985210a4a0dfa0f0c3d304720d6c1ab819b007e00ec00880130372039c072804100860714095815b104e06f441b813110923d7441c81e1108a12bc186824b10a6149c0ca424b81c2078401d8011007e010c00981b901ce0394020819b038a04ac0ad8827106e08e41ad83d31eba02bc03f818d0262212442285091072000c000835305fe0c34420817710a60d0419e870910aa248c35c80bd0dee211c0a585330f3a213429e865b09f507860cd803f0076004400981b901ce03940208043038a04ac0ad8827106e08e41ab835b07a63d7441c81311092049419281bd108602d42928435032a028400785290e52211c1c8872b039a07840ee8923090e0bac1a782330a921c9420f86d50b621cbc125448786ae209c0de8525032a004c0018001108205dc1a0870910aa1ae435286f7090e052a394c35b017a248c0ee82128a5300ec00880130372039c0728041007e010c0cd81c50256056c41383d3024a08e41ab81bd0a4a0654050800f106e0d6c7ae88390262212442180b5000600041a982ff108205dc1a0833d0e12215449186b9017a1bdc423814b0722121e29984870a7a2134281879c890f10d4233c3db083102a60de8525015206521e9c23906ae066c01f803b0022004c0dc80e701ca010402181c50256056c41381bd107a119c0c985010a3614842928527109a0f4c42444678076004400981b901ce0394020803f0086066c0e2812b02b608e441e835b106e3d2411c8357033600fc01d8011002606e407380e50082010c0e2812b02b6209c0de8487109214a40ca85010a361494293884d07a7211442987290d4e1d0432686770f821f0c36686cf0efe1dac23384e107a514a60cd803f02b600ec00880130372039c07280410086071409584871092210c11c8529124602f4423842f06be209c0de80030002063405488450a121ca43a082eb0eda21541a786a5054e052437b86b90e1205e4297879d109613042a185788f3b12c4220855b08c61e2e3c3877d8f7e1df23b6c42f06be0c941a38549107e15e414884cd0d5221423a0c32500060004420817706760d04384883f10aa1ae416286a50dee0d540a5874f096214cc396c6d10f16156a294c33d0a522102394c50904720c940ad803b0022004c0dc80e701ca010401f804303360714095800300020d4c17e884102ee0cec1a0833d0e1220fc42a89230d7202f437b814b096214cc308855b0f0a1e1c36a86cb0f921da434483d309ca3c12243c23906be0d5c0cd803f0076004400981b901ce03940208043038a04ac0ad8827037a210c41b80b50a42131c0938195013e003c24382eb0a52248c05e8847085e1cac2bc81e10a920d3a294c32506860d2c41f88550d4a0a42243c03b0022004c0dc80e701ca010401f804303360714095815b1086131c11c8841067a248c19bc0bd108e10bc1c883b48473066c01f803b0022004c0dc80e701ca010402181c50256056c41381bd106e08e418d8487032614842928527066e21144298839061a14a2243c19b007e00ec00880130372039c072804100860714095815b104e08e418d81bd108620dc05a81250262212419b8839090e0dd413a8923017a211c39484af108a14943968194895f1424257472d885e02840078391076a0f6c2af84188e570e4401c4729807e010441b8827063606f41ba8275002204c419b883905fe0c3442088530a4e065417d85ad00fa08aa243c6af0d62214c428850b061a12dc23482350efe1eb43944337890e02a41bf42398076004400981b901ce0394020803f0086066c0e2812b02b620dc413883d04720cdc39581bd03260dd4292852704f621144298839061214a219bc19b007e00ec00880130372039c072804100860714095815b106e209c19b872b86c60c7c7a445298a1e12be11a83d50e5a1e343b643378372039401f819b038a00ec008801301ce0104021812b02b620f411c8827037a210c41b80e106ea09ec14182751072213c49183050d5602f44238337095e0654280852710a608d433d872b0f3a1f0a257c1bd031a12ba19bc6ab060a004400180010a5214f42a48543109a215442583370b6a1d040a486f70d721c240bb864f04661a2c2aa87248e830b1430883550d1a1d1c2aac7cb0f9112be217883d0af212bc26084cd098e212c428813710920b3c0068101065e02bc281884d077e13da11cc0130006000435186ad0d5e1ac442a885310a20c2416782950e7e1b2c3a48355065a0ccc0bb81490e1206a63da86f682b700ec00880130372039c0728041007e010c0cd81c5025602d40dd81a903560d141a4834d10ca0c941ab855d0abe15842a5815b032606543a088290d4a0a4411c88610aaa215c05e885c90c3219c05e88828aab0d6c2aa46f99b8213846dc45558262049401d86f901420dfa148c2fd058a0a141aa8555052120c63df873e905321bc05e88908e83218c05e88748df3003c268c213006e))) (q (q (ReplayFast.packedGroup 6 0x64a0cbc0a50d5a1ac453c86b314ee15ac1b9837106da0d9c4e9859d0b3e298c4dc821500be20640e988ed032a01f405740a58d621ab453c86b314ee0294059c59f137102961bd8197010e1ab43578a7b0d6629dc052803b00be20640dc8271085603b437386cb0e4e02cc50281c313a60c3411a40b38d5a0294030888b00be068c40c40a5832e021c35886ad14f21abc53d85750ae20dcc1b8836d0166206407e807b014a23b40588513061e070c50282cf034204140838536834306d47ab40a586e6065c2b58367014a2f8414a81ca8167065c2b5837306ce03840d081c301662f8414ac29f0325068635986ad14ee10ac13881b9032e021c3588a790d5e29ec351857106e60db45028309059e068c4458163020a0a5439f86cb0dce1d240748355016a1ab41b986d5034225b20d1c6ad0ad60dcc1b381a3020a041c1ea41a38d621ab453c82cf0d5e29ec18486b314ee10ac13881b9032e021c351856306e60d7c14a873f0d961b9c3a480e906aa02d40d181b112d9065e35886ad14f21abc53d86b314ee15c42b5837306da0d9c2ce859f14c626e42ed881903721da40e18a05061220a40cb88ed1062058c4458107169120c6167803b00c2222c25e810702ae1c0614a88310e0120a61bf848117c1204e2d48e6289a315d42b8837106da0174268479b806e084a3b4c6ad0d6229e43598a770b3a298c2cf89b90bb620642b5837306ce274c57c8be1011e23b477e81968bb715d41b9837100be03fa29bc163111512ce5bc82b9084b0aac06743d5832623b2169c6cf0f3509be1b8836700fa09120e9c17f0462023c0598af8834b00cc00740d186e20db477240cf8d661ac43568a391476033c2ce8a1a819f074c1bf81a5007615d42b883b50d5a1acc51c86af147a074c50e8ab1084a143c0d2803b0d6228ec351837106da12cc2cf89a5042a084c2c681f505a6021c2ed83d504de1da436587870ab6033c11e80ae819f1ab42ba837306e203f406880cf0a6d0b4e35681d3143a069401d857506e60dc407f82d31025176e356837300f61b54591819b128d12ce35681a50076158c1b9837106da0d9c1af8035072a06c47af8a31128e050443e41d38d5a1acc51c86b11476074c2cf89a483a7069401d86ad0d621abc2b8856b06e60dc41b6836717c208541bb8a270c0e0a7c5a4816310fa04240e9426f834a00ec35686b1147615c41b9836d096612f4518887d072a058c091800e834b2b3c35686b314721ac451d859f134a1abc51e826f00c2017c43e8813036e10ac0d28a1d0a1e0b4c04380ed0dce1b2c3b483d485a71ab42b5837306ce2be40488828834b1ab43598a390d6228ec2cf89a500be204c030887d05a609bc2b5837306ce06941bb8af90bb6273c04788288bb71ab43598a390d6228ec2cf89a50d5e0dc41b382450bb6070c30341a58d5a1acc51c842b0d6228ec25e81b70ad60dcc1b3808701da1ba437586cd0d9e1c0c3a6878902ae04140d281d3832623520d2c6af0d5a28f4351856306e60d7c289830f0ab60d540d281d28147028c00742d385a60b544d2806110f909be1378271134a017c409483d89ca2f023e5c7bf0f791f262ba837306e2029c07f47c38bd239e22edc6ad0d6228ec3598a390b3a286c2cf89a500ba1f0a29bca250a6e251a2ecc5db0af617623e1c7cb0f861f2241cc081001d1f0e58086ad107223540c08b4d02021f0a41cc56b06e60d9c0ca47cb8d5a15ac1b983670f9620a60ca88d48f971ab42b1837306be1f2c509816703a51f2e356856306e60d7c3ce81ad16fe251c2c6819b03ea095459447c996021ab42ba856b06e60dc41b3819511aa003c0408b290daa03ec4a3881302ce023c05c8a13139e085c4ef47c397ae1ab42b88563176a12942468a308f3b0d9c1af811b05f51e2e03b83b88eef2ef41f48bee8edb11243b5c0070eee1e5c35f47418b06174a397c6b30d5e1ab42d285d30afa19aa391c58507491af639186bd07111cae1548ea88e53137c22347258d661ab45e18bdf0b52174c2ec858504ba2eb41f58b228e131ab42a485788def146c0ca415d8ac61ab40ae46d586be158c0d746b9897e0df2318c55b0f1611a2092c31b037a04940c945e3837a064a125c24b09ed14a605e80bb107514062f38580895f1d541c44487898e120a0f0c42f0a7a0cbc0f08579077e131c1bf43d38d662bfa1a9c5630aca0dd219bc6b30bc50cbe28a851706fd0c1659b8b3306e90bfe1df841885d316a42ea42c3908e02e443442918e920d520f0c42f03c215e2125c45908b617bc27d42398bca18ba0d5c1bb035507861d68418838b0e44007415d8832107c2d385d482b718c42be8634825b0aa46ad412b8da61e3a073ceb10ded0396021803f0082039407381b9016a004c001800103360714095835906c20dac7a3812d104e20dc16f82d905ce20f441f88510d5207840bb87090d721bdc0a5815b0326140428d8521109a2124295879c82b706e407380e5008200fc021819b038a04ac05a83591e8e04b441b82e710a20004001801305be20f416c883f0d5207840bb87090d721bdc0a584b3058605740ad41e1864e0a420aec1b901ce0394020803f0086066c0e2812b016a0d647a3812d106e0b9c42882df107a210c413836b06c20b0c009803b00060004182830905fa20e44298f4302ee02a42938709108a) (ReplayFast.packedGroup 6 0x256c0b48a5a85471abc35685e70b5a19aa090c56b0ac6048427c85e90d621abc75685fe85270ddc2ff412181020484042857506e20dcc07d856b06ce065435683e1014a074c1108af901261fa2110caf903022d22090c121044109be1d78066846b05b40b3898884433a9c25985e50ed1048604285630aea086408f841d043a08842b5836706e606542c681f5074a0a9c24282330b0213dc2f38121046a2fbc5cb8e6d17aa0bcc75b423580ae1ab42db8be71786139454541218d5a048446341c58b0a174a090c6ad13f605b44f240938122024c46040578d661ab42b5837306ce015c09081951201057609481ec82431ab4359815d1526048435986ad0ae215ac2b1837306da0d7c0d6898b02ce05a452f8aa309f613dc3338235113211d40af415d82421abc35686b315520c3c28986b1154e1a8c2b8856b0ac60dcc1b6835f096e06b44c58169154613ec27b8647087e19dc3e086cd0efe0574232412986da0d7c15b858b0575048635986ad0ac60dcc1af81ad1316071404281290242003a11ac6ad0d660d7c2b18373035a262c2b88141027e2a6c067844b094e18ac11a41298d5a1acc1af856306e606b44c5816714be1abc554830f0a261ac455386a30ae20d9c17d864709e6040c082826f152604a40918a0711320b3c25e81410cee2a6c3de84a70d9618243d4863a84df1abc35686b315520c3c28986b1154e1a8c25b86770f821b343bf846882431ab4359835f0ac60dcc0d6898b0242066c0bf80570ae20db42138add03022c1c1498f0904de2ca2149c0170d661ab40b2857506e20dcc02b80fb104a066c56e808b000e1afc360873903022c1c005816702fe2264099813f051e0a1c58942358c461602090c6ad0d660d7c2b18373035a262c0cd80570aea0dc41b68367161600b401980ff1ebe082c4128899024227220cbc02d10710576082810902be2262093c085001d016e2f285fe80af1abc35686b315521ac4553815d140e3bd44c5805b11320b5425e80870d460db41af813f019e0aec304863b0f521b2c389812700ae2402093c1b70a26041c43040578d5a1ac43598aa700b6226416a84bd0d461abc554815d140e3bd44c5813f019e0db41af82bb0c1218ec3d486cb0f7a1cfc18480570ad60dcc1b38193020a0a4c0cb800f024e2a4c28586770c8e0bcc11a4197814220a20aec19706da0d9c0ae8267054505760ae819704cf08f40e341c582d22a8a0cbc6ad0d660db40cb8f5513ae3bd44c5805b038a22620cbc267053e057635686b31dea262c02d88990d621abc1b6835f032e17fc2f282bb02b9099e35686b31dea262c02d889906da0d9c15081c313ae07160e2815c84731ac4356823884671ac435787c2838b1abc35686b315520c3477a898b038a1ac4553805b11320b540db80870d46076c4ff833504ce0d543a486cb0e4e08ca135c7ad0e0509a63a58354846b0bec52f41c580b61ab435988990d661ab42b1837306da0d7c0d682b71316057609f80ce823f1acc356858505d1015e08f84270d5a1ac43598aa70aea0dcc1b880fd00ae015414a411f8d5a1acc412811f02ba01745388429005e00ec1b8836d041a1ab4359805b113206dc04386af155208f44eb830d04d608cc07687270f7e1b9a0aec11f0d5a1acc412857506e20db40e2826914e210a41f8821303ba07940ae823487e3002c004803301a109a6268811e846b047c35686b3104a1ac4553805b113212f40db80870d5e2aa43518a8f046a27fc2ec80bd04d22c9458b80e907e20fa43758b1b0d9e0f6c3c480a50a1e156a11ac6b30d5a0dc41af81dd04ca16a42e941c586e20db43cd411f8d5a1acc412805b1132272408f8121846a012c2ba8571076a002c00486b30d5a158c1b9835f038a00d45478abb036202ec4c5411f8d5a1acc41289c904da016c44c804b0d622a9c16a84bd036e021c351802d006200bc08f80ed0dd21b343d581210c1218ea08fc6ad0d6615d408f4467836e055c07687030f5a1ba2213c035005a00cc2ba857106e20db410983b50469048635986ad0ae2158c1b6835f09560afc54d8143019d047e2b18423084e2a3c23380a480b70dc41b6836706be3d7c04386b30d5a1ac4553807d023e003c02c805b0529047e1b9836d0ae2057c08286af0d5a1acc55486b10d4615ac2b1835f0202048c090811f035a2a4c50386071202262c28583091566218438c81690da22a8c3e284f90c8e19da382c78d0e09069604181a490c704a40074861861e06221eac10108b50a5635986ad052a16741ea42958d661ab414a8a7090bb1b3c3754857801e00b41da48558c2e214639a879f8f6a1e7a424c2030391211635886af0d5a1794316862f0c021214153828f1063111475a828890332e541b6835f05762f8c15680ce8ed31ac435685890c5d1bbe0eb871f1d2e0a22369cbad17a6122c5f145378afe17fa259cb9517c60db41af84b287ab168c4e442958b3e26da137c00b053e04cc02c81c8846b1acc35886ad154e27242d18a7083a712041bf41a385f608ba0cbc36d06ce3d3415040b38da61bba052c6b10d5a29e43598a77016602940cb83710d5a1ac453c86b314ee0db410a81a30b3a298a0d1c36706e20294122826f0d5a021c01d86b114f21acc53b856b06e6017c0308819015a222c0dc8271085603b425e82d50dd21b343818157020a)) (q (ReplayFast.packedGroup 6 0x2ef45c586b30d6215ac2b1836706be0bec27c87aa8e3703442c180970af61acc35886ad0ad6158c1b3835f05f613e411782470e360a9c0ad848517ce1cac5bd8b6916ea138c179844914aa295c52d87730b3a16cc3da875507091cae015872b172e207c5c8472b8056025c2bd872b0eb60f8c1f483cf1782207e27188ee8eb700ac1c587570eb61e843c187930e4216ec2ca81d48e571acc3588bd505e6138c2248a5514ae1dcc2cf8e8a8e37025c2bd836706be0bec11782470ac615ac27c86b30d621c6c3958b6916ea1eae27182f314aa164452b472b8afa1ac4357802b03b21c843c18779120a2e44271844708c217fc5cd471b812e15ec1b3835f05f608bc123857d0d621abc5c38ba100561c6c0ec40d181a22ef45c58b6d012e15ec1b3835f05f608bc1798247004e1caa094c6b30d6222da068c6b10d5a034409446c383b218ae00386c30e41034604b857b06ce0d7c17d822f048e160c2be86b10d5e18ac48a881f0f562e1c5b482f301a2113448dc5ff16fd1eae1548b9481a3025c35880d10f56269c3d685a10b3e290a40fc36706be0bec35986b112362e1c5b482f3103d246e0678485012e15ec11782470d661abc01581d90e421e0c3ad838b07120f8c1f485b3074e283451b864b179e219478c845301a124565f78b7b172e00ac488c2f30e5523fe47f858e900700ac401471b8e361ed439a8289051e18045fa442586be0db415c8bb1177a2ee45b684251715243634387a10f2616f2484cbf917062e7c0158904920f0aac482c2f31d5124065d8849317d923fe1af8b23012e15ec1b3825d034523be22487730f6a1d5438d838b071216dc2cd81d4900f1acc356880713d923b65168591145523a61238ea891cf287c3068a8091ab1acc3588a990c1a28aa412c6b31049231e24688c5805221f2404c035101123061198b7e8f5b0a5435986b10f5a192c4d38a5d0b4629023d6c6b30d621abc3d6482593823b5453442958d621ab402b8295104a168453948838d661ac444148bf8b3e16844f548b793fa26542d189e891330d7c1b682b9164a2c3c5968b13084b1a1c21248918d621ab402b8a9d0b3e2712445c48d0891220e4fb89930b3e27d2094c12902b521f61c58871800e1d543da86b6895f1ed425748658d661ac44328a35142e167c50c486f80562fe45d08bdd0556122c364c6c903b121b65fc8ba105563aa2433c5931369219635986b11342268c2ce899a90c328ac42bc99f0b3e28b2414c9bd137e16744d848258d621ab414a89cc903f28342c88a0e90171a1c2de4809812e003a0b0c6b10d5a0582403ca850b6a29fa0b0c161100e183430589da900f1ab43588161019e183c4fc47918f6a1e42401cee103b11fa62ce89c28f870aac5c847c197e208cc5ed47bf952a192c54b47bd890a0e2a3d6caa5138e168c53747ab812e15d42b888568f5339ec5bc478d8d5e033c505864914210b3e327864d059d1dfe1198be08ed31d24545864b15111d2e2ca8a9e8e931abc3568a4714961924524472789ca0ef238cc5b3101202ec49547038aea158c2c3858d082d16de2dc85b700ad025e03e85750d5a15f42bd86af012e19ac042856b043a0f8408d857116ba071c5bc858d04060ed41bd422396f6080c56940978102021403e82230d661ab42ba85630b0a10642ec8219164615ac1f084fb178615ac1b38373032a2be45f384e50e062754477809714e91c0e1f58bac844702142b5856309f60dcc04086d506ce01f40ca83710aea03ec356835f083a1c0c5e78b1b178e1c641118265046a162c3438bcc8e331acc35687190e4e2dc41248809100616cc40547278d5a16342c58ba5179a0fcc343881e8e331acc3568719017602f449585b312591c0e042856b0ac613ec1b980810daa01f41b8857501f60d7c381872707de0fac5f78bb109ca1634132873f8e721fe406288068e7302ec05e89288e4f1ab41b8835f164a2cbc1f484e5162e16342c48265165a1a1c02b85b713f51c0e0428563010215d420e856b09f60dcc36a836700fa06541b880fb0d5e1ab43818afd164a2fbc2728a8911de2a2c40e89710c96023c05c8a4713aa085c4f74703810a15ac2b184fb0e062f9a38cc713017223140b489ee8e271acc356897512e616d4492470389ca1acc35786ad150e2a2454585b50c9627bc1118a468ddb066c01080cb000e3a4437146eb836a042416881568be717cc2c046e984fa03ea373c5bb07721d943cc46d18a7e1a820b0c9dd1d1227da02cc05902c10bfe21682fe8d9f10d428b85788d9b10f407d4679861e19e2365c55d0ac20f82360c4c10a8610bc2bc46bd86ca15b41b9865b0d0114460dc80910a220622351c1b50616023c0c44667800e3b9c0bb450f8bd2040423b845c89a301fc1e444b7898a057a214c6bd03ad109e12a822e87e301f4007433586e61b52186c78d0dd90ba61b9857506e23a3a074c271085603a2167c6b10d5e1ab4555859100ad0a8e1d7837a84431e3438c41218bca1602052c3af00d1024e1b3835f02420bec090811b0bce024c167858d16f1024e2f381d301260a8c2c4858d0965024e02b80a50ad60d9c1b981950d621ab41108af91206024c3f4859f0b3a22fc2ed88e8859f15d42b58f2507c10a8e10f8580824315ac1b38373032a1ab415181211dea08d611a88ff11ce05cc45b4235846a) (ReplayFast.packedGroup 6 0xed4174c02f001d05860b088c1018506c63d4890882c3034405a835f06e2058413285830362030c21f87c08363034405a835f06e20584132858306da0ae42bd811b0b0a173c04b86b10d5e0dcc1b381b1052a1de4432860d05562e845c583eb171a0f2c17d86d5045a1eb44d688090b4222644d741b181a202d41af837102c209942c1836d057216142e780970d620dcc2b885630e4a003c25587a903620ba443080cf0c16288c408c94301762042392c57101a202d41af837102c209942c28575076a160c1b682b90b62173c06180970af61ac41b9856306ce002c08084ab0f52057c17d8861019e018c116860b135a288c1e587249013259405d88168ef31acc41487790b46167c53247798d661ac454685a114cd0e6645f87be82c3034405a80970af61acc35886ad06e608ac0b083990b0a16245c18bed049204a41c7880907de2f341e589ad0daa1c643bc439982c2034405a85750ac60e644488b830b06107c44188089123025c2bd879d045d0e6606183991181206e0fe81d6873305841cc80d10492030c1198be88733030c21f85830f8105861cc881b02c21824448416182c20e4c094481b873218241b6835f057e18242b88563095605821ccc609012e15ec11780d1016a0dcc4b685850f3a2dec2db83990e271b540cd871287330e3c40d839892db182404b857b045e034405a86b30d5a15d42b1836706be163c2ec841905f6259e061857d0af61abc356895b89e619a2498c0c30afa0d9c1af845f11ab13cc17d47a38f2e1e8a3dbc7970f6d22fe308886491230db41af82be90131acc358899113e6167c4f8477980ae28042cf89988187025c2bd80d1016a030c2c6835f06e21614132822f0b1215f435786ad06ce0bec3ce86690ef2202240dc36d06be2e0c14a8611057221921ccc38f07321efa402c58b0b0e1acc35886ad14fe2a14540880717da18342cf8a1f03c626ea061c5710ac6030c2c584a301a202d42be857b0d5e1ab41b9856b117e19a427b86d50da6025c2bd85630aea034405a8587083e0f2c2c5880503d2077c4ad889117be0fcc2d988d51771201606880b5012e15ec1158805135a24c44b780b91035239e4738a8492bb20945f6495b8d621ab45428a81143e18345f14931817a03143fb48bf8ae2158c061858b094615d406880b50b0e107c04b856b09f23c6438186d312ba2f9a061c0d1016a0d7c1b880c30b06099404b857d0af61ac435786ad045e0bac498848502b60a9c45f86690f3a2da43bc828c9263025c2bd80d1016a0d7c1b880c30b060994117857d0d5e1ab445f866909a61e745b68b751106009475248bf812e15ec06880b506be0dc4061858304ca22fc11741298d6204a2414c6b30d6220a2061c0c30b1d218635986b110c120f65de883d17f124b64ad8b82917f0d9c17d472f86ce0d7c17d40c3917e0d7c1b682b90ae2158c25180d1016a0dcc3d481b10da6033c06886af13b628bc49e85cf143e030c496872f1412192c5f3492d85d62e547548b78917f0d7c04b857b0d661ab41b382470bb208bc1f182fb01a215f42bd86af0d5a19a4269879d16da24c45c1488396da0fcc5bd4805816a1acc35883730aea0dc44f689f513ee249c05d88051106167407e805f13cd1c0e4968703176104a609488bf132e16744c7495f89f20f3a4aec56b0ac613e4482495b96da122c5ba493196ea0094755492d87de0fcc5d248998c96272a41ec48b17b920965d8848b17a91fa635888251daa1fa23b0c96513d602e440b470387d62f1a068c57d0af61ac435786ad01a2161c2c6883d0cd619a417584d30e062c5c5898b25125a13cc58d83e900f20ef43b087a10e6e0a2c1478898925b20f4356857d0af61abc3358703162603442c58b2d0b1a2c5c33484d305d62c7c24582ad1d6d24765f68bb1172e3b2c5ea470381a200cc12a883d0d5a15f42bd86af0cd2025c1b9856306be24742798703035a037a48ec0d10b160db41af82bb01a2095401981ed0b1a1ab42be857b0d5e20f433480970456158c2b584f70ae20dcc2ba8371123a080c11e83b501fe03641df837a923b158c1b9837106da0d7c10a81ad012e15ec0688255045600cc1b8836701aa03bc122483d907a2c8a44cc601165120f606880970af6176e1b3835f04aa068a068c57d0af61abc35680d10b12176c335866902362024460877989a61de45ba480996d20bac3d4828c8bb703442ed880916451f26271883c8bb703442c48585012e15ec1b9857106da0d9c1af800b1132247477a892d080e0f2c06b89310202114c17d815f073e08b405387c90bb60292498c56b0ac613e2496c56b0ac613ea44cc899165d24762c4835f06da0ae41b382fb0f522f9c3c6c78d059e2472495c4e314b5248e3d4891d8d5e033c3c6864b1465246e3438234922b1acc35780571542192c52a40d181a2046c5bc47798afa1ac4357873b0f061de4223846112351efe35887bf1049241635786ad15062a143248a7c91ff00ac7788e5e8e371abc356871b059e294c3248a508f271e843c948b787c20dfa3adc6b30d5a2fb45e68bdb07d2137c3ad4777916e1ddc5e748ef9d260ef245bcb8717f22f745e7802b09c23aaa433c181119d207e34386528e6701c439947bf8b221654433472780f21c9a3adce6b13dd1c6e35786ad0f7e293a068cb2311fe034438d872b9752)))) (q (q (q (ReplayFast.packedGroup 6 0x1b562b8856309461acc3588bf9107a06c4540880714fe167c0ed89ba8967046c0c9837300b601545f785ad03d6016c5f685ad104a2f542598b25004a1c0c7368ea48967016c02a808104aa0b3c11782a71cda0bac48e43738aea016c2b1841700aa15c41b6835f16f62e0c5b88b8707d216b415c81b1094607ae2f78580836307ac35886ad11cd064e02d85750ac60d9c1af864703620dcc0c980850b5e12cc227c2fb045e095420f83cf0daa01542ba8571001e00bc2c083b5089e0df236ac05508aa16020c9c3730362191c08d805b0aea15ac2b1841711821b5437286e309f6064a389c0251d011b9602a836d06be0aec16746e38e060fa458d41b18c8e15c42b58563094606c42d784f50da61b8a0d8c3730c8e016c2ba856b0ac606c404284b30daa08bc12a841f12bd12ce08d8b830d0e12ca0d8c1b106e51b8e323836706be0bec38d46bf8d7e001a167c255006607d20d8c5710ac6128c02d8575082e1b4c2b585630c8e13d4356890507d22f343e48687152d046e0e6811b00aa3abc0d841938e920b3c0c946d58c8e1cba0c9c6af0d5a1da208dc56b0ac6046c3ce81930b5e13ec5f381cd06be0db415c87a90f19064e0c980550b0217a45f044258102037a1b9c05b17bd064e02d81930b5a2eb42b585630b5e13d40e6836d06be1ddc3e482b90f3a248a0c9c79d039a0d7c1b682b90ae2158c251805b0ad60dc41b3811b09f210940158373048e0994040822d03262e843bb8bf910da20f443783cd055605b405488ce8327158c2b5811b09f207341af836d05721acc358871b0f1a064c5ed87ab173d0dce2b1856b09f215c4251805b0d5a0dcc2ba8367045e0204042807d083e1b543bb81950eb61c6c48d895c8d77038c06446359cde1cd2308c0550b02183e2f28be08363015435886ad0ae2158c1b6835f056e06c219acb6d0d5e1ab45ba892d07161d543da87350ee6112422284d3066a0a2c17582cf0cde2e1a19ac4610d621abc147860716fd064e24587c280b715d435680550d6616a42e985630baa097420c808510261ac435781931d5e0cd45b48b7500b617ac317862d0cd219ac153848509a60bac75b405b80aa3abc5b48b750d621abc2b5856306ce0d7c17d8b8709f20bcc27183cd122a295c2ce8a3f16fe0ddc02d433580aa204c0c98eaf02361cac02a86ad1026064c358836d06be0cd424285cf856e056a1ccc4e3088d0cd635680550d6616a42e983e30baa091c0c9856310263abc358857110060a9c0d8c4a50c69064e35680550d6616a42e985d504ba0f8c4098193161e2db45c18025034606c40f2c5e716fd06c65c38ef316ea17a45bf41a380aa16020c9c0550d5a1acc2d485d504ba091c74f811b03262ee45de89071715064e02a88130d5a1acc2d485d5048e046c0d8819300aa204c35686b30b52175408d85750ba6158c12e8419010a0d7c1b682b906e61b542b5836703460cd40f28194866b1e743588335019e182c507894302ce234a19ac79d0d621ab4308860f120629840b3898c83cb15ac2b183db0f660f3422784f88347015435686b30b52175412385d307c6204c3d48802832701540aec5a90b0103463c186e481870e6414a409789c6112202ac0550b1a0dc404b835f01a202d42c282650af6064a02ac05502ba077c04b857b045e034402a858702ba079404b857d0af61abc356836706be0bec33489670e06003c2b1857501a202d402a8587083e05740ef858b0186114c40286bb1201015604b857b01a202d41af837100aa09940c9c22f0f3a2de202cc93d0176203a02ac58303460cd42e786b30d5a1764123837102ba0db4106821306be0ae406180d1012e15f42bd86b10d5e0dcc2b8856306ce1b8c00787a90956016402a845f0e260f2c4b38931045a08f40e180a90c0204cc0c9471381a215ac2b18713023613ea371c58303460cd42e786b30d5a1764123835f06da0ae41b8815d041a030c06880b5012e15f42bd86b10d5e15c42b1836702021ea425586e307960f3c4b3845105f617fc116823d135a064e0c981b11771064e0c980ce8dc7158c2c18571018612ac3d4810103460cd42e7835f06da0ae41b8815d041a034404b857b0ad61c4c08d879d09f608b43c686e317f11c4e5b683eb16e11b8e067815d01a202d42be86b10d5e0dcc2ba8371047a070c07d860103250cd606880b50669173e0ae836d06be0ae404b83730ae2158c371800f0f5212ac02c85ce8dc70d7c1b682b901860dcc2b8856302021ea4255815f0b9f24ec43a8141143d068e06880b5012e15ec2ba856306ce0d7c20c85cf12ce068a35dc373016a1c4a119c031001d064e1b383730ad6064c35882331022182c5a68867160108ce306861112fa02ec41141eb8d621ab40f58a91019d07ae30586111445058635d800682bb05842c685630aea034405a8587083e162c0ae824703d62ee45f6802507e61de41d383870eae1e840cd80750dc6032a0f5c16102ba07ac0f4858d0ac615d406880b50b0e107c06180970af608cc14a877910ca1c0c30883cf0f7e114c007423382c2030c1b683670e4a08cc08082a503922d8a3d6c3db079505760b0858d0aea15c43d683b5005e05723d6c37301a202d42bd809702c216342b185750b0e107c3bc87030daa0f2c359822b025226b405e80c50ff61fc42d087ea8e4b163404b85750ae2) (ReplayFast.packedGroup 6 0x3b023cdc02f040601a22cbc05506e20db41d080310f35015e2c986b30d621abc02b85971549015e2c980570c8e192435986b10ad6158c3bf859709ea2a7a137c03104dd282610181c6934707dc4d14a078d661ac4536859114d528160cd80ca9403015435986ad080a174a4ffc37106be00d401b826493fb1cec14649fb8492008c0ea49f980620e8a4fac7cb0e991d2e35986b10b321d2a311c62313e927de5cd82a916fd21e643c81411281026e037809a8f1f01bc3c749f586da0d7c15d49f3840600bc0f845b7825216dc3bc49f1803e21c24f6cad303fa2dea4f5c00901f603e41408068832306440ca831b026d27a628a84fa93cf020c00749dd84f217824edc03703e9275e1d6837c90e321c41c349d581be035c4e9c27701fd273e1f483b88b7316e430b49cd8cee1f2c14849cb8302027436e81608f57006c3d549c9855a0a324e3c2311689271635f870d02f1270e0d680de93830c641398374937f16141d049bd8ce619ac28c895c93732bd45798374936b0aac14449af931a0a0c1bd89ad886e0cda4d3c3af04252696265815e93470a3c0e449a18f461c7a4ccc2b103ad177e01285de907b20f43ac48c1891e0ac446049978916220a4cac4310741264e00e880493230b7c109498d87a60a0c13f81c693170a640e4498988721ba24bec4850c2d25d610a81ec92e70fa4294496d9d2e1afa4b3c5ef08ba116c24a84ee92cb0ff433746d18ce219ac1a386d092bf19cc33483170d05257618e86828bbf0fac2ef495b87a20dfa160c457090a0df41d38882857b0b041ac82bc8bbf177c1c3493188e60df2238c10108e21172496c5ef020211d41ea845d06f212541d584ef89d213bc2bc492388e60dfa48ec5ef08bd246e00d80130d7d24561f48f151cc9242621b85e0920f10c42f04905877a240e79784469203169428048e789c2113a469c76b08892306013814e917f0ebc1be466f87560e82336c66f0afe19b244cc3e9070922460d4814e910700ac1c4486f86fa0dec25f851d0af121b61d3846106f9219e30a85a303ad20f676187509053134c1dd482587520e22411c02507d639fc1dc481786f60dfc1d38461071239742224813829a3bdc35f48078d8a1cec14448058026001a3fdc2d905751fae2d285870a011fa614c8f388f870a2408784448f8310e407e47bf8536072a3dac3df06fd1eae00986c48137038c04d47a188620a0c19b479d890a0f8c1d2479786421a0a3c7c01901c600440b086dd01351e3601483888f131e7c30a47878b4a161428047858e5a1f3a3c1c28f03951dde31a83888bbf0ee4257c3a707a20dea08bc4af0d6d043601285de81cf000408b810d0512039c0a64769875e1d6e01880648eab0a343a9c73d0ecd1d4627084488bbf0fac1c542d38bbe0b4c3a747458c2e112434284d30ce51c6628b84f88dd716e438c41a1860e06820dac1b51e1514a60148ecc858714a416146a9836a3c8a345c4b90dd519e63538678831306d40c446898d4a1a2231dc6a50d1506de354863a81db06e40764157836e055a33bc6a70ced19ee353867a8bbf1aac2ef40078e8a001a39ec7450e791c463a287108dfb1d1437e46f58e8a1bd2387c7830e1d1bee3c186fa8db71e0c36d470d8f2e1c32379c7970de51b763d086dc8daf1ed436b455b8f1e156a3a7c7890ab51d363c3855a8e931e142ad43558e9e0d52363c74d06a9001e36380068d6f1adc00347478d66015435685d281d706e407542ff8a7a0bfa368c6ad0da11cae3588c888dd3070437446cd83821b3225bc1bf096d03a60dc80e88def06f437b47258d5e3d0207fc1c101fd03e60e080f881ef070407b40fd838203f207dc1c101f506460de8190831f06f40c74195837a06520d6c1bb0359178635985e082c706fc0b1415f837e057a341c6af0d05191635886448d431ab435046438d62190a320c6b10c8106be0dd81ae8d3f1ab434f469d8d5a1a7234dc6ad0d351a063578680823f047c02d423980aa08e2092c51b024902a618f80a88e37021478c47038b0e204a095c3550ab604ac3a846ed8e8e0d52372c3550ea61d42371c58508261b5601a83a48da7111c308c3d11db9176e07780d6894703bc06a44218916137c2108005089f0ef4214cf2f0891108624584df1d49106e21085610835109e03a86ec86e717a42c0433587b60912111c02b0851016e5d6877f00b5079604082550066037a08dc081084d016e02d80550d621ab42b88563023615fc7344193810a08ba08dc61100b71abc35683730b5e079402d85ef12b5016e0f283730b5e02140c9811b00b615d42b1836706be113c5c341e580b6046c1b980850b5e0cd41e784d30bb6064c0f286d50446015425183f30a022ca2251c373010a16bc19a83cf09a6176c2b1857109461b8c5ed8b2d004a1b4c75246e386da0d7c15d81b0844715c42b184a317aa25745928449004a1dcc3da875507120e9c3f483a904462d7a36ac6d517dd07960c9811b03ca2e1a2edc3730b5e02140c9811b0bb61b940f2c3730b5e046c02a81e50b01176e2ed8b86866b0dcc04285af0ac615d402d841f07c60cd42ed8ebf06e6068e2d781a2866b0dcc2d7811b16d200a419a46d5965e0fcc36a4373832601541b98be7096716b40f54373832615d402d8563082e046c1b984b30dca1b8c36a86ad0b5a1abc2b584f715d9)) (q (ReplayFast.packedGroup 6 0x12b42af84a89513008c00c8c52950f0f6c1bd4a85898e12fc1d14a838aba15a420e4a818a3613e2120c24104860d9a4cac083080e0f2a1e9c3d3132a0cda53fc58b1eb129f62d3840d079529ee24684448f3709f40e346cd805e1b3417081c88d9b018c366879a9497292c53d83ef07e637ca53dce0107d637e253cc34d0a9a06ba53bc5190d0127761a389dd0d351dc62c3877094eb1a043024a73845a08bc11d823714e3094c1b34a4b9a2a34341f48d0e8b8b08f45254431886217141158237066d292e115822d0b9e292a537c53f0cc61a72536c5af06960d040c94a6b899a13241be4a698b5e0d0c19d819294cf19b433985e70d05294604285af1492072c0e3822d06222942532c549068e1a72531c0850b5e298652e8a2284f3174c2ee8279066d1ae629d837509821ae252fc4f50a860df425f837494bb0dfc1e6837b098e14f428a842f06e9296e2d78a230e360e841d289e38a76278a525c23d04ce290c52581ca920b137c48249f593ea19da525c3111495294e2d4822a94a316bc475822b067a292e13a83669493072c16f81c6948b08240e44a43847a099c16f81ca901300dc4044a4184062902131c0330b0e098c0fa4a41838e0c640e44a3d806e0e92511c0850795288626f8448943708ec660831b03952846317863709861912506c5490d3d276e2c689da80a7054c029444f89be113a4ddc08104aa00cc2d485871376046a503c48b11cd2806279891c93ff08bc189822a93ef0034042845b13d2117a4f6c7a9029927962d485870bb9278e260856293c30fbc1de496b8b1a00dc4b549dd85660d9a4b5c1f112d608ba4e6c3d9075a0dd24e0c0850b5e163401b8193137707c44b5c22b0676259e16c888c925b08bc446822a8dc30ef437080ca925715ec0fa48eb8b5e286a446c27b06260d9a437c4e50ca521960f881ed0af60cec117482b806620aa422c1c1037e00bc422486183022ce2422c20300c520ce0e081bb1057095406a4819838206f45a98cc100e22baa408c1c1037606fc44687dd0176212a2e2c4310b8a2772404c58d07411ffe2a381aa8f93053c1c587a98dfa1d723d0c57b00620ebc151837d07460e841ef842d0eff12fc3bcc54306e91dc62ea85dd0f4207c23a5c4f307991d1e19f854103591cbe154862b03ad1c0e18f85e28d9f03fc07c827714691b0626186428d6b12fc22584a68ab3154c2ab85590c960cb44e646b385ce1912314c5450c511ac61a281ac8c530d1c314869c8d5f16bc117822b062609f412246ad86421a02307c5010d0517d62fa831d0b021694340460d8bd63c5a2e7c07d04560cf411645b78a2e147422e4597816202b413e80fc8af3008475e81a901961e740a7405580aa27022bac055125915c602a886e8ad701544b344ef80aa13ba2b1c0550d9d13d602a86c083c301540f0437580aa15e21b3c37500ab283402a435f89a60f8c1e741a3946e261a02dc16911c9015602d84f500aa2f9c5ef81a317a617b45f186871031068e1b3835f05f6016c27a8bdf172a10fc02a8be703461a1c3078be283472f9c179856280ab068c02a456397ce1ab42b5856317a613e4495455593c6279432489e089eb01542d38a00873707dc0e44395880e0f3a1c8c91b1dee05221b8c8ad027e20ca1b6c8a1028220aa14ac5eb1d7106c62aa863a825323ac4b581671489047e1f0811d88a20dfa061c44b09ed024e080800e80ab015450840578bce3ae202ac77f178606c4094805700aa15ac323856309ea016c35886af00fa281c5ae8be1047a0ebc77e81cb159e2d241478013012615fc2ff846106ee111c058877102fe1ad408e4093847a01f4397822c80ab15ac323856309ea2f0c3e4812915f201cc08f8bdf0aea15ac1f0805b018601545f0837f012611843438b95108a2f8a08fc0550d661ab4381811f0b522de4123825d0ba62c8c1f18023077a1d7c733874b03a906c626f81298efe2f4a067c4e51db1030e02d80370186173c1cd839500ae16dc09440c3819e00dc01a8b0f0aea0dc401880fd0ac60d7c0d786b106da0afc5c180c307360e542cb80570ef20a54432860d1011030e067803717060db41af82bf006a2c3c5e1857101860e440d883ef0b6e2dea2b8c03706da00c41b882128473124c1588222819f016c0e68bc30aea15c42b1837106da0d7c01880351e1206bc07e821304720e441ca85cf057e033c55d8b2d03fa0ac4311c90b133e050442c40cf86da0d7c0e685cf057e033c430862303fa0ac456c4623922e26ec05d87fe819f0db41af81cd057e15c478480cf0562051c0a18ad903fa20da067c6b30d62033c510899d0b3e288a067c0cf0d620fbc408860b17da16de2d48746847307343d485cf07360dc41b680310426015402b823910ca188c2c085a902531de41b8836d0062084c01a856306be06bc4ff85b7025227b459280c5121d08e60e682a7047227da3d4c37106da0734018821306be0afc3d488648187030c5c14a3b88ea0dfa51cc3a7070d173e35886ad06da0d7c2e74a3794b2059c47e4a35810208aa2dbc055074227fc2db4a33806e07ca517cec3088d289e0cc824701bd289603a80211dbd28764a889350286210250dc08504591eb603f87ac931f26cc4db85b5131d28661d38a1787d6009473e878a80af015c508ca0d17cd283e01b83a28ef3165c3bc4a0d80aa) (ReplayFast.packedGroup 6 0x118c4458b3e85df068c0e081bb036606f41b2856d037e22bc3f3832b05de23f434185350bf217dc465813b11e20bf4166810f155e155447c82710cfd1e16025826d151a055a29ac1bd0a691d3e2e685008c9b179c324c5ad0ce50bbe0de82ef0a6b23ec0de836f0aee0cdc2c888f885df19d40aa82ef09af19b45f242ef8cea15cc2b2836b06ba0bbc350869d0c8216942f3867085df06ec0de88af0346186c09f88d082ab15940de835d0c8e055434e82ef0c36186426b8535034619240b388f3028e2342324c1bb127e050c4bc4535837606fc2b683650c8e1a040e081b3037a15dc1b78953102a296446f8881149e282c3538513061e12d429a82c706620cdc52a8271085604aa26bc6470ada0d9434081bb037e135c178864902d22872324c1bb037a228c26ec13f1199135e0dd81bd09b90bbe0aa856d06ca191c34081bb037a0bbc26b84dd82e605b432688b489af191c2b2835d0d3a182434f81c1037a193c26b864902d21f94215842311c2170446c44d785e212f416a856d06ca191c340805b0d4e137426b81b7836606da346c1c103761fbc13889548c9f06ec0de895702d2238a02dc1bb037a016a324c1c103761fbc215842312aa17044a642f1837606f40df882d02d221020dbc72d0f5e06da177c6470aca0d740aa869d0c1215b41b28681038206ec0d9857706de06fc19b868d05de254c40a8a591102295c52a86a7061e0b5425e82710c92067437242ef838206ec0d982ef05e2068c0b38985130e1fe432789828d1b07040d981bd037e237c47e88fb0fce20d447c82ef05e2193e35382d5097a09c437286498f6206da2d9c1670a26261a0d1c1bb037a06fc4268167106905562b683650c8e1a040e081bb037a15dc1b782350346192440a81550b6609c436345b3837a237c2b683650c8e1a0452c8513061e06ec4a9853906721a940d9857706de16cc37287d10d1a182432786c7866e2952327c1b3037e22040e088150ae60dac215812b097a190c52b45b38376254c29c8339037e22040e088150d4a15cc1b581b3058e0b541668a0b14ae280c2aa8a550856190c55386090c3e29343468a4f09621e122aac57706de0cda0aac56d06ca191c34081bb037a08d40d1864911be2964289830f12a614e419c81bf1102070440a86a50aca06cc2bb836f0b62178452a85b504e210ac2d98555148e193c20b841d016a1b1c3a7812b10ba055407546c7896a12ec527838d147d19ee075885d0d8d193e2b683650c8e1a040d186490aee0dbc2d885e114aa16cc0e088150b6a06ec4a981bd11be2964289830f067206fc44086a503660d7432782650cf626ac0ed813f141519ee13882d10dca1f1c33d464f948e16c456781bf110206ec4a98a9b04aa04fc5d58b770282200a0d1c1bb037a193c32581a28c9306ec0de864900b7016c4ac4acf8aca15dc040808508392aee091815e95670f6c3d683cd132a07841bd489987d20df41bf83a707a23c5444c4ab184e6091228dc51b0bc51c0e28d8702825f0b8409784cb02c52aae12a81f09553151c0d64a238b5e288a553c2e30bf6191213ec27d01fd2a9603a8006954711e423e8374954316a412e822e937f1c8c4f189be953f00ac0034a9d803e0e2a473c07911cd1b861f782490dc12a561d1842f07491c5e18c82a0812f025c271871695270f3421683ce94bb145c1f049f9875e27e251cc01907de23ba517c767077928ae2a6869c936f0964127836692cf17fc171860487930f6c1e4495f8b56257a1e2c3c3077e0f1452e477f8676072c4b381c8819f01e41f480cf1cc916de21685ef0b6e17bc48e877f08b926ce2d383ce9303147c291837e81a716bc1ab82f914da299a002c56d0aca034c21f800509ed05960b2806f00ee2bc20b2cb1900e62b6a002c98101a6134c0b283e3136611841df800506f60e9c1c38a2f0eb126ce7628164930305941df806d130201c40e081bd015a2bba4c0c165077e0f0c4ca8981136301d40388ada930307040de806d01591d06347874082cb26040e0806d0376035c019890f153606f477f8164931f0bac05f4981964207040de8eff00de2bda4bdc58704ae175a44ac1bb037e28ac4bd813f1129225e0dd81bf1462260409f8896908f123c75b40c1837606fc423814312dd02fe24682a91d6d02de0e081bb017e030405b87f4921f07040dd8eec81a72a54549856506d607040dd83650aee0dbc1ae81bf000a01b403a807115b626e454d882b09e62bbc5748a9d15f61a7c2f089b107c6034c06a824702ca22e40fb81d50e4201947778a38917307040df806282cb01c45748aef0ae60dac0dd81bd0aee0dbc55b8213076a07f41d488b902ca243a069cae915de15cc1b5857706de00b40698ab704260ed40fe83a9131d26c65748aef0ae60dac0e081bb0aee0dbc06b802d156e084c1da81fd075226dc4d885b313652a760e081bb04ba103406d4a9b838206ec54cc035080e035a54aca9515252a5e0e081bd01552a560e081bd1dfd2a4e03c81c1037a01c45788cc116ad2a461548b6a951f0dac1b78215005e0832546c26b04d1266e4b6828c90b706ec0df890f027e216a406c1c1037e266c439804b10190b6e16d81f281bb0b7c16b81f28187145429d80c281b7036c00480dc80d3018c034843d0dd11f763fb813f0fb92a2e1588b6e895b00941f5887c8953))) (q (q (ReplayFast.packedGroup 6 0x299a059c56d06ca1a042f386550b01017601e805b02e606f40dd816d0aca0d74295852f09b6136429688ad046a22a407581bd007a016c0b68173037614b4454852f046a0d942b685cb00ba0c0c17e88b5113e17d4341405d80b600f40b9816d037606f429782350a5a22a42e8889d0652172c0df88270a5622b411088b305aa153c0e087e30aaa22c421582710d5605d40aa8573036615dc1aa859d0b3e0c3438288a511360e341da8129007601743148bbb01da055c0fa8385002a2e1454f875c80b715dc1b78337037602cc01e805b0c9e16444aa41298d1e15cc2b284aa81d71a8434f86250c4203ac2d5858081d715942bb8417093e2efa02dc129037602cc01e81bd0256016c075852b0a5e25441108234825306ec059857706de1aac094405b837602cc0de88a3007a0bc42b9836b097212d425d894f12a2252411082350aaa1a340c186430c8a2a9c30f85f7125e24d402d8309020e0b3419981b4830706ec0e087ef037a228c0488377129504ae0dd81c10fde15dc1b7842b025103ae01e81bb037a02cc451850703661cb43a687c50efa03aa094c33712a903ae01e81bb037a02cc451850705e205540dd81bd11460d942b6867912b21a0c2fb894f021211a2059c03d05e207040dd81b3037a0d942b681bf02d214c43f280b3046a1a942aa88e1085603ac340868314ce16ac094864f0bee17e446d88c90276140c25c810f0e9a2d043be84e108c904a60de803d02d215542c888e081d702cc0aa84d681d30d942b685a514cd02ce0de803d02d215dc1b780b3066e2382059c19d037a00f40b482f101d204ac0c185b1038206f40b487e5118602e421582710d5605c429882f1036612f4094872d0ab61cc4059824d01d6167c09f813d1d3a00fc3154129837a07040dd83650ada141428184d511ca236c34086830caa04a42e580db08e62c72095c03d02d206f42b2835d025503a601e81690aca06f41ae80e902571a8434f86090256193c0c2850511ca195409486250c4e23740a388cc830b00f417884bd05aa07040de81690fca10ac3558531036d04ae0de816902560bc2074c1c1037a05a43f2853105e216c42e485cd0ba2236405d812901d2060e327812b85721372074c4bd01d104a60de83650ada141428188e511b617cc34140e9838206f43f2842b04e21aac2b981b30aee1d242ad876f01660fd4075859d070200ec1da88d6807b00f42bb836f0d8e06fc01e88810252295c25e82d5031206f446f81c1102a06ec4a9836b03660dbc138842b025603a4183830b0306061450189d108ce00ec0258f5d135504ae0dd819d12a503a60cf842b04e204ac1aa8187061a066c0744129831200f40df8881037a070440a81bb12a605542b9826902520b4416382cd1356282c50185550572295411a842b0a721acc0df8881037a237c0dd8953036617ec2fc8a4d146e143425c89f4831300f40dd895302aa06f41b285770ada0dbc35586a50d4e2ad452a8235146e19542f085bf0c1d04a601e826b04d204a40df8881037a237c0e088150376254c0aa857306d606cc1aa82910e0a1f2c0d189ab00961a2c52681890c89068e01e826b04d204a40e0881502aa15540d1842b14a909ae0dd8953037a0ce419882350572282a134c1bd007a237c0dd895306ca15b4183830f1406170c51b41a3837e22040de88df0376254c2b981b305221f2c3598189149a143425c819f025506262fb8a370a2619da094c1c1102a09c42aa8a54807b05540e081bb036606f40d182ef02ce0c043fc803d0a9e155c2a984b9096a12f44bb8979130a0624110823504d209ac09486e484d715cc0dd82d1059a246449985fb0d6509a62b9836b03761f443e386890c1219042fb826a844315cc1b586190c8506260dd81bd064e0cb449f82b9046900f60dd82ef02ce07043fc8301034605540d981bd007a2464025826d05a2062411a826913061aac2158221064e24fc15c859f13090886168826d00960d543c2830d044109a60e081bb0ff206cc2bb836f0bc21704134897101b624a4211873906522ab433d418983460b440e081bb02ce1fe4136804b060206cc2bb836f0d4a0cb43c286e506aa06043e8830d01da1544215863b130616c42f0403d83760bbc0b381c10ff2068c0aa81b3037a0d942b68189007a0d4416382d5059a24fc4c289330aaa260c21582b9046a1444304861f12f214cc34487cf0e5a16cc2e1c5f90d0514462b9836b0c850ae62b9836b0c36190a01ec2ef02ce06ec0aa81bd007a0ca4193832d125224fc11a81db0a22118c29a836b06ba0ae229ac68f17c9118e2b2835d08c514462b283650ada0d7434086830caa1d3c35086270a01118e350869f0bd60cae2d6867084d315dc1b785c30bc100f61778167038206ec3fc803d025309c4094403d85de059c0c481bb060205542b981b30dca1f1c01e893304d2261435985f90b6609ae33b898684d30bbc0b381bb0aaa16444c1403d83660bbc0b38189060209a413581a3020e00f40ab4221830203b20c4c1bb0d5604a62aa8982807b06ec17781670aee0dbc01e86ab066e260a01ec2ef0376059c0d181c10ff200f40b5803f000e1dec0268963020e0a3c18081b3037a1b941aa878104421444094818906ee25da0c4c511038206ec0de85770ada06fc230850d02761a8c0c480870f1e0f8458280831532) (ReplayFast.packedGroup 6 0x1e063c0862c91632f2c2e28cc8915f268c4da48ab9dee053a3f3c4d30fcd228e3d180b2913f14842cb47bf84761efa44ec48f0b66272244dc2fb007909ce42282728847095c2d48422912316ac7ac44d585a6101c26a899491170a34440c24705d6064a426c23d1df920b6416884c90cb08f40e5485d8b5a08ba42ac4e5077506de30181b70c0109ce52089f3040628240f981c904e60d0c06e836690a7037402a47838f060a2a426c5a90b89210627282f3106b066c78240538036014a419c5c5105b08f454b482b80423072411c23b103b0a740e5481584aa108a401c6050bfe0b8c36047fb80322a92295c5a70a5519d633a828f0c091b0e01382a90d851fbe2c482948fcf0f4411047e580462a923e8c2a9100d032e12480ca8f9f0c441524315862a063a3e6c49f07491f2e31589fa882310441ff83748943128420883a48f1b0fbc71347058e0a0a32220c4e10ef61d9c3a88485074a0f8c743417f804e1e320a5c28f02fe110409d815102951f260388c7c8f8f006c60a46e787de1b9a3e2c02115491f060a3828c8f771c340be47b184560bac474477583361dd23c6c2a90f191ebe1548eb28efb0f3c3be83ca8f1b0034363c7210e761b1c0ec441388260b54371825d01be0cfc554478589b6076233dc00b001a103433d47818c660d1c506477d877e20244f182d08ef30ab4059449989320e8a3b7c1fd03a914c603c85308e9f01e41f586a7145d0b7616e86448e270fac389474d85f208ba357c6af05191d2e24687508e93154c7808a790ce51d060a78173051918266508c471b86182467c47399cfa0ee2398c767139d1b360cd86cc8e5f152c0d6472d831e0c5418f822c8e3301c454f427f84fe0cda382c17d0e1e1cea372c493055a11a2367c249084d1b36249814e8d8f136c146468f80ea0094310819b0d1d1ad601280750d891ace0fa82d903e119ee33d83ce8d5b0aa435646af91221cd2356c14f1dee06a43ac877306bd1a9e0128aa48d4703bc055468f9e56031a346c2b303e90b1e0a5814f058e055a345c75d0ef60d7a344c48d1d3617d233fc48b071119ee16a825d0e8e037a33cc1f103ea0b6410a467783fa360232ac7731d6e06a40b7814e8c9f0ab442a46418e7a1eea30dc0290c3518ee27080790991093612680668bbf177c0314627801a03bc307854101ad183e005800d0c1d188624680290715186e24686199dae29ea307c0ef1d1a035c306c3490359182612e8e8c8bf300a42fbc76b14f5110e27085050ef6110a2fac48d0f1917ce12b81f48bbf223c0af84cf00cd17462ae85670949173605580af0a4a178a1a9c36706a615cc25245c9890a0b422e1c3a7090a0ae22e0c3cf079614ec38c40b181561f0405845bf85c61912262c2e1098a3c222c8c31b063216441b1831b063203f405545b7891a00a475245b39d6a111226ec02909b9164605884390155156e19d83668ab307d43fd81f0830b0cec2ac416982d2061444f816d126506160b9818482d323245018169125d156619e89da8aaf0f3c54987788aab1a3c33445538a8206aa2a8c1bf037a04ca2a7c2a703dd14e61a5869e8a6b095c4ff453389c2111a298c4e1077514be5ac814c8a5b095c0f8452b880a0f3c4df83ca8a23009c282450d8eca3a1a283c5150a3a0f32282c079000d0d7e1c5835f0891140e279830d0b6e0f3a27fc4e100f23a5227ec10107e1137603c811689b70bac123822e89b30bcc2718eb689af13e401e44d593c60f3a264c76b088d06e603b85de81d306e407444ad80ee12b225cc0270e5d11a601487c888cf01fc559446584061b32231c079140d10ae1d589cc88530214357442392d6276a1fac077104506d621681b48137004404d43c98b4a18321c2c25310c90d5613e86ce86a327044ed433989962aea199c03315550846240837c841f08441b4820e8663009454443298b5225ea193c5a50e810c8603f83c884c726ec131430f8a761ad2186c5ab0e950c2e04088328613020441543078bd63c4a181c25713c90bc601581d4814b00c405242218b5e0882177c4c9154d0b560408aa085a7020c54d42d18b1a28f2166c34d14550ae62c68a0e85231334359426d868229ba135c5230d59064e2d7819284d307cc0fa820103fe29c2126c2e502bd088604283cc836f0c8428f8680836b10bc1bd41b386b60da415b41a389fe157427e419f89260e220cec3d706f610bc1e541898b36075a0c3c07909c21db20c2c1671195060e03f83cc82ab122c40b412b8b16160205cc1c1037625c440e80b913dd04a62c1812081db17b478840eb881a26ca074c27108560b4a059c6870c2d017621483ba80b706ec0df8853128a050c4bf403d837606f41b2856d02aa00f402d817302da017405985b101d608d4074832d0d0218ec45a87cd0a0a0c0c3e5867681d700f402d817302da02cc0de81bb0aaa22c40aa8535037a06ec2b9836b0c86164445940b3837606f401e805b02e605b40df88270aca0d7405980eb0d42189431388ad02862282075c0b30af605541b2856d14ce2f92059c15506ca15b4059868309ae15b41b2868308c502ce02e81bd007a016c0b981c1037605b43f18555116210ac13886ab037e209c0aa81b3016622d428283030cee1f1439684b9096a12f445588ad116617ec110889f046a0b342ac40b38ada0d9434080b30b5a)) (q (ReplayFast.packedGroup 6 0x16b41b5835d037e2b2c364803d05d60adc56182a9051a1cf443b8ac905a62b1c572c48d0d1521de146873b1d8e01e427087510e0a050443b46c989a62b2c0e081bb06122b042d685650ada13dc1698ac70d920bac05f8ac28d930b4c563848d038206ec1848ac109a6009c11782470d920aa45614a9b95360142571c86115d12aa627b8aa895c3097420b4add967e06045774ad9838206fc3b44801838206ec4004ad387122daa567c5511e9a04d255dc57306d615dc1b783b50426203255acb1516d615940e081bb0aee0dbc1ae8baf04ca107c124880095172a2c5b74ab3837a06fc23a8134955f07040de85770ada0dec66083e0955b0a5426b4aab87d21ce2554c21700792a9e4b6828a89af159426b4a1589722c42442c1bb037e25844398843028e22124b0c961142a050449b4961828604fc4b04a1f891a124c5ec496f8aca15dc20c81bb13be204450f813f12dd2a860098a9b8dae1ada546cb8904722e72022c2a905622e72020c1c1037e01043fe803f10b101060e081bf008a01043eb4a8b87d62c324efc9df17462a345d749df87d60fcc5e249d985522e7241dc143028e20ea400c9d9100202ec490492589f600f2434cb6f09c22dca375c36b06ba0afc2b285b10d4215dc05a841d037606fc3758869124a04fc4ec46eb86d60d7415f81c103760fbc3758bcb1516277a54cc5730aee0ed239fc19b018306ec060893a817307040dd873f01712a361f483ef162925d61b5836f12e90cd61b2836f06692a261b5836f041a22e2538caeb1cea2cea537cb0d0f1e2ba2481cb0d16ce2dcc4818b808aab17ac2aa4a6783fa2d4252cc4d305d600f252bc0d501b600d420b4a55949e1ed44eb8374949f11ec23f8374949b0b9c2dfc27b04250a4653582910b7e07224f3c02d13cd291e28e84828f3729ac3214349947a07d41a48366840f081c3cd806a947f1ea41c44a3d83e609d40fa4a39850203fa503c1ef03da15ec5034a379a0a34241f48d02945f070c30248fd945e23f470e4a2f89c213947154a2b80fe003a50ec5e90c09283e21c837a941b09dc1154a0b80fa08f41134867846e081c0e3480b891e1112377c58d04e50c7e53d886d0be9027e18f809f031d156e16b855a8ca71e7c7338e6f0056122c1558867132d148640586870ca504de0e581c7051e07dc3774133826604dc290819488270204209425b8a2a14fc1ba417d80ea05f2128c25b04a11be637c84e509c636ba503c009045d280e04285af14e527d66f884e51bc912fe28384be93e3145c1df84fa8f6f02142d7822a8ca7194c3db879493cb27940d147918ebe1e4440549ef865e13e24f2c4f90a2e288a4f1c3370bb127462b384aa938307fc4e042fd81aa1cbc06c42cb85fa0b2a4e6c03303d91bb6293819485970b2c37649c1846e071a4dfc5e9001625c422d49bb8bd211724cdc2890e6a39bc0cf49878bce165e30285ff099a0b8c32140cd815a10cc06685968aaf17a4239845a897f12fc2ab45558b4a15524c2c3a913e1260e28a84bf0a760dd24b8c97106f925fe5498709079d25ee3a88f2f0a6125de4f183d909ea0f3a4b8c37f13c6117235dcf1b0d7504862c48120928b0a7c0e4488b851e0e6e1cd84b891031c8439d883391160762389c02f12891aae03b871281d31aac07446e180ee1b822f9c07d106509ce017827289ab020c26a40538026014a281c5ab0a0511961b4846484bf020412f44a1806a128229ac5870be50c2e2d4853484c7098c019830a90a300d44f34815806620e2218c2570b0e07c21e9c4310ba90946128836685070a0c1e94723806e0c2c04088148d5f091c42e468d8af6046a12fc58b00660954185868d04bd052e01080750d7e3a5c77b84610336052a32ac4050e4505d6013862b0552233444081d882e300a424682a910a219540ba81710d5d21461548029091a1afc3b688511199199e15484d882971eec333814b0515171603e85c4905b01f4416496b9e12159c0ca47d1804e1f424b1c0810459097e199825504be24b23bac2f309c601d43ba46d5880e1b52419c5ad1065256614c8a4492af1d643ae8e971dc60a164da8285158925561e7865d0ba5251652088450406282411b894490a33bdc0b9814e8cab00a42468655089118e630285ff051e18e414488510c29254e2c582948e0316842dd45b3891616cc22287730ef6399c39e82851369055e380815692a30aa4144828d050b0a3c14281c903ee3aea2d9c48b0b662b124a7c5a91bc925362d78db0929707240e582010481097e15a825f03e9252626f83e90b6d25161c28366927f01e43b5874a9267169c094467b8b5e19ea33ac6750d7d24be23086749233179479046759d2e1edc14586750ca104ae2f2812a908f0ab44234903855a123c45548fd89c6388a47dc4e11d0d23e614080fc8f631ec411646418c82194a1a6c34d0d4123c624782ad0d7e1db477b8e97029e05cc4e448e5855a123c41848e3804601d4470c62b1d651c5638a873291bf1efc79d836691bb0aac7594579833615e246dc01b11b3054c0a6481b803a206a0bec19b02f9235e27089030a61233601382a913350516146814502f9232e2c882a49193041408144d786ba15b41b282fb09ad230e03b8a38916b151434f41eb8b4a07aa455c0750042066c45586be9167138c17987bb80ea00840cd87bb0d7d) (ReplayFast.packedGroup 6 0x1fd2035c1bf03821da42b98565094a21ec45081bf03821da4035883f108a1fcc2a84095838206fc56f8ab7050e1da404a403f837606fc20b803f0086210a04ac35d06d60d941b789b90ae615942528aef091a2212046c573038206ec0de8577002a00440468377012a1f8c1da884510d20a1c59d83bf167121a643488a1967e12345a14869908a06f40df81350276002c45c87f3838600043f9848d16e621a45c747f380022dac4348b888fc712142b9836b038206f40df8769157a0a1c09d8acb053e123c26b864515ae17ac77d409586d60d7415b82bb108a162c55e8287155902360e081bb037a02543f1808d114d02560e081bb012a022c3f947a990f6004400a85730aca07040df87a90ed20e4c55e8287155a129a3d4c3a7000215cc2b28577094a0ed4143884516762cfc59c82a907121ea40a7488586d607040dd835d037e1fdc425803f156e211457582b715d20aa449e487b838206ec0de87f7011622b243bc1c1037e01ac547806490d7246c3798118907f07040df800b00c920860e081bb004e006c41f830915810efe15488a101161fb2044c48d038206f41f183bf118a23cc044882090d30aa409b4863924e04fc435417780421afc38681768eb707040de8ae6884f1eec21386af85d61aba0bbc19b02ee29643ad483f8036008455c4819810629f2406c48f0ed9200626985b68ffb009c0148b6a8eb700840cd89c48e7f00dc09346eb8d0e28c235dc6bb02c11b6e2b2856d09f208822d0c25714a5144e0178064896b00943624491853e120409d430788e626ea143c101156503a6040830680b70a1c05b838b17322df402281c1037a2d841b5835d056e15cc322856503760d942bb856d06de06fc0cd893d12861fb441f88a1096a1684248860b128e1a8419b86830b62250402d851301d116860de81bb114207043f68cc10aee15b4581806f011602440ba83e112710e3643d814114590a1e14a80b7871a0c1c1b7835d0b1a16142c4838f0726099405b8b2716fa0dac1ae82b7050d02de1ae85850b5a15942c486a10ae60dac321838d072e15f405b86010bfe19a4431800f08a2040a05bc5ad06de0d742c683070b0a099411782eb071a0e5c1c9838f0b1215f432d80b7001d0a1e0e081bb008a1cfc0cd8801017a1fb205bc0b708e6115a05cc2490dd502de1b5836f020602dc14f89a7039102de081871b0ae60dac321836f06ba099415b81c1037e083403184810c060a3c05b8287017221a4022804110020924568428786d60d7415b8b0d15722c441548040816f240c14380270d8a206436d80b716110a1e39d8721008a3a741438a6715850e361c682b90b1a0e2a20bc1c1037606fc3f880470fa50e2e2b98565052a0e2a1c6c1c1037e105c0358acd0b42203405dc41714ce0dac1ae82b7071a2d4c1b5835d056e299c05d82ad0fde2e021c6c1c1037e1d6a05dc1c103760aa41c6890b0ffa02ec4ce480d860e2c223adc80d0ffa013442c45a1882e0c1c1b581c1037a0d7466085a106f60f440e389b104620adc537875b15b62c4442dc1fd002212e23adc1bb0f1e2bac0fe819b0552242a2d0c36f0aee0cdc18381c1037e01ac55c8ac106d606ec1ae82b71586066c15489411216168449b441786d607041b781bf0eb6084a183c1c1037e0c1c016890f082e216c1c7806490b707040dd8307005a0354123890f07c60c2445c81f710b62f445bb8bab0c423b3c178485b860e070401681bb06120dac1b788b9041a23a406a824709e600f4175821703960a3c5c98b770db70aa40138ea2882f216c43b81c103760c2414a8b77060e070401681bf037601941d3819711d20354123890f07c616b436d817f0552085c76388ff007a105c5db4877860e00b40e081bb061206fc14a885b117207dc03283a7151a2d9a42dcad9060d1b6e01380450f610e2e25984a6860f07040dd838b006a0354169830706121b6c5a881c103760c24183838b006a0b4c06a80d70db6299c1b5836f04262d4c1c6c36b038206ec1ae81bf05520adc42c890b0ffa0504026899f071a20323dec72100e61b1236dc57706de0dac10981c1037a15b466083e116ee3b44123801b03fa075439086db00a607040de8cc10aee15b40e48b4707c2218c1bf438b860e0e2c1d48a9907160c1c0e081bb06120dac1ae87bd056e22123deca9906d60d7424282b706d60dbc10981c1037a2aec42d8a67198207f400f8ae9002201c408b46c9855a2e02286c9d917010e2e18381c103760c241b5835d056e2e241c5803d05d62dac15486c90a1a27f2364c1c1037a01e40388ba31dfe2bba286cb6b004e0dac1b7850c871707040dd830916d60c1c5c482a906d60d7415b802706de00141c587210a1b084c02086c4882f134c2798ba7091e11221c5c1c103760c245b58b890552206a183c1bb0d9207041848ac1004e15941b5857706ba0adc56182a90f7a134c2798ac910ee2b1c28680db07c6105c183838b0eae2cf47434307890a124c1838ad68a1b07040dd83091582091c12e8e5f15a21c841f4850c91d315940e081bb0aee035c57080d490ef009c0e081bb006a035c06a83e3048e07647948e868f7b07040dd830915822b0c15486c9004e00f4175828d0e6a39bc73387bd158e00d447480d48f7b07040dd8e5f048e035406d800b07c61ef448e46c9838206ec1848ac1004e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1da41b5836f042a0d941ae803d05f6018c15d8a3306a60e2c0bc40c38aca15b41c182d309f613dc2f78f2701850afe02286c882f30afc18240c38aca15b416984fb09ee17bc143838300c6030c187858107260df2061c5810aee0dbc2f0835d00c60dac15d8171037e07043b4858d042603a405b826500fa073c0bc80c285a70e341698085016d0b4e1c1838d0aca15cc03184f3094e0efc225866509e615942b98063094e0b4c1ae836f0326021413282d107c62c84269803f084d112e1c18580877f15dc1b78585080a1954004833712aa16021c6c38306ba018c2b2857706de1a741c68585080a0cdc2e9438d86ba0d9417d84d705a60dbc0c9808504ca163401b800f08aa3c921c1c57b0afe3c942bf857b0aca15b475c84fa86a7299c55f4305837606fc31142bf857e051c0a18f3c857f06ec0df885f027e245a0e7c57306d6190c42b857306d6190c1ae85650d4206ec0e78921128e250c2da860b17d5073e2b9836b0c8606fc0a0838d0b3e21620b8c1bb037e05c443c8894818706ec0df80c310c505e60dd81bd037e05e40a381431e7a209c0e78ae282f30d742b280630d420dac15f81bb037a06fc44b83710b6a2b8c1588bea82e306ec0df8895028e050c42740c3837606fc41d40a381d226c204ac4ff0c2218ea035c36b038206f41b2836f06ba2efc77f89b880c702542f68f21012a0a1c031806b02ca1ff405180c3013b06f40e08eff06ca0d742d780e905f600f44b1819309a600141188247013a00fc57586c315d102761b5835d056e00fc04e818110c21b0c59d409d807e058438586dd037606f40df8179013a0f4451183e310fa051c1b640c3837a070477f803f17122dac577807102e9028e06180a282cb17b42c48f2481870dbc1ae82650aca0d942bb8381083e064c46a871a81470dac1ae82b717122a4455a409580c6135c2d585eb037a070477f836b06ba01ac15b85730aca0d942bb836f1e4a3c8404280e90b12107c1e582650ffa129438d83d110ba08ac12284d305d6198c118815b0c8a02544d8803f02c21b7453880a30f762c32051c03f1199018e1b5835d00d60adc01f85730aca018c26b80e9052a17ac7908589094a03045868b15163a05c458840638bda01ac2b2856d1e42018c27d80e909661624051836b06ba0adc23980c301822c9a051c06b0bda3c8403185650ada13ec2598589014615dc45b40a3800a1ff4143803f02c21c2c1b7835d0aca15b427d80e904ca16b4269836b038206f41b2807d19822a5c11782a101460bac35e860502fa2c9a031c5ed1e4201ac1b581c1037a0d941b7835d037e00f417d80e9096616240b2807d19822a5c10680a306fa117454c800b00c5028e3ad836b06ba0adc1bb847310ee2c9c01c80c1089a028a0b2c5770ada0f841ae8365007a0bec0748165007a01ac2f6835d06ca0bec2d6836f1e4203a413284b30b120a1c1b5837f08e60a94182821d007e1ff4003875d06f60e9c54c83530016117c2428b2715a60e244ef86cf175d0d4e1b5835d056e00fc0e081bf001e018c22681f701822854586430586d607041b781bf0456072c004820d06f6018c54c406b8aca0d942b6835d0b162ab42f68f2512a60232020c49f05a100fe020806b06ba0dac15d8953037a070401f8eff0aca0d942b6835d011b13ec44d406b808201ac01f81bd03823bfc2b2856d070600340058a97011a0c144ba8287155102360e08041037600fc0de8eff07060c24046800b0a6a15cc2b2836b06ca0dbc1ae81bf0ed203041a984ab08a6254c44d40c193be15942bb841d037e03044b78147077d0e0e020803f07060c1403e82e8870701ac1b581bd06ca06fc567404186d60d7415b8383033601021dfc14110e90106020844b037a070401f8eff070602d42b28577037e0c143b4841900d60efa225c06b037a070401f8eff16ad0efe0dd8b5116aa2d4c1f582a91275010601f807d152e0e0c03581bd03823bfc3ad85650ada06fc14384f7007a085c0208469077e002c09a837710ed0106248806b06d60dbc01d820b08960102248c36b06ba0ada234c5650ada06f40e0803f1dfe13dc01e82eb03762b24565819b09c224a43fc80bd1e09112e23482a9089511a60358b50889701ac5a943bf80d62a221c1c383077e023220bc3d112f50efe16a80e906ca0d7417d430580d62afc035836b06ca0dbc1ae801306090e0e01f81bd03823bfc2b2856d011a01ec54b80e90706085c49243838aca07040dd857714ad0236584806b807e06f40e08cc0807f2d6c57b801500d600fc04687a880d70efc57b8b5b070601aa1dfcaf7002a0a1c5a34095837a06fc248406b802a004455e8845037e07043b48b3f0ae615941b5835d16861294246806b056e02521c1c5730aca0dac0e081bb037a0d740df8287077e0aec2538382877f0a1c2b9856506d607040dd81bd06ba06fc556858b0b120adc252838380d602540a0836d01161f5a04ac1c1037a233c045880e80d707040dd81bd037e051c1b8808b0fb900fe01f837d012a01ac55e848115a901ae20b837d06f607040df8769108a20fc0328009005a01ac1438b3f16722c141c1887b08960efc1f183eb07e62d044d98b4a877f2cfc23482a916750e0e1438b3f090a124c1c18b4f077e17b417f845e882f07040dd81bd0fe2022c45243bf838206ec0de88a90116) (ReplayFast.packedGroup 6 0x3c0e580a103290c6e2928134832b0c6c0ca41c589d61974051843b0389167e04283008323064409a44c5898a04d22bbc3a5152a02da17fc2ff06fd15d629484930eb21e8c3bc45738bba0e94342897c8ae30bec19e822a8adb0d2c34e456b88de0dfa2b2c4050b4e023c2c2846f08d602440518009093619522b1c33b03810c4e189855b85f202722a8c69f12661a720a0c4350145018e21c8062827f154409f885f028e216209fc13f0282267a2a8c917106e050c485452b86220cf404e4527806e16340f88a330392071c1c7c343071d144e23580a286d71ecc1b58320827b169c1ed813c8a1b11ac43f437188e60dc2281c433147113d61b18357045a089c2d4826489df193c4e4412d855a04b226bc43d06f512fe0fe8d3e89770e341be43fd87fa028a248c73d088111a6170888e88cf040423a800488ab16341688a950a7a028a229c0231cee066c78f444f804e0aa40ec8ef9029d112e2d685a90d3d110e39a87730f8510ae1f787910779109e29383230bc5108e2a1837b085a042220cc5e908e60012208c36105be04ca1e7c07707d6113a002c00508b50f161bf837d07a228621dfc00d00160362002c00512e10e3e002885284a30014128438d800a293a1c5c00514a90e0e00284be86eb00144bf4371800a26fa1b7c0051405096e002825a86d700144c14367800a156a1b2c00512ed0d26002834886bb00144a54353800a237a1a8c00508450cd600285c4861f00143be4305800a1042180c0050a050bd6002852a85a700145514269800a09a2163c00508cd09060028240857f001453942af800a26da143c0050789092e00289dc83c300143bf41cf800a24b20e0c005111906fe00286b8837b00143d041bb800a297a0bcc00514a105de0028a6282e30014215416d800a296a0a5c00506a104f60028a6080ab001402a411f800a15d2084c0050ae103ae002856a81d3001427740c1800a158a05dc00509e902e600281e0816f001438440a3800a0dd204ec00506cd0246002808f07960f3c1bb89830739023e1d583d706f50236002803501060e7c4c183ce80bb137c02e40899182289c73b406b810603aa031c0a704f9016e07d86e9141901662f68f20809b16243164045871e0dea01ec6c50e762722002c56506ca15b41ae803d000a023201fc371119d001603181bd03823bfc0028b03007e0a1c038805b176e02dc01481bb0612027201fc063037a070477f80051606016c5db803d17ee15cc2b284ab007e15b427c8bd90db61c6c2718088800b016c5d58029007e124c0028117074e21f41f181bd03823bfc01e85650e36134c4f2828712622bdc01e8bf3007a15b41b28681168e15941ae8063007a1a742b9805b095600fc0de81811dd223dc32588f4800b00f41b2835d000a226a01ec0e900c615cc2b2805b095600f40de81c11dfe028c02c80c1011e0114010803f01760a1c05c4045833600842d583b70c8e00fc0dd81bf0d4e124c0bb86b70ef621f408b88ab109606a41f182af055a01141e784d30f7601340c08109088a01aa026c301037607043fb81bf1096013425d82c70dfe1d0c17a408f80b2066c0de81c1007a3bfc05180630ae6159402d84ab007e06ec5db8b0302ee02dc1438a1f11561fdc04880e3011e25a456b891f066a211428640c1810a00f205ccba711e22e2202cc1bd038200f477f80a300c615cc2b2805b095600fc58a8b2b0052124c35b86bf10fa39bc76183e3008a2c74222846109260302022c5ab140213cc00683ce807b00f43ad83d101d22c8402d8063007e1f143b3804517962edc1f5878a808b00fc010805b00ea1adc0d486c50e7605dc3e287670eba15942bb841900c615cc255804517460eec0b689c917110116010803f038206ec0df86cd0926067c29482b10fba12b440883a7151601342898ac8807b011414380a300c600fc02c80290d6e39bc074803d016f00fc5818b2b169e06040bb403d833e0e9c5578059092603a401f80a3008a00a435b8e6f007a11cc5e4810d1611016601e804508e6016c5d94045814600f4230805b00c615cc2b284ab007e06ec2b681bf09ee01145db8ba71746123c22184e1112604f44bc404580c6287c014803f0d6e1afc7378ec3008a111408680e9163901162228bbe807b016c03185730aca12ac01f836b0aee0d7405c803d05d6030c02c857d0afe197c15d80e9083226c408f8029143e02dc362896f0e42177412b8247120601140ec40c18052398202cc0630ae6159402d84ab0172030c01e82eb007e0dac0e081bb06ba03a475c82bb1362047c0148a1f10fa1adc05b80591cde030408680450b0e2dba08fc9b100b6018c01f8bb717122e9c58a80bb02962272061c5ef08ad02ee02d803f15ba05dc58a40b980b6018c2b98565095615b41258577023e13da02dc36506ba030c01e82fb01d206fc0e0876910420bac031836b057606f41b780b9198226c402d821313b6085c0e5828f01760a2c5c940bb807e25b205bc063007e2c4459588f11639016e2d680e906ba0dac15d857706de071c10b821d066e276c05b85010b020e2c02d865f02e22c442ea82bf039d02e61ae8365007a0bec074806306d60aec0df81c10ed215cc2b2857706de0854169857d0b1a161405b83530bc20994006808502f2129c1c9845d08e62c9c05d8ac101722b42169c1bf0382)) (q (ReplayFast.packedGroup 6 0x9e400489b3079613b42738171014612541ce42798aca10142c283a10caa0b2c1bf41c5860209e2048c4050b0a071404889b300120e8432a82cb8b0a05c42a282ca860315b434e85d706b626b2048c1c50a2e02442c284f905eb14fc16541c5880a169c1e380910796002432a853b13dd024620282f5038a0024180848909d613c42d383cb064e028c04889d6904b0ac473b89a10c2d0c9e2c2856f086e10d419384a70739071620285850742169c41281c5078e10d413c869502e1071620285850742195426085a709e2071217ac00d00160bd218dc31b032102462c284050b4e0024048435d801a02742c8835c91530d0c19d835b06ae0914113488183fe080404e478983fe08041ae829d01390b7e1be8a4706f504ee16f82e5027519ce2b0855d07c21a0427885ab0ce51a9e15588808a571a9c345410d8916043202ac24f04b20154295896288ab00dc22a45a38ee6168c3c448a78042229603b86c49143159c0c846298c5229941d2489f89161a2a350c557060e1214350489b84921ebc434cf1d10d1225e0cd848d029d225611f807d09e921ae053898889a316bc263c7d507f6131a252c4c109490f0e1ad886a86d702140358819081a0b5412e874714a6018c06d4045801600341ed87b3150e0dac26882a3008a2a141d584070806227c051436b80160b1c2bd83c306d5224e0388015022d141e1088102898f00343d98a870f5a141c263888d8816028a442c7b307b61144110449788da125c22b488390a6046c1f182eb0bb9110e221814c90ff0eb424a83a290fb004c61e487b8026312243cc2a9055a363a43bc409014521d636b805290d70a0417e486980ea0084502486380f2341242bc02710ad12661d684988a971ffc0d5854b07490b6e17282da90c3218470684e51bf9218627084e31c09217e37d885490b307d4359867906b60aea091c1230ed1215e010801b182d0f7e1ef837890ab123c156814e906f20dc1344469815204ea097c12f08d20a5c7a248538b5e1c6c0f287470235213e1b48361048a13162b8822c8273131409c484b89ce028a373c07704921b9a12dc4c704b5145628b86cb09f5115628a8a8508a9211601b858d0c2327e41d788450c220e82422c1b50cdd210e014899a8d9b00a4366445380ea114a130c58704c10d2e11d834a885701dc215408d880e0232209c0350825033600480cc832b0ebc0ca482780f22152412c5ab1e4d115601b84548dc3008c37047e3804e26623e9c58512c918d62c387d28ac70b642b14633862e1f8a2a6c5170c690d362a6834c89431624250435393820d4a317c6330a8a18ba21ec43d00be23e23edc031024d1c264f3800f00ca01fc4f540d78016003406f80d70e12283c4e9404f9cde007c02788828ba318dc31785d10fae151c26180a28fab16bc3d647098016003438489d48fa7002c006853504ae16842d481f10d66158c117404f9cce06a40a6804f1d391dbe15488808d531dcc737801f091a20922e7c01d0edd09de13b85cf04c919c629e89f0882b0fcc1f58e3e8803035c20a84008c7335c42708d748803100405144bf8f1e33aa1b6c6710a7e19aa161ccb90302357a138c2ad0c71051e13886a8828712fc61440c585861f6c3e980c50fa900fe01f836d028e050c41343f78a7a13ac1fb80a2837f162424f839c837705dc1eb83d9037e06ec38d483f8a7612ac2b384fa907713844614837856a0acc04e44c5898a116a229c24908a5190632089c88f9b00d42c487cc9043002c30883a28af301d42bc48118bda117a38ac4e30e2a0e62407c37f06f610bc1c648098b5e0cd23fec29f02710b2e2b085a70595135e03184d714711fe6009815310d5067e249801b02a60ea44f6819e8fef00dc2c681f08feb007c3f9c0110d89075e15581d68fe319f41f0479387e627ec124871d0f2616ea352c22d0cda148c3cb460d81ae183406c432d801a1062165c40904f106c6352832d03620b2a3f1c65b14ed1f7606084f10d951f5e2b0856f0949196632c85368f8716ac1e347a987fe00d41d5839e8f430f4476d479187ae028a30dc3f30c351e0e14f8efd128a2934301477f8052067a3bec6330c5e0d0445a40dd947a07d406e852a8e07020c180450588be11740a2c49b08de028a088c0711dd502be179807909ca0ef43b187670e1a3a5c0a2817b0516044428240ad815a1c0c057475b886a0f823a1c57d0c051c26217843d01ad1bfe23a837c8db717bc233440f80fe0f6c1e6413d80fe04f21fec40f07f9065601889f9032a0e82211c2b908462022367c43905451b2624584448d7b15f435cc1f3039207c40f481c68d43134c35546658a7613ea130c2610ee20d1c0fa4663806e003a32fc23d14160bac3c145e3943617322b4c0b101fb03f42b485e28cbb1b2c1bf464f9dde1d940dc436b874a19bc1b5464b80ee27821cac083072906be4e681ae86cf0c441b346358a7a10b4051434b846e02741a0834b045d188e13a836906b616b40e746118a860422305c3a900a5178623083d111ad06562a181948bbb14a431a89c88ba717b422e845b09ce125c051438f8016002423a8f070afe0f341c7837c812f01d40cd848d012d0e3e1bb845d08b215fc1b241e983ce07a41c745c58396292413a852a8b6b0aac40d452585ca084a21dc435076906561bd837d085a0e32050c0a90a4a) (ReplayFast.packedGroup 6 0x365c27085a3091a367c741820c8b47138424682b10e9e1d442d18688927f24fc4c4c0651b6124fe4cb8989127d266600e8094931301e44c4493f89c201e4013893f101a364c3f78d9e932f01e46cb8989804e2622221c7591cde3bdc2214123824622fa4c6c63f0c05262636285ad02fd260e040885c8fc7123c3f18cbf0ea12606763831e907300d441c497f9dde1d943d0c3e90f42273a044c48f0ea2239c3b983e30352399c044497d891a2472434c3ef049221a44fd497b8b0a18424bcc3e911f525de003876711f525d61f7878a8c5718ac3f1411f88ea047c1ee80ea92df16140f549639dc61cf432a485f87de226a3e4c0230d6e399c3d7442d8b1210b23c2c3ef08a511c62f784708e9f1d2c65f87e28bc30ebc1bd85e1117d1d360cd86e4864f138419346af84a21d3404e45198cd6146434146a789c21d3a32ac2ab0f0a2b12028c3a700a1103e03c80750f9101962d5806509e6103c03283f78b3e0c362f784f30b560c321afc0230022038c1d481fd153501960328dba817302e4543406586be019426a8da680cb01941afcd99010a00ac2d582a9091a1a2c771873d03b21abc1464175810a0fda0acc35f0d4d01966cc896302ea000403289750336056442f86a680cb00040e685ab0552021432a8247049210a46798c7900ce004460a83ad00620192033c94b00cd19562d881cd1d521ec4175865510ba0d5c474417592da05d20acc96f012205646e6497599e6024467d497199360244651496f9b560f246d4496d80e201d463c480187b61eb40c183e3100125a665180151a950b2e1658bfd002632021afcec71dde122c1af49218022329a106c3c91b35029e053820c901f102c40746ad80563b4443843f780560fda13bceef1d8e09da1fbc48d03361ab213bc9210d91083613b822a82b3162444840678aca0fda032c06500ce0564311820c8f9701d43e54965806222b226ac5ab072a13c42038995006a13540b8839e92c716ac4abca8707b61eb405c81828ba301d401185d092ab10e4306494b8806250e278871a8ba31b14353437589e616ac1b2c5d111710c36006830d15260f641ba837d06ca115a4a0c69512bd24f6040825d14a510ae124842a8b7716542dd485988e622fa1cec5ed006e19e429d887f073a127c0208635152a0b7454180b6894700cc19982cf04aa020416c885905760d1425188a8927700dc49d4679806e0ccc12a80810c220f0c33c493b84ae184442c493989a622e230cc3e90c32118444c4937806e10b2496c3b5099a17fa314c0331ce1017602e84af0d110f3e24683ce8b93137c477452d91de17243b644e98b922882141c0370b5214b429a8257050618a42ea447189d211c2494c2ad100d196616985fe892f17b42b3855f09f6125a2b5c5ed092e18f432c442f8a76127c2f680ed08b611ac49489e8885b14ec24f85ed10fe0e8c54a83a505ba03a4216856b085d24a629f82dc921b11ac16e4731953e1cc2210c3e9084119962398557060e1e4433246118062184229dc53b121d1c76486871c8faf008c45244a5853e3bf41088f31124904263eb84a50211228e45187588b930f8c2e44061853e3bf410880611249249e2f284810f0516ce4ab85b2924b1204234837e8b6716cc490c86d132d247e24782b111b63be43f1491d91a621b408b491b8556201c362828f0e4207240fb81d6922f3a8440d4843855a210a111c1fd0445243e1b888b9124621fc2a683a48a77127c24d849508e61e4429d80a291c3008c4704903860a0e7a1cec5ed073923fe14b8a448d570ecc35548f988e6248c47bc37d07a20e9c55548f5874e24c23cec79d0ed90936126806486eb17bc1f0847308d616ac1ba895e87ab17bc1ea48f384fe1752316c2a90c591bb671a84e31c5118b60158ee11d750e0e2f6845d07062042275c02b07523bc42e742dd8c5a0b7431b425b88de16242f6862d04b613aa191c3230dd923c64c6837a91d30d8c13245d38bda174c276845c90ef01fc05643f987f221da460c2f3051510be21780b6911b0fec44643c786f20f1a275c5890bda2044316800b0aed0de623583ad06f10f1e460808f078e100c27548c1916a15ec2bf837f08d611bc1bd83ab11aa028c22f840300160e92410c45106f910b62f68589085a03b422b83771041144e28e85128c8703a406142e38afa1d0c321836105c629d23a1c57d0e8623042ff48df806a0e7a3a3c7470e35235e018839e91ab11ac13c48cf8daa150446746d5872a15ec36a48cf81ae214218ec26b0d020c740e548c59a5634c43438d2e91830c74340455194da154222cc4750202116245cc4730bd2115a3e7c1cb14921f3a0e7c1cf045627fc45bc35b048922d624d84950aca22d424d84950aca05141bf43c7811e09e41e348b587560dea456c0451455212e4c086808f6b11d445f47918bd2200c2918922828311cc491875b02820df21efc46f07bd1d6e23787b48a770eac1be44d58b56023c01a8083072a101c26a808d0a761eb445f856c8d570ec40514655956221722ebc9230eb624c22e8c32d12460d94498456d8c1a03fc4e9835b138515961ec879087ef288c1fb822089d715ac05144e794f2174222ac5ed08cd101623481ca873b162c076849f08aa116a193c48d0d550c061d78210859700540088c2884f313b44254091880a16142d38091011e))) (q (q (ReplayFast.packedGroup 6 0x17b424f8589121e10bc0058499152a0e942c0837905b902f606380bd10b234ca05ec0bd018e0104000815d0636021c2de8d17055215e409b431b84b6040451d83df08ea072c097831a84b7096c5fd801318ed096e00a80111825057605e80c7008205743ad85bd0e3a163401b842304b621fc1d580a309360b441f1866f1832004c670466f8cde02bc674471d818e341a0aec0bd018e010438e858d0a76096c0ae80408e3b305c0088c7a817b031c05e80c700820edc38281010cca33f2382cc150026337a064cc15002231e2063c0c7019216f470840d198c6004c6b240c78192031c06880310552010400083af117e1ed4151846b049a21ac09b40d1818e0324020800101a20384361c2a90a990386154800101c2304400a8c3b026e0f7e0808475147602a474c812f026903860088013192a119c2f48cdc81a3031c15483df0081031e02080030002034401883af117e0a8c23a846b07a209340708439028a0e7c1f1878b0ebe3af40cd80c681a3032402080d11bde163412d853b0cdf35fc0098c7281f314ec0ae40d181920104068875b01f2163401b842310fe0eac051849b05a20f8c42040f981f237b22dfc01318a9034602080d10b1a14ec12d815c885710ac6078015187110ae00880131925096e080825a82bb057461b83fd802a30320aec01100263242068c04101a231640088cb281a303e402040c9808205742df80c91b3636842158d9e8193000c00083fd1b9e0fbc12487af0e4203443b280c912ea03941e882a3189d171e62680131a9d16fe2df8d810b1a14ec6ce45bf8b7e36442c6853b1ba516fe02080f90717363c2c6853b1ba10576020815d071636740ae8dd307fb0aa41efc003009503e600180f88743161401883af10fe0e841ef83fc871716141db838b0f2103e6156804b83360bcc2728704808303e468980f90096010401382a9019604dc03985788b7b17a449184730a760c744eb880308ae0cbc1714579847a31fa2a6c23d026d144649184730a760df44eb843507370e4c32141bf839216fc0e541a98afa119a07cc04101f2012c0d48077004606fa07cc04101f20e6c28882b11c25144603b804111c2383a222c2b11c310e6e02080770fa20a3c1cd804a81f30574020804b1c2201dc065c88b0fa1012e0258cf10082012c03c84b903fa305405ec85919f9012e02080bd0096127c2c480770046066c45281610e423c6c0658d9b055227e407c40cb80ee008c1f780ca809702f4020804b00ee1114288854b8f0a366a288c2b100ee008c45288e10b5a05fc20c8dca888b367c3e48dcc817b25bc025c04b017a06a62c4849f121d02f605e8cf1017a012c2f4804100ee06a46cf8da11b361a1c1f7824910b2119c2de8c3f1a821eac3cc442b89ca10aa0d4c04b02bb17a40ae40bd817a33e20a4c07318f102f602580410a76161403b82a9097223840fe88591891012e6ce804b008233f42c485851b96374c6e883ef04921c7446e404b9b3a02f4025804119fa0aa424f8077114e23844fc872101f3206c62440bd80b2012e3088041009615346e88d9d19fa01dc45388e10e4216d4624404b808215342d48041039a083c15e80270b8e0024036807d10fe1f4c2a580f90a221d9c35b844519fe06a40cd85790fda052448580bd00961c9c63a4445804e1b1439085110f4e1d9c73b8247088a0f8c1fe846f12b60ee22e3cd9d09b601dc67e44db919a136c361454d85520ac46cf441d876e1d42159ca3b1e1e1534337428399c20fbc6b1425b806e1634308887f1e7611d451d8f09014204d2020c25b00821634259404d855a22aa020c25b006e16341db8283093e17b402082b9152a16041bc8637009a0acc266853b0c890de62a485c708390a0e12d82830b1a14ec69942838042096c2c6853b1cae01dc0038767050639441f7872680a3149c21180e303ee0142148c23d1486232c0e5425b8f8e341a0dfc5ed093e16240df84d31022115c0058a8508de15dc16e41bf800e1d9c24f88ef07760f8c1e881bf06fe0de414883ab04b51f1e01087cb00ee001c3b38deb0f0e1f1a3e5c02100ee001c3b38deb0a76161403b83b712460f444ba89f507751f1e6f4892307a225d23c8c53b1b191d562bf83348ea301dc43142838b1a0a0a1afc06f06bd1d3e01187ca8ad711cc3c843c384ea0f0a208c2e5082111b6236856a8d4b163449b4615924a3bf22b9c061124d14be1eb837e828b11ac0a2431d8a460c72030c061128912f61ec837e8933162424c44458b0a15ca1cec5ad0d4904e60808138871716341ce893a85db0bcc3aa8726841b01e427288ee82bb16140ae41fb80421f1a0cac01b004230620abc07912ed042e4c4893f032a08346dd81570fde138408280010552371c3f1848f108e07ec0fe875105da1dcc3bd81a90f3e1cf40a68615021626d2106cd49127e055c3a78dba81cf123c0734157927e36ec0ab800109c2369c6e1897907d21d7c3b18e6f1d860e1c436844682af08340ca8dbb02ae369a106c3c91b8d055e329848b0ee61d42085c4bd02ad039e00080e710621114085852e832b24fc10689971b2e06546cd838b0bc230fa1c5c00b03fa00443f188691932367c678858909420e2c1ff866e832b0f242c28d9f032a1f8c0fe8c3e932f35241068d97127e1d3e00985e1188d168e0098c3e841b24fc00180011b26) (ReplayFast.packedGroup 6 0x14342b243698cf6279a1aec3f300ea21c20c6c18d0a350d36239852f0ba50cf61f9824909d50c6e0108c20860b1ca426f846105a10c0601b8d8885bb124446042d19e6a0dfa126c79d11dd03ee03987f2814b0ebc018830108f2093421c80fb06d20a044d280a4859b1b14390873b0ca90826157898283af137c29641b583ae36c472082a30c2215ec19a83af06fa1474018830107c206d421c839f04de1da410484b68577070c11442b385e61c520ebc5e112f605c40eb80f58c2215ec1d7837d06f614740188081066a0f8436583ff01ea18320ebc041075e0dec2118e4707a2379c694818592ea1b9c3af8e670b2a27ea0b8c0411b75024e39e8ee3115e075a025c0790552012a020c041006a024c2c4849f07461b8c3e684a10bda06143c084cd0a7605c20c2c041006a10b20b8c2dd05a21912096c1fd17f9047e0c087f88127047c70982b302e201040c280350102024c08f831b025a37640688027057632dc62d81fd00e218aa15dc0d118be009c0fe80790c550ace08f8d9f023e0aec159833d1b2a01040408035080e16bc4ca839509da25542b642b3867a0aec08f8041006a020404980d10566009c1588c3f19321ef440d42bb823e010401a82bb115a365215dc0410102047c159831b008200d427e825b039a009c03c862b0cee30fa159c11f00820b346ec411f823e0acc15d8171060904b6040823d02590ce6040823d01de178a182ce430552009c020854d006a0204049831b08560de215dc171008200d4040811f0566024c18d83391b6e171c2d683048567047c02082b3030a37b2159c11f071505160408255059e1acc45482ba823f0acc08f834d008200d40408093063605140b88e4106ba0de603c80ca86bb000c1ae8c6d0e4216d21aecc6d0f5635e21a6c11f067305146e242cd859a06160c28722859b163425142b3823e01041598145059a06146f542cd8e4637aa0c2c57b010200d412a8333059e1bbc35982bb030a0d1450584250a060352159c11f00820acc2bd84a30f210ace0208723028a363208fc339059a047c159430580f2136a166c5ad0082020401382ab0f620cf41ae854d008200d404084b30b5a17bc209800f059a1444237846b08a21e5c1828669069a035a1aec5ad188e1b6c03c8d490026136a19ec04101020c6a19cc0410b5a1c8c2888dea8637010401a83af1ce622fc237846b089a240a166c37d13ae0eac1cd4171808200d40418407011e22d40b886d5115a13b42b641458a7624c41c988b9065e05120b2c013019504b60e581c70786264208fc0410106101c279848881f31a1c43740e1899a1d0a020c04102ca038402088b5078e0f6c1ec811f028a34ca076c68709dd03860208171116a0f1c09c885707b6047c1e8816501da024403a817904620f7c07080bd0d8a058439d86dd01f204b4630878f197904b6179828d055a04b43788cd881f3396c6f885d11c2d038602080ed02e205e41ef823b046201d40b288b5078e0f6c08f83d9028a04e442b83d101c203e4124891101a2111447040f9857a37b407c8c510f1e32aa07cc19b0d0e0b341568f0105f629b44a340e1808203b40b8817907be01d40b288b5078e0f6c08f81391bde038470d80d101f1038602088b5078e0f6c08f817101da038406542cd85e6066c1568687126a0b3450942db810a16bc3db88eb067a23a42b842d186b21a7a063c2db1e11010616880c700823902063c0c70b7a03b2168c0410567144472041ff998e00546b740ed81da07fc45a83c702ca0f6c1ec811f028a33f2076c0ed03fe0f1c0b2806507b205146e24283802607f43a741ff808236c20b8c3c7116a023c1d788d706fa100c28940ed81da05c445a83c702ca04e46c74171808236146db86a5018d03b60b88091116a0f1c1ed8139023e362c6c08d91192e1a1c17980ed0c82005426984591a7d05c60208d850b1a14ec6da41458a7611cc49883ad05c504e615c82d1080605c208fc30d140103e603a82b111c103b603a82f3007b008401e40eb9b2a36143d78db2817b07fc0098015181502de0cd84e50dc10106020849f0b1202f42f7842d121e002c2c0800501da198448640ad886602b2020c0bd008203ac05b8145027203460688013002a3002068cc2d0022321205bc0bd12de010405e80eb023e02dc06880f90026317a068c58d0a76034212dc5a31a8102de05e80eb108a0e8405b8d8119e2152c6cf40f999c2359c6b18d530506114a075c0bd12de010405e80eb028a04e407c825b0a220acc00980151962217c60542b3837a217c0ffcc8f002230d20decc83002230aa07cc58d01f104e62f7810108e211d478783d50272064424a86f706c23c220a2c0310f6a0ebc45f846b049a1b3c23585ef01d203ec282836905020ce405240eb817a17cc07540b78eb6047c2f7803110b20ebc0de88bf054611ac1ee824d028a21ac1cf81cb0f9e02dc4de40eb817a03ac15e81ff12de010408f87050bde0c6c1598d4e86370ab4382820f03360acc0a1890b14f2154c78086488567004c624885f1879047e080811e83ff03ac42c83a119fa363442f8dca81d702f42f780410b1a00dc422853b10fe03ac159852708461d6c0ff8201075603a4051850509360d742bb8357030a1a0c33642b3989605760098d4881d7163401b887f0bde040423a82b301d502f61db80bd018f)) (q (ReplayFast.packedGroup 6 0x374208dc003000209dc4bf88f90bde16b42c0873b0b5a05fc6c6858b023503b6026804901da000400181d911f236720ecc00100060ffc1f488f91ba602bc6a6414d90fa34fa08dc11b05d627246e840ed809203b42f681d903ce36540a68cf5113636142c5894d0b01079e02485ed01b637120ecc1e71b6103b60768db903b23652076c049035e36740d78dd305e603b46e8424f86fa10d452e404d849e012402682779b62097e2cf88850619036e23985af06ca3c9425e852f069a036c410404d849e013212cc4191b89052603b8148849f01e4014842e809b36c4026824f009200a46e48d990b5e096412f888512da1b140bf8d8884bf0bcc2d7808507060d3426987bb19f909662f6858b1e49093e02681e78b5e012404281e7110a093c6e24215855236420f3c34d1b8902ce0428475001e12f41c782ff09da1f541bc404d816601346ca8db91b6e05342ba404d809206bc0268d9c835f16bc070c4730bd20d9425e837d0a5e160406dc4ed01c2028a026c04d03ce15d46e8404d9baa3404249804c81b322dc17d40b3809206bc6d880b31b42367c34380d9092620941f182470faa064c214874701b502ce2d7802b010202cc4428215049f002c239892306ca12f41be852f0ce213b4355856c8167371c2d7802b07020aac4b187a7049e374c24980b2849f11cc2f483070aae12f479284ed095608fe2618742842b37442d782cd00e232920d7c2151b2a06bc6c04215842a36e40ecc1d91b6d08560d78d911b1e076617980ec835f16bc0408033023609543db89ff05f60d641ad8385067e085412280ef061101260248dc2831321b431d404980923662075c0790849036624982b1114614a2067c2770f4901260248dbb01b2033a072c64d073903662d68db107d213844bc84630ebe1d8c7378ec3088e11841be83a7070e00ac0728dc6819f00a406c8dc11b5e0fa437c8e8705e601e406788ef0ec63c1474b87c081b336c44a48dc88093036402440e594fe362206ccdbb01b2039401485af001a12343458ee319f21ebc1118d8881cb36ec06c85af04be0034014848d0d163b8c39e8d89055220ca06cc0eb04160364072413f855a1b3206cc4d10b5e002c006825502361edc21489ff01aa036417c82450816188c35881ae81d703ac072ccf901ca371a075c381095200a42d7800d09a203ac43c8445057a21e401485af091a1a2c771873d051a0bac0c9824704b2076434d8d8f0dd63642075c5af0016003412a811b085203541df833f0e5d01266dd813f009206240a686210eb21d747618ee3047e254c3a580eb19e908fe0a686f90b6d06360088c9c831300a411f818d005212342d780850d163b8c1f183f30e3633bc26982a903121a2211fc5af044704ac6e241e787e633f209fc049027e36ec2d6825f010239cc246820b03ce16dc2708222841701946c4413f9b760204739848d027e079c40a82231292313c1058d908447310c6c2820b83fa18b20f3c48d010239cc1f48c430752253412f8d850552088a09fc0290b5e097c09f83e3031b1884777876f1b1104fe2d7825f01021f54511871b07ae134c1aa86890b82213c4f2855f0a823c2406d824f04b2082c15b859b027d05ce39087990b7627ea0b7c073002223ba0a8c18d1455053e2d7808506ae0d8c13289fe828b01bc216404f8bca18f432c4049809205140278dbf1b5e0ab424983e912e617743ab875905d62cf43d186170d0a36f42f3864909a63a1a027c48d009e36dc1f488e6809f12342d68029055a053c1f4814d010239cc40a8c431b0a258c027875d0ef61e9c39a83c7089227240b9844e829f16dc37281730bb905361f483f319e905160a28dc11b7e36bc1f48574828b0e04254848d029a0ab40a282bd0df2068c514414d9baa25246db4145829a10840a2857b02360bac07685dd07d236e20a6c02907e615d46dc80770849051631480330289012611f8065009216bc6df8d87110633dc072c3f30e99012603285af010a00a4246868b0dfa1cf402488791b1e053c0a6828d0d9a1d040b78cef0d1220344f3804718790126014848d0b5e021434582e900923134093803319fe0fcc34780e50f89012604282e9005212342d7868b0e7a1bf41c084a9055a21544e48883029a066417581510326049c366874102de07740f38c150d122034024813e847f16bc0428029047e21e41d684459b8236fc6c384930166258c3d343ad90f216bc0428029091a1a2c771873d051a0bac0c9824703b213646c8423f8b5e08fc6e08dbf0aea220c1f98cf6847f021417485af0052123434586fd034a08fc15684d90d9a340211fccff0c3611843d98ca7088a0eb20acc02b02b108860388c9c831b0f6c3ea823f0442033429e818d09f110862108cf48923005c09341598b5e02140ac411382260e62076c49301d911c6179817c80bb123426f805c88a71a846ce444d8eba1d9c0dc442188423402222c921189910e62458618885f001c3ae87670f410ffe23a88f706fd045e00a811107fe045a216c0110d75109624686188807004c6a843ff890a24e21efc47908fa0b4c44684f109110f563b58398878f122c2dc8a9c8787122c48e438b85e60e2a1d6c3f300de231a1d2c5e908cd0e8e49783988743353c0888ca6873f1914508855f0a710e6e1f186088727005448e438b89c604421bcca230322) (ReplayFast.packedGroup 6 0x21c0eb81af1b61075e62783cf188502e604380b90091068608680870342075c0a5c14b1b5d075e04380490b4a255a0d0c10d031a021c024807d04ae0f2442e86b50d4e0bac39d89c91b6d063604380490b4a2002086c10d19420044623410d831a04340d08c45010e06be1f580771309068604383eb00ee00942e48985189d0436043818d07d601dc0868985188904360438025031a01dc35b8e6f00921fac0868049079237420c6c1a1031a36e44598dae831b06340378ca0831b021c02484b50e76161c0428257061616840c9824505d609ec0c641a1810e009402481a11b5e327403783c3079236da0d0c087009225b425a873b0b0e021412b830b0b42064c12282eb0c4606362a7828c830f1d743bd811483071adc0b08e6f167a06e20bfc07707d6172206cc0d9045d05f612f81ae82db02142d78025091614aa0a5c025154a11320a4c5870b4e0dca08ac67f10da1b22076c57f08cd02ce08080b2819313943994099804a225a043cda71b3200dc04c8087115a06d2043ccf9029203b404c807d06a2010437c81710192021c08a81050b1a00dc0a58db308821c44238414b80ea0bcc01b858d1b62033416e844107de1ee4388890505da19440bd82c50a16068208ac03105960b3408a8c48829300dc4568098819303b46e44099908a02640a58171029200dc2c6844102da03240fd81d682db1c44179817109be05f20a5c099029605c467a818d1165052e01b858d029605b412383e3030e33e42c6803702da0f8c0a58247008205fc0c18c9e830f01046228c150307138c1798a24813301040768d011b8232a462780991b9e02446dc8019002200dc21881f701c6170c0c34099802201046e0817f0131033626f87651d8e13a41de40b98b4e255a056c5a904ae10c429a85a10ac608ba03fc5af00fe0f6c3ea80b9019a060c17f80b3015a2352066c5af00fe0f6c3ea80b905d228ac0c180cd0a7a2a02184c4cf0769049e31a812685c701d41ea417f803200dc2c6817e85a3123c3bc40e3803201bc071417f829605fc0b640e381c62a6a166c03110f60b2a05cc00d0f5a0f6c05c83cc81db03b46d3418d831a310a165c0311a9509de3c68d1a84df1f6c0da42638042006c60d425991f2383a11fc23f0b0109360188da883d7161c0f5423f8bd211cc11f845706fe145c27d855f05c508fe239856b047e0b8a078c0f10b9908866e287eb0091085629884e10da5083e245874483b309640ec41e58062373a0ecc26303cd07461458ec90e7611843b282d0839f00a449441ad835a07920aec9731bf5055e00d81530721054607785de828b28fc46d4143853a1812018c5b1006104b600988c2823707f448f41118ac215bc25387a881d300d42038083011a22b42b640458bde11cc491837d07620ecc0748643093a18940a087f10cd100c602480450061016e38185ab098e0c32018c03100b6079c0da8065108a362202dc1e70222016c6238cf902ba20ec0b8411183ce00c4076820b1b6103b62d6858d0a02371205bc48706fd016e0f3805b187e096c01885ad0e4636040328d95003a35046cb8081006a042c7388c9900e61b1439085cf048e217417584e10221016e024803103ce16b4391817100b6138403c8d89188e16b40b88081006a00740858e7105960b3412685891b8d016e2d68723010200d426a8c431b0a046c00e810b1ce2088416687ef1b6d00c60248031008b01046d3403180b6079c02281b5016e021401840b783ce2114022405b83ce02dc0224031829e0b6c0da85af0062023c456884f1562016c0e7826e816f02340da40459b32055c0f380450df205c40768049025a051405b8143187a310c3f287670c9502de05b811a828b33d43828c15041e0252096c12d028a30a462183ef015d05160ae8143907604546a2412d99ea1c1403c81fb0a5903b662780ed1a02026641d8db8808b055c0f380451a8e37046228cf70026006403a82f30d7e058438686dd0b5e02641638c9e813301d4009818101c61ccc3f38098822b01d417984e300321fec36286bf0ef61cec3868115073101160f3815703b2051416d8045059604b466f8d3f02861d3a096c2cb028a138c096820f187a30540e8874e825b0b2c0a2838b192e31e4096874e828b0bcc27185af010a00dc0a5830f115a091c1f1852102a230a466f8145190105460fd82f309c60e2c1d0812b19490116022815083b303b468083b703b2364410a88e2841f006400e8cee82af079c0ab8d97060e365412d8c3f04b226646c0415783ce05c40f3803504ee079c6e483070df2068c1658259061201e41078c29166a2cc469f801d0c761db40ab84ff096214241f283ed0c61083e10782f31b1207444d58315117a060465041d185e604b41c5873303a21c2c39b828c8613310c6a28c9d1b0a00741c54307810216bc2038395132a17044f288df06ee1ecc46742b18e663cb440f4277820639c208ac11502f509662c68678822b045446041e78092369a0a2c0190289076601b858d1a0236e46278019115a052c0b68ca902ff091c1f18144811b0ebc30888bf011e023208dcda31a8a06d40098c42811b15ec04640b78e0a02dc0a640ed8806313a024c0491b85013608a817a8093012402680ed0006000412c827711f2367413b811b000600044bf88f907d216b40ec817f12a636320ecccfd0e9a)))) (q (q (q (ReplayFast.packedGroup 6 0x18c02581cd014204ee2b985eb02ee05e40dd808507ae02a409781c9037e0b9c16c813b02b61a441c6412f852e04ba06bc8ff00c2018c3df886702da0272050c0a101ae012c0b7c0611c21035e05080cf809607341078e108143018c02587bf0142018447f8867013a05b406b80cf1a5a16cc69d40d78096018406b416d85f216b42f5869301f7146432440a18096073410780a101f605b4696864f1caa1c8439d828482db0734025820f026b16cc72a40fb81420734025820f01af39142d98e3881430734025820f01ae34b40e6804b041e035c69284e1039a018c025820f079217ac3df838101f60a3c14b812f001200340b6837f06fa028421a8309026905b62d6846108fe3b2434182eb02dd04be09781c70c46084a097c5ad046e0d2c18989bc81f70734031804b039606fc122823706b20034132898f10b9035e02580d7019f033c02540d7839a083c72040cf8c9e07ea031c06301ae033c076833481eb28ec0e580a91d31033e031847506fa28ec21a8101008203d403180cf08ea0df451d843508aa04044f380fa81eb0ed407a88a08247209c3a988c0819f018c23a837d147610d422a80cf01f7010409180fa819f033c03140fb8dfe28ec21a80fa82471b2c4e883e081f728ec52e845881eb010418486fe81af018c1d28dc480c70734131824d04c6048c04081cd01ea018c7248e5718da00740b680351c82035c0e581c910ca06fc0fb84d706b20bf412381d519a203ec39040d784c6048c0e680f500c639047088c6d051e0aa400e854d0512334407d873a817f138405f406382ee05e413d83d907ae018c14b81c905ca11a423d838d111a1c6c122854101ad018e0bc823702ee018c1ec822304f603a40dd85af01021efc15781bf069602740c9812f06ce0b1419f847b01aa002c0c840f584c6048c07a8e571c9205b67088e2f091a199a091ce491a660764091818904c6390472b802309be05b470886c319a105b6728816d18d907660918d33036a390471783cf1cad06266998263105a076409182c700ee008c1668c7119aa07f4008818901c50b3666881750597004463642c79bfe331c634806f10b5076609182630f7e23fc0ec81b51c5e0b1c16583cf1c2216cc69a42cb9c2a16cc72c42c79bfe16cc7214123839a098c0bb83db02f221ac091823107a23344636878f1a6509be63f8c09067a333a091c17707ae05e413f8237010a06ec2d787bf11fe048c102834b013a157c53482210589048e091826e84a316bc12888f30f6d0b16322815b0be2163c792427b87b6203c3ea405580aa08aa131c04b04c603a411181e684c73724131804b016a36ec6d88da709be1a244a4805d0b6e0ea4039839a84c737240da8d99188e0bcc15489170519091612281c8849b01841074245882206fa11fc0730fe9088e1b4836a81d300d42038851011a22b407480d70a8e049a110c40904a21762107cefd128a068413d8524841708141bd837f08fe1aaa102c3d907ae1aac25d41fb8e421cec4a841d990ce02742c185a904a21a642ea89ad11e10546016815083af010418340e9811e03a2041c08307bd036e2f680da81eb023407a417f805205fa071c01101c504460208110809f157c02740e7855a039a0e2c02904c506be024824c83430a7c30a418d88ca01fa0c2c3b7036905c623784bc829f076403f41278816233a06cc5a90bd204a411f40cf808202ca025ccf9024e012c06781711b49012e03f8d89019e369c02580d90062370a06cc0d91b8a049c2d6806503a608442408501075616241cb89870fe2042c1f840d98096033c06c80311a9607940a782cd12d225940da414f9b36008c0a785af058e0e2c4b8414f804636cc03b817481b306146e2804b03a636c403f85af010a053c1ed82db156203620c2cdc50096074c1e881851b85012e6e28787009602446d8404b9b92012c6cc4175800e1d9c3bd830482df0db427b832a82db0fbc0b740cf824e36ec067807f1b11033e193816d1b8a366403281751b6e0aac2f380490b4a194c39a8773158a0bac067820e82eb01242d2812882db36646e2816d02ea36e46db848b055613620bac0490b5205d20b6c049126636c20a5c3c9009105264b18186824f01046d3807f0296082c024814b0b4e03846e2410d85e62b1204bc5ad0d5d021e2d389b307960bd41eb81c480ff01fc04b8cf1010e04346ca80490c6a114a086c09700fe021c02481491b3901fe04b8d9719e2021c0d080971b2e049c0178c3f021a004464c80870702063403f410d810e025c6cb848d19e204342568d94821b021c04b8127091a012400485a1046200bc61f8cf1004a0e04086807f193201bc3c787e70ed90436024810d02da367a093c087012e33c4024812703430c9c6ca4097812e33e20bfc4930eee272205cc02502fd025e05c8097010e052e6d88dc508e60f1204bc14b012e00bc04380490862081402485a904ae09843b882230d3a15842a48337065102e604380490172021c0248097005e049a0a5c221010d04362c38890817305246e24097821a052c0d080970172021c6d783eb009201f412b85a9045e0bac37c8834812f06840d7810d010e0c9c03e80490b52095c11782eb012e36e20d7c0b9021906866dd8087004a04340c6804907921fac6da83eb09c23aac6e8414b821a068405c814b010d068608681a10172) (ReplayFast.packedGroup 6 0x6660da81fe82a301e402f81b518be264c02f80410331024e2f4892308e604d418e837d12b21cac2ff405f80be387c0a8805f0126099c07881f7005638fc69184150f2627ec2c98ef08287179412c892308e60cb418e8143047a093c13341bf8bca072c0e881be82a320b4049405f812617cc02f412f8c86151c200405f82a2091c11f8093025e017c719412f80fa099c432828f039a264409782eb05161cec13a87d71a3909d60098c6684b301ec09a4247812608fc0a8803500b208f403e826710ca0a7412781f7105a00ac0e6825900be09d432787210e76091a13acd3101d634e202fc05904ce219414e823d00fa00d402f424785e2091c32f405f851e173402f837b07a2048a12cc865053a099c03e899106b60bec097424f88e60df421e85cc82a3024c078c059006a219414e83391486099c0e680f1132101ee077807b12b217a40a8892308e60c740a18a2f0b9904d649184730eb60f7409a837c847f37dc0498035105a099c0fb823f0672344c327872113f6383a11fc09303ff016401a81cd03f7099c432829d04e903c61ad80f083a318fc0db409383a2387c0e8803503fe331c6ff81fb012638da0fdc24f0e321d720e8c1fb04b201646fb8cc3002a01cc11f8e2d012a00740118c6712b201542708e3305e60acc15881d108c238c4147837f0bca0c74302423f83f6330c039801504b237dc21f8059006a16a448c8e310556246c00e802318ce020449e82d510ce2564396823b06260bec27081a30676060446841fb805609640fd823f0b6600ac02c8cd3123203ac66741fb8056016465d801500e607ec1e18e0f1232384a12cc259058201647128cc31246005403983d1004e12e44e381d2858300ac02c82db002a01cc48d81fb153e1d741278e4b1232391a127c0590bd2248c239824f05810b6e665814b199e0b6603c88f884b337dc02c8cbb00e600ac703814b04b10156040805482972464239829301b1015602a82370c46071a049c02b0295015604085ad00aa08ec049405580aa072a166c6cb09ed0a4603e8290858f12fc61c424387ae144c1024059848601642d78335058d049e02085af072a101c26a812713c9013617984e305c601d435f8aa70e1a0132163c02719a2099402c42c5805609960bb817907a208c40e9c01500e2272a0c2c2050ad901660e98e4100b2099466880151c9238bc0c2899918d9099602c802b19a2005404a8e4880b3390402c81d39c22009c36140599c2209941628041198a00ac03c891b03a6336c02c8cd6858b01cc0654295999e0164669429380820df41bf86cb086a29741f089d1018503ce3d9846b02e20f6c446832111aa03cc43b428580f61a8a140c49d08ad09ee00980151805091600983fc804700ac0118d1c83fb07f41228c308483072c12081c882bf15bc0af405d9c92395c02e8e2e84eb08f403e899105021732132c01519a1098e6178011190d02de05b837a848b07f400a8c06848700d46bc4241836e0b9c0df423f802a0252107c015041d084e00a80111865083e0098c0481e301ec07842098ad21732078c09d048203c2102c37f06fa0ecc2b241898312169c07041fd8026004464541fb80e6074a0ecc013002232520c4c473124606241be41d59be60f0c70141d387d21cc41e886ac83331d9c3bd8e07042a37fa0c8c4730832248c1be830d031310d41f08567076905be18e829282db001c3bd82f30732138c230867482b311cc491837d063a10d4496414b85521234221898103f504d61da810b8abe130427d88b881a7034c09a810b064504de48389091445042e085850f14ee04d623b829f143904ce51189e3086e1762097c237038e09d411340e581ca04ca088c29708220722085c29b0486072a072c96b1e6d035e2a284aa81a7040423b87fc814309040e3409386260822031c02b0126227a01ac0630db6018c069804b014200d4040810b001d028606980a11b4d034e03180d7039a034c70840d780c6035c088806701c9044623d89d681cb073403180d3025e16b419a80d7026a00d472a81b502220d5401382ab010216b409b89630d8e39243bd87a70df6123c40588550892185c230819909a61a141bf80d5042e03920a4c023003a307a09ac13501ae018c0da81cd01a639040a581490046307a0a5c01d02933924049877b0ece085209ac063039a034c0978e5481af073406b8062825f018c14a8589039a035e0698e2f0143035c0508d9881af018c0e680d31c2202860978dbb026a028406b8063025e01ec02485a500ca0b54175813b017e36da09dc02b029104d6031814b025f035c2f9806281af018c0e680d7090208440e980d3086a019402487f10b4a04a44c340d78142018c06b806500920b541758db5017e36ea06bc0d7026a392206bc063039a17ac06b81910275035e03185eb014202043df81cd02da035c09781cb039209140fb84d700160bf412382f10e423bbc763831f1c82332c11f8c6a81a7179c24080610f050286031804b0be60282067c3c511f611843b18ec30a650286050804b02de033c050c0a100c6012c0ac88ff0416157427887bf10ce034c04e4159831202840ea8d3502b234a20eac04b031207341078e490b6631bc1af8cd28313018c050804b039a15cc0c4820b0bd61574278869112bd064647f85ab0f7e219c0bb81790e4a0814189836c8313)) (q (ReplayFast.packedGroup 6 0xab424680290bf2201c087881282cb01042398191008a0a4a0afc15f1bb60fbc6ef415f87e60fac6f2415b8092360a0acc6c10e560ae20aac3e9041905462f4813b00820564069c4190006341c00587e90276034c50482030bbe21ac491414589260ab40a2414b9246090c13c849d117104ee09d8029008234720a1c1c70f9e04f60ef8228827704f40208d1f008204ec03f8143029317cc0c84143827601fc139857b012504f612f8d23027601fc0a1858b04e6115403c813d11f233a46118013085d04f609e8d370276050c2c58056828704f412f813b00fe050c69b84730be60a4a0a1cd3305b2097c691413d83d604ee68381338006012a093c2551469048619a814e8237007c1e1411385c20b940e4403b8076004c0de410d810a095c18580fb032629b417d40a18fd21e2405040fb829e095c2c383d3060503ce10187130392063416b8255139903c64e080b706dd037e4e0817901be0c4c1b740df810a003c12f8f3b02050196001806481970afc05bc2f70ab5024e049807d031a080c01786bd138228245208219043a02740f6834701f6251403440938e2617cc0c6408f90d6177a034c5df00d2057c374408780462402041c003010600d40d74083800616c4016c04b1b4e104c6e140238046000c0258083010e00b42c182d505d602240018dc68113194c39a8ac4810f0164011402d804600d400185851a86023c04380830046000c2c28583009636ac6d1802d01020222047c0230006088c02540878046000c04185850b0636ac08d8c408047008c2c38d888047161c0478de30b06024c2c380870045024e2c38dea810f161c04980cb010e0cbc27882050d560dec1eb82d31bd5021e2be813d016e021c06f40b7810e02dc0788695041503c605b85cb0f8612241eb8377148e002400684cb0e1102de2be813d01be15ec078820b01e60a1c19780b70906121c1eb84cb040e278c086866b042e17140e3410d8f2e25740e540f38afa15ec334851f12bd03c62ae84f112bd037e1be837f040a0ecc3ee83d91281032e2c3808f1bc5024e04785871bc6024c2c3813d1959025e00f8c548127025c04185830b0e05dc04980f1182e342c00f801100e20f0a049c02507a205e4118878f18b231440c386fd027d023e2c385851bba024c041808f0b0e160c2c28ded09520af42458029055a061c39e8289051e072452289af0f3623b2049c0830b0e160c04b8ded18aa0ea400f8092814b105c0aa40978b0e16146ee4093891620f433f409180f20f0a047c5871bb102361268dea8107161c0338de6808b0114280407380522b92035c07700423a4c4ba4067800636ea031c003006a079202fc10101e6002c006806b081a206422884ed07ae061202cc0031b3101560018035079206ba026cdc50007017c404805f00b201340468055006a000c026805900be16bc0908d7b191a084c619801d00e2246a02ac0a5009b017c02c85af010a0134001803500e635cc6b08d6d00c635ea027c2c719250136001805f00b200d40e685e5126601546b08d6d1aee00ac0be804f009a35cc6738d7d07e6092403387590e3e1e541c3870113f5019e17984e31d860e8a02ac0350006017c02c8933039a35b46bb8c33067a013c673400380b2017c001806700be000c02c808d0006015402f81d70291015602a826500bd019e4a5808f00cd015602f80030122016404681bb024e333c63f82831811000e041805f00b20734001809300aa017c0bb817904620f4404b87070dbe3a5c718810d1c65025e162805e8127015c2c780878bce05e411d823702ee0f641eb8085012e0a644c582e70c0611e416983f91285015602f80590b5e01cc04280030106330c665813b19a5008e0bb831d02f208ec1ec83d7010a008c2be808708120fe4169855114d6181c14c8250804705e40bb83d704fe032c11d83d90b5e02142c0824105321e6c1a5822105a61d0a001c00300be05dc0bc81cd00b2013c11883d10046074a001c1cd00b2017c02785e51266330c001826f009b05e411d823702ee0f5c2d7808512b20d2c189866b0ce6024a001c05f00b216bc03989330106332c661802b039a013c0018c7f009a3352001cccf18fe0fcc1248cd505e605cc27180030e1e3b1c089817a809f05e411d823702ee0f641eb805502660c744ac804f013a037c2b24083814a020a033c06705a6275a052c05900be02340bb81bb024e05e411883d11976344c3c78c5e811b0a8c45f808d0149020e0a18df680ab17940bb83d70106015414c898c828700ac02f8179046205dc1e881d31975037e042802d111a069c15780de826705dc1eb831d009e05e411d8237037616bc04281bf076a0a641be834b013a17ec534815a81e30dac035840d05aa0974433826d0265032e0bc823b02ee0f5c2d7808512b20d2c110809385a60812039c3f701c1017e02f80351ade01cc02c8035039a024c0da81fa8127017c01a807300b235b42f98d7d012635cc1e780f119cd024e0a1809280e7052c0da815100be00d464680730426032a0a5c15100be016401a8d6d0056052c6b985b31af624640758d768297323403988f9029635da0a8c0351ac2017e01a805f036a01640e681fb02ca017c01a819902a2017c0da820f081e032a0ccc041020620e20b2cdff02a305440cc805e82a3017c0da815100f2059406580151811) (ReplayFast.packedGroup 6 0x2d608180351bce053c0818f3b1c9202ce03084a4815b162c005800d015a27044a98075038e072c52480af06ae0a741888227045a076c2bf8a11073e18bc22540af9382162c41b40ab80161efc13440758b1601d2054c1c303e607a40f840a18056013204dc9c10b5a032a02ac00d00aa03ca045c2730342084426780c680f700d40814075847620da02ac20304cd014e71481551c99013e0e18226808f006c550805280871fa4078403d807a03c405085af14fe1fa479d8085066a037c00b817702f208c41e880f30136015421581fd01a2039c6bc403d80ea16bc19a808501e605dc1e8817904620284086819d037604e405a80a70abe0ed41be8461008604ac10887e9057e0bac4e0823b013a0cfc0b18a690206003c00b8047015200fc01e842b03fa0344087827a807b001c01e84c911a601cc24786ec807b058436e8707058600f46664047816a35cc027889d1ac1010e04285af033a05dc0dd8139066a03cc05a80a1021a029c2af83b506fa270409b817901520b7c0828f3b06a6191415f832514d2094c19f807b013607140bc823102ee0f4404285af066a03cc02a81bb02ee05e413580850b5e0cd407989c1016a03dc023808b00861f7c2ce87e08087010c636408b8ec220bc44387d9111221cc164808b028d011e636804712c1029e4f7841f0e3502860bb81bb027202142d780b5066a03cc059802b014216bc19a809b02f208c40bb83d100aa028e63680131af1028605a81c4813701bc668405582c21b74668809b18d900ee0de803b00a9025e13d8262811f37f406881d480f7044c799405f86ae0d141a4405b805637aa02ac01517fd01160158e10804f009c04b402b8056191c2f48473074a010402f817d008a24c445c837f0a2e042c0d7807b00b50116491805f008a00ac32385e908e60e940208055035d017e01586470b52038406c405b808a00ac323832d0bd211cc1b880410b1e3c9433289311246016c45c8671023a04d4313859704d629dc31984f480b700ac3238931008a248c21a832d0bd211cc1d28041100615ac26084270d02016c13583b5062e0a1427a4045874a11cc015864701b6125c49889190bd201040228485093a050404785ff0c0a187430f828f12460f4421a83b500be0b3c0d7802b08e60e9402080031bc601e40a581231bad017e020802b0c8e036c4988497008a12744918435076a0f442f484730282023c3028967074e24641968371074a017c05082a10006378c069815f142e35540578dd681430c6418884f4811f248c02dc5230bad0116015864701b6125c498891908e60cb42f48371074a01042ab88b906fe19c4197811d018204d4313853f00be01143408633112901164b38605024a01142bd863703660adc1a1836706ae282c1504045814e0cd438b80aa805700ac02285e908e601041be892300b6053c03dc4350fd20ed41398a090b1609ac3cd85fe80b711cc1be805b008a159c085405b805601142f4847302e203841be8923086a0f0422b84c1014612740a78055863a200a015c02b00aa05f46f14055876e00ac022805500823784014807911f237c409a818880ab00ac1d280451aba01046f08029065a11cc491837d07a20e9c03d8cb502f6005403881d3022e1214003823105d622e43b388eb045a05cc414894e808b00ac1b883a500aa248c022805b00bf01fc50482030fd2023a02dc02b00aa0dd4239807b0b5a0592022c47306fa0ec41d98643065a0dc40208045095602ec2a385430bb5015647a805506ea010449183d100b607dc02f8de3014201fa031c0751be638846328d69055a066c0ab405f80aa018c02f40a1838e08f40c8405f80aa04ec49183d10082285c6ee405b80aa04ec02d805f142e010402a8ddd00c70104031405f86ea378c3f58e3e80b7015409d837508e60cb42f483a5008216c420d805b00be378c03f837f06fa261c0c887e9086a109c050879b076a0d6c301855f098202c40d580c30386196c70f83f31176244c0b389a880bf010402a813b12ea1d9c02f8063829201fa02fc077074a010419888f91aaa2014629405b80aa04ec1ba83a50082016c6f18857083a25d447c875f1aaa21d4629405b88e6010453f837f06fa11b421d405580aa17cc239837d00b60e9402f83c9008206ba02fc3a70082053c6f1814f1b0605346c7849309b901560208190805700ac02f8041074a000c0d7813300aa11cc491837d086a261c1da84c10186196c16a405f80820e9400181af02660cb42398371030a248c1be875b01de0f741d9812f0d5500ae0158041000636b2015c02b000611cc1d28063009600c420c892306fa368402f83d1074e36e403c873907ce2464154800316ca37543bf8239108605fc3ac81f9036216643d18612823b145408e41858082015405d417b9bc2357465a8029112502ee20c8473061a0a4a03dc37d07620ecc49183d1065a0dc41d287b30282378c3ad807b0082377203dc3a700f6190c24280bb0a8e176c1fa8d0680f7285c683807b1b21052e44c817b1ab101161be83b30762052c2d6804482f705ec6f185ed005237ac20c892306fa0e9c1d983b107121d5c59e807909ba209c48a8739077600541f184d308ae1274051860f0a4632d42aa8cae82f717b41bf824309da0a020b9c071002a05840e98b3d0462273c4758de2823f01c408f410f81ce))) (q (q (ReplayFast.packedGroup 6 0x2e00a800d1e7600cc0058023002a00e414f8e408067008c00a8039109a3902011c015001a270401c802300fa021411e8755109a022c05080b1031600cc14782970262026c04e84c504a615ec113803b05d607140218061107e01ba021ce1105161cf472a8e49030e38ba019c8650029008e00680151e76008c005c015001a1efc424800a8047003405080430012008c0194043802a0a7c7088015001a03cc04589c1052e0a6c04e8253053e0a3c008804f00aa089c2bd81c303de071415380430079013e175828b001e1cec00b80430d8900ce019800d002a270414b829b013a0a7c0048081009e15ec2c6806b00220172035c00d04a600544e080b7137a08a41a381c303d9016e72a81cf1c5d013e00a800d04a60a3c00889f304d20a9c75c8043007a07140ca82891cae3924066873a80870b2c668403d900e384201dc00d002a270404e8253015e0ad4508800903de0d040274033801a00cc1a98014806700cc006802f06ae0d64005803300120034129803b01da08aa01dc015038603b40198009001a094c117833b035207ba019c0ed002a00cc07a8015001a070c35e846680670054006835304a6072c114833b03520372013c00d0b520982012c7ff0aa60162011c015001a15f42bf86bd015a1efc1a9827304d2002c129833b057500560a7800c802300340a7800d138201b401c80150e26008c11e8865014202c42c880251dfa0042012c0791c81008e00680390142103a00ac015001a00e41ac83610402290c17d840f0d1a0cca00ac06d001a00e42d6809b06b2080413380f3081e00cc093825505fa09f42b084330359004607e85cc801b003402180150072378c0128094801b37ac6c480111bde17cc0218015070200e46f1800d049a00ec0388d0700ea033a006cdeb002200346f740118022008c00a805b004d004602d803d0002004402180150072378c0758c56807b37ac01e882d049a00ec02dc043002a00e402d8de2807b00440218deb002a0e0401c8de300fe16a401e805b80e20f3c683403d800204a462c848b0149004601c8de30086137c6f580150702007c0118011002600f403f8d810b5204a417988471b1d00f602180150072378c0468c83105a03ac6ac40238072378c03c8043007205d46f140159bba00541808015007a012a00acddd002a02346ab40158072378c02180ab1a0e01dc00a807d00e6029c2f980171bde16fc0ba4015808602ac683802300b600e405581b51a0e008c6f180b3016a00540358c56816b06d45ff40b387a20a8c62a405b8072378c009883b1bd1008e011804380b6379a011c4131a0e016c01181050c22010c00c8c54808720b402d80230c2200ec01c80951bc5009600b80251a0e00f6040800e807300e401e805b0085002e00580e4815b002c08840ab801620e2053c00b07e1028600588148127002c739408b8016198a002c00b0009021e00589e6810b002c1744073801608ca038c00b032d01be005845a80c3002c22e40598016117a007c00b001d010e01c8de7007b053c021803d00e2036a01ec03d029d010e0a7803d00e234a201cc039029e00f400581a50b5e010c0958d328087002c21f814f008601640d280610b5e0214689819d024203cc69987e900aa029c175855f076a0df4230889d1a69010e0a780f10b5e021409080f3138200f40218d3306b20214019825500dd010e021814e80e3002c0d2406f90a60bf41fd80fe80c3002c39f4039801601bc01c808b010a16bc0bc8335046237747428233195a0184683406f87a205da030c78f18a900e66f5800b011600e40cb85af010a0cd4043824d195a00ec0398071000d00e6005848d07020214045800f0b5e0cd40438d0700720184656806f0726355a045c04b044603a40ad40878016124203fc14f02b501ee049807e80eb057c51b405f846e01d202cc5a70219015615f814e808b0d6402f40298b5203ea006c02b010d002e05a80550016023402a8d89001702d4005814f0052163404586ef0196108c1d380ad008a15644ed833b068a07dc00682271416135c06a8d3318da038c6684045808a10fc081814f0052163406581db015500a602c8045087e040c02a80291bba38bc79d80b280b30154014814f1b0500a601480bb00ab011421f807a8053053c02a8045087e00a41be846114f61aa42838c6c805300a402c8045091a205c056814f07020e9c21a8377076a0c2434485f50ace1d6477b8e9701420f8406082ad0e81030621a83b514d639542f9875502dd02860148045091a205c21f88c9008a10fc0a780a1029e002c0068d7906a605e420281c3070902b6056814e8177011421f8d891bd60934081405980b23844022843f029e02863f480a0816b3d2c02240a18166040a02cc0591bb1011602280a10169011605a80bb008a030c06380c1029e01540158c6c8183053c0568029075205140a780c101b2037c14780d303ee032c2c38e5281a70ea4009815301a5037e432829481b300a41d48145029e030406c828f10ca334a06cc3a90052004c1ae8145029e03040a980d90eba0e1c1f183e901be15ec06581f701a7182c02386d90de63a5c06940df801a22c442980db82a234ca06cc6f50e7a001c069c11902d60a2a065c00b0d71031e05a8101005635e2061c05b01690306038811f1346011a022c045016902ee020802b1c5d) (ReplayFast.packedGroup 6 0x1400580151382006c003823d0411001e006801513821fa400c8007002600ac007401b9046005200cc0010012005400685a90b420d2c014401386ce0782007c00705d600540008009001a1fa404d802f006e005c002800b1382004401c800f051e0a7404e8341002631fc1098aa71a2225f46864013851e0bac009858b0bca1df431b82ef0cba0422009c013004a2a9c00c8a4b0b92023a007c00d000200bc0028015138203dc003800b0fd2223c004809b006e005c008803903960724118823b042e087c0e081f702560cfc3cd884b001e181c230801a801f31fc3cd884b0426181c00f84611a3217dc6904007801a0004017800b002a1fa44478009013600dc00b80051382004401c80550af615fc2d4800f046208ec11e821b013a03dc00382b5140e07dc01584e7109628bc230801b18fe084c00f8d271a1e05b4690401f803e34a200dc41b018a006c0108153191632143ba8c948043319c603861b1815006e00d8c6718d2084c0c1401b8f1e12bc0714007801a00544e087e9001e08ec04e80010012015410d823d0b5215fc04d802f006e005c002800b002200e400d8a07054e092c1a2802b03920a3c2bf8007109611f41bf83d1004205844038b3d14960ee40474021812e07f421580d1091a09c2003c18f03920a3c3f486810f3614dc230804f000d006e0e1879b036d003e0008009002a00340e381dd044d00060068015138200043f4801b0046003c2d68057016e008409e81c6804300e40028027001a000400a801b0046003c02b858d0fd2026c4e085f3016e179c2d6800b002208ec04f8219013a1d2401081e30da20d1c0e485fd0cfa192401582cd06fd00863f485e70f36223c07b81ed069e070c34b86030c02118432b802b02120714010808f00661afc77b803b0bee348409f8e3a8077018c68c4033817a025c0fe820f0c36338a010c1c5004202f404b81fd087210aa010c41b02c21adc59e8e6f003e05a401f8021018a06e40838d6a804331fc0c08ce4803f058459e86bf1d86085200dc001002a00cc006400f801a005400087e91382007c11d809d04a6006c0fb87f7001d006e00a800d00021fa4005801f0476001411e8027002200e400d800f800a071400f800d002a00043f489c104760274007821d0016027c129823d004e004401c802b0f36212c0108461007606dc2be8269008a0a9c1258007017a025c0fe842b01a2186c21c80e719c5001e0e286c50d7e0584003873b1dee3b0c59e803d011e0a341798e3d1c460264693403d834600f439482350e4e23141f58276807b00f447e84471c5500f62268c2719da067c69e403b838a0a3c0e1804f03da05841538b3d100e292c0478861077900862ff86070afa02a200dc58d02b202a4425860708c2108c1d38041007a010c01d87731d861e7c010801b0d7e02f421580d105a20762010cc6f1866123c01088d301ce0342010c19500420c6c3bc8c268087108c1d3804103fa35cc0038047105500f621183a700821dec01d8d73008e31aa01dc4471016138c31c804718e9007e00a800d00021fa4002800b138200440e381cb03ee0a3c14e800f013a01f4129803d003e01040ac89db054e00ec0218461032a0a2439d8ec70036008460e880b1849010e020842300760e9c230804f000e201c3bd80430082202c6b98c5d023e32e2021cc6f008e359a01ec00d002a270400087e903960a7404e82530afa15fc0218268803f00040158005038a009c00a800d001e01f40e5828f00021fa4005801100721e6c01d8461009e007c01e84c911a61234376403d9c76014c727401f802a0004013800d13821fa40e5829d013a094c007807d051e002c008803900a2004c175801f054e092c4038df5068a00f2028c4c9078623f2027c1fd08562394068403d8022001c3bd875d002a000401c800f0346072c14e800b00fa063c00689c10fd20274129828f004e001408a801305d6007c11a82a7118a201c0c18dfc807717fc18e837e804b02f404b842b01a20fcc2ee4019800e2a9c3ae8e171c360574702401383fa1b1455387b91c1a382c70480f91bf90006000800581420032000c0051c92000472b80391c820054009800d1482138c6998027003239440968c6c803f24ac1144013802a003400f884910ca004a00fc00d002a2704007801f013a220401d401f80160d641524013802a0034699800b002200e47208019048a02e40094019801635e2000c015001a002c00885ad0be601ec0008d33002731b400c8d7900261adc36b8cd100a238ba000c00d12a616b403d8001000a004472a8c6d02363922000c0150be60014013800d0016004401c8001017a07f44a9842b08723902002c00b0046028c0118015001a003c00f8219014208ec02f8041007a07b4134857d000a11ac440821d002200e40e28025000e0d3c06b80590a7e27dc09d8e41089a38ba01ec00d014201040058011054e071435f8ef718da38bc72a8d790926236200fc015001a003c01180410022072c147804f0af608940fa82a7007a31b400f8e2e809f002c00a81cb051e00340208011028616042f6805b1c21009e0068015138216a412b8535004e072c021c3670451009e006858704ae1acc00a89c10476009c04e4023801e01f400680a1001600541018023038d00ee52482d7043207b2019c0af00be2072011c18d00d1)) (q (ReplayFast.packedGroup 3 0x1600380010006012c0408035012600140188c3f1b2a366c00e8413001202440068d9e800f001c005400d800e00040018035009216a41e481291b760004001800f001a374a007c0010006012c0028db4801b000400184df1b3a0004001804b0092263c16a400b80ce0002004c083000100161118004800f00ac0034005800a000400180310059001e0268000800b000400180488003003400a800b000a000401780070522002410081c9051e3344636811f1af1002600a800d000200bc002800b000e0a4400b8009002200e404d800f1cae0bcc708400f81461afc3868cd11cae39040648d78800f0034000802f0012) (ReplayFast.packedGroup 2 0x2c00080030096001c0028035001e00240d7800d05aa0bac00880891b6d00460008003009600d400781af05aa0bac0048005017e001a007c001000602ac025400b8002000c0258065010e088c0eb81e6800b001400080030096020401a809304b5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29308 : (runProg 6 (evenMask 217) (s29308,get4 s29308 0) p29308).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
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
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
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
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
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
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h11 h13 h50 h52 h66 h75 h77 h85 h89 h98 h116 h118
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u9 := (R u13 (R u11 (R u1 Z417 1) 11) 13)
  have u21 := (R u85 Z1042 85)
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
  have u54 := (R u52 (R u50 (R u49 Z2523 49) 50) 52)
  have u58 := (R u52 (R u50 (R u49 Z2524 49) 50) 52)
  have u18 := (R u52 (R u50 (R u49 Z2526 49) 50) 52)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s29308 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4814,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1017,Z5585,Z1017,Z1017⟩,⟨Z2013,(R Z6720 u89 89),Z2013,Z2013⟩,⟨(R Z2994 u114 114),(R Z7708 u89 89),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R u85 (R u65 Z232 65) 85),Z5007,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u96 Z1244 96),Z5825,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u98 Z2182 98),(R Z6903 u18 18),(R u98 Z2182 98),(R u98 Z2182 98)⟩,(R Z3208 u118 118)⟩,⟨⟨(R u65 Z441 65),Z5189,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1522 32),(R Z6092 u58 58),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2348,(R Z7094 u18 18),Z2348,Z2348⟩,Z3433⟩,⟨⟨(R u13 Z676 13),Z5302,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨Z1765,Z6442,Z1765,Z1765⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R Z7490 u18 18) u89 89),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,Z3715⟩⟩,⟨⟨⟨(R u11 (R u1 Z99 1) 11),Z4889,(R u11 (R u1 Z99 1) 11),(R u11 (R u1 Z99 1) 11)⟩,⟨(R u85 Z1078 85),Z5683,(R u85 Z1078 85),(R u85 Z1078 85)⟩,⟨Z2029,Z6744,Z2029,Z2029⟩,⟨Z3037,Z7774,Z3037,Z3037⟩⟩,⟨⟨Z282,Z5061,Z282,Z282⟩,⟨(R Z1354 u89 89),Z5864,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2232,(R (R (R Z6954 u18 18) u54 54) u118 118),Z2232,Z2232⟩,Z3262⟩,⟨⟨Z488,Z5223,Z488,Z488⟩,⟨(R u96 Z1560 96),(R (R Z6150 u54 54) u118 118),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2387 112),Z7145,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3505⟩,⟨⟨(R u13 Z738 13),Z5359,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨(R Z1814 u97 97),(R Z6532 u89 89),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u52 Z2647 52),(R (R Z7521 u18 18) u89 89),(R u52 Z2647 52),(R u52 Z2647 52)⟩,Z3854⟩⟩,⟨⟨⟨Z153,Z4926,Z153,Z153⟩,⟨Z1133,Z5713,Z1133,Z1133⟩,⟨Z2084,(R Z6797 u18 18),Z2084,Z2084⟩,⟨Z3101,(R (R (R Z7809 u54 54) u58 58) u118 118),Z3101,Z3101⟩⟩,⟨⟨Z316,Z5101,Z316,Z316⟩,⟨(R (R Z1412 u75 75) u89 89),Z5978,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R u112 Z2273 112),(R Z6990 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3324⟩,⟨⟨(R u11 Z519 11),Z5254,(R u11 Z519 11),(R u11 Z519 11)⟩,⟨(R u96 Z1602 96),Z6202,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2431 112),(R (R Z7204 u18 18) u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3566⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5404,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1905,Z6604,Z1905,Z1905⟩,⟨Z2821,(R Z7551 u18 18),Z2821,Z2821⟩,Z3876⟩⟩,⟨⟨⟨Z187,Z4966,Z187,Z187⟩,⟨Z1192,Z5751,Z1192,Z1192⟩,⟨Z2136,(R Z6835 u89 89),Z2136,Z2136⟩,Z3145⟩,⟨⟨Z353,Z5144,Z353,Z353⟩,⟨(R u96 Z1451 96),Z6035,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u13 Z2313 13),(R Z7042 u89 89),(R u13 Z2313 13),(R u13 Z2313 13)⟩,Z3384⟩,⟨⟨(R Z616 u75 75),Z5271,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1648 96),(R (R Z6390 u18 18) u58 58),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2474 112),(R (R (R Z7243 u54 54) u89 89) u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3665⟩,⟨⟨Z970,Z5537,Z970,Z970⟩,⟨(R Z1974 u118 118),(R (R (R Z6680 u54 54) u58 58) u118 118),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z2890 u118 118),Z7604,(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z4748⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4822,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1029,Z5657,Z1029,Z1029⟩,⟨Z2017,(R (R Z6726 u54 54) u118 118),Z2017,Z2017⟩,⟨Z2999,(R Z7714 u89 89),Z2999,Z2999⟩⟩,⟨⟨Z249,Z5019,Z249,Z249⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5830,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u11 Z2202 11),Z6909,(R u11 Z2202 11),(R u11 Z2202 11)⟩,Z3234⟩,⟨⟨Z472,Z5195,Z472,Z472⟩,⟨(R u32 Z1532 32),(R Z6114 u18 18),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2359 48),Z7103,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3443⟩,⟨⟨Z697,Z5306,Z697,Z697⟩,⟨(R (R Z1789 u33 33) u51 51),(R Z6498 u89 89),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u113 Z2615 113),(R (R (R Z7496 u18 18) u54 54) u118 118),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z4907,(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,⟨(R u85 (R Z1090 u81 81) 85),Z5693,(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨(R u48 Z2048 48),(R Z6750 u18 18),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3044,Z7780,Z3044,Z3044⟩⟩,⟨⟨Z293,Z5065,Z293,Z293⟩,⟨(R u11 Z1374 11),Z5871,(R u11 Z1374 11),(R u11 Z1374 11)⟩,⟨(R Z2239 u75 75),(R Z6958 u18 18),(R Z2239 u75 75),(R Z2239 u75 75)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z495,Z5230,Z495,Z495⟩,⟨(R u32 Z1574 32),(R Z6160 u58 58),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2401,(R (R Z7153 u54 54) u118 118),Z2401,Z2401⟩,Z3530⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z5365,(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨(R u52 Z1828 52),Z6576,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u113 (R u85 Z2720 85) 113),(R Z7535 u18 18),(R u113 (R u85 Z2720 85) 113),(R u113 (R u85 Z2720 85) 113)⟩,Z3859⟩⟩,⟨⟨⟨Z157,Z4930,Z157,Z157⟩,⟨Z1167,Z5730,Z1167,Z1167⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6802 u18 18),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3108,(R (R (R Z7824 u54 54) u58 58) u118 118),Z3108,Z3108⟩⟩,⟨⟨Z323,Z5116,Z323,Z323⟩,⟨(R u32 Z1420 32),Z5998,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2280 112),Z7014,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3328⟩,⟨⟨(R u11 (R Z533 u9 9) 11),Z5258,(R u11 (R Z533 u9 9) 11),(R u11 (R Z533 u9 9) 11)⟩,⟨(R u96 Z1606 96),(R (R Z6216 u54 54) u118 118),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2435 112),(R (R (R Z7210 u18 18) u54 54) u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3615⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5414,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R Z1919 u97 97),(R Z6618 u58 58),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2828,(R (R (R Z7560 u18 18) u54 54) u118 118),Z2828,Z2828⟩,Z3880⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4971,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u32 Z1209 32),Z5775,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2162 u34 34) u58 58),(R (R Z6858 u54 54) u118 118),(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,Z3152⟩,⟨⟨Z377,Z5156,Z377,Z377⟩,⟨(R u96 Z1458 96),Z6050,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2327,(R Z7050 u58 58),Z2327,Z2327⟩,Z3394⟩,⟨⟨(R u13 Z622 13),Z5279,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R u96 Z1652 96),(R Z6408 u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2478 112),Z7257,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3672⟩,⟨⟨Z980,Z5547,Z980,Z980⟩,⟨Z1989,(R Z6692 u58 58),Z1989,Z1989⟩,⟨(R u113 Z2927 113),(R (R Z7623 u54 54) u118 118),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4846,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1039 u116 116),Z5661,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z2021,Z6730,Z2021,Z2021⟩,⟨Z3018,(R (R (R (R Z7724 u54 54) u58 58) u89 89) u118 118),Z3018,Z3018⟩⟩,⟨⟨Z262,Z5035,Z262,Z262⟩,⟨(R Z1328 u18 18),Z5836,(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨(R u11 Z2208 11),(R Z6914 u58 58),(R u11 Z2208 11),(R u11 Z2208 11)⟩,Z3249⟩,⟨⟨Z476,Z5199,Z476,Z476⟩,⟨(R u96 Z1546 96),(R Z6126 u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2363 48),(R Z7121 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3449⟩,⟨⟨(R Z719 u77 77),Z5332,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨Z1798,(R Z6508 u89 89),Z1798,Z1798⟩,⟨(R u52 (R u50 Z2639 50) 52),(R Z7500 u18 18),(R u52 (R u50 Z2639 50) 52),(R u52 (R u50 Z2639 50) 52)⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4913,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1095,Z5697,Z1095,Z1095⟩,⟨(R u112 Z2064 112),Z6757,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3048,(R (R Z7789 u54 54) u118 118),Z3048,Z3048⟩⟩,⟨⟨(R Z298 u66 66),Z5069,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u11 Z1380 11),(R (R Z5934 u54 54) u118 118),(R u11 Z1380 11),(R u11 Z1380 11)⟩,⟨(R u48 Z2243 48),(R Z6968 u58 58),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z504,Z5237,Z504,Z504⟩,⟨(R u32 Z1578 32),(R Z6177 u18 18),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2405 48),Z7157,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3542⟩,⟨⟨(R Z775 u75 75),Z5374,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u98 Z1857 98),Z6588,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2787,(R (R (R Z7541 u18 18) u54 54) u118 118),Z2787,Z2787⟩,Z3864⟩⟩,⟨⟨⟨Z164,Z4934,Z164,Z164⟩,⟨(R u85 Z1178 85),Z5741,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2116,(R Z6807 u89 89),Z2116,Z2116⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R (R Z7843 u54 54) u58 58) u118 118),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z336,Z5133,Z336,Z336⟩,⟨(R u32 Z1430 32),Z6014,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2287 112),(R (R (R Z7028 u54 54) u58 58) u118 118),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3337⟩,⟨⟨Z565,Z5262,Z565,Z565⟩,⟨(R u32 Z1628 32),(R Z6350 u18 18),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2458 48),(R Z7214 u18 18),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3619⟩,⟨⟨Z944,Z5459,Z944,Z944⟩,⟨Z1924,(R (R Z6634 u54 54) u118 118),Z1924,Z1924⟩,⟨Z2833,(R (R Z7564 u18 18) u58 58),Z2833,Z2833⟩,Z3886⟩⟩,⟨⟨⟨(R u13 (R u1 Z199 1) 13),Z4983,(R u13 (R u1 Z199 1) 13),(R u13 (R u1 Z199 1) 13)⟩,⟨(R u32 Z1221 32),Z5785,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2169,(R (R Z6877 u54 54) u118 118),Z2169,Z2169⟩,Z3156⟩,⟨⟨Z382,Z5173,Z382,Z382⟩,⟨(R u13 Z1482 13),Z6070,(R u13 Z1482 13),(R u13 Z1482 13)⟩,⟨Z2335,(R (R Z7084 u18 18) u89 89),Z2335,Z2335⟩,Z3412⟩,⟨⟨(R u13 Z633 13),Z5287,(R u13 Z633 13),(R u13 Z633 13)⟩,⟨(R u96 Z1656 96),Z6420,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2482 112),Z7270,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3697⟩,⟨⟨(R Z985 u81 81),Z5562,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1994,(R Z6704 u58 58),Z1994,Z1994⟩,⟨(R Z2942 u89 89),Z7629,(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z4774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4875,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1071 85),Z5669,(R u85 Z1071 85),(R u85 Z1071 85)⟩,⟨Z2025,(R Z6737 u89 89),Z2025,Z2025⟩,⟨Z3031,(R (R Z7730 u58 58) u89 89),Z3031,Z3031⟩⟩,⟨⟨Z269,Z5053,Z269,Z269⟩,⟨Z1348,Z5857,Z1348,Z1348⟩,⟨Z2223,(R (R Z6948 u18 18) u89 89),Z2223,Z2223⟩,Z3255⟩,⟨⟨(R Z480 u9 9),Z5203,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u96 Z1556 96),Z6138,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2377 112),Z7137,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3456⟩,⟨⟨Z724,Z5339,Z724,Z724⟩,⟨Z1808,(R (R Z6522 u58 58) u89 89),Z1808,Z1808⟩,⟨(R u52 (R u50 Z2643 50) 52),(R (R (R (R Z7517 u18 18) u54 54) u89 89) u118 118),(R u52 (R u50 Z2643 50) 52),(R u52 (R u50 Z2643 50) 52)⟩,Z3824⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4922,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R u85 Z1124 85),Z5704,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u112 Z2071 112),Z6762,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3052,(R Z7800 u58 58),Z3052,Z3052⟩⟩,⟨⟨Z308,Z5078,Z308,Z308⟩,⟨(R Z1408 u89 89),Z5958,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2255 48),(R Z6985 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3320⟩,⟨⟨(R Z510 u66 66),Z5249,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u32 Z1582 32),Z6182,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2411 48),Z7169,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3559⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5389,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1894 u33 33) u53 53),Z6596,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2807,(R Z7545 u18 18),Z2807,Z2807⟩,Z3871⟩⟩,⟨⟨⟨Z175,Z4940,Z175,Z175⟩,⟨(R u85 Z1188 85),Z5745,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2131 u97 97),Z6816,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3139,(R (R Z7848 u54 54) u118 118),Z3139,Z3139⟩⟩,⟨⟨Z349,Z5140,Z349,Z349⟩,⟨(R u96 Z1444 96),Z6024,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u13 Z2308 13),Z7032,(R u13 Z2308 13),(R u13 Z2308 13)⟩,Z3355⟩,⟨⟨Z611,Z5266,Z611,Z611⟩,⟨(R u96 Z1644 96),(R Z6376 u18 18),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2467 48),Z7223,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3647⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z5524,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R u98 Z1955 98),Z6646,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2837,(R (R (R Z7583 u54 54) u89 89) u118 118),Z2837,Z2837⟩,Z4741⟩⟩,⟨⟨⟨(R u13 (R u1 Z212 1) 13),Z4998,(R u13 (R u1 Z212 1) 13),(R u13 (R u1 Z212 1) 13)⟩,⟨(R u96 Z1236 96),Z5815,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u98 Z2176 98),(R Z6887 u18 18),(R u98 Z2176 98),(R u98 Z2176 98)⟩,(R Z3182 u54 54)⟩,⟨⟨Z401,Z5183,Z401,Z401⟩,⟨(R u85 Z1507 85),(R (R Z6084 u54 54) u118 118),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R Z2344 u77 77),(R (R (R Z7090 u18 18) u54 54) u118 118),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3427⟩,⟨⟨(R u13 (R Z640 u9 9) 13),Z5298,(R u13 (R Z640 u9 9) 13),(R u13 (R Z640 u9 9) 13)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R Z6432 u54 54) u118 118),(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u112 Z2487 112),(R (R (R Z7284 u54 54) u58 58) u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3704⟩,⟨⟨(R u52 Z996 52),Z5576,(R u52 Z996 52),(R u52 Z996 52)⟩,⟨Z2006,Z6712,Z2006,Z2006⟩,⟨Z2985,(R Z7701 u89 89),Z2985,Z2985⟩,Z4779⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4818,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1018,Z5603,Z1018,Z1018⟩,⟨Z2014,Z6722,Z2014,Z2014⟩,⟨(R Z2996 u114 114),(R Z7710 u89 89),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R u65 Z233 65),Z5013,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1245 96),Z5826,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2185,Z6904,Z2185,Z2185⟩,(R Z3210 u118 118)⟩,⟨⟨(R (R (R Z455 u75 75) u77 77) u89 89),Z5191,(R (R (R Z455 u75 75) u77 77) u89 89),(R (R (R Z455 u75 75) u77 77) u89 89)⟩,⟨(R u32 Z1523 32),Z6094,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2349 48),Z7098,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3434⟩,⟨⟨(R u13 Z677 13),Z5303,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨Z1770,Z6444,Z1770,Z1770⟩,⟨(R u113 Z2612 113),(R Z7492 u18 18),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4891,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 Z1082 85),Z5684,(R u85 Z1082 85),(R u85 Z1082 85)⟩,⟨(R u48 Z2039 48),(R Z6745 u58 58),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3041,Z7775,Z3041,Z3041⟩⟩,⟨⟨Z283,Z5062,Z283,Z283⟩,⟨(R Z1355 u89 89),Z5865,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2236,(R Z6955 u18 18),Z2236,Z2236⟩,Z3264⟩,⟨⟨Z489,Z5225,Z489,Z489⟩,⟨(R u96 Z1561 96),(R (R Z6152 u54 54) u118 118),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2388 112),(R (R Z7147 u54 54) u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3506⟩,⟨⟨(R u11 Z741 11),Z5360,(R u11 Z741 11),(R u11 Z741 11)⟩,⟨(R Z1815 u97 97),Z6570,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u52 Z2648 52),(R Z7531 u18 18),(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3855⟩⟩,⟨⟨⟨Z154,Z4927,Z154,Z154⟩,⟨Z1138,Z5714,Z1138,Z1138⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6798 u18 18),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z3103 u116 116),(R (R Z7810 u54 54) u118 118),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z318,Z5104,Z318,Z318⟩,⟨Z1413,(R Z5986 u89 89),Z1413,Z1413⟩,⟨(R u112 Z2274 112),(R (R Z7004 u54 54) u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3325⟩,⟨⟨(R u11 Z522 11),Z5255,(R u11 Z522 11),(R u11 Z522 11)⟩,⟨(R u96 Z1603 96),Z6206,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2432 112),(R Z7206 u18 18),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3589⟩,⟨⟨Z920,Z5405,Z920,Z920⟩,⟨Z1911,(R (R Z6612 u54 54) u118 118),Z1911,Z1911⟩,⟨Z2822,(R (R (R Z7557 u18 18) u54 54) u118 118),Z2822,Z2822⟩,Z3877⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4967,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1193,Z5760,Z1193,Z1193⟩,⟨(R Z2158 u34 34),(R (R Z6836 u58 58) u89 89),(R Z2158 u34 34),(R Z2158 u34 34)⟩,Z3147⟩,⟨⟨Z354,Z5145,Z354,Z354⟩,⟨(R u96 Z1452 96),Z6036,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u13 Z2314 13),Z7045,(R u13 Z2314 13),(R u13 Z2314 13)⟩,Z3385⟩,⟨⟨Z617,Z5272,Z617,Z617⟩,⟨(R u96 Z1649 96),(R (R Z6392 u18 18) u58 58),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2475 112),(R Z7244 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3666⟩,⟨⟨Z971,Z5540,Z971,Z971⟩,⟨Z1977,(R (R Z6684 u54 54) u118 118),Z1977,Z1977⟩,⟨(R (R Z2892 u116 116) u118 118),(R (R Z7607 u54 54) u118 118),(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩,Z4751⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4825,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1036,Z5658,Z1036,Z1036⟩,⟨Z2018,Z6727,Z2018,Z2018⟩,⟨Z3005,(R Z7716 u89 89),Z3005,Z3005⟩⟩,⟨⟨Z258,Z5028,Z258,Z258⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5831,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2203,Z6910,Z2203,Z2203⟩,Z3235⟩,⟨⟨Z473,Z5196,Z473,Z473⟩,⟨(R u32 Z1533 32),(R Z6116 u18 18),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2360 48),Z7105,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3445⟩,⟨⟨Z714,Z5309,Z714,Z714⟩,⟨(R (R Z1791 u33 33) u51 51),(R Z6500 u89 89),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u113 Z2616 113),(R Z7497 u18 18),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4909,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u85 (R Z1091 u81 81) 85),Z5694,(R u85 (R Z1091 u81 81) 85),(R u85 (R Z1091 u81 81) 85)⟩,⟨(R u48 Z2050 48),Z6751,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3045,Z7781,Z3045,Z3045⟩⟩,⟨⟨(R Z294 u66 66),Z5066,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1375,Z5872,Z1375,Z1375⟩,⟨(R Z2240 u75 75),(R Z6960 u89 89),(R Z2240 u75 75),(R Z2240 u75 75)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z497,Z5231,Z497,Z497⟩,⟨(R u32 Z1575 32),Z6162,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2402 48),Z7154,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3531⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z5368,(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨(R u98 Z1845 98),(R (R Z6582 u54 54) u118 118),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 Z2724 113),(R Z7537 u18 18),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3860⟩⟩,⟨⟨⟨Z158,Z4931,Z158,Z158⟩,⟨(R Z1170 u21 21),Z5731,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2110,(R (R Z6803 u18 18) u58 58),Z2110,Z2110⟩,⟨Z3109,(R (R Z7825 u54 54) u118 118),Z3109,Z3109⟩⟩,⟨⟨Z326,Z5122,Z326,Z326⟩,⟨(R u32 Z1424 32),Z6002,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2281 112),(R (R Z7017 u54 54) u118 118),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3331⟩,⟨⟨(R u11 (R Z534 u9 9) 11),Z5259,(R u11 (R Z534 u9 9) 11),(R u11 (R Z534 u9 9) 11)⟩,⟨(R u96 Z1607 96),Z6218,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2436 112),(R Z7211 u18 18),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3616⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5415,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R Z1920 u97 97),Z6622,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2830,(R (R Z7561 u18 18) u58 58),Z2830,Z2830⟩,Z3881⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4973,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u32 Z1215 32),Z5779,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u98 Z2164 98),(R (R Z6864 u54 54) u118 118),(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3153⟩,⟨⟨Z378,Z5160,Z378,Z378⟩,⟨Z1466,(R Z6058 u89 89),Z1466,Z1466⟩,⟨Z2329,Z7051,Z2329,Z2329⟩,Z3395⟩,⟨⟨(R u13 Z626 13),Z5280,(R u13 Z626 13),(R u13 Z626 13)⟩,⟨(R u96 Z1653 96),Z6414,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2479 112),Z7258,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3675⟩,⟨⟨Z981,Z5548,Z981,Z981⟩,⟨Z1990,Z6694,Z1990,Z1990⟩,⟨(R u113 Z2930 113),(R (R (R Z7624 u54 54) u58 58) u118 118),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4768⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4848,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1040 u116 116),Z5662,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z2022,Z6731,Z2022,Z2022⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R (R Z7725 u54 54) u89 89) u118 118),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z263,Z5042,Z263,Z263⟩,⟨(R Z1330 u58 58),Z5849,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R u11 Z2209 11),Z6915,(R u11 Z2209 11),(R u11 Z2209 11)⟩,Z3250⟩,⟨⟨Z477,Z5200,Z477,Z477⟩,⟨(R u96 Z1547 96),(R Z6128 u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2364 48),(R (R (R Z7123 u54 54) u89 89) u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3452⟩,⟨⟨(R Z720 u77 77),Z5334,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨Z1799,(R (R (R Z6514 u54 54) u89 89) u118 118),Z1799,Z1799⟩,⟨(R u52 (R u50 Z2640 50) 52),(R (R Z7513 u18 18) u89 89),(R u52 (R u50 Z2640 50) 52),(R u52 (R u50 Z2640 50) 52)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4915,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1116 u18 18) u21 21),Z5700,(R (R Z1116 u18 18) u21 21),(R (R Z1116 u18 18) u21 21)⟩,⟨(R u112 Z2065 112),(R (R Z6759 u54 54) u118 118),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3049,(R (R Z7790 u54 54) u118 118),Z3049,Z3049⟩⟩,⟨⟨(R Z299 u66 66),Z5070,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1395,(R Z5942 u58 58),Z1395,Z1395⟩,⟨(R u48 Z2248 48),Z6969,(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z506 u66 66),Z5242,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u32 Z1579 32),(R Z6178 u18 18),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2407 48),(R (R (R Z7164 u54 54) u58 58) u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3553⟩,⟨⟨Z777,Z5378,Z777,Z777⟩,⟨(R u98 Z1859 98),(R Z6590 u58 58),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2795,(R Z7542 u18 18),Z2795,Z2795⟩,Z3866⟩⟩,⟨⟨⟨Z165,Z4935,Z165,Z165⟩,⟨(R u85 Z1185 85),Z5742,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2122,Z6809,Z2122,Z2122⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7844 u54 54) u118 118),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z345,Z5135,Z345,Z345⟩,⟨(R u32 Z1431 32),Z6016,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2295,(R (R Z7029 u54 54) u118 118),Z2295,Z2295⟩,Z3339⟩,⟨⟨(R u11 Z567 11),Z5263,(R u11 Z567 11),(R u11 Z567 11)⟩,⟨(R u32 Z1635 32),(R (R Z6358 u18 18) u89 89),(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2461 48),(R Z7216 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3620⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5480,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R Z1946 u34 34),(R (R Z6636 u54 54) u118 118),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2834,(R (R Z7565 u18 18) u58 58),Z2834,Z2834⟩,Z4734⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4992,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1229 96),Z5787,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u98 Z2170 98),(R Z6882 u58 58),(R u98 Z2170 98),(R u98 Z2170 98)⟩,Z3157⟩,⟨⟨Z383,Z5178,Z383,Z383⟩,⟨(R u13 Z1485 13),Z6074,(R u13 Z1485 13),(R u13 Z1485 13)⟩,⟨Z2338,(R Z7086 u18 18),Z2338,Z2338⟩,Z3417⟩,⟨⟨(R u13 Z634 13),Z5288,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨(R u96 Z1657 96),Z6422,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2483 112),(R (R Z7273 u54 54) u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3699⟩,⟨⟨(R Z986 u81 81),Z5563,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1996,(R Z6706 u58 58),Z1996,Z1996⟩,⟨Z2978,(R Z7697 u89 89),Z2978,Z2978⟩,Z4775⟩⟩⟩,⟨⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z4877,(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,⟨(R u85 Z1072 85),Z5671,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z2026,Z6739,Z2026,Z2026⟩,⟨Z3032,(R Z7732 u89 89),Z3032,Z3032⟩⟩,⟨⟨Z270,Z5057,Z270,Z270⟩,⟨Z1350,Z5859,Z1350,Z1350⟩,⟨Z2226,(R Z6950 u18 18),Z2226,Z2226⟩,Z3259⟩,⟨⟨(R Z483 u9 9),Z5205,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u96 Z1557 96),Z6140,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2378 112),Z7138,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3500⟩,⟨⟨(R u13 (R u11 Z735 11) 13),Z5353,(R u13 (R u11 Z735 11) 13),(R u13 (R u11 Z735 11) 13)⟩,⟨Z1809,(R (R Z6524 u58 58) u89 89),Z1809,Z1809⟩,⟨(R u52 (R u50 Z2644 50) 52),(R (R Z7518 u18 18) u89 89),(R u52 (R u50 Z2644 50) 52),(R u52 (R u50 Z2644 50) 52)⟩,Z3829⟩⟩,⟨⟨⟨Z141,Z4923,Z141,Z141⟩,⟨(R u85 Z1126 85),Z5706,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u112 Z2073 112),Z6763,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3075 u58 58),Z7801,(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z309,Z5080,Z309,Z309⟩,⟨(R (R Z1409 u75 75) u89 89),Z5960,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u48 Z2260 48),(R (R (R Z6987 u54 54) u89 89) u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3321⟩,⟨⟨(R Z511 u66 66),Z5250,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1599 96),(R Z6190 u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2428 112),(R Z7170 u58 58),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3560⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5391,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1896 u33 33) u53 53),Z6598,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R (R Z7547 u18 18) u54 54) u118 118),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3872⟩⟩,⟨⟨⟨Z176,Z4942,Z176,Z176⟩,⟨(R u85 Z1189 85),Z5746,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R Z2133 u97 97),(R Z6831 u89 89),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3141,Z7851,Z3141,Z3141⟩⟩,⟨⟨Z350,Z5141,Z350,Z350⟩,⟨(R u96 Z1445 96),Z6030,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u13 Z2310 13),(R Z7034 u58 58),(R u13 Z2310 13),(R u13 Z2310 13)⟩,Z3357⟩,⟨⟨(R Z612 u75 75),Z5267,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u96 Z1645 96),(R (R (R Z6382 u18 18) u54 54) u118 118),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2471 48),Z7225,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3649⟩,⟨⟨Z967,Z5526,Z967,Z967⟩,⟨(R u98 Z1957 98),Z6648,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2838,Z7597,Z2838,Z2838⟩,Z4743⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4999,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1238 96),Z5816,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u98 Z2177 98),Z6888,(R u98 Z2177 98),(R u98 Z2177 98)⟩,(R (R Z3184 u54 54) u58 58)⟩,⟨⟨Z403,Z5184,Z403,Z403⟩,⟨(R (R Z1515 u77 77) u89 89),Z6086,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R Z2345 u77 77),(R Z7091 u18 18),(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3428⟩,⟨⟨(R u13 (R Z643 u9 9) 13),Z5299,(R u13 (R Z643 u9 9) 13),(R u13 (R Z643 u9 9) 13)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z6436,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 Z2511 113),(R (R Z7285 u54 54) u118 118),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3706⟩,⟨⟨(R u52 Z998 52),Z5580,(R u52 Z998 52),(R u52 Z998 52)⟩,⟨Z2007,Z6713,Z2007,Z2007⟩,⟨Z2988,(R Z7704 u89 89),Z2988,Z2988⟩,Z4780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4820,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1021,Z5624,Z1021,Z1021⟩,⟨Z2015,Z6723,Z2015,Z2015⟩,⟨(R Z2997 u114 114),(R Z7711 u89 89),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R u85 (R u65 Z239 65) 85),Z5015,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨Z1255,Z5827,Z1255,Z1255⟩,⟨Z2189,(R Z6906 u89 89),Z2189,Z2189⟩,Z3211⟩,⟨⟨Z459,Z5193,Z459,Z459⟩,⟨(R u32 Z1530 32),Z6102,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2351 48),Z7099,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3437⟩,⟨⟨(R u13 Z679 13),Z5304,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6446,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2613 113),(R Z7493 u18 18),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4900,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 Z1084 85),Z5686,(R u85 Z1084 85),(R u85 Z1084 85)⟩,⟨(R u48 Z2044 48),Z6746,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3042,(R (R Z7777 u54 54) u118 118),Z3042,Z3042⟩⟩,⟨⟨Z287,Z5063,Z287,Z287⟩,⟨(R Z1356 u89 89),Z5869,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R Z2237 u75 75),(R (R Z6956 u18 18) u58 58),(R Z2237 u75 75),(R Z2237 u75 75)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z491,Z5227,Z491,Z491⟩,⟨Z1572,Z6156,Z1572,Z1572⟩,⟨(R u112 Z2389 112),(R Z7149 u58 58),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3527⟩,⟨⟨(R u11 Z743 11),Z5362,(R u11 Z743 11),(R u11 Z743 11)⟩,⟨(R Z1817 u97 97),Z6572,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2718 113),(R Z7532 u18 18),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3856⟩⟩,⟨⟨⟨Z155,Z4928,Z155,Z155⟩,⟨(R Z1147 u118 118),Z5720,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6799 u18 18),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z3104 u116 116),(R Z7815 u58 58),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z320,Z5107,Z320,Z320⟩,⟨(R u32 Z1414 32),(R Z5988 u89 89),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2275 112),(R Z7006 u58 58),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3326⟩,⟨⟨(R u11 Z529 11),Z5256,(R u11 Z529 11),(R u11 Z529 11)⟩,⟨(R u96 Z1604 96),Z6208,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2433 112),(R Z7207 u18 18),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3613⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5407,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1912,Z6614,Z1912,Z1912⟩,⟨Z2823,(R (R (R (R Z7558 u18 18) u54 54) u58 58) u118 118),Z2823,Z2823⟩,Z3878⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4968,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1199,Z5764,Z1199,Z1199⟩,⟨(R Z2159 u58 58),Z6848,(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3150⟩,⟨⟨Z359,Z5146,Z359,Z359⟩,⟨(R u96 Z1456 96),(R Z6046 u18 18),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u13 Z2315 13),Z7046,(R u13 Z2315 13),(R u13 Z2315 13)⟩,Z3388⟩,⟨⟨(R u13 Z620 13),Z5274,(R u13 Z620 13),(R u13 Z620 13)⟩,⟨(R u96 Z1650 96),(R Z6397 u18 18),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2476 112),(R (R Z7245 u58 58) u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3668⟩,⟨⟨Z972,Z5541,Z972,Z972⟩,⟨Z1980,(R (R Z6686 u54 54) u118 118),Z1980,Z1980⟩,⟨(R u113 Z2921 113),Z7608,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4839,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1037 u116 116),Z5659,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z2019,(R Z6728 u58 58),Z2019,Z2019⟩,⟨Z3006,(R Z7717 u89 89),Z3006,Z3006⟩⟩,⟨⟨Z260,Z5030,Z260,Z260⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5832,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u11 Z2204 11),(R (R Z6912 u54 54) u118 118),(R u11 Z2204 11),(R u11 Z2204 11)⟩,Z3236⟩,⟨⟨Z474,Z5197,Z474,Z474⟩,⟨(R u32 Z1534 32),Z6118,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2361 48),(R Z7119 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3446⟩,⟨⟨Z715,Z5311,Z715,Z715⟩,⟨Z1796,(R Z6504 u89 89),Z1796,Z1796⟩,⟨(R u113 Z2617 113),(R (R Z7498 u18 18) u58 58),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4910,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 (R Z1093 u81 81) 85),Z5695,(R u85 (R Z1093 u81 81) 85),(R u85 (R Z1093 u81 81) 85)⟩,⟨(R u112 Z2058 112),(R Z6753 u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3046,(R (R Z7787 u54 54) u118 118),Z3046,Z3046⟩⟩,⟨⟨(R Z295 u66 66),Z5067,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u11 Z1376 11),Z5883,(R u11 Z1376 11),(R u11 Z1376 11)⟩,⟨(R Z2241 u75 75),(R (R Z6966 u54 54) u118 118),(R Z2241 u75 75),(R Z2241 u75 75)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z498,Z5234,Z498,Z498⟩,⟨(R u32 Z1576 32),Z6164,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2403 48),(R Z7155 u58 58),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3533⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z5369,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨(R u98 Z1846 98),(R (R Z6584 u54 54) u118 118),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 (R u85 Z2725 85) 113),(R Z7538 u18 18),(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩,Z3861⟩⟩,⟨⟨⟨Z159,Z4932,Z159,Z159⟩,⟨Z1173,Z5733,Z1173,Z1173⟩,⟨Z2113,(R Z6804 u18 18),Z2113,Z2113⟩,⟨Z3115,Z7828,Z3115,Z3115⟩⟩,⟨⟨Z333,Z5127,Z333,Z333⟩,⟨(R u32 Z1425 32),(R (R Z6010 u54 54) u118 118),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2285 112),Z7020,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3333⟩,⟨⟨(R u11 (R Z536 u9 9) 11),Z5260,(R u11 (R Z536 u9 9) 11),(R u11 (R Z536 u9 9) 11)⟩,⟨(R u96 Z1608 96),(R Z6224 u58 58),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2437 112),(R (R Z7212 u18 18) u58 58),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3617⟩,⟨⟨Z936,Z5416,Z936,Z936⟩,⟨(R Z1922 u97 97),Z6624,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2831,(R Z7562 u18 18),Z2831,Z2831⟩,Z3882⟩⟩,⟨⟨⟨Z194,Z4974,Z194,Z194⟩,⟨(R u32 Z1218 32),Z5780,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2165,(R (R (R Z6875 u54 54) u58 58) u118 118),Z2165,Z2165⟩,Z3154⟩,⟨⟨Z379,Z5164,Z379,Z379⟩,⟨(R u13 Z1472 13),(R Z6060 u89 89),(R u13 Z1472 13),(R u13 Z1472 13)⟩,⟨Z2332,Z7052,Z2332,Z2332⟩,Z3397⟩,⟨⟨(R u13 Z628 13),Z5284,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R u96 Z1654 96),Z6416,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2480 112),(R (R Z7260 u54 54) u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3677⟩,⟨⟨(R Z983 u81 81),Z5560,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1991,Z6696,Z1991,Z1991⟩,⟨(R u113 Z2933 113),(R (R Z7625 u54 54) u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4772⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4854,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1041 u116 116),Z5666,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z2023,(R Z6734 u18 18),Z2023,Z2023⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R (R Z7726 u54 54) u89 89) u118 118),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z265,Z5043,Z265,Z265⟩,⟨(R (R Z1333 u18 18) u58 58),Z5855,(R (R Z1333 u18 18) u58 58),(R (R Z1333 u18 18) u58 58)⟩,⟨Z2217,Z6916,Z2217,Z2217⟩,Z3251⟩,⟨⟨Z478,Z5201,Z478,Z478⟩,⟨(R u96 Z1548 96),Z6134,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2375 112),(R Z7124 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3454⟩,⟨⟨(R Z721 u77 77),Z5336,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1800,(R (R (R Z6516 u54 54) u89 89) u118 118),Z1800,Z1800⟩,⟨(R u52 (R u50 Z2641 50) 52),(R (R Z7514 u18 18) u89 89),(R u52 (R u50 Z2641 50) 52),(R u52 (R u50 Z2641 50) 52)⟩,Z3822⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4916,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1121 u18 18) u54 54),Z5702,(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,⟨(R u112 Z2067 112),Z6760,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3050,Z7796,Z3050,Z3050⟩⟩,⟨⟨Z300,Z5071,Z300,Z300⟩,⟨Z1404,Z5951,Z1404,Z1404⟩,⟨(R u48 Z2249 48),Z6970,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3318⟩,⟨⟨(R Z507 u66 66),Z5247,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u32 Z1580 32),(R Z6179 u18 18),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2408 48),(R (R Z7165 u54 54) u118 118),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3555⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5379,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1869 u116 116),(R Z6592 u58 58),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2796,(R (R Z7543 u18 18) u58 58),Z2796,Z2796⟩,Z3868⟩⟩,⟨⟨⟨Z173,Z4936,Z173,Z173⟩,⟨(R u85 Z1186 85),Z5743,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2128,(R (R Z6813 u54 54) u118 118),Z2128,Z2128⟩,⟨Z3133,(R (R (R Z7846 u54 54) u58 58) u118 118),Z3133,Z3133⟩⟩,⟨⟨Z347,Z5137,Z347,Z347⟩,⟨(R u32 Z1432 32),(R Z6018 u58 58),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u13 Z2302 13),(R (R Z7030 u54 54) u118 118),(R u13 Z2302 13),(R u13 Z2302 13)⟩,Z3341⟩,⟨⟨(R u11 Z573 11),Z5264,(R u11 Z573 11),(R u11 Z573 11)⟩,⟨(R u32 Z1642 32),(R Z6366 u18 18),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2463 48),Z7218,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3644⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z5483,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R (R Z1950 u34 34) u54 54),Z6640,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨Z2835,(R Z7566 u18 18),Z2835,Z2835⟩,Z4737⟩⟩,⟨⟨⟨(R u13 (R u1 Z205 1) 13),Z4994,(R u13 (R u1 Z205 1) 13),(R u13 (R u1 Z205 1) 13)⟩,⟨(R u96 Z1232 96),Z5791,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u98 Z2171 98),Z6883,(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3158⟩,⟨⟨Z386,Z5181,Z386,Z386⟩,⟨(R Z1488 u21 21),Z6076,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2342,(R Z7087 u18 18),Z2342,Z2342⟩,Z3420⟩,⟨⟨(R u13 Z638 13),Z5291,(R u13 Z638 13),(R u13 Z638 13)⟩,⟨(R u96 Z1658 96),Z6424,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2484 112),Z7276,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3701⟩,⟨⟨(R Z988 u81 81),Z5573,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z2002,(R Z6708 u58 58),Z2002,Z2002⟩,⟨Z2979,(R Z7698 u89 89),Z2979,Z2979⟩,Z4776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4878,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 Z1076 85),Z5679,(R u85 Z1076 85),(R u85 Z1076 85)⟩,⟨Z2027,Z6741,Z2027,Z2027⟩,⟨Z3033,Z7769,Z3033,Z3033⟩⟩,⟨⟨Z272,Z5059,Z272,Z272⟩,⟨Z1351,Z5861,Z1351,Z1351⟩,⟨Z2227,(R Z6951 u18 18),Z2227,Z2227⟩,Z3260⟩,⟨⟨(R Z484 u9 9),Z5212,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u96 Z1558 96),Z6142,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2385 112),(R (R Z7140 u54 54) u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3501⟩,⟨⟨(R u13 (R u11 Z736 11) 13),Z5355,(R u13 (R u11 Z736 11) 13),(R u13 (R u11 Z736 11) 13)⟩,⟨(R Z1812 u97 97),(R Z6526 u89 89),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u52 Z2645 52),(R (R (R Z7519 u18 18) u58 58) u89 89),(R u52 Z2645 52),(R u52 Z2645 52)⟩,Z3830⟩⟩,⟨⟨⟨Z146,Z4924,Z146,Z146⟩,⟨(R u85 Z1127 85),Z5707,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u112 Z2074 112),(R Z6793 u18 18),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3081,Z7802,Z3081,Z3081⟩⟩,⟨⟨Z310,Z5083,Z310,Z310⟩,⟨(R (R Z1410 u75 75) u89 89),Z5962,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R u48 Z2261 48),(R Z6988 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3322⟩,⟨⟨(R u11 Z517 11),Z5252,(R u11 Z517 11),(R u11 Z517 11)⟩,⟨(R u96 Z1600 96),(R Z6192 u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2429 112),Z7172,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3561⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5393,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1897 u33 33) u53 53),Z6600,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z7549 u18 18) u58 58),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3874⟩⟩,⟨⟨⟨Z177,Z4944,Z177,Z177⟩,⟨(R u85 Z1190 85),Z5747,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R Z2134 u97 97),(R Z6832 u89 89),(R Z2134 u97 97),(R Z2134 u97 97)⟩,Z3143⟩,⟨⟨Z351,Z5142,Z351,Z351⟩,⟨(R u96 Z1446 96),Z6032,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u13 Z2311 13),(R Z7035 u58 58),(R u13 Z2311 13),(R u13 Z2311 13)⟩,Z3375⟩,⟨⟨(R Z613 u75 75),Z5268,(R Z613 u75 75),(R Z613 u75 75)⟩,⟨(R u96 Z1646 96),(R (R (R Z6384 u18 18) u54 54) u118 118),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2472 112),Z7226,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3651⟩,⟨⟨Z968,Z5529,Z968,Z968⟩,⟨(R u98 Z1963 98),Z6652,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2839,(R (R Z7600 u54 54) u118 118),Z2839,Z2839⟩,Z4745⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z5001,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨(R u96 Z1241 96),Z5823,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u98 Z2179 98),Z6893,(R u98 Z2179 98),(R u98 Z2179 98)⟩,Z3190⟩,⟨⟨Z404,Z5185,Z404,Z404⟩,⟨(R u32 Z1520 32),Z6088,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2346 u77 77),(R (R Z7092 u18 18) u58 58),(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3430⟩,⟨⟨(R u13 (R Z644 u9 9) 13),Z5300,(R u13 (R Z644 u9 9) 13),(R u13 (R Z644 u9 9) 13)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R Z6438 u58 58),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 Z2512 113),(R (R Z7286 u54 54) u118 118),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3708⟩,⟨⟨(R u52 Z999 52),Z5581,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z2009,(R Z6717 u18 18),Z2009,Z2009⟩,⟨Z2991,(R Z7705 u89 89),Z2991,Z2991⟩,Z4787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z4821,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z1027,Z5649,Z1027,Z1027⟩,⟨Z2016,Z6724,Z2016,Z2016⟩,⟨(R Z2998 u114 114),(R (R (R Z7713 u54 54) u89 89) u118 118),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z247,Z5017,Z247,Z247⟩,⟨(R (R Z1275 u9 9) u17 17),Z5828,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u11 Z2193 11),Z6908,(R u11 Z2193 11),(R u11 Z2193 11)⟩,Z3222⟩,⟨⟨Z471,Z5194,Z471,Z471⟩,⟨(R u32 Z1531 32),Z6104,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2352 48),(R (R Z7102 u54 54) u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3441⟩,⟨⟨(R u13 Z680 13),Z5305,(R u13 Z680 13),(R u13 Z680 13)⟩,⟨(R (R Z1788 u33 33) u51 51),Z6448,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u113 Z2614 113),(R Z7494 u18 18),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z4904,(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,⟨(R u85 (R Z1089 u81 81) 85),Z5692,(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,⟨(R u48 Z2045 48),Z6747,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3043,Z7778,Z3043,Z3043⟩⟩,⟨⟨Z289,Z5064,Z289,Z289⟩,⟨Z1360,Z5870,Z1360,Z1360⟩,⟨(R Z2238 u75 75),(R Z6957 u18 18),(R Z2238 u75 75),(R Z2238 u75 75)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z492,Z5229,Z492,Z492⟩,⟨(R u32 Z1573 32),(R Z6158 u58 58),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2390 112),Z7151,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3528⟩,⟨⟨Z770,Z5363,Z770,Z770⟩,⟨Z1818,Z6574,Z1818,Z1818⟩,⟨(R u113 Z2719 113),(R (R (R Z7534 u18 18) u54 54) u118 118),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3857⟩⟩,⟨⟨⟨Z156,Z4929,Z156,Z156⟩,⟨Z1148,Z5727,Z1148,Z1148⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z6801 u18 18) u54 54) u118 118),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3105,(R (R Z7823 u54 54) u118 118),Z3105,Z3105⟩⟩,⟨⟨Z322,Z5114,Z322,Z322⟩,⟨(R u32 Z1419 32),Z5994,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2279 112),(R (R Z7011 u54 54) u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3327⟩,⟨⟨(R u11 Z531 11),Z5257,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨(R u96 Z1605 96),(R (R Z6214 u54 54) u118 118),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2434 112),(R Z7208 u18 18),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3614⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5413,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R Z1918 u97 97),Z6616,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2827,(R (R (R Z7559 u18 18) u54 54) u118 118),Z2827,Z2827⟩,Z3879⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4969,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u32 Z1203 32),Z5765,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z2161 u34 34) u58 58),(R (R Z6851 u54 54) u118 118),(R (R Z2161 u34 34) u58 58),(R (R Z2161 u34 34) u58 58)⟩,Z3151⟩,⟨⟨Z360,Z5147,Z360,Z360⟩,⟨(R u96 Z1457 96),(R Z6048 u18 18),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2326,(R (R Z7048 u54 54) u118 118),Z2326,Z2326⟩,Z3393⟩,⟨⟨(R u13 Z621 13),Z5275,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u96 Z1651 96),(R Z6406 u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2477 112),(R Z7246 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3670⟩,⟨⟨Z979,Z5545,Z979,Z979⟩,⟨Z1988,(R (R Z6688 u54 54) u118 118),Z1988,Z1988⟩,⟨(R u113 Z2924 113),(R (R Z7613 u54 54) u118 118),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4763⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4843,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R Z1038 u116 116),Z5660,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z2020,Z6729,Z2020,Z2020⟩,⟨Z3009,(R (R (R Z7723 u54 54) u89 89) u118 118),Z3009,Z3009⟩⟩,⟨⟨Z261,Z5031,Z261,Z261⟩,⟨Z1307,Z5834,Z1307,Z1307⟩,⟨(R u11 Z2205 11),Z6913,(R u11 Z2205 11),(R u11 Z2205 11)⟩,Z3248⟩,⟨⟨Z475,Z5198,Z475,Z475⟩,⟨(R u32 Z1535 32),Z6120,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2362 48),(R Z7120 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3447⟩,⟨⟨(R Z718 u77 77),Z5330,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨Z1797,(R Z6506 u89 89),Z1797,Z1797⟩,⟨(R Z2626 u116 116),(R Z7499 u18 18),(R Z2626 u116 116),(R Z2626 u116 116)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4911,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 (R Z1094 u81 81) 85),Z5696,(R u85 (R Z1094 u81 81) 85),(R u85 (R Z1094 u81 81) 85)⟩,⟨(R u112 Z2061 112),Z6755,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3047,(R (R (R Z7788 u54 54) u58 58) u118 118),Z3047,Z3047⟩⟩,⟨⟨(R Z296 u66 66),Z5068,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u11 Z1379 11),Z5887,(R u11 Z1379 11),(R u11 Z1379 11)⟩,⟨Z2242,Z6967,Z2242,Z2242⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z501,Z5236,Z501,Z501⟩,⟨(R u32 Z1577 32),Z6168,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2404 48),Z7156,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3536⟩,⟨⟨(R Z774 u77 77),Z5370,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u98 Z1848 98),Z6586,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 (R u85 Z2726 85) 113),(R Z7539 u18 18),(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩,Z3863⟩⟩,⟨⟨⟨Z161,Z4933,Z161,Z161⟩,⟨(R u85 Z1177 85),Z5738,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2115,(R Z6805 u18 18),Z2115,Z2115⟩,⟨Z3121,Z7832,Z3121,Z3121⟩⟩,⟨⟨Z334,Z5132,Z334,Z334⟩,⟨(R u32 Z1426 32),(R (R Z6012 u54 54) u118 118),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2286 112),(R (R Z7027 u54 54) u118 118),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3335⟩,⟨⟨(R u11 (R Z538 u9 9) 11),Z5261,(R u11 (R Z538 u9 9) 11),(R u11 (R Z538 u9 9) 11)⟩,⟨Z1624,Z6226,Z1624,Z1624⟩,⟨(R u48 Z2457 48),(R Z7213 u18 18),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3618⟩,⟨⟨Z941,Z5453,Z941,Z941⟩,⟨(R Z1923 u97 97),Z6628,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2832,(R Z7563 u18 18),Z2832,Z2832⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4978,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1219 32),Z5784,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u98 Z2167 98),(R (R Z6876 u54 54) u118 118),(R u98 Z2167 98),(R u98 Z2167 98)⟩,Z3155⟩,⟨⟨Z380,Z5167,Z380,Z380⟩,⟨(R u13 Z1476 13),Z6066,(R u13 Z1476 13),(R u13 Z1476 13)⟩,⟨Z2333,(R Z7082 u18 18),Z2333,Z2333⟩,Z3399⟩,⟨⟨(R u13 Z632 13),Z5286,(R u13 Z632 13),(R u13 Z632 13)⟩,⟨(R u96 Z1655 96),Z6418,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2481 112),(R (R Z7267 u54 54) u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3680⟩,⟨⟨(R Z984 u81 81),Z5561,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1993,Z6700,Z1993,Z1993⟩,⟨(R u113 Z2936 113),(R (R Z7626 u54 54) u118 118),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4773⟩⟩⟩,⟨⟨⟨⟨Z88,Z4865,Z88,Z88⟩,⟨(R u85 Z1070 85),Z5668,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z2024,Z6735,Z2024,Z2024⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7729 u89 89),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z267,Z5046,Z267,Z267⟩,⟨Z1347,Z5856,Z1347,Z1347⟩,⟨Z2218,(R Z6946 u18 18),Z2218,Z2218⟩,Z3253⟩,⟨⟨Z479,Z5202,Z479,Z479⟩,⟨(R u96 Z1549 96),Z6136,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2376 112),(R (R Z7125 u58 58) u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3455⟩,⟨⟨Z723,Z5337,Z723,Z723⟩,⟨Z1801,(R Z6520 u89 89),Z1801,Z1801⟩,⟨(R u52 (R u50 Z2642 50) 52),(R (R Z7515 u18 18) u89 89),(R u52 (R u50 Z2642 50) 52),(R u52 (R u50 Z2642 50) 52)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4921,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1122 85),Z5703,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u112 Z2070 112),(R Z6761 u58 58),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3051,(R (R Z7798 u54 54) u118 118),Z3051,Z3051⟩⟩,⟨⟨Z303,Z5072,Z303,Z303⟩,⟨(R (R Z1407 u75 75) u89 89),Z5954,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u48 Z2254 48),(R Z6984 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3319⟩,⟨⟨(R Z509 u66 66),Z5248,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u32 Z1581 32),(R Z6180 u18 18),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2410 48),(R Z7167 u58 58),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3557⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5381,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1871,Z6594,Z1871,Z1871⟩,⟨Z2797,(R Z7544 u18 18),Z2797,Z2797⟩,Z3870⟩⟩,⟨⟨⟨Z174,Z4938,Z174,Z174⟩,⟨(R u85 Z1187 85),Z5744,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R Z2130 u97 97),Z6814,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3134,(R (R (R Z7847 u54 54) u58 58) u118 118),Z3134,Z3134⟩⟩,⟨⟨Z348,Z5138,Z348,Z348⟩,⟨(R u96 Z1440 96),Z6022,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u13 Z2305 13),(R Z7031 u58 58),(R u13 Z2305 13),(R u13 Z2305 13)⟩,Z3352⟩,⟨⟨Z591,Z5265,Z591,Z591⟩,⟨(R u96 Z1643 96),(R Z6370 u18 18),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2466 48),(R (R Z7222 u54 54) u118 118),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3645⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z5505,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R u98 Z1951 98),(R Z6644 u58 58),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2836,(R Z7579 u89 89),Z2836,Z2836⟩,Z4739⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4997,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1235 96),Z5813,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2172,Z6884,Z2172,Z2172⟩,(R Z3181 u58 58)⟩,⟨⟨Z400,Z5182,Z400,Z400⟩,⟨(R u85 Z1501 85),(R (R Z6082 u54 54) u118 118),(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R Z2343 u77 77),(R Z7088 u18 18),(R Z2343 u77 77),(R Z2343 u77 77)⟩,Z3424⟩,⟨⟨(R u13 (R Z639 u9 9) 13),Z5293,(R u13 (R Z639 u9 9) 13),(R u13 (R Z639 u9 9) 13)⟩,⟨(R u98 Z1749 98),(R (R Z6430 u54 54) u118 118),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2485 112),(R (R Z7283 u54 54) u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3703⟩,⟨⟨Z989,Z5574,Z989,Z989⟩,⟨Z2004,Z6710,Z2004,Z2004⟩,⟨Z2984,(R (R (R Z7700 u54 54) u89 89) u118 118),Z2984,Z2984⟩,Z4778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4882,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1077 85),Z5681,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z2028,(R (R Z6743 u54 54) u118 118),Z2028,Z2028⟩,⟨Z3035,(R (R Z7771 u54 54) u118 118),Z3035,Z3035⟩⟩,⟨⟨Z281,Z5060,Z281,Z281⟩,⟨Z1353,Z5863,Z1353,Z1353⟩,⟨Z2229,(R Z6952 u18 18),Z2229,Z2229⟩,Z3261⟩,⟨⟨Z486,Z5216,Z486,Z486⟩,⟨(R u96 Z1559 96),Z6144,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2386 112),(R Z7142 u58 58),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3503⟩,⟨⟨(R u13 (R u11 Z737 11) 13),Z5357,(R u13 (R u11 Z737 11) 13),(R u13 (R u11 Z737 11) 13)⟩,⟨(R Z1813 u97 97),(R Z6528 u89 89),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u52 Z2646 52),(R (R Z7520 u18 18) u89 89),(R u52 Z2646 52),(R u52 Z2646 52)⟩,Z3852⟩⟩,⟨⟨⟨Z152,Z4925,Z152,Z152⟩,⟨(R u85 Z1129 85),Z5712,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2083,(R (R Z6795 u18 18) u89 89),Z2083,Z2083⟩,⟨Z3082,(R (R Z7808 u54 54) u118 118),Z3082,Z3082⟩⟩,⟨⟨Z314,Z5087,Z314,Z314⟩,⟨(R Z1411 u75 75),(R Z5974 u18 18),(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u112 Z2269 112),(R (R Z6989 u58 58) u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3323⟩,⟨⟨(R u11 Z518 11),Z5253,(R u11 Z518 11),(R u11 Z518 11)⟩,⟨(R u96 Z1601 96),Z6198,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2430 112),(R Z7202 u18 18),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3564⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5394,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1899,Z6602,Z1899,Z1899⟩,⟨Z2818,(R Z7550 u18 18),Z2818,Z2818⟩,Z3875⟩⟩,⟨⟨⟨Z186,Z4946,Z186,Z186⟩,⟨Z1191,Z5749,Z1191,Z1191⟩,⟨(R Z2135 u97 97),(R (R (R Z6834 u54 54) u89 89) u118 118),(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z3144⟩,⟨⟨Z352,Z5143,Z352,Z352⟩,⟨(R u96 Z1450 96),Z6034,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2312,(R Z7039 u18 18),Z2312,Z2312⟩,Z3376⟩,⟨⟨(R Z614 u75 75),Z5270,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1647 96),(R Z6388 u18 18),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2473 112),(R Z7241 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3663⟩,⟨⟨Z969,Z5531,Z969,Z969⟩,⟨(R u98 Z1968 98),(R (R Z6676 u54 54) u118 118),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R Z2864 u54 54),Z7601,(R Z2864 u54 54),(R Z2864 u54 54)⟩,Z4747⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5004,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1242 96),Z5824,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u98 Z2180 98),(R (R Z6896 u54 54) u118 118),(R u98 Z2180 98),(R u98 Z2180 98)⟩,Z3207⟩,⟨⟨Z405,Z5186,Z405,Z405⟩,⟨(R u32 Z1521 32),(R Z6090 u58 58),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2347 u77 77),(R Z7093 u18 18),(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3432⟩,⟨⟨Z671,Z5301,Z671,Z671⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R Z6440 u58 58),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 Z2515 113),(R Z7291 u58 58),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3710⟩,⟨⟨Z1016,Z5583,Z1016,Z1016⟩,⟨Z2010,Z6718,Z2010,Z2010⟩,⟨(R Z2993 u114 114),(R (R (R Z7707 u54 54) u89 89) u118 118),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4793⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29308 ok29308)
