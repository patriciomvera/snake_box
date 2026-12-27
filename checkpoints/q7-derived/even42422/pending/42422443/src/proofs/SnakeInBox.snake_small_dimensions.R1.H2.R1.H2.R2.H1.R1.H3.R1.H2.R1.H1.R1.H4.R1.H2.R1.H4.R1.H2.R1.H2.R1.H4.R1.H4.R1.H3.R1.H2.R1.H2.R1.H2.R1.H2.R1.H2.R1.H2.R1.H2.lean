import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s25824 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506559) (lf 972880879511273532) (lf 57349)) (node (lf 8633913991695816810658) (lf 1135001672419213336) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 48934106488855) (lf 9298113889528636407886) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 1099000918181838922) (lf 7986667575) (lf 7986667575))) (node (node (lf 1171595) (lf 1135014318951071772) (lf 1099008059235991644) (lf 1171595)) (node (lf 16443138197) (lf 8855364982673246896156) (lf 16443138197) (lf 16443138197)) (node (lf 778319) (lf 882786897200971796) (lf 778319) (lf 778319)) (node (lf 2056383) (lf 74772964999176) (lf 2056383) (lf 2056383))) (node (node (lf 10182981046450943836164) (lf 138546787147840) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1728707) (lf 8265105209906579554348) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 882810541465698342) (lf 7047274535) (lf 7047274535)) (node (lf 3326247) (lf 8560262109091584475156) (lf 3326247) (lf 3326247))) (node (node (lf 1269911) (lf 8264916043329066860560) (lf 1269911) (lf 1269911)) (node (lf 1513271053890756686) (lf 138550948364346) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16175194347) (lf 1062954528037240892) (lf 16175194347) (lf 16175194347)) (node (lf 3359063) (lf 1062968266563715108) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597575) (lf 13087408144) (lf 107758314192964) (lf 1597575)) (node (lf 12684992683) (lf 14362001432) (lf 12684992683) (lf 12684992683)) (node (lf 48934106603545) (lf 8855419057754612645974) (lf 48934106603545) (lf 48934106603545)) (node (lf 8255266907) (lf 1004421478253002834) (lf 8255266907) (lf 8255266907))) (node (node (lf 1286277) (lf 1008913530458210348) (lf 1286277) (lf 1286277)) (node (lf 94905178124558541550665754) (lf 783720897457799212) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140752589668512) (lf 1062972117538930708) (lf 140752589668512) (lf 140752589668512)) (node (lf 8657969217) (lf 7969903241739952013320) (lf 8657969217) (lf 8657969217))) (node (node (lf 13745439023113) (lf 963883583041880142) (lf 13745439023113) (lf 13745439023113)) (node (lf 98531217821735768159698950) (lf 7822257252446690033710) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642341) (lf 1098983323579875366) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424567) (lf 882798990016725028) (lf 3424567) (lf 3424567))) (node (node (lf 4362346521) (lf 1134986279256506384) (lf 4362346521) (lf 4362346521)) (node (lf 120410819158163) (lf 963883575726948416) (lf 120410819158163) (lf 120410819158163)) (node (lf 8657969261) (lf 972885278027612228) (lf 8657969261) (lf 8657969261)) (node (lf 3408225) (lf 1062940778772955174) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221568645) (lf 1335320) (lf 7969903275824812474438) (lf 13221568645)) (node (lf 1071961176664260774) (lf 774704902110019612) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51133398278219) (lf 127558314950719) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366077) (lf 1062968266563772504) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 13892706443) (lf 1597494) (lf 13892706443) (lf 13892706443)) (node (lf 68723570860061) (lf 94566053494828) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925351) (lf 108858027065380) (lf 1925351) (lf 1925351)) (node (lf 3260681) (lf 882786895388770324) (lf 3260681) (lf 3260681))) (node (node (lf 12550627475) (lf 123158389522528) (lf 12550627475) (lf 12550627475)) (node (lf 15772278987) (lf 138550143057966) (lf 15772278987) (lf 15772278987)) (node (lf 16040943787) (lf 1044928579018416170) (lf 16040943787) (lf 16040943787)) (node (lf 3178821) (lf 909830483788398628) (lf 3178821) (lf 3178821))) (node (node (lf 1315075282931302404) (lf 138548129792016) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 51132995624981) (lf 131949449314368) (lf 51132995624981) (lf 51132995624981)) (node (lf 7852679219) (lf 1004413780866187334) (lf 7852679219) (lf 7852679219)) (node (lf 3178861) (lf 909820589391822890) (lf 3178861) (lf 3178861)))) (node (node (node (lf 13355835527) (lf 107212853133340) (lf 118753430536272) (lf 13355835527)) (node (lf 1369155862459154448) (lf 102265050841116) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 53332555817045) (lf 122604674056200) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153060609204256956) (lf 1099008059235991647) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 10134659219) (lf 1135014320964337722) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 116559775957036) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 14966030372) (lf 7315693637) (lf 7315693637)) (node (lf 3490077) (lf 882786896999645204) (lf 3490077) (lf 3490077))) (node (node (lf 10537361557) (lf 702640711002193936) (lf 10537361557) (lf 10537361557)) (node (lf 100949364644900102929465414) (lf 524342) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104396091621) (lf 1098976173398679602) (lf 139104396091621) (lf 139104396091621)) (node (lf 3342667) (lf 972886377069330468) (lf 3342667) (lf 3342667))) (node (node (lf 15637733513) (lf 1134986279257047056) (lf 15637733513) (lf 15637733513)) (node (lf 119311307530389) (lf 119861129461846) (lf 119311307530389) (lf 119311307530389)) (node (lf 68727597867109) (lf 111057050402890) (lf 68727597867109) (lf 68727597867109)) (node (lf 3342709) (lf 7305793462074738245692) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 548869) (lf 107212047581200) (lf 1098981670956695612) (lf 548869)) (node (lf 1417261) (lf 1008901980485435416) (lf 1417261) (lf 1417261)) (node (lf 119311441748167) (lf 9298122896727891165262) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528440393833) (lf 122610042732624) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 11476787339) (lf 107213926875180) (lf 11476787339) (lf 11476787339)) (node (lf 16443220117) (lf 9298113862040845713436) (lf 16443220117) (lf 16443220117)) (node (lf 1827023) (lf 81370236452884) (lf 1827023) (lf 1827023)) (node (lf 1958111) (lf 9002758780282980319240) (lf 1958111) (lf 1958111))) (node (node (lf 10537312389) (lf 14362894422) (lf 10537312389) (lf 10537312389)) (node (lf 1459221259480481796) (lf 8855419034664868462636) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040927463) (lf 909832139229970470) (lf 16040927463) (lf 16040927463)) (node (lf 3457325) (lf 1098959680724238356) (lf 3457325) (lf 3457325))) (node (node (lf 1237135) (lf 783705504295010320) (lf 1237135) (lf 1237135)) (node (lf 1728595) (lf 9298113878533520130106) (lf 1728595) (lf 1728595)) (node (lf 16040943823) (lf 891820491177246788) (lf 16040943823) (lf 16040943823)) (node (lf 3211609) (lf 134148203970596) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1335443) (lf 981891930814890000) (lf 945863680062013508) (lf 1335443)) (node (lf 129754989961386) (lf 983064) (lf 129754989961386) (lf 129754989961386)) (node (lf 66526963769429) (lf 9298167937122211463254) (lf 66526963769429) (lf 66526963769429)) (node (lf 16980599019) (lf 1044957723190165586) (lf 16980599019) (lf 16980599019))) (node (node (lf 1171471) (lf 95668450885678) (lf 1171471) (lf 1171471)) (node (lf 138001394393259) (lf 8264925065921484406828) (lf 138001394393259) (lf 138001394393259)) (node (lf 942181) (lf 105014500835364) (lf 942181) (lf 942181)) (node (lf 17248952545) (lf 972852292208951304) (lf 17248952545) (lf 17248952545))) (node (node (lf 10330573015638421454868) (lf 1135020368882270286) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1035945575865442498) (lf 954858784151830574) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1621361843598311524) (lf 882810541734133802) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3440955) (lf 93464662720548) (lf 3440955) (lf 3440955))) (node (node (lf 6510092321) (lf 954842291477413904) (lf 6510092321) (lf 6510092321)) (node (lf 8929206034056162730178) (lf 981901273039798336) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 111225898279995991999184976) (lf 122608700588100) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3514795) (lf 8707908129171172032550) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 116561319460888) (lf 8707908146763358076998) (lf 1105927)) (node (lf 4362461229) (lf 7895981168451274506268) (lf 4362461229) (lf 4362461229)) (node (lf 51133398212635) (lf 74773166325768) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792889672658288700) (lf 127550328922204) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1187857) (lf 119859854393398) (lf 1187857) (lf 1187857)) (node (lf 68723570745373) (lf 7822257251347178405932) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990891) (lf 122609103093796) (lf 1990891) (lf 1990891)) (node (lf 3195157) (lf 1062930883167944724) (lf 3195157) (lf 3195157))) (node (node (lf 14698373275) (lf 702640708586242064) (lf 14698373275) (lf 14698373275)) (node (lf 129207314800843) (lf 8855392014166615818286) (lf 129207314800843) (lf 129207314800843)) (node (lf 1941613) (lf 882810542271004722) (lf 1941613) (lf 1941613)) (node (lf 3293509) (lf 103360267517988) (lf 3293509) (lf 3293509))) (node (node (lf 10773348923200854310916) (lf 8043735258429244735504) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 51133264076869) (lf 117661569302606) (lf 51133264076869) (lf 51133264076869)) (node (lf 7718199347) (lf 945864779774967878) (lf 7718199347) (lf 7718199347)) (node (lf 3309933) (lf 1098971775352045610) (lf 3309933) (lf 3309933)))) (node (node (node (lf 7305658333200028598407) (lf 13087506460) (lf 1062977062656868432) (lf 7305658333200028598407)) (node (lf 11289668611578869858322) (lf 1008892084880932892) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 51133398294557) (lf 1062924286098661384) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007735) (lf 7748299118475156291592) (lf 1007735) (lf 1007735))) (node (node (lf 12013723795) (lf 116559171977280) (lf 12013723795) (lf 12013723795)) (node (lf 516143) (lf 11543707692) (lf 516143) (lf 516143)) (node (lf 6778560549) (lf 129749620351012) (lf 6778560549) (lf 6778560549)) (node (lf 3490079) (lf 9002902902068126203924) (lf 3490079) (lf 3490079))) (node (node (lf 270363) (lf 8264843985735028801552) (lf 270363) (lf 270363)) (node (lf 113813078204559) (lf 8053588022) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104396091565) (lf 1004411581171810364) (lf 139104396091565) (lf 139104396091565)) (node (lf 3178833) (lf 972888576092618788) (lf 3178833) (lf 3178833))) (node (node (lf 32438747504683) (lf 981870486713761816) (lf 32438747504683) (lf 32438747504683)) (node (lf 134704738771141) (lf 138552827412566) (lf 134704738771141) (lf 134704738771141)) (node (lf 13724936101522781798484) (lf 972888583004946506) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3449251) (lf 882808887232200764) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1106053) (lf 774698305241579536) (lf 9002983988851651575868) (lf 1106053)) (node (lf 33538124898341) (lf 1135009369000722456) (lf 33538124898341) (lf 33538124898341)) (node (lf 9076798002144061571270) (lf 8043744303011894837332) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13872496543863466164312) (lf 127550328922192) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 11611119755) (lf 11544059948) (lf 11611119755) (lf 11611119755)) (node (lf 11437512784544503578646) (lf 8265123215508996046876) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332555800609) (lf 972882532805312532) (lf 53332555800609) (lf 53332555800609)) (node (lf 8658067577) (lf 9002776794681489833992) (lf 8658067577) (lf 8658067577))) (node (node (lf 1237015) (lf 15033983072) (lf 1237015) (lf 1237015)) (node (lf 14295801989) (lf 9298167914032467279916) (lf 14295801989) (lf 14295801989)) (node (lf 16040911047) (lf 945860936248999974) (lf 16040911047) (lf 16040911047)) (node (lf 3326257) (lf 765703198936973348) (lf 3326257) (lf 3326257))) (node (node (lf 1826959) (lf 8855220860888101011472) (lf 1826959) (lf 1826959)) (node (lf 102157552558725185994768402) (lf 13825065024) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040714415) (lf 909834883244310596) (lf 16040714415) (lf 16040714415)) (node (lf 3490139) (lf 6936741474914936373286) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1409359877) (lf 1080971122617221136) (lf 8560262135479863541828) (lf 1409359877)) (node (lf 7449468967) (lf 1135023662652096536) (lf 7449468967) (lf 7449468967)) (node (lf 12691900407449987498068) (lf 9298239996915272777818) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16846315707) (lf 1098993765584724050) (lf 16846315707) (lf 16846315707))) (node (node (lf 5301739535) (lf 13087653934) (lf 5301739535) (lf 5301739535)) (node (lf 9224227824150619963546) (lf 837764092583657516) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 843811) (lf 105015306240036) (lf 843811) (lf 843811)) (node (lf 3219847) (lf 8707809033486695284744) (lf 3219847) (lf 3219847))) (node (node (lf 3959660571) (lf 116561319755860) (lf 3959660571) (lf 3959660571)) (node (lf 8486466157489704943750) (lf 1080959575597252654) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 1004413778987139114) (lf 1925227) (lf 1925227)) (node (lf 3350935) (lf 909824986230177828) (lf 3350935) (lf 3350935))) (node (node (lf 123156108116112) (lf 79172890787856) (lf 123156108116112) (lf 123156108116112)) (node (lf 8929206034056095482002) (lf 1135023662652096576) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153054011731837160) (lf 1062957277017636932) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3228003) (lf 7453331375972059414570) (lf 3228003) (lf 3228003)))) (node (node (node (lf 4764803079) (lf 123156241842200) (lf 1098989367538090058) (lf 4764803079)) (node (lf 7583834159) (lf 9297933718055750565916) (lf 7583834159) (lf 7583834159)) (node (lf 138003407855819) (lf 1004410478170505224) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224719085) (lf 134153237332060) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10035389081661512728584) (lf 13087752250) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 12685107357) (lf 11543248940) (lf 12685107357) (lf 12685107357)) (node (lf 1990819) (lf 115461539381284) (lf 1990819) (lf 1990819)) (node (lf 3375385) (lf 7231970434992514236436) (lf 3375385) (lf 3375385))) (node (node (lf 33537319477269) (lf 9663873040) (lf 33537319477269) (lf 33537319477269)) (node (lf 1941707) (lf 8265105211006091182126) (lf 1941707) (lf 1941707)) (node (lf 13429734148749317144620) (lf 97862910869554) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3227975) (lf 891820483057057828) (lf 3227975) (lf 3227975))) (node (node (lf 10847144912193109418018) (lf 8855401004873196158992) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 48933972254741) (lf 13825409102) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662515) (lf 122608834805830) (lf 16443662515) (lf 16443662515)) (node (lf 3457393) (lf 8707908131370195288106) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9731907719) (lf 963877533110681628) (lf 1062964968028864594) (lf 9731907719)) (node (lf 16308986035) (lf 117658213859356) (lf 16308986035) (lf 16308986035)) (node (lf 68725987057693) (lf 81370236092436) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105595) (lf 747672307484622856) (lf 2105595) (lf 2105595))) (node (node (lf 14161436819) (lf 119859854393408) (lf 14161436819) (lf 14161436819)) (node (lf 1597507) (lf 8265069181109560524844) (lf 1597507) (lf 1597507)) (node (lf 16443613413) (lf 134153237332004) (lf 16443613413) (lf 16443613413)) (node (lf 3227941) (lf 1044916484390387732) (lf 3227941) (lf 3227941))) (node (node (lf 778267) (lf 774698304369164304) (lf 778267) (lf 778267)) (node (lf 999912930287337614) (lf 16912449590) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 15906676909) (lf 122608163618876) (lf 15906676909) (lf 15906676909)) (node (lf 3293521) (lf 6174670884) (lf 3293521) (lf 3293521))) (node (node (lf 90068884532266470469812234) (lf 94561624227864) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1098997070630109380) (lf 138553095848026) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 139104664461525) (lf 122609103241290) (lf 139104664461525) (lf 139104664461525)) (node (lf 3219847) (lf 891816085681651772) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 837759150552727568) (lf 7969885260326791331908) (lf 1597573)) (node (lf 7315234853) (lf 8053587992) (lf 7315234853) (lf 7315234853)) (node (lf 9076798001593970114710) (lf 8855446078252865290324) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615723) (lf 129757338239056) (lf 8389615723) (lf 8389615723))) (node (node (lf 11611119761) (lf 981891932693938220) (lf 11611119761) (lf 11611119761)) (node (lf 67624059232307) (lf 9298167905236374257692) (lf 67624059232307) (lf 67624059232307)) (node (lf 106390194929471084095471648) (lf 122605479362580) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658034801) (lf 882780299929878536) (lf 8658034801) (lf 8658034801))) (node (node (lf 5838675991) (lf 1597560) (lf 5838675991) (lf 5838675991)) (node (lf 12027736550504854511682) (lf 11677384750) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15503777959) (lf 122606687322150) (lf 15503777959) (lf 15503777959)) (node (lf 3277107) (lf 91265639432228) (lf 3277107) (lf 3277107))) (node (node (lf 2214830097) (lf 79169132609552) (lf 2214830097) (lf 2214830097)) (node (lf 120410953392339) (lf 15033172032) (lf 120410953392339) (lf 120410953392339)) (node (lf 7584211049) (lf 122608700489796) (lf 7584211049) (lf 7584211049)) (node (lf 3277149) (lf 846767995585265702) (lf 3277149) (lf 3277149)))) (node (node (node (lf 4630683653) (lf 89620666875928) (lf 1098986069003305028) (lf 4630683653)) (node (lf 96218744414351) (lf 1135030259721961496) (lf 96218744414351) (lf 96218744414351)) (node (lf 123159866687700) (lf 122606687084582) (lf 123159866687700) (lf 123159866687700)) (node (lf 68727732084829) (lf 122610042765400) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 9731956871) (lf 1080971124630487086) (lf 9731956871) (lf 9731956871)) (node (lf 35738222026781) (lf 954857684640120876) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925349) (lf 107764957872164) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 747678904554389524) (lf 3350935) (lf 3350935))) (node (node (lf 10537361555) (lf 119859854639194) (lf 10537361555) (lf 10537361555)) (node (lf 12175328513094792527882) (lf 119858445107246) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7181262891) (lf 972882534281707562) (lf 7181262891) (lf 7181262891)) (node (lf 3473729) (lf 1062947375842476068) (lf 3473729) (lf 3473729))) (node (node (lf 417827) (lf 119856431841296) (lf 417827) (lf 417827)) (node (lf 64327403610195) (lf 1135024762163740736) (lf 64327403610195) (lf 64327403610195)) (node (lf 140753663525096) (lf 1098986069003329604) (lf 140753663525096) (lf 140753663525096)) (node (lf 3178857) (lf 8707709972986590625834) (lf 3178857) (lf 3178857)))) (node (node (node (lf 10134560903) (lf 774708756574732316) (lf 1098989367538188362) (lf 10134560903)) (node (lf 7583670289) (lf 8043564128240474112028) (lf 7583670289) (lf 7583670289)) (node (lf 999919527894007962) (lf 909801897895477256) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 9445872513900345131196) (lf 1062977062656868447) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1204243) (lf 1008913531397734458) (lf 1204243) (lf 1204243)) (node (lf 12684992669) (lf 1008900880973955116) (lf 12684992669) (lf 12684992669)) (node (lf 7852597349) (lf 118753631862820) (lf 7852597349) (lf 7852597349)) (node (lf 3195163) (lf 8707709960891962720276) (lf 3195163) (lf 3195163))) (node (node (lf 85837127663781805736280084) (lf 79172890460176) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 44535523139655) (lf 1080959576134516782) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104396091627) (lf 97862910967858) (lf 139104396091627) (lf 139104396091627)) (node (lf 3162443) (lf 107758314094628) (lf 3162443) (lf 3162443))) (node (node (lf 127005338427527) (lf 1008885489422041104) (lf 127005338427527) (lf 127005338427527)) (node (lf 64327672045589) (lf 123159530176596) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315699) (lf 1062958370959122502) (lf 16846315699) (lf 16846315699)) (node (lf 3195253) (lf 8707746006181656166450) (lf 3195253) (lf 3195253)))) (node (node (node (lf 2885804043) (lf 1008913529384468508) (lf 1062968266563747928) (lf 2885804043)) (node (lf 1466517) (lf 10469965852) (lf 1466517) (lf 1466517)) (node (lf 1826911) (lf 1004396185324437524) (lf 1826911) (lf 1826911)) (node (lf 2105535) (lf 882780298319003656) (lf 2105535) (lf 2105535))) (node (node (lf 46731190542357) (lf 131954482479168) (lf 46731190542357) (lf 46731190542357)) (node (lf 680003) (lf 8265096202707324796972) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 1004396186532397094) (lf 1892455) (lf 1892455)) (node (lf 3162407) (lf 945837291782946836) (lf 3162407) (lf 3162407))) (node (node (lf 1319063) (lf 7600833256674315042832) (lf 1319063) (lf 1319063)) (node (lf 62128917192783) (lf 1008908577555349562) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211047) (lf 105015977672764) (lf 7584211047) (lf 7584211047)) (node (lf 3227987) (lf 115454895603748) (lf 3227987) (lf 3227987))) (node (node (lf 129205167038635) (lf 954857684640038936) (lf 129205167038635) (lf 129205167038635)) (node (lf 1098997070629994644) (lf 16107110512) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1135041812513980628) (lf 1062960575552520266) (lf 1135041812513980628) (lf 1135041812513980628)) (node (lf 3539325) (lf 7969903270327254335548) (lf 3539325) (lf 3539325)))))) (node (node (node (node (node (lf 90117) (lf 3539327) (lf 103360267681852) (lf 90117)) (node (lf 8633859947400709554314) (lf 95661806960664) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 103366625961301253300994070) (lf 8043744299713359953998) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577880279) (lf 115455096930384) (lf 16577880279) (lf 16577880279))) (node (node (lf 1269899) (lf 783720904101576748) (lf 9003074085033454960744) (lf 1269899)) (node (lf 1548437) (lf 8043735265026314502172) (lf 1548437) (lf 1548437)) (node (lf 1843423) (lf 1004410478975811604) (lf 1843423) (lf 1843423)) (node (lf 2023663) (lf 1062924286098178056) (lf 2023663) (lf 2023663))) (node (node (lf 10537312403) (lf 138551552344128) (lf 10537312403) (lf 10537312403)) (node (lf 1613893) (lf 8855401020266358947884) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 882796792805621798) (lf 7449927719) (lf 7449927719)) (node (lf 3162411) (lf 8707836061681529323540) (lf 3162411) (lf 3162411))) (node (node (lf 1269903) (lf 8855211853688846254096) (lf 1269903) (lf 1269903)) (node (lf 1513262256791076880) (lf 8855364999165921312826) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16175194343) (lf 1062952873400983612) (lf 16175194343) (lf 16175194343)) (node (lf 3424599) (lf 1098997064119549988) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1204363) (lf 927831143100301328) (lf 1044942872669454404) (lf 1204363)) (node (lf 130304812884139) (lf 14630469656) (lf 130304812884139) (lf 130304812884139)) (node (lf 66526963769431) (lf 981902374564741206) (lf 66526963769431) (lf 66526963769431)) (node (lf 8255266875) (lf 115455097012306) (lf 8255266875) (lf 8255266875))) (node (node (lf 1417349) (lf 1080958479508570156) (lf 1417349) (lf 1417349)) (node (lf 94905178124558541550600218) (lf 95669054717996) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1153045214564909216) (lf 1098983322371915796) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8657838145) (lf 909801897694150664) (lf 8657838145) (lf 8657838145))) (node (node (lf 18143619751945) (lf 1008919577168183374) (lf 18143619751945) (lf 18143619751945)) (node (lf 127008023109831) (lf 8264979110216524578862) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196226605860044900) (lf 1098969576328912934) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3506487) (lf 891806189405683748) (lf 3506487) (lf 3506487))) (node (node (lf 6509830169) (lf 102264245534736) (lf 6509830169) (lf 6509830169)) (node (lf 133604958691475) (lf 1008919572671742016) (lf 133604958691475) (lf 133604958691475)) (node (lf 7584194641) (lf 1004421477313478724) (lf 7584194641) (lf 7584194641)) (node (lf 3440993) (lf 1098969576328790054) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1220741) (lf 1597464) (lf 1062958370958999622) (lf 1220741)) (node (lf 1071961176664260750) (lf 94568469331996) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 67626206978131) (lf 127556167467103) (lf 67626206978131) (lf 67626206978131)) (node (lf 68727329235005) (lf 1062972122102333528) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 11745222791) (lf 113262784528438) (lf 11745222791) (lf 11745222791)) (node (lf 35738221912093) (lf 1135001672419295276) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990887) (lf 122608834625572) (lf 1990887) (lf 1990887)) (node (lf 3293449) (lf 945837291111481364) (lf 3293449) (lf 3293449))) (node (node (lf 14698111123) (lf 1135030264486920288) (lf 14698111123) (lf 14698111123)) (node (lf 13893197963) (lf 8265069182209072152622) (lf 13893197963) (lf 13893197963)) (node (lf 16846250155) (lf 1062954526829281322) (lf 16846250155) (lf 16846250155)) (node (lf 3195205) (lf 103359462211620) (lf 3195205) (lf 3195205))) (node (node (lf 1315106069726666786) (lf 8855364976076177129488) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 64327135158341) (lf 1135039055815114816) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986896979) (lf 108864469598278) (lf 7986896979) (lf 7986896979)) (node (lf 3195245) (lf 972870983906623530) (lf 3195245) (lf 3195245)))) (node (node (node (lf 11208417415) (lf 837759151358033948) (lf 1044953867785797712) (lf 11208417415)) (node (lf 1466419) (lf 7822257242551085383708) (lf 1466419) (lf 1466419)) (node (lf 68725987057755) (lf 1044940126038065160) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056887) (lf 1099008066416705644) (lf 1056887) (lf 1056887))) (node (node (lf 10403094675) (lf 1335360) (lf 10403094675) (lf 10403094675)) (node (lf 532543) (lf 119858310889516) (lf 532543) (lf 532543)) (node (lf 7315693605) (lf 127556167467044) (lf 7315693605) (lf 7315693605)) (node (lf 3522845) (lf 8707745989688981749780) (lf 3522845) (lf 3522845))) (node (node (lf 10805813397) (lf 85771570872336) (lf 10805813397) (lf 10805813397)) (node (lf 100949364644900102929465358) (lf 116553870213174) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175177957) (lf 1099000916571226162) (lf 16175177957) (lf 16175177957)) (node (lf 3359055) (lf 108857825738788) (lf 3359055) (lf 3359055))) (node (node (lf 1908873) (lf 774704900767711256) (lf 1908873) (lf 1908873)) (node (lf 134704470319301) (lf 123159664394326) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727597867093) (lf 122609103142986) (lf 68727597867093) (lf 68727597867093)) (node (lf 3252619) (lf 882808886426894396) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 155655) (lf 734172510832263184) (lf 8707809062073997606972) (lf 155655)) (node (lf 3020251173) (lf 1080959575597105176) (lf 3020251173) (lf 3020251173)) (node (lf 135804250415315) (lf 8265123242996786741326) (lf 135804250415315) (lf 135804250415315)) (node (lf 70926621122665) (lf 6376095824) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 11476885643) (lf 837764099630121004) (lf 11476885643) (lf 11476885643)) (node (lf 134153036513428) (lf 8043744272225569259548) (lf 134153036513428) (lf 134153036513428)) (node (lf 1843297) (lf 122605479264276) (lf 1843297) (lf 1843297)) (node (lf 1958079) (lf 6936741458422261956616) (lf 1958079) (lf 1958079))) (node (node (lf 14295474325) (lf 14631067738) (lf 14295474325) (lf 14295474325)) (node (lf 11953940565910645915652) (lf 9298140892434703007788) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577798375) (lf 1004413778718703654) (lf 16577798375) (lf 16577798375)) (node (lf 3506479) (lf 8707908119275567382548) (lf 3506479) (lf 3506479))) (node (node (lf 1564823) (lf 95667175669776) (lf 1564823) (lf 1564823)) (node (lf 50033618231379) (lf 8043744288718243676218) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040943791) (lf 891820484734795844) (lf 16040943791) (lf 16040943791)) (node (lf 3227993) (lf 1062977062656868388) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1597587) (lf 1008895936393117712) (lf 8707809066472044118084) (lf 1597587)) (node (lf 1433647) (lf 16912449560) (lf 1433647) (lf 1433647)) (node (lf 53332287332377) (lf 8855446081551400173658) (lf 53332287332377) (lf 53332287332377)) (node (lf 16980599003) (lf 1062964968028889170) (lf 16980599003) (lf 16980599003))) (node (node (lf 1140973579) (lf 95662008434734) (lf 1140973579) (lf 1140973579)) (node (lf 7010609527555859234970) (lf 8855220876281263800364) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 876647) (lf 122606686879780) (lf 876647) (lf 876647)) (node (lf 141304157569248) (lf 74772965359624) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 10330573015638421454856) (lf 963886881576763476) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 963883583311200390) (lf 963865983540789294) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175145191) (lf 1004410480452206634) (lf 16175145191) (lf 16175145191)) (node (lf 3506491) (lf 1044928579017981988) (lf 3506491) (lf 3506491))) (node (node (lf 10805813393) (lf 963849490866372624) (lf 10805813393) (lf 10805813393)) (node (lf 8043744303020015894674) (lf 1008922871206674496) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507192107241) (lf 1044942878508122180) (lf 132507192107241) (lf 132507192107241)) (node (lf 3539297) (lf 6936777505910978658346) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1006706695) (lf 117658683621400) (lf 972888576092667978) (lf 1006706695)) (node (lf 3154485265) (lf 8043555121041219354652) (lf 3154485265) (lf 3154485265)) (node (lf 50033349713947) (lf 860278797419986952) (lf 50033349713947) (lf 50033349713947)) (node (lf 114852675792889672121417788) (lf 127558314950748) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1140973577) (lf 138551552344118) (lf 1140973577) (lf 1140973577)) (node (lf 11658900736126696767532) (lf 8264979109117012951084) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1925315) (lf 12818448420) (lf 1925315) (lf 1925315)) (node (lf 3277077) (lf 1098959680723779604) (lf 3277077) (lf 3277077))) (node (node (lf 8043618171440365453450) (lf 774698303697911824) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8634058124478159274122) (lf 954858786567913518) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930605) (lf 1004410480989077554) (lf 68727060930605) (lf 68727060930605)) (node (lf 3342661) (lf 1044938474622779428) (lf 3342661) (lf 3342661))) (node (node (lf 1368103) (lf 8855391997673941401616) (lf 1368103) (lf 1368103)) (node (lf 64327672078421) (lf 119860592590926) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577896691) (lf 1004418178912763974) (lf 16577896691) (lf 16577896691)) (node (lf 3342701) (lf 972870984175124522) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1122313) (lf 927831143905607708) (lf 1099008059235991632) (lf 1122313)) (node (lf 11289920813158002606098) (lf 85769960554524) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 68725718605853) (lf 1098953083654496264) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007711) (lf 7969660047360073564168) (lf 1007711) (lf 1007711))) (node (node (lf 14161207443) (lf 116561319460928) (lf 14161207443) (lf 14161207443)) (node (lf 1564859) (lf 138550008840236) (lf 1564859) (lf 1564859)) (node (lf 15906709733) (lf 129755190755364) (lf 15906709733) (lf 15906709733)) (node (lf 3522847) (lf 9002920916466635718676) (lf 3522847) (lf 3522847))) (node (node (lf 778273) (lf 702640714760290320) (lf 778273) (lf 778273)) (node (lf 131405532717199) (lf 138546787123254) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175177901) (lf 909832140706365500) (lf 16175177901) (lf 16175177901)) (node (lf 3211601) (lf 111056849027108) (lf 3211601) (lf 3211601))) (node (node (lf 90067113590792198824411146) (lf 1008892084880637976) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119311307415701) (lf 123159932829786) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104664576213) (lf 972888576562495562) (lf 139104664576213) (lf 139104664576213)) (node (lf 3506553) (lf 8560172059089269456956) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1138821) (lf 878297594512916496) (lf 1062952873400959036) (lf 1138821)) (node (lf 59926403964965) (lf 524312) (lf 59926403964965) (lf 59926403964965)) (node (lf 8191327264458147414166) (lf 9298122900026426048596) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13872528070710259417176) (lf 127558314950736) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 1286283) (lf 13087637548) (lf 1286283) (lf 1286283)) (node (lf 11437512784544503480342) (lf 8855419025868775440412) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 70925010313297) (lf 1004421474092253204) (lf 70925010313297) (lf 70925010313297)) (node (lf 8658067569) (lf 7231970428395444469768) (lf 8658067569) (lf 8658067569))) (node (node (lf 1677910035) (lf 16107462768) (lf 1677910035) (lf 1677910035)) (node (lf 1026937276495052932) (lf 1080958476622889004) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911015) (lf 1004418176765280294) (lf 16040911015) (lf 16040911015)) (node (lf 3162419) (lf 846767993437601828) (lf 3162419) (lf 3162419))) (node (node (lf 8191210140627507527822) (lf 783705508053106704) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 102158438002440724053245970) (lf 14227767360) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8855513644349823500462) (lf 1004413780731969604) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3539291) (lf 765703202292449318) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2483101701) (lf 107212048367632) (lf 8707836088069808390212) (lf 2483101701)) (node (lf 25841409253391) (lf 1008926169741606936) (lf 25841409253391) (lf 25841409253391)) (node (lf 123709622509781) (lf 1135026961187274842) (lf 123709622509781) (lf 123709622509781)) (node (lf 16846250203) (lf 1099000918718709842) (lf 16846250203) (lf 16846250203))) (node (node (lf 5301723147) (lf 954870335063883822) (lf 5301723147) (lf 5301723147)) (node (lf 9224227823600260169882) (lf 94562295398444) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942187) (lf 122607492284452) (lf 942187) (lf 942187)) (node (lf 3252619) (lf 972852292477452296) (lf 3252619) (lf 3252619))) (node (node (lf 6107144219) (lf 981902379597906006) (lf 6107144219) (lf 6107144219)) (node (lf 1663051) (lf 95665565204526) (lf 1663051) (lf 1663051)) (node (lf 7315742795) (lf 105014769614890) (lf 7315742795) (lf 7315742795)) (node (lf 3375425) (lf 945853783786012708) (lf 3375425) (lf 3375425))) (node (node (lf 303139) (lf 1134986279256588304) (lf 303139) (lf 303139)) (node (lf 1744981) (lf 981902372551442496) (lf 1744981) (lf 1744981)) (node (lf 132507124990184) (lf 1062957271447494724) (lf 132507124990184) (lf 132507124990184)) (node (lf 3260771) (lf 846770193803214890) (lf 3260771) (lf 3260771)))) (node (node (node (lf 2617368583) (lf 123158389325848) (lf 972888576361168970) (lf 2617368583)) (node (lf 7583686673) (lf 6862972507520915324956) (lf 7583686673) (lf 7583686673)) (node (lf 120410684874907) (lf 891817738707189768) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224653501) (lf 134148203995228) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 9731956873) (lf 954865386523361338) (lf 9731956873) (lf 9731956873)) (node (lf 16980091067) (lf 927836086473326636) (lf 16980091067) (lf 16980091067)) (node (lf 8929278100447367282850) (lf 115455096930340) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408153) (lf 7453331363877431509012) (lf 3408153) (lf 3408153))) (node (node (lf 51131384569877) (lf 954842291477086224) (lf 51131384569877) (lf 51131384569877)) (node (lf 1941701) (lf 8855401021365870575662) (lf 1941701) (lf 1941701)) (node (lf 13429788193594314407980) (lf 1004418177570586674) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3260743) (lf 107757508788260) (lf 3260743) (lf 3260743))) (node (node (lf 10847144907794593103878) (lf 8265123208911926280208) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 64327403610133) (lf 138552290541646) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880275) (lf 1044943978019749958) (lf 16577880275) (lf 16577880275)) (node (lf 3482023) (lf 846774591849726002) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9731907717) (lf 981874339434151964) (lf 1098993765584699474) (lf 9731907717)) (node (lf 16308920467) (lf 119857237147676) (lf 16308920467) (lf 16308920467)) (node (lf 68725718556701) (lf 122605478903828) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105591) (lf 765686706262540296) (lf 2105591) (lf 2105591))) (node (node (lf 7748434236364146507923) (lf 123156241842240) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 565315) (lf 8855364991469339918380) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 134148203995172) (lf 15906676933) (lf 15906676933)) (node (lf 3260709) (lf 1062930883168305172) (lf 3260709) (lf 3260709))) (node (node (lf 778263) (lf 6862963493724590800912) (lf 778263) (lf 778263)) (node (lf 1071978770998050958) (lf 1080981565829988406) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16980484269) (lf 1004418178241675324) (lf 16980484269) (lf 16980484269)) (node (lf 3342673) (lf 127550328799268) (lf 3342673) (lf 3342673))) (node (node (lf 102816082665643) (lf 837764092583575576) (lf 102816082665643) (lf 102816082665643)) (node (lf 972894631594852500) (lf 131956428636256) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16980549861) (lf 1044946177043005514) (lf 16980549861) (lf 16980549861)) (node (lf 3391869) (lf 7969885255928744820796) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1138823) (lf 89619861864464) (lf 8707755023276515573828) (lf 1138823)) (node (lf 7315365933) (lf 138546787123224) (lf 7315365933) (lf 7315365933)) (node (lf 1777753) (lf 9298167936022699835476) (lf 1777753) (lf 1777753)) (node (lf 8389615707) (lf 134148203995216) (lf 8389615707) (lf 8389615707))) (node (node (lf 1286289) (lf 1008900880973791267) (lf 1286289) (lf 1286289)) (node (lf 32439015923739) (lf 9298239962830412316700) (lf 32439015923739) (lf 32439015923739)) (node (lf 106390194929471083827036192) (lf 1044916484390510612) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 8658034785) (lf 8707745983091911983112) (lf 8658034785) (lf 8658034785))) (node (node (lf 5838921751) (lf 16912769148) (lf 5838921751) (lf 5838921751)) (node (lf 12027664488512300269574) (lf 954858784151748654) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9076870068535266164902) (lf 1044957720237375526) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309875) (lf 1062940778772611108) (lf 3309875) (lf 3309875))) (node (node (lf 4362346525) (lf 9664118800) (lf 4362346525) (lf 4362346525)) (node (lf 133605092925651) (lf 16107044928) (lf 133605092925651) (lf 133605092925651)) (node (lf 7584211025) (lf 945863686705791044) (lf 7584211025) (lf 7584211025)) (node (lf 3293533) (lf 8707709970787567370278) (lf 3293533) (lf 3293533)))) (node (node (node (lf 4630814725) (lf 107212852920344) (lf 8707908145663846449220) (lf 4630814725)) (node (lf 131403384971431) (lf 6420241642551826022428) (lf 131403384971431) (lf 131403384971431)) (node (lf 14564376788) (lf 107764958093380) (lf 14564376788) (lf 14564376788)) (node (lf 68727732084797) (lf 1044953867785855064) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 11745239183) (lf 95668451344430) (lf 11745239183) (lf 11745239183)) (node (lf 68723839311931) (lf 963864884029079596) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990885) (lf 107758515421220) (lf 1990885) (lf 1990885)) (node (lf 3178761) (lf 765693303332306964) (lf 3178761) (lf 3178761))) (node (node (lf 10537361547) (lf 1135026965952036954) (lf 10537361547) (lf 10537361547)) (node (lf 12175328519691862294538) (lf 123156980039726) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040960235) (lf 1004421475568648234) (lf 16040960235) (lf 16040960235)) (node (lf 3506497) (lf 1098976173398310948) (lf 3506497) (lf 3506497))) (node (node (lf 1368227) (lf 123154966773776) (lf 1368227) (lf 1368227)) (node (lf 48933972369429) (lf 1008926169741606976) (lf 48933972369429) (lf 48933972369429)) (node (lf 1990771) (lf 1099000917779185732) (lf 1990771) (lf 1990771)) (node (lf 3211625) (lf 882798991627550762) (lf 3211625) (lf 3211625)))) (node (node (node (lf 11208302727) (lf 878296495806578716) (lf 9003074068540780544074) (lf 11208302727)) (node (lf 7583834129) (lf 783712105122873372) (lf 7583834129) (lf 7583834129)) (node (lf 1126021967331868826) (lf 74773166686216) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1153060609606975676) (lf 1062977070374420584) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 3422724115) (lf 1080966176089964602) (lf 3422724115) (lf 3422724115)) (node (lf 16980091053) (lf 1080958476085624876) (lf 16980091053) (lf 16980091053)) (node (lf 7047258181) (lf 122610042732580) (lf 7047258181) (lf 7047258181)) (node (lf 3375389) (lf 882786896194338836) (lf 3375389) (lf 3375389))) (node (node (lf 10478164998020239958042) (lf 1134986279256260624) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 61028331806791) (lf 9298239972726016966702) (lf 61028331806791) (lf 61028331806791)) (node (lf 16175177963) (lf 122607492628530) (lf 16175177963) (lf 16175177963)) (node (lf 3195211) (lf 1044942872669356068) (lf 3195211) (lf 3195211))) (node (node (lf 1035923583015338118) (lf 9298167898639304491024) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 64327135043605) (lf 131955623329876) (lf 64327135043605) (lf 64327135043605)) (node (lf 16309182643) (lf 1062972120894373958) (lf 16309182643) (lf 16309182643)) (node (lf 3228021) (lf 8707809056576439468082) (lf 3228021) (lf 3228021)))) (node (node (node (lf 2885902347) (lf 89620667629596) (lf 1098997064119582808) (lf 2885902347)) (node (lf 2007219) (lf 138548935098396) (lf 2007219) (lf 2007219)) (node (lf 794719) (lf 1004400583371014164) (lf 794719) (lf 794719)) (node (lf 2056439) (lf 74772159692808) (lf 2056439) (lf 2056439))) (node (node (lf 10182728842672787832836) (lf 10939727936) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1614019) (lf 8855392013067104190508) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 860285396503117862) (lf 7449944167) (lf 7449944167)) (node (lf 3211559) (lf 8707809040083765051412) (lf 3211559) (lf 3211559))) (node (node (lf 1319055) (lf 7822194185559232315408) (lf 1319055) (lf 1319055)) (node (lf 53331750412305) (lf 1135009369000771642) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584211023) (lf 122608163717180) (lf 7584211023) (lf 7584211023)) (node (lf 3277139) (lf 1062964968028782628) (lf 3277139) (lf 3277139))) (node (node (lf 102816082649227) (lf 1008900880973791256) (lf 102816082649227) (lf 102816082649227)) (node (lf 1761367) (lf 138554572243056) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 1062960569982378058) (lf 8121147479) (lf 8121147479)) (node (lf 3359103) (lf 909830484996472892) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 155653) (lf 1597475) (lf 1044938474622943292) (lf 155653)) (node (lf 8633913990596238000266) (lf 11677319192) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 103367511432038939215151126) (lf 8855401038958056620110) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781975) (lf 122609640030288) (lf 16577781975) (lf 16577781975))) (node (node (lf 1400971) (lf 878297596391964716) (lf 1400971) (lf 1400971)) (node (lf 2007229) (lf 8265096193911231774748) (lf 2007229) (lf 2007229)) (node (lf 1827035) (lf 1004411578487455764) (lf 1827035) (lf 1827035)) (node (lf 2023647) (lf 1098953083654012936) (lf 2023647) (lf 2023647))) (node (node (lf 117108525670547) (lf 13826023502) (lf 117108525670547) (lf 117108525670547)) (node (lf 1459221260487139394) (lf 963864886311043116) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7986798631) (lf 1004410480183771174) (lf 7986798631) (lf 7986798631)) (node (lf 3244331) (lf 9002983966861419020308) (lf 3244331) (lf 3244331))) (node (node (lf 1564827) (lf 774698308798349328) (lf 1564827) (lf 1564827)) (node (lf 1513271052884099088) (lf 8043735281518988918842) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16175194319) (lf 1062972120223285308) (lf 16175194319) (lf 16175194319)) (node (lf 3490135) (lf 127550328897572) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1335435) (lf 927848735286345744) (lf 1062957271447371844) (lf 1335435)) (node (lf 15906218155) (lf 15033171992) (lf 15906218155) (lf 15906218155)) (node (lf 53332287348761) (lf 9298140915524447191126) (lf 53332287348761) (lf 53332287348761)) (node (lf 8255135803) (lf 122609640112210) (lf 8255135803) (lf 8255135803))) (node (node (lf 1417373) (lf 94568939716652) (lf 1417373) (lf 1417373)) (node (lf 103916399648939) (lf 7600842279266732589100) (lf 103916399648939) (lf 103916399648939)) (node (lf 843877) (lf 1098959680724262932) (lf 843877) (lf 843877)) (node (lf 17249050865) (lf 8707773004689676255240) (lf 17249050865) (lf 17249050865))) (node (node (lf 48929945329673) (lf 1080977171206242382) (lf 48929945329673) (lf 48929945329673)) (node (lf 118211393151111) (lf 9297996778346138517550) (lf 118211393151111) (lf 118211393151111)) (node (lf 13282196226605860044900) (lf 1099000915765919782) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522871) (lf 93463857414180) (lf 3522871) (lf 3522871))) (node (node (lf 4362346513) (lf 837748703581650960) (lf 4362346513) (lf 4362346513)) (node (lf 133605361377491) (lf 1080977167783411776) (lf 133605361377491) (lf 133605361377491)) (node (lf 8657969257) (lf 107764958068804) (lf 8657969257) (lf 8657969257)) (node (lf 3473761) (lf 972868785151868966) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1613957) (lf 113260637044760) (lf 8707836089169320017990) (lf 1613957)) (node (lf 1071961176664227982) (lf 7600833263271384809500) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51133398278171) (lf 666607518017028104) (lf 51133398278171) (lf 51133398278171)) (node (lf 68726792364093) (lf 1098997069152944216) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 13892706439) (lf 116561319460918) (lf 13892706439) (lf 13892706439)) (node (lf 68723839311917) (lf 837764092986343468) (lf 68723839311917) (lf 68723839311917)) (node (lf 1892547) (lf 111063492804644) (lf 1892547) (lf 1892547)) (node (lf 3326217) (lf 972858889278357524) (lf 3326217) (lf 3326217))) (node (node (lf 12550627467) (lf 131954482544752) (lf 12550627467) (lf 12550627467)) (node (lf 15772377291) (lf 8855364992568851546158) (lf 15772377291) (lf 15772377291)) (node (lf 15772246187) (lf 1062972119015325738) (lf 15772246187) (lf 15772246187)) (node (lf 3227973) (lf 945859281344233508) (lf 3227973) (lf 3227973))) (node (node (lf 10773348923200854310916) (lf 927820696129224720) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 46734814781461) (lf 138546787582016) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986896947) (lf 108858027147334) (lf 7986896947) (lf 7986896947)) (node (lf 3244397) (lf 1044928579018293290) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13355901063) (lf 878304192388087836) (lf 1062968266563715152) (lf 13355901063)) (node (lf 32439284424723) (lf 9297996768450533867548) (lf 32439284424723) (lf 32439284424723)) (node (lf 53332555816989) (lf 1044909887320743944) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056863) (lf 666607514057605128) (lf 1056863) (lf 1056863))) (node (node (lf 12013707411) (lf 548928) (lf 12013707411) (lf 12013707411)) (node (lf 516155) (lf 123156845821996) (lf 516155) (lf 516155)) (node (lf 7852564549) (lf 127550328922148) (lf 7852564549) (lf 7852564549)) (node (lf 3359007) (lf 9002893894868871446548) (lf 3359007) (lf 3359007))) (node (node (lf 12684861589) (lf 7600761199080276983824) (lf 12684861589) (lf 12684861589)) (node (lf 100949364644900102929432590) (lf 119852807749686) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057823917) (lf 882810542942093372) (lf 132507057823917) (lf 132507057823917)) (node (lf 3457359) (lf 1062958370958917668) (lf 3457359) (lf 3457359))) (node (node (lf 15570616456) (lf 85766202163224) (lf 15570616456) (lf 15570616456)) (node (lf 117112149942421) (lf 131955757547606) (lf 117112149942421) (lf 117112149942421)) (node (lf 112434676557187077582389332) (lf 945866978798223434) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3375481) (lf 7748515319844572790844) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 155659) (lf 878287698908119056) (lf 972880879779774524) (lf 155659)) (node (lf 4094009387) (lf 95665565057048) (lf 4094009387) (lf 4094009387)) (node (lf 119311441748119) (lf 9298140911126400680014) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528306077785) (lf 14966030416) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 13624500363) (lf 94568939257900) (lf 13624500363) (lf 13624500363)) (node (lf 30239992635415) (lf 8265105201110486532124) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332555800657) (lf 945860935041040404) (lf 53332555800657) (lf 53332555800657)) (node (lf 9445859000902036996286) (lf 7969759126551875895304) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14295408773) (lf 14631329882) (lf 14295408773) (lf 14295408773)) (node (lf 11953940565910645915652) (lf 8855446056262632734764) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257863) (lf 91265841102886) (lf 15638257863) (lf 15638257863)) (node (lf 3178801) (lf 9003056024455457079316) (lf 3178801) (lf 3178801))) (node (node (lf 1826967) (lf 7822203192758487072784) (lf 1826967) (lf 1826967)) (node (lf 63228026216531) (lf 8265105217603160948794) (lf 63228026216531) (lf 63228026216531)) (node (lf 16040911055) (lf 1004411581708681284) (lf 16040911055) (lf 16040911055)) (node (lf 3277145) (lf 1099005860212703268) (lf 3277145) (lf 3277145)))) (node (node (node (lf 7158066364012550996100) (lf 1008913528579162128) (lf 9002956971651933814852) (lf 7158066364012550996100)) (node (lf 3154468903) (lf 981901273039798296) (lf 3154468903) (lf 3154468903)) (node (lf 66526426865689) (lf 1008926171352268890) (lf 66526426865689) (lf 66526426865689)) (node (lf 16980598971) (lf 1062972121699680338) (lf 16980598971) (lf 16980598971))) (node (node (lf 1140973575) (lf 107214061174830) (lf 1140973575) (lf 1140973575)) (node (lf 9224227824150620029098) (lf 783720901215895596) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942183) (lf 105014769303588) (lf 942183) (lf 942183)) (node (lf 3162371) (lf 1044909887320621064) (lf 3162371) (lf 3162371))) (node (node (lf 1269787) (lf 1008922877850550356) (lf 1269787) (lf 1269787)) (node (lf 1035941177349128326) (lf 981880382318706734) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175145189) (lf 891817740988891178) (lf 16175145189) (lf 16175145189)) (node (lf 3522875) (lf 1062942977795899428) (lf 3522875) (lf 3522875))) (node (node (lf 15100813469) (lf 1008885487811166224) (lf 15100813469) (lf 15100813469)) (node (lf 8929188018558074372242) (lf 1080980466318344256) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141303419347177) (lf 1044942872669577284) (lf 141303419347177) (lf 141303419347177)) (node (lf 3162467) (lf 7231970447087142141994) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1543577607) (lf 117660831105048) (lf 111056849076298) (lf 1543577607)) (node (lf 7583686701) (lf 8264916049926136627228) (lf 7583686701) (lf 7583686701)) (node (lf 67626072629275) (lf 1004393985495842824) (lf 67626072629275) (lf 67626072629275)) (node (lf 139105067245805) (lf 129749620613212) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 5435957263) (lf 102265520652346) (lf 5435957263) (lf 5435957263)) (node (lf 11658900734477227884572) (lf 8855274919476792344620) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1925283) (lf 6375997476) (lf 1925283) (lf 1925283)) (node (lf 3293461) (lf 9002758786880050085908) (lf 3293461) (lf 3293461))) (node (node (lf 1286173) (lf 783705503086870544) (lf 1286173) (lf 1286173)) (node (lf 15906463941) (lf 9298113871936450363438) (lf 15906463941) (lf 15906463941)) (node (lf 13429788193594314408036) (lf 1004411580500721714) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162439) (lf 1062952873400696868) (lf 3162439) (lf 3162439))) (node (node (lf 56628540203047) (lf 954842293893496848) (lf 56628540203047) (lf 56628540203047)) (node (lf 51133264076821) (lf 123159127523406) (lf 51133264076821) (lf 51133264076821)) (node (lf 16846332147) (lf 1004421477447696454) (lf 16846332147) (lf 16846332147)) (node (lf 3285391) (lf 8707836073776157229098) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9739988966106397196292) (lf 927848736091652124) (lf 972892974407680082) (lf 9739988966106397196292)) (node (lf 11289920815357025861650) (lf 113260167282716) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 68725987057749) (lf 1099000913752653832) (lf 68725987057749) (lf 68725987057749)) (node (lf 974943) (lf 8707529810309797806088) (lf 974943) (lf 974943))) (node (node (lf 12013756563) (lf 117653516083264) (lf 12013756563) (lf 12013756563)) (node (lf 1564847) (lf 7896134299634698403884) (lf 1564847) (lf 1564847)) (node (lf 16443580645) (lf 129749620613156) (lf 16443580645) (lf 16443580645)) (node (lf 3178789) (lf 945837291111841812) (lf 3178789) (lf 3178789))) (node (node (lf 221207) (lf 9297861653864642740240) (lf 221207) (lf 221207)) (node (lf 131405532684431) (lf 14227767350) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980484325) (lf 1004413780195098684) (lf 16980484325) (lf 16980484325)) (node (lf 3244369) (lf 1062960569982205988) (lf 3244369) (lf 3244369))) (node (node (lf 90068884532267570048622626) (lf 1134992876326060056) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 134704738771093) (lf 131956025983066) (lf 134704738771093) (lf 134704738771093)) (node (lf 16980549875) (lf 1004421477716131914) (lf 16980549875) (lf 16980549875)) (node (lf 3539321) (lf 8707746011679214305340) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1204357) (lf 89619861782544) (lf 1098981670956793916) (lf 1204357)) (node (lf 59927477723179) (lf 123151745286168) (lf 59927477723179) (lf 59927477723179)) (node (lf 9076798002144061571222) (lf 8265123246295321624660) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13872528070710125199448) (lf 129755190755408) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 1417355) (lf 954857689941966892) (lf 1417355) (lf 1417355)) (node (lf 1531963) (lf 9298140883638609985564) (lf 1531963) (lf 1531963)) (node (lf 106390194929471084095537232) (lf 105013293318164) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 8658067553) (lf 8707709954294892953608) (lf 8658067553) (lf 8658067553))) (node (node (lf 1677910023) (lf 16107724912) (lf 1677910023) (lf 1677910023)) (node (lf 1630279) (lf 9298239971626505338924) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 1004421475300212774) (lf 16577781959) (lf 16577781959)) (node (lf 3195187) (lf 882796790993436708) (lf 3195187) (lf 3195187))) (node (node (lf 1318945) (lf 9297942718657935556624) (lf 1318945) (lf 1318945)) (node (lf 102158438020455122562727954) (lf 14362001472) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1974385) (lf 107764957970500) (lf 1974385) (lf 1974385)) (node (lf 3178845) (lf 801731999311478822) (lf 3178845) (lf 3178845)))) (node (node (node (lf 4630585349) (lf 1134996725959720976) (lf 9002983993249698086980) (lf 4630585349)) (node (lf 61026049810471) (lf 1135026961187029016) (lf 61026049810471) (lf 61026049810471)) (node (lf 123159866687700) (lf 9298240000213807661152) (lf 123159866687700) (lf 123159866687700)) (node (lf 16846119099) (lf 118760074346584) (lf 16846119099) (lf 16846119099))) (node (node (lf 5301723143) (lf 1008901984982138926) (lf 5301723143) (lf 5301723143)) (node (lf 1548349) (lf 11543167020) (lf 1548349) (lf 1548349)) (node (lf 106994141370981130044981282) (lf 105015977410596) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3285391) (lf 8707836055084459556872) (lf 3285391) (lf 3285391))) (node (node (lf 6107389979) (lf 117660831383638) (lf 6107389979) (lf 6107389979)) (node (lf 12175328519692063694914) (lf 1135002771931004974) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7315742763) (lf 93464864358442) (lf 7315742763) (lf 7315742763)) (node (lf 3408193) (lf 972875381952888868) (lf 3408193) (lf 3408193))) (node (node (lf 319523) (lf 113259361976336) (lf 319523) (lf 319523)) (node (lf 51133264076883) (lf 1008923970718318656) (lf 51133264076883) (lf 51133264076883)) (node (lf 140753663541484) (lf 1062972120760156228) (lf 140753663541484) (lf 140753663541484)) (node (lf 3309923) (lf 846770194608521258) (lf 3309923) (lf 3309923)))) (node (node (node (lf 4765048839) (lf 13087211544) (lf 8707836091368343273546) (lf 4765048839)) (node (lf 4362444817) (lf 95667980976156) (lf 4362444817) (lf 4362444817)) (node (lf 138003407855771) (lf 891787499385962504) (lf 138003407855771) (lf 138003407855771)) (node (lf 139104664527037) (lf 134155384815708) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10805715081) (lf 981886984287633466) (lf 10805715081) (lf 10805715081)) (node (lf 103916399599773) (lf 954857684640202796) (lf 103916399599773) (lf 103916399599773)) (node (lf 1876069) (lf 122609640030244) (lf 1876069) (lf 1876069)) (node (lf 3424537) (lf 846758099175309332) (lf 3424537) (lf 3424537))) (node (node (lf 10478020867438799962132) (lf 1008885487810838544) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 15839346884) (lf 8265123225404600696878) (lf 15839346884) (lf 15839346884)) (node (lf 13429788191944845590572) (lf 972882534818578482) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3293511) (lf 945863679390810148) (lf 3293511) (lf 3293511))) (node (node (lf 11745419399) (lf 981863891657768976) (lf 11745419399) (lf 11745419399)) (node (lf 64327672045637) (lf 117661971955796) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880243) (lf 1044957722384859206) (lf 16577880243) (lf 16577880243)) (node (lf 3539313) (lf 846774592655032370) (lf 3539313) (lf 3539313)))) (node (node (node (lf 79174032212100) (lf 981891931620196380) (lf 9003074072938827055186) (lf 79174032212100)) (node (lf 1089973376418857106) (lf 123155772080156) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 12839492374438441861204) (lf 860278798225293332) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2105583) (lf 801715503818375176) (lf 2105583) (lf 2105583))) (node (node (lf 1220629) (lf 123158389325888) (lf 1220629) (lf 1220629)) (node (lf 581699) (lf 927836089292013612) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 134155384815652) (lf 16443547845) (lf 16443547845)) (node (lf 3309861) (lf 1098959680724140052) (lf 3309861) (lf 3309861))) (node (node (lf 86441664369572614215221262) (lf 774698305040252944) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1071978770998018190) (lf 12482773050) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 9298240007368016167084) (lf 972882535489667132) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3162451) (lf 129749620490276) (lf 3162451) (lf 3162451))) (node (node (lf 96218878664843) (lf 94562295316504) (lf 96218878664843) (lf 96218878664843)) (node (lf 1098997070630109332) (lf 15033368672) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16980549845) (lf 1044946171204460618) (lf 16980549845) (lf 16980549845)) (node (lf 3416479) (lf 8707755018878469062716) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204359) (lf 107212047908880) (lf 7969903274725300846660) (lf 1204359)) (node (lf 59927477723173) (lf 13825064984) (lf 59927477723173) (lf 59927477723173)) (node (lf 53332287348821) (lf 9298239993616737894484) (lf 53332287348821) (lf 53332287348821)) (node (lf 8389615675) (lf 134155384815696) (lf 8389615675) (lf 8389615675))) (node (node (lf 1417361) (lf 1008900885470511148) (lf 1417361) (lf 1417361)) (node (lf 67623924949035) (lf 783720896786710572) (lf 67623924949035) (lf 67623924949035)) (node (lf 140752589668568) (lf 1044957719029415956) (lf 140752589668568) (lf 140752589668568)) (node (lf 8658034753) (lf 9002893888271801679880) (lf 8658034753) (lf 8658034753))) (node (node (lf 14429642899) (lf 16913031292) (lf 14429642899) (lf 14429642899)) (node (lf 12027736546106338197510) (lf 963865983540707374) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1908841) (lf 1062954526560845862) (lf 1908841) (lf 1908841)) (node (lf 3326259) (lf 1098969576328445988) (lf 3326259) (lf 3326259))) (node (node (lf 6509830173) (lf 963849490866290704) (lf 6509830173) (lf 6509830173)) (node (lf 118211795902611) (lf 983104) (lf 118211795902611) (lf 118211795902611)) (node (lf 62129722695761) (lf 945863680263340100) (lf 62129722695761) (lf 62129722695761)) (node (lf 3318163) (lf 7969876236634862157862) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122437) (lf 102265520603160) (lf 9003056050843736145988) (lf 1122437)) (node (lf 131403384938639) (lf 774704901438930972) (lf 131403384938639) (lf 131403384938639)) (node (lf 15034163414) (lf 122608834625599) (lf 15034163414) (lf 15034163414)) (node (lf 70926889558125) (lf 1044957723592818776) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 13892722831) (lf 102265520603190) (lf 13892722831) (lf 13892722831)) (node (lf 33539064438813) (lf 1008900880973873196) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876163) (lf 122608700391460) (lf 1876163) (lf 1876163)) (node (lf 3211529) (lf 801722100888141844) (lf 3211529) (lf 3211529))) (node (node (lf 12550643867) (lf 1080987066810892384) (lf 12550643867) (lf 12550643867)) (node (lf 99740291233317385788735498) (lf 131953073193006) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846266603) (lf 122606955757610) (lf 16846266603) (lf 16846266603)) (node (lf 3522881) (lf 882808885621522468) (lf 3522881) (lf 3522881))) (node (node (lf 1400995) (lf 131951059927056) (lf 1400995) (lf 1400995)) (node (lf 51132995625029) (lf 1135026961187029056) (lf 51132995625029) (lf 51132995625029)) (node (lf 8255348851) (lf 909835989198389318) (lf 8255348851) (lf 8255348851)) (node (lf 3309929) (lf 9002893906963499352106) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13355786375) (lf 878297595318222876) (lf 972892974139195472) (lf 13355786375)) (node (lf 1369129474180087824) (lf 10469425180) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 1126021967331803290) (lf 1004421473286946824) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1153060609606910140) (lf 1099005860212703327) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 5570207763) (lf 102265521111098) (lf 5570207763) (lf 5570207763)) (node (lf 16980091037) (lf 94566053576748) (lf 16980091037) (lf 16980091037)) (node (lf 7047258149) (lf 12818546724) (lf 7047258149) (lf 7047258149)) (node (lf 3391773) (lf 7748515297854340235284) (lf 3391773) (lf 3391773))) (node (node (lf 10478164998020038606868) (lf 6420169578360718196752) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 61028197556295) (lf 1135002771931463726) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980484331) (lf 1044957721042681906) (lf 16980484331) (lf 16980484331)) (node (lf 3244363) (lf 1062957271447273508) (lf 3244363) (lf 3244363))) (node (node (lf 1368201) (lf 1080943083460100112) (lf 1368201) (lf 1368201)) (node (lf 119311307530437) (lf 14228062292) (lf 119311307530437) (lf 119311307530437)) (node (lf 9224480056519836713138) (lf 1099000917913403462) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3277173) (lf 8707836078174203740210) (lf 3277173) (lf 3277173)))) (node (node (node (lf 5033385995) (lf 107212853674012) (lf 8707908156658962727000) (lf 5033385995)) (node (lf 12685041813) (lf 8043708243428550230044) (lf 12685041813) (lf 12685041813)) (node (lf 778331) (lf 860290892853379092) (lf 778331) (lf 778331)) (node (lf 2056431) (lf 945830694041714696) (lf 2056431) (lf 2056431))) (node (node (lf 83418980732527781374738436) (lf 138546787123235) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1630403) (lf 954857687056285740) (lf 1630403) (lf 1630403)) (node (lf 7986815079) (lf 1004400584578973734) (lf 7986815079) (lf 7986815079)) (node (lf 3260711) (lf 9002956945263654748180) (lf 3260711) (lf 3260711))) (node (node (lf 1564833) (lf 7895981161854204739600) (lf 1564833) (lf 1564833)) (node (lf 62127843434513) (lf 119859250413626) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584210991) (lf 1044957721713770556) (lf 7584210991) (lf 7584210991)) (node (lf 3293523) (lf 1098993765584617508) (lf 3293523) (lf 3293523))) (node (node (lf 129205167055019) (lf 1080958476085461016) (lf 129205167055019) (lf 129205167055019)) (node (lf 48934106587207) (lf 16912449656) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147447) (lf 1062972121162809418) (lf 8121147447) (lf 8121147447)) (node (lf 3383707) (lf 8707773033276978577468) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 286725) (lf 89619861536784) (lf 1062952873400860732) (lf 286725)) (node (lf 8633913991695749628042) (lf 963865983540641816) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 103367511432038939215052822) (lf 963883578008715342) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 135805928259798) (lf 118753631862864) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1663115) (lf 94568939175980) (lf 1663115) (lf 1663115)) (node (lf 2007189) (lf 8855392004271011168284) (lf 2007189) (lf 2007189)) (node (lf 1827031) (lf 1004413777510744084) (lf 1827031) (lf 1827031)) (node (lf 2023615) (lf 8707610875103090622472) (lf 2023615) (lf 2023615))) (node (node (lf 14295408787) (lf 14228676692) (lf 14295408787) (lf 14295408787)) (node (lf 1459212463387459588) (lf 8265123224305089069100) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 6912794663) (lf 1004411579695415334) (lf 6912794663) (lf 6912794663)) (node (lf 3326251) (lf 1062930883168403476) (lf 3326251) (lf 3326251))) (node (node (lf 1826971) (lf 9297933711458680799248) (lf 1826971) (lf 1826971)) (node (lf 1513271053890756624) (lf 8265096210403906191418) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16175194287) (lf 1098981670956818492) (lf 16175194287) (lf 16175194287)) (node (lf 3539287) (lf 129749620588580) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1597579) (lf 954870333050617872) (lf 7969939303522319876164) (lf 1597579)) (node (lf 15906349229) (lf 16107044888) (lf 15906349229) (lf 15906349229)) (node (lf 66526426882073) (lf 8855446079352376918102) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980599027) (lf 1044950569250971730) (lf 16980599027) (lf 16980599027))) (node (node (lf 774704907479498884) (lf 107213927415852) (lf 774704907479498884) (lf 774704907479498884)) (node (lf 103916399583387) (lf 7822203208151649861676) (lf 103916399583387) (lf 103916399583387)) (node (lf 876645) (lf 1099000914557960212) (lf 876645) (lf 876645)) (node (lf 17249050849) (lf 9002920909869565952008) (lf 17249050849) (lf 17249050849))) (node (node (lf 10330320810210796666888) (lf 1080977173353726030) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 127007486173319) (lf 11677466670) (lf 127007486173319) (lf 127007486173319)) (node (lf 1621357445551800420) (lf 860290894329774122) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3359035) (lf 972870983906312228) (lf 3359035) (lf 3359035))) (node (node (lf 6509830161) (lf 9664200720) (lf 6509830161) (lf 6509830161)) (node (lf 133605092909203) (lf 1135020364117164096) (lf 133605092909203) (lf 133605092909203)) (node (lf 7584161873) (lf 107758515617860) (lf 7584161873) (lf 7584161873)) (node (lf 3490145) (lf 8707836071577133973542) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221666949) (lf 113262784528408) (lf 9002983994349209714758) (lf 13221666949)) (node (lf 8781505959233624260750) (lf 7822194192156302082076) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 67626206978123) (lf 105012487553032) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672658419772) (lf 1099000919121363032) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 13892968591) (lf 117658683621430) (lf 13892968591) (lf 13892968591)) (node (lf 68723839311901) (lf 102266124582956) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892515) (lf 111057050353700) (lf 1892515) (lf 1892515)) (node (lf 3457297) (lf 81370034765844) (lf 3457297) (lf 3457297))) (node (node (lf 14698111115) (lf 138551552344184) (lf 14698111115) (lf 14698111115)) (node (lf 14698504331) (lf 8265096203806836424750) (lf 14698504331) (lf 14698504331)) (node (lf 9224444023324234301610) (lf 1099000916034355242) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3260741) (lf 972880879511109668) (lf 3260741) (lf 3260741))) (node (node (lf 1315106069256880132) (lf 9298086833846011674640) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 64327135158293) (lf 116562057658446) (lf 64327135158293) (lf 64327135158293)) (node (lf 8255332403) (lf 122608834707526) (lf 8255332403) (lf 8255332403)) (node (lf 3260781) (lf 1062942977796210730) (lf 3260781) (lf 3260781)))) (node (node (node (lf 13356032135) (lf 89620667170844) (lf 1098997064119550032) (lf 13356032135)) (node (lf 63225878470707) (lf 10469507100) (lf 63225878470707) (lf 63225878470707)) (node (lf 68725718605909) (lf 1044957718224109576) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056831) (lf 7231790284410349322248) (lf 1056831) (lf 1056831))) (node (node (lf 14161191059) (lf 1597504) (lf 14161191059) (lf 14161191059)) (node (lf 516151) (lf 131952938975276) (lf 516151) (lf 516151)) (node (lf 7852564517) (lf 127558314950692) (lf 7852564517) (lf 7852564517)) (node (lf 3440927) (lf 7969885233938512265236) (lf 3440927) (lf 3440927))) (node (node (lf 846764701413228692) (lf 8043483056850111528976) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 131405532717255) (lf 123151745286198) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980517101) (lf 882808887433527356) (lf 16980517101) (lf 16980517101)) (node (lf 3490127) (lf 1098987168514752548) (lf 3490127) (lf 3490127))) (node (node (lf 1400875) (lf 954848888546885656) (lf 1400875) (lf 1400875)) (node (lf 134704470319253) (lf 14362280022) (lf 134704470319253) (lf 134704470319253)) (node (lf 13724918087124272316500) (lf 1004418179181199434) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 3424633) (lf 7969876248729490063420) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 77978150488493595035746308) (lf 774708755769425936) (lf 8707836083671761879100) (lf 77978150488493595035746308)) (node (lf 7315234859) (lf 102258876825624) (lf 7315234859) (lf 7315234859)) (node (lf 135804116164807) (lf 9298239990318203011150) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872528070710259515480) (lf 127556167467088) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 1187979) (lf 107213926957100) (lf 1187979) (lf 1187979)) (node (lf 65424633258023) (lf 8855401011470265925660) (lf 65424633258023) (lf 65424633258023)) (node (lf 70925010313305) (lf 1004418175557320724) (lf 70925010313305) (lf 70925010313305)) (node (lf 2105473) (lf 8707628889501600137224) (lf 2105473) (lf 2105473))) (node (node (lf 954848892909928580) (lf 15033720928) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 15369674949) (lf 1008900882584829996) (lf 15369674949) (lf 15369674949)) (node (lf 15638257831) (lf 122606687223846) (lf 15638257831) (lf 15638257831)) (node (lf 3244337) (lf 9003074038853966594068) (lf 3244337) (lf 3244337))) (node (node (lf 1564815) (lf 7895990169053459496976) (lf 1564815) (lf 1564815)) (node (lf 102158438020456222141603906) (lf 8265123232001670463546) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040911023) (lf 909834889686761540) (lf 16040911023) (lf 16040911023)) (node (lf 3440987) (lf 1099008059235991588) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1089541) (lf 1080953530431176720) (lf 972885277826285636) (lf 1089541)) (node (lf 3154436111) (lf 1008922871206674456) (lf 3154436111) (lf 3154436111)) (node (lf 66526963769369) (lf 9298167939321234718810) (lf 66526963769369) (lf 66526963769369)) (node (lf 16846315739) (lf 1098993770618060882) (lf 16846315739) (lf 16846315739))) (node (node (lf 3154255887) (lf 11678277678) (lf 3154255887) (lf 3154255887)) (node (lf 9224227824150620029082) (lf 9297942734051098345516) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843843) (lf 122606955348004) (lf 843843) (lf 843843)) (node (lf 3187075) (lf 1062924286098538504) (lf 3187075) (lf 3187075))) (node (node (lf 1946378259) (lf 1080980471888609364) (lf 1946378259) (lf 1946378259)) (node (lf 1035945575395639430) (lf 1008901980485582894) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131957033582820) (lf 1004411579963850794) (lf 131957033582820) (lf 131957033582820)) (node (lf 3277117) (lf 1098971775351734308) (lf 3277117) (lf 3277117))) (node (node (lf 15100813457) (lf 1080943082922835984) (lf 15100813457) (lf 15100813457)) (node (lf 8929206032956583854226) (lf 116556286296128) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1153054011731837160) (lf 1044957722250641476) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3195235) (lf 7305757423382114566186) (lf 3195235) (lf 3195235)))) (node (node (node (lf 2617319431) (lf 119859854393368) (lf 1044946171204337738) (lf 2617319431)) (node (lf 4362461201) (lf 8855211860285916020764) (lf 4362461201) (lf 4362461201)) (node (lf 104576584825608357357961242) (lf 882780300131205128) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067180221) (lf 129757338239068) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 5435957257) (lf 12483584058) (lf 5435957257) (lf 5435957257)) (node (lf 12685107373) (lf 9297996777246626889772) (lf 12685107373) (lf 12685107373)) (node (lf 1990851) (lf 14965932068) (lf 1990851) (lf 1990851)) (node (lf 3326229) (lf 8707664924895688933396) (lf 3326229) (lf 3326229))) (node (node (lf 51129237069845) (lf 79169132363792) (lf 51129237069845) (lf 51129237069845)) (node (lf 1663173) (lf 8043744282121173909550) (lf 1663173) (lf 1663173)) (node (lf 110016824881924623630630956) (lf 1004413779524010034) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3211591) (lf 1098981670956531748) (lf 3211591) (lf 3211591))) (node (node (lf 10846928735012479320070) (lf 9298113855443775946768) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 64327403610181) (lf 131955220676686) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662547) (lf 108858027245638) (lf 16443662547) (lf 16443662547)) (node (lf 3441009) (lf 1062942977796309034) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1188959098322862084) (lf 963859940924637212) (lf 9002984000946279481426) (lf 1188959098322862084)) (node (lf 12550824083) (lf 116558702215196) (lf 12550824083) (lf 12550824083)) (node (lf 53332555767837) (lf 105013292859412) (lf 53332555767837) (lf 53332555767837)) (node (lf 115457138689183988937637950) (lf 9002677715489687502856) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14161240211) (lf 119857706909760) (lf 14161240211) (lf 14161240211)) (node (lf 11806492703664705601568) (lf 8043708252224643252268) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15638241477) (lf 129757338239012) (lf 15638241477) (lf 15638241477)) (node (lf 3195173) (lf 972858889278717972) (lf 3195173) (lf 3195173))) (node (node (lf 221199) (lf 6420241635954756255760) (lf 221199) (lf 221199)) (node (lf 1071978770998051014) (lf 16107044918) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 139104127590573) (lf 103360469008444) (lf 139104127590573) (lf 139104127590573)) (node (lf 3260753) (lf 118753162035236) (lf 3260753) (lf 3260753))) (node (node (lf 90068884478223274941366282) (lf 783720896249823256) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 134704470204565) (lf 14630715482) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662549) (lf 111057050501194) (lf 16443662549) (lf 16443662549)) (node (lf 3187075) (lf 9002893916859104002108) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 107212047826960) (lf 8707908141265799938108) (lf 1335429)) (node (lf 4094009381) (lf 131948912050200) (lf 4094009381) (lf 4094009381)) (node (lf 9076798002144061472918) (lf 9298140914424935563348) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056315) (lf 129749620613200) (lf 2056315) (lf 2056315))) (node (node (lf 1187973) (lf 954870334929666092) (lf 1187973) (lf 1187973)) (node (lf 33539064487979) (lf 8855446047466539712540) (lf 33539064487979) (lf 33539064487979)) (node (lf 106390194929471084095537184) (lf 81370236551188) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658067521) (lf 7969876220142187741192) (lf 8658067521) (lf 8658067521))) (node (node (lf 3691192343) (lf 1335416) (lf 3691192343) (lf 3691192343)) (node (lf 47834057990151) (lf 1135001672419835948) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577781927) (lf 105014501277734) (lf 16577781927) (lf 16577781927)) (node (lf 3227955) (lf 972868784883023908) (lf 3227955) (lf 3227955))) (node (node (lf 2214830105) (lf 837748699420868624) (lf 2214830105) (lf 2214830105)) (node (lf 102158438020456222074355730) (lf 14630469696) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 62129856913489) (lf 107758515519556) (lf 62129856913489) (lf 62129856913489)) (node (lf 3244381) (lf 846767994779959334) (lf 3244381) (lf 3244381)))) (node (node (node (lf 2483200005) (lf 1135014318145765392) (lf 1062957271447470148) (lf 2483200005)) (node (lf 91277957943849737030778894) (lf 1080987063388209176) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 123159866687700) (lf 12818571300) (lf 123159866687700) (lf 123159866687700)) (node (lf 2072701) (lf 118753631895640) (lf 2072701) (lf 2072701))) (node (node (lf 5301985295) (lf 1008913530592428078) (lf 5301985295) (lf 5301985295)) (node (lf 35738222026797) (lf 927836086473244716) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892581) (lf 122608163455012) (lf 1892581) (lf 1892581)) (node (lf 3326211) (lf 9003074032256896827400) (lf 3326211) (lf 3326211))) (node (node (lf 85232590957988797898440714) (lf 1008926176385433690) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12175256455500754599946) (lf 113261375242286) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8255266891) (lf 122606955659306) (lf 8255266891) (lf 8255266891)) (node (lf 3440961) (lf 97862709297188) (lf 3440961) (lf 3440961))) (node (node (lf 352291) (lf 116557896908816) (lf 352291) (lf 352291)) (node (lf 48933972369477) (lf 1080981565829988416) (lf 48933972369477) (lf 48933972369477)) (node (lf 140753663541480) (lf 1098986074036666436) (lf 140753663541480) (lf 140753663541480)) (node (lf 3342691) (lf 8560136020396645777450) (lf 3342691) (lf 3342691)))) (node (node (node (lf 9597689991) (lf 138551552344088) (lf 9002983996548232970314) (lf 9597689991)) (node (lf 7583834157) (lf 7822203199355556839452) (lf 7583834157) (lf 7583834157)) (node (lf 1126021967331868874) (lf 1004411577682149384) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1153060609606975724) (lf 1062977068226936936) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 87970662170760) (lf 1008908582051905594) (lf 87970662170760) (lf 87970662170760)) (node (lf 139100906021037) (lf 963864884029161516) (lf 139100906021037) (lf 139100906021037)) (node (lf 7315726437) (lf 118760074313764) (lf 7315726437) (lf 7315726437)) (node (lf 3490073) (lf 846758099980615700) (lf 3490073) (lf 3490073))) (node (node (lf 10478164982626875818004) (lf 1080943082922508304) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1695823) (lf 9298167915131978907694) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314358828) (lf 1004421476105519154) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3342663) (lf 972885277557686308) (lf 3342663) (lf 3342663))) (node (node (lf 15503581351) (lf 9298140877041540218896) (lf 15503581351) (lf 15503581351)) (node (lf 51132995510293) (lf 119860995244116) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315731) (lf 1062958376529264710) (lf 16846315731) (lf 16846315731)) (node (lf 3178869) (lf 882803389674061874) (lf 3178869) (lf 3178869)))) (node (node (node (lf 1138699) (lf 1008895937198424092) (lf 1044953867785830488) (lf 1138699)) (node (lf 1548467) (lf 131951865233436) (lf 1548467) (lf 1548467)) (node (lf 12839492374438441861148) (lf 1004393986301149204) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2105567) (lf 846751500763168776) (lf 2105567) (lf 2105567))) (node (node (lf 15944596496389) (lf 131952334995520) (lf 15944596496389) (lf 15944596496389)) (node (lf 614467) (lf 8043735273822407524396) (lf 614467) (lf 614467)) (node (lf 1099008067021611204) (lf 860280998456541222) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3326245) (lf 7969939277134040809492) (lf 3326245) (lf 3326245))) (node (node (lf 1319067) (lf 94567664025616) (lf 1319067) (lf 1319067)) (node (lf 8781650092016033906830) (lf 954865381221597242) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 1004421476776607804) (lf 1957999) (lf 1957999)) (node (lf 3195219) (lf 134148203872292) (lf 3195219) (lf 3195219))) (node (node (lf 129204361732267) (lf 11543085080) (lf 129204361732267) (lf 129204361732267)) (node (lf 1098995421161226388) (lf 138553498501216) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443547861) (lf 1044957722653294666) (lf 16443547861) (lf 16443547861)) (node (lf 3506557) (lf 909830484191166524) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1335431) (lf 10939924496) (lf 972885277557784644) (lf 1335431)) (node (lf 11068532865973856059428) (lf 14227767320) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 66526426882133) (lf 8265123247394833252438) (lf 66526426882133) (lf 66526426882133)) (node (lf 8255332411) (lf 972892981051457618) (lf 8255332411) (lf 8255332411))) (node (node (lf 11611119749) (lf 1008900880973979692) (lf 11611119749) (lf 11611119749)) (node (lf 67623924949019) (lf 6862972516317008347180) (lf 67623924949019) (lf 67623924949019)) (node (lf 123709958062240) (lf 1062930883168428052) (lf 123709958062240) (lf 123709958062240)) (node (lf 8657969249) (lf 7748542312855034740744) (lf 8657969249) (lf 8657969249))) (node (node (lf 14429642887) (lf 954876383787122766) (lf 14429642887) (lf 14429642887)) (node (lf 12027736550504384708614) (lf 837765192497971246) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66528037642343) (lf 1062972118746890278) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359031) (lf 846770192460890148) (lf 3359031) (lf 3359031))) (node (node (lf 2214797329) (lf 79172890705936) (lf 2214797329) (lf 2214797329)) (node (lf 133605361361107) (lf 16912449600) (lf 133605361361107) (lf 133605361361107)) (node (lf 7584194665) (lf 1004418178778546244) (lf 7584194665) (lf 7584194665)) (node (lf 3375457) (lf 909818390368567334) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10000343173) (lf 10939269144) (lf 9003074065242245660740) (lf 10000343173)) (node (lf 855780147877691534) (lf 6862963500321660567580) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15034163412) (lf 12818571356) (lf 15034163412) (lf 15034163412)) (node (lf 68727329366109) (lf 1062968272133914712) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 11745222795) (lf 10939269174) (lf 11745222795) (lf 11745222795)) (node (lf 68723570860077) (lf 1080958476085542956) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876131) (lf 108864469516324) (lf 1876131) (lf 1876131)) (node (lf 3227913) (lf 846758097832935444) (lf 3227913) (lf 3227913))) (node (node (lf 14698127515) (lf 1080987068958376032) (lf 14698127515) (lf 14698127515)) (node (lf 14698537163) (lf 11677925422) (lf 14698537163) (lf 14698537163)) (node (lf 15906726059) (lf 1044940128319766570) (lf 15906726059) (lf 15906726059)) (node (lf 3547567) (lf 891816085010481188) (lf 3547567) (lf 3547567))) (node (node (lf 1466531) (lf 9664659472) (lf 1466531) (lf 1466531)) (node (lf 64327672045651) (lf 1135030259721961536) (lf 64327672045651) (lf 64327672045651)) (node (lf 7852679251) (lf 909835982755938374) (lf 7852679251) (lf 7852679251)) (node (lf 3342697) (lf 8707755008982864412714) (lf 3342697) (lf 3342697)))) (node (node (node (lf 11208351879) (lf 89620667088924) (lf 1062964968028782672) (lf 11208351879)) (node (lf 1369155863667130412) (lf 837755296893321244) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 9224371956382669815962) (lf 74773166784520) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1139548161054703804) (lf 1099005867393450088) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 5570453523) (lf 1135009371618508858) (lf 5570453523) (lf 5570453523)) (node (lf 1135011022429847708) (lf 113261241024556) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7852630117) (lf 6376095780) (lf 7852630117) (lf 7852630117)) (node (lf 3440925) (lf 7969876226739257507860) (lf 3440925) (lf 3440925))) (node (node (lf 10478164998020239958036) (lf 702640710331105296) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 43435743043599) (lf 102258876825654) (lf 43435743043599) (lf 43435743043599)) (node (lf 15906726061) (lf 1062972119552196658) (lf 15906726061) (lf 15906726061)) (node (lf 3260747) (lf 1098986069003108388) (lf 3260747) (lf 3260747))) (node (node (lf 1908903) (lf 9298239956233342550032) (lf 1908903) (lf 1908903)) (node (lf 134704738771155) (lf 138552693194836) (lf 134704738771155) (lf 134704738771155)) (node (lf 2007157) (lf 111063492853834) (lf 2007157) (lf 2007157)) (node (lf 3309941) (lf 9003074055346641010738) (lf 3309941) (lf 3309941)))) (node (node (node (lf 5033517067) (lf 1134996726765027356) (lf 9003074076237361938520) (lf 5033517067)) (node (lf 16443220147) (lf 8265069172313467502620) (lf 16443220147) (lf 16443220147)) (node (lf 778327) (lf 882810540257738772) (lf 778327) (lf 778327)) (node (lf 2056415) (lf 972852292208590856) (lf 2056415) (lf 2056415))) (node (node (lf 10182981044251920580612) (lf 138549404860480) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1663171) (lf 9298113870836938735660) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 860290894061338662) (lf 7047274567) (lf 7047274567)) (node (lf 3309863) (lf 972858889547218964) (lf 3309863) (lf 3309863))) (node (node (lf 1826977) (lf 8043555114444149587984) (lf 1826977) (lf 1826977)) (node (lf 62128917192721) (lf 131953878499386) (lf 62128917192721) (lf 62128917192721)) (node (lf 7449731119) (lf 1062952873400721468) (lf 7449731119) (lf 7449731119)) (node (lf 3342675) (lf 118753430536228) (lf 3342675) (lf 3342675))) (node (node (lf 6862972516324592599178) (lf 94566053412888) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 65426915254343) (lf 8043735292514105196622) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986798647) (lf 1098989367538212938) (lf 7986798647) (lf 7986798647)) (node (lf 3441023) (lf 945859281344397372) (lf 3441023) (lf 3441023)))))))
set_option maxRecDepth 524288 in
private def p25824 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ff4393471f8ffa1c7a3dbc7cd0fb91e663e687988f1b1f343c6472f8f9a1cba3cbc7e30f2d1db63f1876c8ebb1f8c3ae470f8fc61c3a3c4c7f10f111dae3f8876a8dd71fbc37546ad8fde1ab23bac7ef0ee919be401866e8f6b200433747b38ffe19ba3d8c7fb0cdd12d63d984b48f5f1ec425a47ad8f5e12d2375c7ad09691ba63db84b48dcf1ed425a41758dd205d2372c6eb02e91b6637381748d6f1b940ba41378db204da007c6b7001d1ab6356800e85430b9415042a385ca0a8a227c47d089d101623f8404880711fc201440788fe101a1b0c48106c10d962408364866f0bdc19b433b85ee0cea19ac2f706690e5617c8394892f11ec24b449588f61252843c3d1210d45560d49154a29b0bac8a6431385f60c4a2dcc4850b7144c61759130a2770c0489d51138a72444a880c5db220142de17990b6a1cb0bd487250ef890a43ba852c2ed21494246277909084830bb4120424785da091a1bbc48906ed07fe0de81fe840706f41014201837a080222bc48508ad0d2e17f834a86e312241b8436f89120dba1bac48906e90ea618083a885670bac15942ad85d60ab2155c2eb0555076e0dd81da840b06f410243b186020ec21d5c30107550cbe17e832e8833121c20c4417890e105a20ac487082920c605f883084eb06fc13a4207837a081a196c2fd06590ca617e832886570bf419543af86020eba208c4870821104e2438412a2d3161447c445f890a117a22dc48508b51166242845888bb121422e449f8906127a24ec4830939128624184a086630bf41985137860244da892c1bd2249459e2c385b6a2cb04c40ad5163825245863d186d58fd21b52888c10122220c2a8afc7230f0b1ea43c247218fd21c828aec5870b61456e18587490fbd456636687de8663019c28c8330a2af030c05f802c86170bcc185515588f61a8c24b4ef79dee0ee41e983cf1db93bde77b83c707863b7a77bcef707b6409a8a9c2ed017642928a8c3c72051453e34d842908de451c0ce87ab02b21b8e39f86e2a29b18b41565077a25e3d5476083c11eb1126e23d849a862701041894f01a0623c041eb9076a297160c2c084d2a2931e8c3f3c7e90fcd451e23d819d08de125a8a2cee5206a0eec81651439e1240e41e29072a28319cc33d8656a27f0bcc01c80ff22220c2a89ec6a50ad21962157c2eb055d1c1e3988706a277039c1d75139890e120c21c5137890a121c1d451358a2e144c346513383e60ab2135c1b904d52cce1298b32875b0c0407383aca26318b4157512fa25e3b0c1de8ec6a25f0f5c1e28f78a1d31a94874512d86020eb2895c7bd0d871e74361512985fa143419642b185d60ac2893c2eb0c5a0ac2892c545011a0812122c2ed0489448e26d8528a243090488fc58f0b16134a183c2f3060d4476213842517e9446e26d830aa2332cfc5ce824f137d445e3498648a22b0bac2e685d10559444e0db807f03e10c36270830c8e931e743a446cd8f3a1b32888c74b0d9f1cc4367510f8852125a886c69705dd442e17984e10611427e26f909ea2131c0c376510785fa12242438330a20b06bc87941ef80fe07ba389c7ef0e25440e88184e709c640fa881cf5d09be3d7a880c0f107610a461738290a1ff1af43a150fd806a0c2287dc41d084a28c287cc487211e00b409c8192a1ef1e8436ec7f50db943d6217909a8c4f18a431384d2a1e702ec06b50f18c5619721b9c489018e0dca877c62f073e116a876c73b0f4f1ea43d350eb8086038401650e98b021a32867c4b5219e1552873c3db01b604020e3c4dd038d43962838055063d438e0e290e180de1bbc35ec7f10d79437e2c385b4a1bb1a9432b50db8f8a1bc286cc54d096617a286bc1b3038d43563c087fd0da1434e10581c4a1a312d4867c7c10fde1eb2359c6b30de1433631f83d90bd1432e2ce90c98a6615420e4c1b304220722365c6410aa51ad63a386b50d960402863c0a702c2058c0c950c586121554861c7450f8b1f8c3e250c18c8217a285fc59f0a4d42f635a87dd0bd142ee3a286b38d661f1485cc59f0aa142de272803907b60c3285ac3c701ba0402859c4e7039142c60ce8175092e1b943fe879ea15f0404856c6f30f9a1b2a855c1190bf642a60958613214f1b5c3d487eaa14b161c122509b85ce045c2fe82930c261c7c3fe87e48b7318ac22d4557810a029a251c4830945154e2ab84a70aa516ce2d986750b71038e299855481c3038c07081928eb31c4c3f787d686e716441b9424385da090a330c2151e51197e32f86710cc10026004800321351c0624483728d731ae438047558f3a1d523a6c7ef0eb11abe357874ca147001c000850103a51c0e3f78702a1431d3c3ad509f8c8215523bdc6b50ef5427600480010f7713fc18e46b18d621eea38cc6b50e311d3e358874ea13714cc19c47158eba1f8c3bc46fb8df61fc438a50998eb21fbc3e050978fe21bea84ac4ed09de3d7a11fc2ed047d424e76082831e7942461f587168df31fbc37c471785f60c4a382c7170fc61c12363c7a50fa61b1a847c11d023e00b247cc485067e0dca45cc07100e600b2418c6790cea07d412141c58366071240ec6790ce204f41574813902623e440e82531159204e40988b9049e20c2846c5a30b4e405a409c25104b6204a845c05f00c6064a844c25104b6264a843c3b707923be2842c1a905dd) (q (ReplayFast.packedGroup 6 0x17049458cfaa523037406d8d1119f64a3e175928d81e2176c13a528b85d616ec2df827501e23442944c20b19ed42460239090a4ff14d493f8cf6a50f0a1c6904705800600140f8870504d94a0e6548209043a0844941528585d60bb493d52839a3a33dc940c2eb05da46aa93fc2eb05da14c42998207011a34228e9c04723a549f62778716a4f702140ff50ad81fe42b40e3527989fe49de028831ea4eb00dc939c0ff24e342b486b512389fe448a1d6c409075949be2e480df072549b627a83e90625474e27a91d2a4d707142f392698f6e1bca933c0470e2d499627a8312a2bf457c203526389de0c4a91fc427247d4986172861d0f61497e38f8732a4bb497492f8bcd06fa26ea92fc37f06f226d292ec9bd179e0dec5f9518980760c148c481c4a4b7130c19685d8a4b306f40dd82408bb30e9c20c45d58bb217528f1c02d22ae478a92bc0370381495635490fca4a7090c12281f703ae134a928c1af0d52128a927c17b0e011d960d380b10eca126a926c1490c6a116a863c695218d492e35384a0a49304c430e82a0a48f1a9c2b982d70cb94916300811b0525490e16481e9235d4906238815aa47f04642fd84048e531c84394523d88d6056a91dc6f70dd148e613185df051548de274830aa46b0b240ad523381d600b2392c49b245a1c943d550eb810a06f4875523188d611a460d522f86f229da890c19d026611948908496a45b045c2fe8292a4572894914d11d17c5485e90b8a28a3c3186c8f05227a44e108c5f7846317f9489e538847117d146760d1919ca44b118c4f65223834604aa910d21f17ce10bc510521f88461094514521d8bf6183a90dc11702322aea077c117242903ae07780eb032548662158bdca42f10a450f52158d36068c217919ca42714b42d95211827a0ac2907c9bf17f20df45e8520d827e0d1422e51d7840616248eb51f1823647c2905c0850a7e080a904c0850405481e01e80a68dbf0e6420a412782620b940cc81550dbe1b6c36a86b70196049a8f9c59123e548162a18204a407186c325520182561b5c3915179a2f2057a8ffc03f00e91d961b187650f4947f623681a30856431e24b90c70c9147ee392866ea3f307548c951f7a2ae09128f7d1ef073219ec22d51f586020bfc22c51458aee45128f9c0c7048947c63008290a3df0e6422c8415068e423a8f6c33f0ce219d422e91eb83061c028f4c7f902b5479e36a86d8a3cb010c05351e383ea090a8f0c133089d477e0c1845ca3bb1464033832ea1a7031c86951db8d621d0a8e0c2eb238147660c180d6a3af1514380516f8c5645ba8eac5690b69474e1f78716a3a305241575177840607fc2a291768807109408c849b0806473e3c187a282af03e40ab51cd8dc21cea8e5d189061547263539172a38f1e043cf849aa35b04c48d6413b827204ec01651ad858246b28e2c1170255470e301868ca38318c415785d58baa1a328dfc529237b1ac437751bb8cea09128dcc73b236f1e9c24d51b580ba01d28bdc1f322f6060c89351b382620ae40ad45ff858217fa8d8c67d056146be09891ad8c3a0a8a8d5c53f040146a627a8716a34f1aa48b951a58f9a1cd28b4d169067e03140608459074200b28d1c7b30f06101a8a2c0a902de45128d0c62b233f04fc8b7519d89364584095519b8d621f0a8ccc06b232f072c0f251958d4e43f28c9c23f048a162c102519189d2463e01d918d860a462e86b91898dee1d2a874c2ef21d204aa8c3c0b706c9461631a845ea30703e409451818ad616ca2ffc13108e2067489045798e261bac13585ff0af21ec28bfc0b901ad45f605d917b83e6090a8bcc6df0daa04a28bbc14908b91fe637187f8a2eb06bc05e80d6a2e706b42505171827e11728b7c33f08b945b619f916b829218d422e51458546079c12147398176090a384c7090e7144ce2b685f10cad448687b815aa23702ec873510fa1da1262886c62b08b91f5639e87d4a1fb06bc25046d38dba1b4a874c6d70e75439e2c38242a1a7164412150cd8ef61d1a863c7cd0f4143163d8879ea167015c02c8192a16305d43da50ab8f6e12d2842c5870481200e0f382a29003010c86347ff88f642c23fec2f321891fee17691208feb109c85547f39dee45123f8c69b221d1fbe26f90cc8fd300d488d46298c5243a23f1c2ed22651f76171910c861b0bcc18647d385e643f20f7c53903dd1eee17a87ba8f5300dc85941c989ce07220e3c1b3038d1e7601c90e68f2313748694269837209a20e0c1b3038107b60db81ec83e306dc0f8433d85ee0cf224cc47b09310c6617a8318863f0bd418f429385ce0a4a0e8c1b503a1074e0da81d2839f06d40e7433985ee0ce211bc2e9046d070e0d981c283d706dc0f5426d837209b239fc2e321090bbe17182ee86130bcc184430585e60c121c9c2f907250c6e17a831a863b0bd418e432185ea0c821c7c2f9071d0e5e17c839687230be41c8436389020d8a372c73f0dc91cf639f873c8e5b1cfc39647258e7e1c920bac7a902e91b863d486e08ecf1ea43b347318f521e4236bc7a90dad003e398800e8e231cc438846f78e621bda362c7310d891c76398871c8f371e743cd47718f3a1dc23bec79d0ef91f463e987d08ecb1f4c3b247098fa61c223c1c7e90f051f363fa87f28f631ff43d846b78ffa1ada3c0c7fd0f011d8e3fe87628e4f) (ReplayFast.packedGroup 6 0x463c1e283db04f638ba696c30b21861542646c03b251e323413d8ca319ef0f0c8c64b458e9242da13fc27918fe00dc5a28209038a1bc43e2827f1a5208843b08b371aca36c42988ce38aaa19146d24c4b878e16fc860427f866600dc9478d9b168a08240e286f30f6e1bd436686ed0eea1c0c06e81b503ce08b40f78d8f04fe0f1c2df90b50bd20e542358da484ff36dc13f835104512d1619982ed250a34a4105822d15452cde17582ed253d2a061168d288ec30bac176853f253d1ace13d8db686671d84540833309ba312c67b8b37250e08643598ce30a6a34b46658b450f7d338e199859d150213745c146b3966e4a1c69985350d652cde540833309ba312c67b8b371b8636f42ce8533170608241098c751a592e0e0e190db0aa12cde540833309ba2cdc66587bf0dee070c10c8a80966f2a046258ddf0a661acc104821318ea34ca359c3331502137435981c28ec32cdc5408761066613740e286ef0d62338c5c1835318c63852671cb83069e0d4c59b876115020ccc26e8c4b19ee375c6e18dbd0b3a14cc65fc551197e1f2a665c4ff0b3a149a631c4ff18a52cde59b8b82988f01bc8958526966f0c0c59b8a8097071d84540833309ba312c67b8b83188e362427f81c50dde1ac46ca8c538b4e149a623cb830ec22a0419984dd25462a041998ba589ba07125c1c76117062a0419984dd06121d2c37b87611502071c1994b8398964aec54047618ec22a0401d8b378432350a3b0ca810666137459b87610eae2d1637b81c28ec3312c1998a810066314c01d800119ee0d4c6c483511b1e1d846ca4b3786662a0426e81c3150200ec37887c5166e2a0419984dd1b6242e429a8533256d2cde37786b10dda1abc1998a81189600cc62984dd069e42fc6258333150200cc629800119ee375c70a8df90ec30d6418e43339896077495f8c4b19ee374c540868b031e0bb46318033188e0ccc72b835306a236ac1bb8df31c1e2e0c1ac8b3717221d2c37b824903890cce54092bf18960ccc104821317490cce95f8c63188e0ccc6d58b830e961bdc540833980660712199d2bf168a311c6258cf71ba6318c540803306060d3c7078df306b20ccc69f807f04261d8419c4333989631d404e83328ec32a043b08cbf8dee0712623ca81257e4acc27183531cad2e9663a8d3e97072a040198308968b14d42998d3f250e37ca598c3590012428484e4a81988e2d142a48b3100024afc6258cf705d61a2c0c7867919c632fc95e8cb925860d3c6568375199616bc6628c75044216741ac80a5196a2e0c5d282b91501311e0ee8c4a968b2cc495f8c4b19ee338c65f8ceb09fe2d141a884db198a332c1ac909d0b4e1abc3dc85269663311c5988b4599720d4c6754b318d1619e495f85490b62311c6258cf7031e0bb46718cbf1972167c1a78375199633141ac8533168a2e94124919a86674afc6d58333069e37ca4e1c24b04aa2cc2199c68b189633dc0c7833306ee19e495f85490b62374c6318e0f0b460d6406789c2a58b13fc293519b89ae13fc2ce852723361542961c34f06a6332c6628ceb0a660d6403f87bb21420ce2623cc4b03ba311a960c25304b62c9a501c25304b6280a623c303257e312c67b92b3197e311c02887d30e961b1403780cf19954afe0ef8c4a9a87312c1048c7504164aec1a98d428ffb18fc3fe518ba3160c2295ec03b006a311a95dc209041631d469452b981b60374658928f19a14ade69492871b1d4ad601a830b21fe01ba3a9d0bd0ea531d617582ed040231d40ff52b3a566137426d8cb8a56736ac2748ce2a5630bac0728274a55f429c09452ad84b6094c59452a787660c2a94fc085040d314e67b82ed09f213fc0ed805b18a54a7637a87490fa54a4e3a592918dee071a943c2eb05da4a0e2a2808d040d49fe01981c6a37f1f5c3f751b78d9a0402856c539067134868db87229a3b10bc60f4d178b7e0e4a67fc4d919fd344626e91bf038d30b62128c2c9a13120405b81749a03036c8564cff8b824a9a67dc77d0de933de1768ca98a32019c0ed4c758982006c0ed4c4b99fe340465483531a3a138c93f8d2118961d343e08cf70aa9312e67f8d0119524a0c1a98d1d24fe0614340834f08ba34240198c4b0006345c67d8c750676110468883e5227612ec189528399fe340494e8cff1a0232a41a78d091a424a0c67bd29f042633da941c4e3038a436c0714d219a2e33ec63a863f0c8a348267fcd1719f631d467f83d5250d33fe654803b09d233ec63a830b0e961bdc0e29283050633fa690ccff05123482945c4e9251300ec952431989fe0c6267dd28b19f634841ec8d1699f74a44654803719f6345c94486f50d9a4a4c07d52ab88124aa602e832e99f70a1467f928304f633ec94580f9076632a4340867924ae1bcc3978d1707ae0f046808d1109ea173c2fc86370cba0b3414b8cf70ae64a02945d28b1a2d4a6e2dd826ca51732a401b92a91a42139c86b92a91a424a2c65484e7252200dc37a86f30d9a1edc08087ef0bd24a6c68e52a9a52232a401b92890dea1b349498100a51332a49449256a527054c949529b8c6e4a6a953c60d07a6179a952c1c525471bd43a48308a543053431b82dea51332a4944929f84124a1294ec3531a394a6e0a682eb02a633fc11382dea5330b045ba5297808a1c5a94ac5cf0bf14a4e1428cfea517))) (q (ReplayFast.packedGroup 6 0x42c1418c7f1afa38a432183bf146103ee72f8e4b0906121421c89e7029a05fc0c380f502ce09dc6ae8ce701b600dc273927101f527a6243848518f90cae243848509120ca419584c100360d2a21cce4b0cfe19dc0bf818713d228b432d828702ce10e2516c63704ee19541418d5d1cbe327467380db0b820f64273803701fe45642f449e98cfe19dc32e82850cad279e4f489e7146611c451a49e788ca11ac51c44398906121c24285f50bda44dc21c8e291c7a0ed45168a2f08ca279a608c487090a118c2368c109827121c2428c1308c230923c4c7890e8532c634486770b6d300e2418487090a122460f8c2106f2300a656c483090e10bc9144c9581ce0ec263fc487090a31fa646c5cf226d31fe07383aa98fb0c048804c6f80ba0caa625ca891507118c5414c3b8c6a05241584c378a662d362708d2c8b8f171c30e826c8fe311ec23685e30fe245243074b3785a644c2590d22f14d927a64f4922513d52c6e1f18312959f01540e94a818efa1c6a531c39300160c7a52bc60d0861294e31584569157135c6658761a37a071213fc27f04d91cbe280804f03a51b6e2f986588c7b425c377415b807648da03dc15b00f6014c2bcc4e900760ecc8c6454f89d234fa170c69d04cf0bbc0f6c0790c1d074610c81c482b701ec1d98053042a0ccc6a48c7f03a20a3414781ed04ce1cbc6d88b1b006e08546a480db0b8a34a410981c50dea1b3408080ff032e1bc438786f30f6e1bb43898535056a30ec19981b505c20bb42e0826d0bd21fbc14d829d0c7a153c0ad8a6311561b6c2bc825e8e5f036c11382851b6e1704397426789ce2c6a0f6cc7f006e35940f690d709c636c43b08d290422495a0f6cd651a9231fc06d803704cd074601b81d11aca294c0f681c094a7036c133c3b30dea1b3408081531b49074601b80db0666295c0e8407b80f6294c1338c7e84ff1c4c37641d184fe1bb486b84a9094a09ac37d81d084ff1be4389827e84cf014c1338b1b07b2369252bc5c51501099e59b82151a920ccc56785c51a52036c15a81b505d60bb45908b29050a099c6db872f0412089c16c82db0f5236c452b8b4d0dda066c31f87130a9d2cde2e28a5f94be34a2397c03709ce1cba567c5c51a520ccc1768ace96370a146db4a5380f6294c0294acf845a2c6a529d19114a60f5c5674a53a322294c64a4acf87aa0a146514a5387b60a14728472fa1ae0bac37a86f30d9a1edc08092a10bd1171611092848a9f09b414d815b239a1f72134c0df04d10b2e274918884d317241ca407b80a601ec6b2803b09d2435c37a874905963604186826918f90b3668487b4859700ec27490d70dda1d846938703066606d4105822d03de0d446b5426987ae35e203dc053042a1f6c03d41ed841208449428d2880f731fc01b8d49051601ec1348db109c6087486b86ed0e0607b46948b37097213242fc41ed86660a5c29a822d03d909a63b084f11a52084414b80db24ae1bb4389929b0bf101ee63f833305d605f40c282ed0c6e01ec6d887611a5236940b3829702a3054c529407b806e30ec271821d21ae1bb437986f10e061c4c39787c500f634a46468b3680f7036c19982e1052e14d40f681f104da0b2c16682690a9e08d4119807b0b8a171c3508151051a42c2562c00d04d91f6e01d84e923151c1e274803b061101e639e87ec80a7085465c8079196a32c43838c6f050e33c427285c1186e014c65692850ec22cdc1048ceb0a6219043ed4053850e33c461b85c109ca32d45678005158a014a567c2970b8209b438987d7159d30de1ea8cdc959f17a4562c64319b91c1e658817d030a03d414581670e0d2996254830a8e3b09b438e86e88e0f1c1c1eb8cdc94c70ccc170822f046242c2529c22d14a5297e11683328e0f32d41758707250a32b414b8ac514be17d453182c316ed297e1758acf14ca0b1452f4acf85d60b0c1648b7a958b0bac5648a3f158a17d41638ace8e0f036c65a833305d60bb41048707195a0a5c1168a5302a63372383c761166e33ac29884e1189501e610a8cb9196233141758283050a31bc67880db007217043838c370fbe1b34080814d00f20b7a61bc4e500720bac2f4863705be053488847078b82139401c82b505e630dc1998209044e08846758cad0a6a08b469987ef0e0e1d2c185470781b60ccc17086cf0e0e1c74007810101fe07b41358131032e045c6684d338072456a668c6b70db6056a03cccf10b82139401c863700a7456c2f4400f836a01e4029800e998b0a0c1428c6f07b633c2646c5310aa91ae622083948d671ae43a5427f83a212b4135421584fe08543594c4b80720bac185874b0e8a1b3c3e281010aaa0b1c94c421584fe32349478cd1197208549588c6f189632b494282210ec232d46c48cea989709fc65c8c8d042a4ac463782eb04ea03649478cd1078616fc6998cc519d6312c6ca4215a51e33441e185bf09922cdc656821519d6366c662c35119ba331403f853908820e5438a833a9b374ae413c8c6e842b132459b8cad0a6a4a3c66883c30b7e366c637827d196a190410a87db8bd21f6c3e2909e9b374a3c66883c30b7e2d143ef85e90c82365613b8cb49b13312c699cb450fbd323613f8c8d09ca32e2646c27f0d6709ec678427f84fe13a427386b284ff09e413f8d331919350e29a85509a7f00ec86b4d33a51e) (q (ReplayFast.packedGroup 6 0x3741e3839301fe0e542f385e90232182c30d91a298f7315c1ff84ff0a021b3c675879298af13fc2808c5718f60ecc1ed83c5193b1e3c64684ae98f7315c01c8c7b180530f62438489187a0cc461c4c7b894a463262bc4ff0a021b3c3c984a50a3a07446018d1d18a600ec2578cf70f1d28ce93490d68d9f140427f86cf0f1e183424746cf8d9e13fc28084a509f2121c2428c7b095e1ff464683e30b9e28cc1ff83b101b2007489f9107024a341c0ee8c5698f71b3c27f8501094a0a1c6018a33006e03749398125088e1eb666e81dd1a0d1ba614383f28d9f13fc28086cf0dd21e3a367c3cb0d9d1ba61d984ff0a02323425783b50d9d12c66a6833119f912be24384891a260cc46e54447890e122462b8331189907c62438489065107261a881c918f631e400786890322121c244878f09b207c429f8225010a080c1a9844706620912223ccc31b8e363401d830923b61eba0f8c00f0f1e1364243848903e20cc46618dc11a9a34bc0d982f70b8214e43d686b10f5e371a0f8c00f0f1e13646558d0b1a0e33f467c81b305ee170429c86e90dee49fc66e8c4c839331ec63c81d1001e13e425884af094a140427f8c030f1e0d4422381c91a0e33f4883804900360174626803324fe1bb437a86c30e9201bc06481f119f201fc35680df1a26331463f92a707fd07c6021867f030e14fc11282050aae059415741c9801e19fc243818709120cc40e4853f044a02141028283055d072627f8d4d06a2111c25684ab1a5e01fc1418d69052e08440f887050e061bb40e44c8b8df21aea63dc27903a1300e243848918051e76704879d1b993036362875697ff2ffc2368c0c98f30a1c0e84c5387da44e23fec3e718fd07460078a3318e613740e88ca106a6320c01d83090e861ac464587af89ba314a0e8c00f18e6137464e81d1194e1ebc6438cb5069e31e46418213193200ec3fe47af98e606cc0e8800f09ba322c64e8a33194e31ec17b87af0f8a16742a6863f193107460e88c9d8a6614d46438cb518f107460078c7303a2323c64683e30766320c10c84dd21760c120e8c54918e6003c3448677090a07446418c99069e321c22085af191616745f641d189ba00ec184874b0dee074263dc487090a16fc2e08c8f18fa31ea64ac4891c5a38146f38dcb0b3a1b8e1ac8bce8cdf1b8c3374b099612293a63bcc3108ca30d2584c483090a2c342328b0898cf037c1364c4186b20bca616cddb0662347a605c53f0409300e28084ff14c732ac1988cc29467121c244850109fe31dc1988c848f3b1214244835917951246243848507570f741d5448f8906121c5fa921f17cd11261f59138888f121c244850109fe342c1988dc0880312cc2558a6287ff121c244850109fe0d7e68283311b190d76241848708f212142448bd117ea2fbc5f3835f06ba12442478449088e10041ff90b08f27121c2448d15066237323c7c487091234941988ddc8e5b121c2428c948dcb011c36cc4f30e2d1b3e24384890a0213fc68c83311ba11ad629f8574889f13d49334269888209a218ec6b5060d003e0078e3d029f120c243843c81f71f9c3d940b58906121c5f1837917c9003e725831d029e1d2c367841b01f636bc05a83b3090e121464e83f300720c048808d5d01b6003c6be81530201003e142800e863b0a1c007414f81f636bc05a83b3029e0c1a07dc0b5001e03ec344867707c60fa41f78e4b1c5238f464e812518ce33746ea83fd069e0d4c6fb85af1c26110460140b5801e02d46d784f51996003c05a8daf09ea03ec89c8e3d024a0c4c63340b5801e32347148a3301690bce02a8507063902d607d8483090e10dc5ea8bd9084a38f2007ce5f0cfe19dc242800f1b5e02d471e8e4b05e60f74714834f06a637dc6968e5a85e702d489c8e3c816b003c6d78e5f0cfe19dc241848705e60d4c05a42f381f6120c88e40b59c96384c72d8657091a18fc614400f9cbe003c1d980b4801f003c0a7c03b19cd02ce8a48612801f397c00785bf0166139418587470f6e17a472584410c7e37dc1a88e5a801f02cc72f84e506161d1c3db87410e261d2c07d8c41090e11e42428e29060244046ae85c1001e327463f8d1d1c7a179c7258e5f0b8203ec213842f0906121c2f4846b02162a32007c5c10d9e1394179879d01b617a42f381970266171c136826b08d6113c16081170f1e1e4c390872d0dca48b400791ae8167397c272830b0e8e1edc3a586cf0e821c4c17980fb1882121c2428d331c520c048808d5d037217047258c2d1a3a32743ce80db0bce065c0a7826b016611c42f440b38906121c23c84850912307c605811b247e02cc3c186d89a3b0f8463f4c2d81f6120c24384851c7a34746168c229a3b120c2438485084e347269fc5c10bd134ce72f84e506161d043ba85bf072a037464e826904f2357205ac3db078602d464e40fd8d9e03f2696c657088218fc5f84d278a66110419a43ab875644dc00a84bb0e2d33c61f18c8c99d70fa489c4cdd890e12246374cd1a17a1d1a665d267193933161f28c7e9513120c2428a89182e119460d4cb5890a122451cc08d0a8a0d2a519c3bd1c9528be00d80a6816b31fc71440b3816602d435644398fce184a07dc0fb1c96120c242843913ce05fc0c38a2f050e059a517c28501f528b68d2864681f703ec64e8e5f1c96120c242843913ce) (ReplayFast.packedGroup 6 0x362479e84f5061e0d3c32c8f4f1e923d0431f8c1d181e0f2c1ec83bf06b23d1c75f8f45075a3cfa6cdc5a715cd13de2d3851d0972135425b867d0cea3d3427b820d1e5a0214101822b0b2208ec78d81e51b123d7427a834f0cb23e3c7c38f6d0c86303c1ac8f651b2b01741964d898a02362227bc5a70cfa19d427b84f5061e19647c78afb162a178c58944f78b4e3d3428e84f69b13149c3dc87bd0df21d2485183089afb1c4c1364d798c3a47ea6b5c5c101b609b26b4c6f90e5d13de27b85f30cfa35a458a827b15b60abc163813d149d35767a18d5d04363dd26aecf430db635726b4cb15159a0aec56d4d5d9eea167c58a86451ee134ce7ba821b1e851b6e33e86750db52e0e2718b829a5b49648f14d1da23e494a3f8c6910fe1346e270929c9a0300dc680476586f61d9268ac19d2481344e34a91fc8fd306743f4412188460482609c03721ad0f9e1e083e6982330446094d0f89ae432a684c2e91a11342e23292309a0f10bc90c4cff8d3643d25d2c03317492c6e27a8b1a8bb3180c2ec4cfd858249221d6c3e1075907be3169246836f06dc0f747a983661ea239fc6a30e7d237e112920a863f0c7c68d487f99fa33fc46f82b910fd33fe15d82c710c533f646688ff0582219a67cc21704163eca67bc4db0fa5339e8c981fe99971424285868c993b06cc35686ed03811fc621487f0992b17f41484c7b83e630ea63cc0850102090a62bc399189931465f589b906f62f2a626c13f08b5312e0d6849e987b1a0c33e85dd229530e600e811d24b530b6288832c980701840c94a7184b2096c5684a638a02074a426c27904ee059a425c489017a064a3fec1a102511fa623284968f7f212c42684d28f5b066c0d281a1129112be21184ae8f2f1e5c3bc479d8b12134a3c9c33f0f1f47b4250817702f61174367c67d0e011ae6058837d0af60d92305c085040914a633a867d0cad13f60cd91b2895f1a6c90e44019c0232d46a3435f890612145f58a7308e22fc2090c69b0346471c91f40b586be33c40908401069e1a2433b8487091214741a985af016a38347128df11c9e16741ac83fd180902d625786890cee14742d78315090e122464a83fd08822f2405a8de2895f121c24284af07fa2f82257c6890cee14742d78483090a38b4702859d091a30aa200c14f06be38e41a78ded19e238842208121062a0d3c3ce8dec87cf037435c435f8a3a31e413d840107ce0d7c26d913f01b212bc27dc0dd01b6354a257c487090a173c1d8440187ce0d7c0a784db00720c2c3a586f708020f9c1af812109b600e418587430d6212bc2139122895f120c2438be3090e10bc5f34401a1ae336a1f3c14f0906121c6d183e7095e100462844af83ba0c7a247c037215e435a224cc4b1509111e3c087e487cf147463c435d8d36448218fc31f029e345218fc1210906121c28e831f1a0a0f9c1ae8c4d08030494512921f14410f9e243848903a233141a78d131a160ff45e483591a1d0c7e090841b03e2147426d8447063e074465581b30802344c63f83e70892123a200c2f507fa0edc18587410d5e1dd420086eb0b7e1724692828119f90c7e68c84470242136c1af830b0e821abc0f88483090e12142578be117c60c7c232804900a229c462680a1013601d2257c12109b60d7c2418487090a0ff46898301220233f406d911d227d111e01d8caa86bb0d741a78d0a86bb048461c8d1906ba111c692435d8c1a0d72223c34f1a16121c24284f51a322c6c2238d12889f06cc3d4910903dd1126692860d1a29111e1fe844117c10d7e1d9913907660d7c64684471caa0f4c71c444787b20f34723435f86be0eae1e683c11c410d7e71283bb1c71048609081c9890e122453141218f5a111c0f8851d09ba112425781210f1e0d7c22783ab039200cc27d83c724e6049463d435f8f5a111c01984dd21ae0ecc22484af02421e3c2df82f90f5a111c01984dd187a07c423c851d0dda1bd437986ef0eea1b343a487b70d621fa4293852906be166430686090f260fac30581d0889f00cc26e90bf04321efc37b8ba48757121c2448c2c8243147463c8121076613f463d412189f6112425787ad088e00cc26e844f083609ec1d58d0121ae048437687130eea1b3a227c7ad088e13ec01984dd0f26049493944498f5a111c0198487090a14741809101075611243c78c8d0ffa0ecc1ef81d11a0204943c94449890e121418091010756113c3d6844724fe1bcc3db8cff0891113e3d68447090e12141809101075649fc37987b70b82137428e81d1089e34742f3860d0f250d7e243848906bd113e28e81d1090e12241d98c7f095e300c1988c9d089e315c6c6444f8a3a07441d98c7f095e12242438c030662113c64ec78f077e3742601c51d03a20ecc63f84af18061e3c1dc8c7ba2721e4a601c51d03a20ecc63f84af0086300c6828c57876e314c3c94c03876646a2367c5c904d60e4c922860122bd13ee06e80db09f612bc2ed83aa89fb0ecc1e983bb193913ee243848501b203741d884ae896305948f24449829e1e4a1ffc4dd0f5e46f486b43ab890e122425841f189fe140427c851d0d9e1e4c62b83ff03e2341c0ee8447075611240e843ab89fe140463d878f0d9e1e4c62b83ff187a13f427d84a5095a121c23c84850062300c86b86ed0dea1bcc3ba86cd0f6e182c1d584ae8c17)))) (q (q (ReplayFast.packedGroup 6 0x86428e81a304ae15dc77887a5220310bc5ce50ff8b522cba778c25706f23bc42c88b908f4b1a7c3d2849a9c7b27e471e8a00a1eb10ac2178afca047126c3d1879f0e421d8c1b2902315e943b68f38128836f06dc57350e981da064a0dbc1b70d8e2b441288aa30b222b7c0b48ae506f22ba4865c9f700d603bc55a4a2f8d161a248758a2ea18b0de407741b7836e2b9a860c43f073210f20dbc4bf0d8e01b42d481b7217f2b94834c37915be16446fb4eaf87f610f2190c507064137560a48141075d06de0db84ed0b5219f433a8ae515a22ba404d8a4313ee1f5415a82c71ba906de0db825115a106de0648aa303ca13542c881d5185a3abc2cf81b69d5f41a4757904300662e9402890e0a1771b0c03750b98256429c307463d959e18f486b50af8a662e0a827c63d159d408e9168ab69f8b007403a4ead9c12006a747cad304b625e2743ce8f04763a1a0dbc22b03ca3ab411d80331f8a07143768703036e413c1a792892045428e0f290a184763f1c2d38fd08d8f382485040d18d8e0342567c507159d428600d8ae68b4b2acc12d89708b4316942d0509d8336425e16387dca12b04cc8f4920284ff170413f41698cea43f20afc67d0cea19720aec15d02d2057a849c037038919be23d866f1a291ece30d87b29f0b05b40ac4f77a1ee057a7b9cb9d04ae2fe237fc50700aa1bfc0e94f6d84ae09644d44f6584ae09644d84a63828222e24c8c6f914c5262634e8e708a97264412b8259049a2622036c54b03c601b2738c1a121d113de02a8a6280db13dc2a58e710226034c06a807303ba01ac0368f1d097a1a2c344867519d21f440c980850222423c7b284a3084b289c5f28f47084a2fca7b2c675094210f27a3c2b51736289c0d0812b0daa1cdc3ee873f17f646545f94f45808201d2793c0590831152e036854b1e3b3c74778c257049a2c9a2a5c4f700da39c477881df0fa2164415a84b90b52026c30582d30a963c2e5fc8a2717e610bc5fd8b9b17e629dc2388e0e8a97095c5cc8b91173e0de42a58f749de339c403684f702260ad47858ef11e3b2cf41248b9a9de316a40f286830b2202ec0ea8ef101ae30b45f98179082e289c2128be49e17044c15a841b1de316a433e8675013629dc5f98b9b1c1e11c42378bfb22662f6a75cc149056539d65fc842f17e539c6704806c9cbf3e041078f269c13392c7044e2f817e38ba08ac69d0342045272dcf75041e3c9272bc2ef00f2184a728c04f1b5d392e12c8257134d2dce08c811716e538f62fe87f099d3060c674823e9c1326f412a8b9a9387341c90b49af8d4644824c8c9c3135e09244c84c0f8062303a517ce09145d38e6217835c9c27418c2cf90649c13169c2d18f0a945f3bcc2cf8ef08f9f1a443aac5fd022e42c237dce850d93033c7bb46bd8d36068c217849a8c130044517406d80da2b9a2d2c42f084e2c022d0c9ff161e1094582411382263e2c2d38f7484d706a4704401b94e225da009c01300350456916925f05dd044e2d1859f1ee501b627b860903c6077c4fb857709aa0ad4142828304ee169430484ef00da168413590931d963af47328eb90b82013c568825104b6068417787370daa2ba408987fd085a4ad2089c113022909ae2bb84d5056a0a1414182770b4a1824277806d0b421af47428e791cea39c41ed80db0b822b4412881a105de1cdc36a81150256106c1fc8ae0822b045c08a826b0df6073a35ec5a10b460ad414285a5024a048c568825104b60bbc70487370fce1af430985fd153a25c48828abc8d7b377c5569105161d16a60d784b9096e4414709406d9eba3e3c7648f391d063c6c01c83db01b6013c3aa85a91c2a03fc06486c90d7a01b22d4c125024616a23aac0cf256916a63aa86a10b511d5656e8ab30d321f3a304c2b5050a16943048f8a8dff1bfc3aa90e499d30a9c04591928c13168c7b945a58aee167c2d28ce919da3e3c574860915a227dc0d082ef0e661ec47c385290c722baa3eac1a10fa938be042823e9c53458c24d4e1593ea096c4a547d5885e38222d4c5a90faa0bba709c0d7017a164a707d15521da1cfa704c6a323721cfa6fcd12b00dd37de56882511545377e56e8dd784b626126e9c6252189370e01180a6968b065c8bc496f92de094c128897492df2a8412d896e89ef13dc6e18b44816702cc24d4dc39b86374c2768f4b0cfa19d432e8dde9ba713b47a586451f09370e6e1821b15ce370c6e986411bad37ce2fe86129bbf086c57544398bfa10e26ebc21b0cfa19d46eac65915d5374e7c681e31d0a077c78e804f212a086c26a8ad104b636ba6e1c67d0cea196425c84d51e963d3c2778f3d1b86083c78f8085040608ec78981e31cee013c6e98b9b04aa36be01a8dae9ba7095c2a58b9e9b8f01748944dc395d618fc7a44dbd86f62bca6d7c06f21fe1f4a6d5d1490935369609e82ae968b13dc5a284ed1f152d167a6867d0cea19645a28da504ae0b145fd4da597363d3412c8b9f0592269c6cdc09b14cd03ee07d8612968b19f433a86591f1e2d1457547cf8bfa16a430987e70f9d2d167a686431f0d1f4605d823e8f4b1e943e885a88e370a541368b450e3535761278aaa991702ec0d580d68037006c03a4c1d806a303e027872f191601ba27bc4bb0972135433e86751aba169c27b8d9b0436083c78f8085040608ac2c8823b1e26) (q (ReplayFast.packedGroup 6 0x22344478ab32296045c1b08c9515ae098c18b472595aa1c94559499187361052452c5670cb120462c0867d055e0ac40df82710406009c8a546c18ace195a30ac61513fe43d458746158c2a1b0457c479d95f61c9455f472f95862bfc392c11722411c660d187f08dfb2af455c8d1315851ae629d85748c77150490446018cfa19d432d45c79f0a04a22dec5090a5d169600d8df68b43094451d458b8b1a1e72290c44d06c505a613882ae82431a442f1860e8037006c2c38ae6803704840b4801a89ef2ba44fb842d15c1101e09e8b3686c31f9c08d85df24390c5e33e8683073617bc2ee412182422b9214cc043021d048609089f6823f1054208811f0659097618082fd082104860d1869f0b2216f490d85a10242169c1bc8aed15a63a3c57a8ab700d602ec6f980d70fd61fb40d587a70dae1cf452291550252054c39f41218b7a168490d81a30d3e11ec2c5858f0b2201b42bb8c2d1c521e8c3cf872102422b745828ac10c760b8c12d826b0c0247c42dd88a50f62036c14c8d7d0d7504862de85a1034630b43d187e724361a7c8ce858b0b1e1644115806d0aee048406487d1114a097435d82e304d61be418b8d210e5e37ca18bc1a311122adc55d831709a504860d18c2d0f461f9c39087830f3e1a7c714847b0b4a0d841738d210bfa37cc64a8121243a43dc20387b10a4213dc06d85bf0dfa1edc38c85c70bd116f61fd81a30d3e1644115857706c2032455a906915d2045c69080ef0bfa10bc8658e29009e1e8c01887e700de184c4c886ba8a6f045c8278d210a3f303c6f9425d8d3e097455987250e1a413c6b48df286c3068c34f847b1bbe3a3c2d285fd218a10bc1bc82e7022e30b46908e290f461e7c0da86ff009e00c43f387630f621ae41b0806f1be6183c2de853710221aec290851f0dd50c5e2dd90f7062d229e0df83010bb6134a452c5a10346486c8ce8e29006201bc0258051009e408a44acae506f22b7a360c61521ea27e231dc8a5114e134a202c895112e134a08dc601023619f434187830e42101218bd0cb0f461f9c3cf842f08f617ec18b921d0c261ec436084d90c7642f2890c42b034603e48b19146a1ef10ac08c8121243a0f1c71447e58f021f943094fc9873610fa3e8c1bd03761f42576c1a30d3e169c1bc8af50fea2bb218bc1a321961e8c3c186d5085e17ec08c8407242a04a418b803100dd198e8478416880b10148f8838904c6177230ac42d085227ea308c6150cc61842556d123049244724c2c985049e2ab27e3d0f71301396e7e38e5a95474484551406d9f9201b2891d11d0496269a890c24f12ed4476593825513153f3604482029cbf48243fccfcd1cbd056630d81330c921fe40ac4b958d220ba45338b97172a2e440cb847d0c3604cc888c1190bf60b32887c1191ce1442616287dc9f8f082c10c8fc69f9b082c10c8fcca20f18640e6871ca2030f7420c50ff858e29327e4c52d1f91344e0d187f10bc619a46894aa595a6093c55249ef93de093c4fa50f795b2093c55450d5a55e183a865c42f217f1a6c24d4fc98ac616ca7d1cfc9045a3e8a717ce2f2325303e6078e2892f30dfc1bc8978a15743dc24b50a386a20dc2606c05124f2303403750a180ba0dc2827c1170d3203bc91185a70dae1fac6f94ead82ee116a088cbf9085a2f6a036d0a1209e3ab40368255137901b60368ead214602ec08850a3a142413c1248ead167942867568b9aa09f3ab45735049a1aa04aa821cb15149e3efe23882c71c1d3ab675681691f7e095c8218ef11731410e7df8257173201b47df825714261a7c12b806b2202441c8ce4fbfa17e3efa7e8c11723393efe574806d21962b927d0c1171929392e0ce82bd22c929c622e8457028644b22d4c6a3221e1cfa11ec69b1a4101b65388e0900da08f45388e4b0b523e827d4c5fb080d3e8627581e50396026c7a3ca2717f22dbc5f98a77245a0b0c38f8e878e661cfa725cb9b047b29c411e8e4a9a43068c4b74c2d8d3e126a11ec06d09d630b40f28591047a29c412b8d209b2b42ac2f44d21839616a406b8195173a2e645c88b6114261a641bc896e94e32b9c6908a7104b625da538cd2114e225d2690cd2115cd1c9656c89f503461c92690cc2d00da13ac0f2823d01ae06542d481cb1a411c964fa8ad915662b4c56e869f06f21c92690cad115ca27dc55a90bf15d21a844b7d22d085e34822a5c54b12de260c6aecd5d15b530b678e8a2f9bee2b9a0dbc9f513de09444fe406d836e01b43d2ca270c7b095c509442580760c2a036c4bf0d8e43fc05d863d00da06dc1058219042e1e94088c1dd0fa201cc03584bf097a12e4345867d0d1219d406a80850c1622e40a081930222423c07482af1e8e109420d84a28f4b164406484d50f4a07940e581d504763a1c6168fd100663efc0288df925891e960ef87d10972182c276867d0cea16a404d8f0b05a6196231ec7a5036e095c12684bf00da086436384bd09aa12dc85090a303ca01c487f859101761f446ca80d5145e18f401b85a721ae3ea482790488c7b12f426a80d5145e3e8482180370c7943fe78e81b6a14706dc12b824d097e01b410582190d8e077485190fea143078c2d48b988f4b12fc03681b70f4a068c34f82571de2440424d8f1d0f461b5485081e500d6488c883c11716c14286105821921411e9625f806d036e) (ReplayFast.packedGroup 6 0x2eaa05bc9ef24aa01b400d827302ba092422685850dba04bc5d188f311ea452c05b8481177e065c17481b916f2490c098872b02ea045c5b341b989021a440cb82e90aee26141388bbb062e04cc30d9111176904be036801b04e60574124844d0b0a04bc48188ff174e452c05b88fd120210bc34d847b0766065c174857703722dec0f48131039a2daa0dcc98504e22ef418b896f02322ee2097c42f0d3611ec0cb801b049201b433e89ff08e2125c3d1879f06ba160c0dc812f229506e60de81bf11de3ae4466412f876617bc39285bb0fce1c842bb85fd1be63e8491683610c1e13640dc8263045e04bc18b88ec8b070c0417f845711e111362c08583056a0af4164890311fe2dec22684d28dbb006c0ae824904e61b745df8bab0a6e2d9a36ec58100360924036867d085e169447488eb1762452c4ff8b7706ba09c45d4814924120aca2d2c42f0d36065c07c914708de3dda0aec15d04e6222459e415d84e62cfc4f782730dba05742b389ef0b6614748ca82731676065c2b3801b0cfa19d434d842f0b4a0b0c17787370fce195c2ef86108b4b159c036867d0cea22a4456914b0eca2ca42d282b51021169603688ad1152452c38f81310b4a2c7a0aec27302ba2cfa398c365169505760ae89ef04e61b7604d8a5482bb27bc139815d24aa065c00d8b2f16ae1a7488487370e761ccc3c187310e162d1c0368727116a22dc8a58585168612042bb86dd1646498467e85fb04c60c5c5a846dd916a22dc8a585ef04e2261444f846b16a905761398b41085e1a6c0cb801b00da0b2423884970f421eac36e873d06ba442459688a9115a452c0ae89851c962c7a0aec1970d3610bc23884970f561cf488487a10dba0b2459480f902b927fe23892430e561b8472549ef84e6006c4f7824b0492269a4f7d11d00351c2e21683648c47160c2c28683083610b4915811f12222f64487861f8736452a0e6c117039908de23d8dd30fd107362fe82e9016e342438587eb0f6a08dc6f9860f0c3e188c0e684d91b2926160a490ee92df119409987fe914b01ac09548a18602493449d489fa29630f418b8389073e48fc8f08b4e913711c48558d149113165431ec2731e3a006a139c67504e643f444442738c7a09cc2c38bf2911f4abc309463d8036095c1398675111243f45cc45378d22065c21680f90bc6046a139c2730b0e289c139863d003509ce2c3827317f209cc00d8257173904de09b841884e7006c03688890a6e223c2c387d1085e16445b78b9b122a045c88f827300d62624161809b164109ce5cd80bb0916035c04d8177012e023c5908f4704e60b0c0e58f0b166e464a447c5870456032428f8b6e8a6f006c778825711120324115853716c122262c38e09003509ce26884cf04e609c48fc802c8a3f068c86587a30fce10bc34d811712de147c0774883841e3c7a408c5ed0cb11ece168879c8a6f068c86587a30fce10bc34f85368f3b09c46d247258cfa1a0c5b18b6516be0e7c13885dc8e3f03e48a7471d9126224426946fd95462b422f0c51d1be5171e0d3837b093501f60cd82c70fba01e4090401b80fa19d487e8ad100362a8a2d2c2d3089b160433e827111110d9607c81a1058e11cc3ee87370e761b5437085c6825f17f408b82e90d22065c38f86b70f6248b464a812f220d046e08b85fd21a901f64fb8ae90b4a01b408d807d161a227445085e0853f17d432d407d80fa026c08d85a500da1bf438e86190d3619f433a836509a217b414f844c880b09c48e843658b0616042028365022e448442d885922951c76171869b034611ec2d2801b1556293c55f879d022e17d430082b505a61cfc08a8acd0e6608bc09886b68dfb1a6c56d888d111e29048a587650e4918662fa872e889b10bc34d873f0e761e9c22685830b0210148a5914710b517868a5844d8bda1cba14fc2b51149046e2d2801b00da15dc08d8b0d15b222744508b110b02161434e81a122962bc4240829f10222b2c15d82ef0e6649842fe8abc853f12042dd8ad903421a741718b111552226c44f867d0aee293416382ef0e6e1cec39987210fce2af408b85fd022a325468492610f620734131812d026604bc5658619160e0acc38e8203011a178422f860f073e185208dc07d0136113421785a500da1bf4575842f0d3611ec2bb829f05c63efc51e885b10b2045c2fe914b0236098c1388c951af228fa08dc85910b6452c2f78577062e30f4524839f02361ecc525429f885e1a6c0d18a4113fe11c414f46fda0862b6a226c5a5003601b42bb8883089a204457581a30dfa27bc3f885fd15660aec55846fd8d3611ec37e8d130bfa2b5456492611d0d204609e82d110211136217869b034611344c287f10bfa2acc7df8a3c93df2b5415d8ac8930b2b547df8a46911320441568885828a080a441c1a3162a2bec3f885fd157d1d962f5872f8cfa19d436046ff8312035a226c72f14a10d96444888722950a7e3d18496826f3f2420b407d803604dc03e89ef129504de4c28adc80fb25dc00d8fc7085e1a6c0d1847b0b4a01b42bb8d5d0b0a2a94058837b0eca432c3d1879f0daa1c843f3876306ca1bfc174824f111a223c55989ff2296045c2fe80ef06c232546f9872502521adc3d8927901b601f414f844d0e9e04da37fc1a321961e8c217869b110a220c54e914b1a420d8437f49ff8e42))) (q (q (ReplayFast.packedGroup 6 0x256c3d682c714910c96192839f933226cc4d4853712c10c960d08a49064a0e7c684811712be0b1c4d0439f92ca0b1c4e3432592ba0b1c4ca4133913e26c44ac81a1026501e609b85410a5a16ac0dc851d12de02dc416822900f20ad421d841b016e19d413b828305b60a14192872f073e0c0417d83f6873f106c33a914b187a12841c4839f032a187c509824f108a28a230fc675094206542c285770c3e2c9c5ca8b9e8c3f1a741278a290fca17f458e43258c3e12840ca888911c501e621d8821103e452c15a8585083619f433a827705b60a1461e84a107120e7c0ca8325129e01e44ac4325826601e44d589b30d221f9203cc69d149201e41924133936225ac4f08993138a27542358132905b16ac41682ff05f60d52416c52d0b024a7c04281bd0cea452c18bc271144205760bb84a0826f150429681b9083625bc05b843f087a04dc13b815d062e20b4311c623229520b6471824f115d187e47d824f1175057613b82db062e20b40ae861e905b20ac416914a82bb20d44058fbf103504de2a081b9087a10fc2d5896f016e08a40ae82fd026e188e458824f11cd05762c0929f037a14b40ae914a826f160494f8085037a14b409b81810c4506e605b80a5037122b64ca825113bd21461278a12908b17ec5034765945217f458c41b98cea12740dc471f945229242fe873b132e29344af4623944209c430fc821229504ce44f899f13c2045c16387dd0e761b8468484fd0266269455289d48a83188c4b78540837306e4284c5ab0e3d081e103861f131d081e3b28253049e2eda0dcc1b90a12081a3b2cb2b04b62d4a30fc9ab04a22742284c50912de1a2c29689510b0a1a0c454825d023e187c50a824f1411187e4e188410c3d1cbe5ce824f167d1b7650c824f14191a2e2a08623a58229722a0c9bd134e09444c5444f889e15045e0824f16b115068448b32889f1a2c4ee427384e6280c4a7825112990c963098df30bf62672139ca1712ae093c5054207816e25bc0f182730a5a06e40ef80a3012a16142ca8209064a0bec1a78717089e452c2f7872f040d113e0de8851108a201c1bd89ee840f0bec104914b040e088413b8283187a0e7c4f3844f1dfd081e2c08229116a081a192c8ad12a109ce0dc81e30a3a25bc05b88c7116e240c31141b98a121a0c139825d0a820c942968585023e06e4097839b122e452a345d089136104be4e1812f085a2f622a0c27312de0c9405b850903c614b42c280a30d06047c12e85410e2e0e6c8a581bd11e9150605b8209115a1d92192c27312de02dc0d8809501461a0c12e85090d161a2436e852f097e423c3318415064a0db4919427383c609ca227c9011efe414c83d844f1f9509ce13985410ad602da2a0c0b704e622a421e896f0a8208842d988f5816e1654104852d0eca27bc0678eb51cfe23d474649efa0ca3dbc7e188f58a6a2e0a3b2c81f0ec9150605b8273115210f44b78229010a150447a85b2930b2cec12789ba91eb02dc11481bd041214b445a88ad0ec922d617d80450e2e452c2f78271187a0f9414548ad915a033c45a47658cfa269c4b189bb10423efc8a5889f1381164e2d38cfe84e71d9429d871f0b2607948ee827300be428a3b2c8a9087a25bc3b288eb130a29744de4765915210f44b780b704121d944c288f5137a033c45647658a3a27bc454896f016e0b6c3b249ef915210f451f89ee94bb2cf41278b9a93df261405b88c713dd28fe33e867511da196428e88a912de1d963b281970c47188c3b289ef147e1a7c52e8df30fd61e9c24b849b08e20dfc4e04aa98b82319a52dc537173d1cc652d873116b9159629685650b652a96167840494bb29745b08fbf16e127be4f7876495471a2c34480e921d1298e0a28a62953b1a841774a79885e243a528c03b006e3b7a526c6e109f9292634e82ee948b039c0874a3f97fa29e47df8b9c947b0aec5304a3ba00e167c8024a37817a0dc23f2c5fb0fca48fa514c69d1cad01a605c8068944319f411082af0a8127fe01990e2915b39fc75a88ad1d2d27be7858bfb058e2e6a4c2ce130b4e168c83e496f813a02da481c1a9033a068c4f249019f9608b47d248fd885a109c5ea441f943e288420f8a288a83150410348f59d52407c83190651ede346c5d248f188ca11bc5eb48c78cfa19d416d88c704521b6c32c81bd0b7a17b413980210b1523b627685bc91d713bc2de427384e60792463c2db0b26150411447658eca299a45bca37142a094450448b59ede419480f88ad89c64a22454d2212455227e16d85ed2279198e12e866291131a7417787370fce37cc30985fb118d04de09b843c8dff05e437f41378d06106409b83012295204650a819714d11c964e1922a8b27164c36e87248c472e643118bf28f071a743508bf88ecb29dc1288a548e4b144c0f2471f89d616f236ec68b0cfa1a2433a8ccb0b7a12e42c9463d89c236ba139c68b0cfa1a2433a82728c47094459d4083810602040c9461980c20cb22c1c08b032509ce89a81da816f006c05b8273089b28141248a12839b05dc8ec40b7816e18f20aec271062d02de05b801b02ba09245ce412f9a0e2fd205bc0b70c3202dc00d815d049207340978581003609cc21f85671cbd07360e680b686c333e47a1820d1e4907368ca89ee816f006c4f7815d049202dc6cd41b9885e188a097c42f085a) (ReplayFast.packedGroup 6 0x2b0463890b70e861dac58f4b2988fa11ec5944ac1805e168c51f402f8fb600ba55dc3c3166900be5978ce480030324000804900ba120423f847b15820e0c3b486af06363302000c0c90976120423f847b167a0f3c1ed83c3005e2b041c187690ed61abc3a1910b00020c6c6608c7119a60eb466c402f81921354240847b005e2aec1844b3d819213545964b3586164334599c47d08fe16fc1c7402f807600bc597c4eb19d92cb6240847b07062894182402f807200bc25f84bd08f2310c64d80d501a60384047802c8f2f11f423f85bf077e2cb43cb838e965b11f423d863f077e11d2595c08700592c8e01d847d08f62c8c18687470f32373c594c63f08e92c8e1ea8dce963f168c1c0477b810e1c0212cc2591b721dec3b4874d06a63984582834f1bfd2c16240847d0a660cd23bdc77b160a39723bdc77b194a2c7c6358031090211ec0ef8d23019e013c1c18b2180de1b143b94b1f963e2c843b887bd04b236e41a98e610b3a135c293850103ba348a18cc48108fe0c62590cb05163f078c72e4b1d86122c3e3a18aed8ed62bd2564c47d08fe03741c847958e9a1e523bdc77b1cc209641a98db88ef709646dc8b0f1cba13bc5648dff008e1c5c240847d0a660cd43af877b15da1e5423d83b307ca394c718847504d219146b0827d1b0d2c662ce8380961f09646dc8ac91bfe2bb43b48b05890211ec57ac5a707012bb6240847d0e9a0cd429983531cc12b7623d848117992b5e0bc841295a71aa424e4ac984b20d3c6dc4ac780a20c6a560c48108f61c1c55dca250705096667984e9090211ec3838a3f0e861dac1c18259251128fe240847b147d0cee299833a956f13a40e245a9835216a253cc06714f12a96927849e95470b7432f41dba116076a53cc519065929ae302841694c30c041ce915694bb0aa490245d789ce49aa2e9c5d70ba61a32526c3bf1ea9291e1e18f78947f1c1c5128380945344a4286861900ce4292512c76d0e8928862e685cb0d1928660cc9234942f040c0849156941b13ac2974a0b8d5216da504c119084e3ea2503c2d12421280e022927c8c3f130426483af003a0cb2308c61f0c2127be665852e93d70a141fc49e7a4b200b48ab805b048927860dd824693bf11045f649d581361b1a4e5c2ff05f6132c25e857506a90ea62e783a88afb15f43d849a99352275412d825515f526a64e589a893bb277412a8b129397272c12b897a93ab2b547b68bac93a32b747b28bc091232244449802c939b26dc5ed825b1725271e25b84c10ae9018619780610e0127162fa865e938719f433885b4936714ac2968626936302d400749ab97ee2e641638a7492b313a44ac49178a92245a36dc19f0db5264630189908f3b18c43ce49a58afe461a3d9c6031871176631887b2823b04742ec49a18c6648324cfd1f523dd26768fa91689333017479349978d36125a422c845223d26563f98ef707a20edc77e49938302116a4c7c76b0f86154a44ac89515cd26362fa843e93170f54185496b80fe42b24b2cad5148e0ae45644029802e00a24b0c3d50595257e0de822892bb08b460e495b89ca3e324acc4e109b63e2a2b7c4dd09c613a481d41b98ade06e24abc7b712a716fc2f44029805206fc087828a929b1bfc0e680d710961862420c8410a812526027803321c2435a1b2c1bf06c9176e13d8658864b176c192491789c2440a480ce95202e3d347f688fd806a4a4c67b489f91fa299c56882bd16e9204644f881091fb23f416182b9158d23f652182b714c123d621f9101087920464818810884306842fd8a28883f107c47e8bdd08422f9a463cef907863b8245bcb99116e2e6a420c91714f2210245dc465121504be4e1812f144922de1bc8b90916b10bc5cc4157832e055a456c33f06e122168a6888522612296572842f13ed227e48181a1033627aa444c43f073a10f2422c2db03e609c48a6483383e60b3c114439f8b1e20cc2f6839e90670b6c33e86750cb206e42f6911e905b1cf439f454188361502311c69b084636ac25743218c46096c19048178bc610a423690c68fcb0dec5c8476580ea0792398c0cf24011cbe11691ac8e3f17f4514851d022e26248cc81148a83198c454407980f215020f7c117213637cc0e587eb03de079236ec5a70b46420a30fd2ad0c3e2eb236dc1a1032e2582311c321049e2d6a30fc24f169118464d489cb04a2263224dc1a9093501e603c9181016d101645689b2873f14ec2b784d286cb2a8c01640b38d3617ec21180b2864b03c41d743219786094c59a43178bfa28a20f7c6d7114906e616d86da826f01541904133807a01d203cc0b7014a06e420d81df03c614744b780b7026e01e42198133056a088416d8285062e07bc1b28a13034a0c921b2c19f064a2e4c5cf85e3164e3e8c0678e91045a3a22192c24f0ec907be36e81ef14d62da45e28baf01f2045c2398b44862f0ad416782db062e0c944a7894912b6254c3d684730e3d0c961cf81a1145217f44cd4317936225644b589e106ca2732099c137037201e421985410a5a16ac20d851d12de02dc11481bd0266188c2c0929f010a19d418b41ef849e1cc2099c581253e06f4099914b104e205c419880d101207bc29b88368267160494f80850b0a19f4341889f187210141388a21025a028c087828b0bbe04cc30887eb0fda1cf4192894f1292)) (q (ReplayFast.packedGroup 6 0x96424087170022011c24f8179082e44a43678bc68ee71dcc36f478d890211fc5e4878b84a61e4c1c046cf9c760f4c64d440f828600b21d2cb1f079e2c72129c48108f6094c5e64349874a180c08f425387020cf4000825908f61b3c18086c107320e944878bd90b161e2c207832309a60d241b987011676063c05e89bb0f1a094c5f9478d88f211ec3148bf70bc62fd23c5c58b06de0dd41a4818914d6134a367c381067e13541c0445f83020624367845e86d3060c1b4845e8ee3104c20881890d060dd21c0c47508fe11f45f08771067a0e043c4c4150ee705e424f4771867a19cc24e44318d4e12721c0c475067a00043b88381093a127c339867502f20c04240847d08fe2f845e5890b0736105c380832308610e0623a833d04b211f424e86a707011dc619e876982f6127a218c34109a50cf619e847d08f610c45f5454d86de0dc43418189083110c6218854d0b7a0cf43b4847f08f610245f147698862153426a46c188fe11ec5f145bd86de0dc433e91de89ab115c22c867d23d510c6240847b067a2f321d6c14923090cf619e87d30a9a1e3c218833d84b20eb400080030a9a10cc19e85bd09aa1b0424087688d831c041b7817b06461284354852e8b7b0964000800308660eb426a85bd00f3161c03c433d88f2492c26a817b0d821dc419e87008ee3120423e8bca8ed31da45e846338c5e18cc26943ad8006106c21983ac8edf161438043ad97ba12045e38a1f075a01ac0679175136d1d7e27383bf0c86254a2a6c47f09021d7c19f8bc90ebe0cfc2408bd10ebe0cfc001800104b212043b78e490a9a13545e3454d80060e642a68e268edf1d7c19f8add0ebe0cfc2408433178e11e400086c104b212043b4c5e317a51b0692586a70c5605f436089ee8ebf106c23e87d308ea10cc3af8a230006096423e838117de472453980f90cda05ac0b98665111d1d7e219802e8a9b000c12c879706a23962291c47d17d5135672483d507b236b49338c9a88eb11f423d8bea875b19b40b581730cca42a21c0cbd717e2178c5f7433d8b0a16f219bc50b0c06134a18dc6a50b69084e2ce821280070cf418d80030b3a0964240847b066e0e041d983dd1c462ccc4b0877687030c6c19b800300021e2219bc0030b3a0964000848108f60cdc3af83810ede1e6459483b307b21c5c0238c70866f000412c833707660f641898af4866f096426c80030b3a18fc59487990f361f1c3ef90d886370964001831b1b4e0964001831b0f2e367419b833d0b3a120423d83ad0702130c3b992ab0dee313c93f8cba866f0964001831b0b3a120423d833708ea362a19bc0030b3a0004240847b066e0c4c1c087690d5e0c6462a875f19810cde19e80030b3a0964240847b07660f7419b8769070111d618c87510eda0e0219ec25900060c6c2ce84d90002120423d833d0c1a0e043b7876b0ee21e343e187bd09aa148c1d983cb0956153432084750f130c4c62f875f19bd11d626a83d319020a0c6b3433d9c6e0964001831b1b42167426c863f131e0d3c6f5431b89b22b043b587430f11000e12c8aed000636cc18d83d51c990c6e26c8db30636390418287410d5e1dd418c8b331bb238ac2048b0f0fa5000e576878b00060d4458c400386a2096426c848108fa11ec59183050e821d2c3a387430d5e1dd437b87990ed60c6459983810b2a000c6f7833d1b7e379423a8637138e4aac62c927f198d000e001825896470f540018dee8f172bb43c58258963f2c7c6d04b1d8796369a3c5c4d906a22c7418d8da707961e2a58ecda1000637aa576c35315d92bd69338c4495db0d3c6fd87af8f5e33b23c5c48108f61e2c26a4a57890211fc60343378d5e1dd418c8b331b91000e26c848108f62c74240847d08f6000c19b8aed0eb525863b58380867b08246f78961198d01fe240847d00fe14e419e498f8a662c1484c854c8f2b2c143ca8b288ebf1674240847b07021dcc37b927e8427120423d8b0507021dac3ad40018002084c27984ef0b66169c240847d08f62f3c5f9879317d9135623f847b14ad11de1b48618842700042778ce509e6396426a8259090211f423d8045069e39246fa863f160a1d7c3ad874d0f321dac3e084770706038c0a680c90412084c2ab8d408003000412c8af51b5a13ac6d98cbb1b4e18fc240847b0b4608644c7838095eb000459182588f171e2c3b68af49647369c58c84bb075a0d446d94b19997636443d7c48108fa11ec2d383810ed21dc43a687bd066a12ac3d74abb8ed60e0a1d6c48108f616743cb83811b3a1da43b786af0f320c645948d8b07b20f2c64083ad1b41000612c8abb00012c3e1aa833f08612b06240847b16312aee26a848108f62c3c3c447d388fa11fc5f047898e0e0c141ea8cde8863120423f8bc8863711fc23d83cf0c1a0c143c48430800309640008ac109d60c6c26a87d318d2312401d910a86371d1c3cc831b18d2317c1ea8b2886371d0435784bb09aa120423f803515760c6c1e783d507b638dc7118c97075a2b1c6e7431b89aa0c6a560c4d518ca39241ea831b819e2cb2000c00104b100be23e8bd6800300bc26a848108fe0004024805d15820c143a087470d5e1e6418d8b291b9d2b06000805d009200bc240847f07aa2b043a086af06362c8c6604ac18e0e337a000c00123fe2b0258fc3d51c6d2b06017848108f6) (ReplayFast.packedGroup 6 0x16261438e350cf2160c6ba80e31a720a5c199868105d60bb4722865b0c8608b459240e38b1208242c18d7505d60bb49418de9044a38fc27181c30de21f1471a864501c516262c492851a7116262c18d750b120ccc17582ed052e08b454f4589843a084471f92811a71160e141858303d6324466b85af050a39143d486f30f6e16242e087ef1c6916be2e28d390416335a2c4c3531c7d160e2c18303050e01ea2c1ce4519ae00ec2748e350a9e0f548e54523832e1f3a26ac4c9075d11d624391c288bf0e6492644318d5215ac2da43a1837221120a1c14307421162207c2cf18f50f1e1e383d9079a3e0a1e3cf8907a63dfa150c66905410e96318816883ff07fc0448582872b131c25f852e86d7136c4ad4369a03e419c1e1905c86833fcc80083591ff10bce26084b90a5d099e0de89e0842b19f415741eb842a07ac179826704510bce10a8cb90b8a359410481eb1b62138c0e186f10f8a0bb417592831b1e14cc6714215a50a07ac6d88d2914be083c17982ed05d62a7c55086810cf20ad415d8297155e176c6a441eb85d60bb417981eb250234a452f820d153e0a5c10a8d4883d707ac1128a5e83d70bcc0f582251a5107ae65c8209042a01ec6a48297050e36dc27385c103861bb43818713158a07aa179cd6504cf0a0c03d4213834206944aa416599c23834179800f02ca099c6d483411ba233746308ba50de21f141a78df11a1e084a1a0c2f3001e099c6d4834f1be205941a98e4f1c1a2cc445542f385e6099c6d4834f1be2059424184891c1a0cc46e8835906a6393c92e809d0b462bca198c48709120962179c2671b520d4c34486770b69099e274803b254a05961b5834102ca31841338da909d21a240c884870912237c12283311ba201446d780cf1c19059624481651ba2121c637416582ca0bcc4d8800f03e2099c6d484e90e0e1d043a186f90d622b3c126852685e738341338da90432393c1a88df106b21c1c3a086af05e6078468c416582ca0d061058d3c82cb0594133c21904270d4c7274165810a0d041048da902ca356c1528c0b06d505960b28e550426099c104836b0e36302a0b2c34104121a240c8817f19320da4007836b010a059446f91e5048a078406b436d89ce28cc4a9436986d20dae10c8e4e86d307c41a98da91c1a0d9e01d83fe8683085c6bd421381ba036c10942678b8216fc109cd5b13d238920b9c0dd078e05ae2df8394808f11c40ce90c6805f04fc0d681668007452c2db4001805e00048d380a513a900060238003090205ac0b9800114d905ce0018481178d05ae00184811439000600080030bbe19b4240816b02e619941098bd0808f011c0178003090211fc2198bc884b3143419440478006120423e8bcb005e000c240843104ce0d040bb8259008e0e645e38bd317222f443858a1c8683127c0174267800612040178c4b14d9011e0178431000600042ef866b090205ac332847f17423024163849d14ae1aa40238c0484b3116c338849c828f051c2074253807a2caa109c0f9085a4352017cadd000700bc8f68002808f168c5168a48805f11f423d8beb08fa11fc5f080030d5211f45f680030d4e00bc0008047086617e427884ed0b46169c72c4047805e000423e821309ea13c42d180470bee2f5a109c00308fa242c339825d005e19d4552849f068205ec12984d2831f06bc24f402f88fa063c5f7800304261a9c00082590bbe17440c7841b04ce10cc01786a908fa2e5c23e8bf10cda19942ef860f0fda1cf40b58a49056a11f403e82c505760d9c3ce91151526292c0f9825114b10d9e23e8b7c84cf19b423e816b0cca11fc6128bb318460d9c1334259831e09643e9436788fa11fc15a82c705762a2c40e8b8a867b19248d28a4884b3000c10980010b9e19cc3c4421388ea063e00085cf000619d4338833f06de0da4380400388f6000c0c785228007084c0c7800308f60cfc26a839917b1084e360818f831e1274219800308fa1e4c5eb418f8f261f4a001c18f00060ecc000847d08fe11ec60f825904262a3419e85f909ea13c419f8354867b17342e78c4c842711fc23d8c29076611e42398c3f067a161451082130bf10cf623f847b08fa307c335817102d6309c61485df22da2e3416091e9222d0966001800108fa11ec23f8c1f0c560ecc19f8a710b9e13520c7c7930fa6000e0c7847d08f6000c5f5421389e213b42d74003800605ec251841b0426063e001818f08f2000419e8a2103060cfc3c9916f076600042fc84f109da16bc00084f109ea11ec5f982591b661f6c6764259800213b427a859d04b236b219ec00306da0dac2de4003867a23e419e8003115a10241b384d4870312fc26885f8867b000c23a841b042711f41098a22864713b42fc421388fa2fbc00085df0cda05ac0b986650425094e2c6832306e9084e86a80f922e629ca001c003093a11d2023c3b31b6639041e883b7193e44ec715400391f2000c19f82128007000402385cf0d0609742c4858d0006134a109c00109ea13b412982591b22084c6d6425984b22c146fa8cc70b3a28fa12cc74d0e821d6c3b58ac10e0e3392129c00109da13c46fd87af1cb1011e3418771082a0d9c22f400388f61e4c4874001867a094c24e8001067a0e04129878d0ce61dcc3c5825909020e945e34001867a0e04129878d0ce61dcc3c580030002))))) (q (q (q (ReplayFast.packedGroup 6 0x21f20f6c1a3123a1a54023848b08f6056417d82fd05fe0c040f686d10daa1e043d186bd092e0fdc08584af0fa60eb48fa84570b7a21940c0867b10da498420c835b141221c20f6c04703460bec18083f702b203d40858129022e2182023c1590bbe011c4a3869b03da0974052809b139620dc46c85c7125107b6023894710ae177c0f6888084bb1e8c3f3825c83db07b4473425d8d36056412e41ed8d36068c0ac81ed04bb183c2fe88ca83db05643f587ed0f4e1cf43f482ef11420ae447040478bbe056434a825d03da10a43d488e7008e131442d84af10da183c3f587a70b8e027440644c582b23efa023c2ff060221f41638471008e185c30d8457127110a612e86950bbe122c0ac82ff060210a422b87fb11ce240c8aa87a30f421eac3f387cd0e7a131443e8939058e22aa262c159212e1312214c5df0916185c21491f50ff6011c2bf8649107515fe2ef8617008e1a540ac81a3092e1e8c3f3857f0c930b1c473457f82b221f4262c60f095f17f443044298cfa185c33d869508f60bf417f8301025a06040c1841906ee10a4238883b10fa2174438886d03460ba408c85fb059910a617e867b0602060420c86170bbe056402388e722aa0b1c3d1887d10e21f9c25741ed8bbe10a434a848b02b20bf417f830108e21f4c41d887d23ea115c0d181810cf6106443885fb11ce07b488442cd8afe0b32214c8e702b206a48aa87ab0e7a4422004c1590ff2002212ec5df0d2a056417d82ff0f2e097423184291272213c0d188e7058a442439b87350fce1f341aa860f0a9219a4323425d8d2a0564052889304ba125c0d381a30136202212ec6950f421eac3e6873d04ba068c88488e684bb1e5c427861b04ba1922214c79708c6029444c425d858a239a023c159008e431c0d1883a82b30bec180841b02b20974374878c84bb10a40acc41b05fa0c04262841302f2097433984a305f6214c4a0842d12ae0fc40ac85f51285056618082fb0836131417e841302f2097433984a310a62504216895707e20fcc14080f50bbe0bfc33d8457030218dc34888450ff621e41448197055e0562262c41b099e12f426584c512b61efc4b08845126a10b4495496188360bec18089610dd31ba41f8496192b621c426584c5097a133c3df802b05f60064180892b021e03e48438ee1076a3b724adc843084e2462215c2fd05fe0de451b8904885310ac214478d8f1a21224acc2e311cd255e3c6892c90ab02c4413442988522152493c9050f5222c2455c61b0d2e1922412c1870d191f1e4ab87c6902704f4155439788fe11f41cb45278366138c299923b03890026293928b1156027417e8f6105fe3da47b783590a4e22ac4098825124e16542b58f8109c214cc2a887c10f921d343a480090611249e17e8f6105fe3da47b78359124e255612d88e690271ea446c88128a4f0bec7ab82fd20320d040ee81e31f3a40c4473850709ba070c37686ef0df21ac456782510a4d24fe019889189c632fa1a0c8910a3a24641a0891d1086239c46081a1127e0c5a448c9191086239c4608341123a224449fc2c5058e224c05288689123465c08a434185f60d04180902705fe40743d7890d088240ba1a0c8e7112224fc17e82ff04aa095c41089150b5e24141a0809b058621a2448c891111e0ad44aa893f91264a2c04e8e7f127e20824aac25504ae208448a809b24a221a44d78910912300ac01080270032255443480a50136224412a882092ab0a540a689591cfe4a2c104895492b3053414a893f104202744aac02b0042009c26580191122081416f82570ff2159c48a493f84aa033c49dd28b1edd226e34a889a926f086485746b3959e1acc38349319e0a0f14837490b8836265246cc2fd05fe1e723fdc7d30ff62202456c96f22f922ae0158021004e0064448488f85fe0c0446883ad121921d643a89410d3e251243ac6990d3624fa422c2fb0602042c1f947fb9286119449d4159926e236416081588fa71f4c2358471126d1f4e43c846310e91f3e08583f68f87469c01382fb00320bfc1aa856b014d1ef62fa83f08f5f0bfc1808a528f53164417e82ff018e0dda330c18102f2059a1e1d06d205e0f0c83d4211842219847c34211842208747e7479d8b0a0dba3cdd1a710d11e5e09f91f48f1f0bf417f85770af60ddc48f478d885e24c23c5c117118904e609c810302cd046e2f1842d0235111e2fd923f088e183a3c4c2bb102d11463468451075d1dce27886ce8ee328941c243af8ba60eba3adc40907ed1c6e80f906707b63bba385c3510b5d15c621781172445157e2b8855f09a51b3e88f84d30a7e090a1e3c3c71d8914ee29d853f0e7115be4c18dbd1619135e2b789591eba135c7ad46cb93a227747b28dd68d83423451d46819dca0f2c77044c984361b2a044c53f011109b6540826c82a313240a8466d8b8209b2335c4db1b1119960428228840315a411440899816080404482448bef14fc11285748bb7109c08c90491411171605d82448b5f02f43b745898ace16d22c1c53f044a182a14bc1a7217d07de2b386a522b905460fb87fa820311ac84a40e381c6355408082791921040666b80e31aaa4a3c70f8e35078205446ba815301ba00dc08086cd0fbe1d7c13d8e4482a3038c13b8d5481c7335c2c48e3502fa160c6ba80e31a720a5c19982eb030a0bb4648816702a1) (q (ReplayFast.packedGroup 6 0x42c3978866838306f44468229053a223447f80c705d206fc0de8295004e0ab415582d506a223bc30b812d117e219c23e846b038208c4117883f0a4623ea0e0c1bf037606f47cf8f191f2614e488987030dda070c0e084a90e0a3e5214ec0a510fd0a6e04e881a80530e040144019837a0062063c8af053a0a6c3e8842b018e0dec24a882e85370a7445783b9037e06ec0de87d124b2421411f85770cfa20bc054818305661a7c40d829b04ae203a14dc81b0352206440a847b08720a6c16d8835095e0b6440544af88e216a214dc2e7037e06ec0de8fd31f660a6c7cb4439814a10e224bc46111d10ee647188af04b60ee2146c28d110d0ee624a8912818f031c0dd81bd210a249214ec3b9115e125449e87d11056096c479429b85360a74146828f216112560dd81bd210910ae1dc88af018e1254215882a892b0ee445780c706fe0df449144399036206415c880a88570de441144298852216415c888a88530adc161886284cf223447f82bf1199031e063859104cd0ee64579259037a06ec11f817b0cea12821d6c4d1097e1334263871c8743220c7a6435b837a0d06114854902010b560df81bd05aa204a150c1bd0ae608a2148cfa10e5233f20a4c2a10521009e0a48026867b06fc0de82d322990c6e00383a0860317f408b86d50e421f9c0948fa10c1e03d491c42ff89d2252217ec40923b90bee15782ab0a864822178cbf714ea11ac5f542e59dee1fcc4858930852f22ec4874159879e0ee4814404787960f241da902c805711a4239846f185d009e0df81bd0c6a0aca010c22114b900662b5822880131d344b5400780320a5c0108009122a159c00340098012224c45688e704a222c2004c25711cd001e0238007004e132c04e802b0b0e10fc101800880570c6c14b40218056234200cc047000e05640108019087e0d02023c047052f247417282f108ce0a5a172c2f11232178c26784bd000e17e417d90390fb63e2214bc02b111d09762fe8718846f17f4307412b8cf6196a090c96f0b6900ae0038907046e0a5c01583ad0f2e246412e88e70c3a0aec09081a503422022090c5e30d220564177833d0e6e119c3f3812b024100ae0158868852f2444003890712320974473861d03521e2212ec237123900ae11b891d000e00ac2398906805700ac00388490056097448c86910c3a04c41728007032e1e2c14b835b11660e3448f82fd085202bc41342fd82b20bf417f83010ffe24b43c9854d06de13142bb90b0871b1204166435b800e1e2c0cb87a911ce247c84e84810e7605d404e8854852f00ac12e89190d22187414a82e5000e009c2658205112e0a5c45987a911ce247c84e825509021ccc41387b101761e3c88d892e852f1e2c0cb813124861cac3708d091432247c21488268057246426784bd000e08dc2fc85e3029a00ac17d80190602043c8a142378f5e011c11b425d9232001c14b404785f60bfc0238354846f097411b42f1800e241a11bc915046e239c12d82571052027444c4237922221d448c800702b225544108429046e15ec48f846111ce230c8aa87a30b3210e211bc007046e241a14bc5fd118908de43a8955104208dc1bc862508fa0b9448c815908c212543cf87b10bfa230211bc42905ca24640ac88c30bfa08dc04d886c825717f44644047804e00648e491950ae6029a003c919000e0974023400785fa0c041ad82f11222001c02387af05fe153414b812b01921a6c3d78159071a1af424a884f08ca026c41d438d8f3e1d8c3d187e70d36056442188c1120a045c6f980ef06c600c428f8c0d13490a5e34d847b24ba0a5c410879f034e210c48a890d12b223044828763022e17f42bd80b10d6e14843d8429782b21af414b880886c7068c714435b85e2011c17d8301087a1ef2178c007008e1a9c48482fd060210cc56b84a2825710ac48a40079086011c00387af1219001e003804711ce04642fd86370766056434e81a1025642e42ed87f50da21b5c26c84ff0f0248fc1c689530fb21edc35892c50d3a0b8c2fd847f05e216643da8621100a12d2003c5fb08fe011c31b83b302b20bc424b86d10dae1e043f5923f14120e34028835b0192239c171869d0c1e184c26c84ff06c617a43eb87df0fb21b0c358806f258a001c2bd86eb0c421ed21adc781247e0e3450481590bf618dc1d988e70d3a183c30984d90bd21f64358835b2589125e0ac80470bea046417d830111ce1ff407a83f6889745844cb434180ea0d021b1c4d90ea61eea12ec2fb05fe159c1aa4047808e24441d6825d10d20564010801900ea0d04219825d123a1e6c22582fb0602042c1fb836310860684473444b8d261a444a243638f2e0d8c17e82ff0896060c24b857706ee241224bc79706c6125c41080af124d125e3cb84af12b2131424b89190bf62422225c1ad0895131623f847d126512be30d890c892f1e5c1b181ad05fa0bfc225812d030642c41b8884702322482225c28502cd0d8e2408843123224544848821121a046434885fb0af60df4058819f0c3625643da90b10f0a1d9c91f844b06c50eb692a83ac84bb011c12e891088530bf417f8a36875b02744e5425d84ba02743e188e7122a0d6e12d882084bb05340138019014e49544e541ed8d5216d2023c91d008e05647df88e6808f011c17d830103da1f3c41d41ed808e0bec18081ed0f9e) (ReplayFast.packedGroup 6 0x2e2409a90ec8bc719fc0c38485182e0afc3098b848717176c05285fb0716178c6b8438b8906121c2428b01160e0e2c57c45e38b8e17ec2f1817f030e059c33f8483057e188422084670c1e2e1c65a8a068c4319fc2418187090a2e3c309c279055d17ee2ed817f030e059c63f8e048bb7171c0bf818702ce31fc04d84830bb617ec6b986270c26188460d46278906121461786218c860a1c71946138906119c5fb45fb8b8e026c2ed84830bf62f62307c18702fe059c6b68643050e38022fdc5db0bc6120c242848908ce31422f1c483090e12146148c2f0716306a2edc4890bb611842318c0106f6273a2edc4850912176c1bd8bfe8bb7272423689d68b8f05fc0c3816718fe029404d867f0cee120c244865d06a2159c1a9925d090a35c46f18d991c0a333c22083bd042e2bda14fc67f0cee0a7a2deccc9088233522d4cded088238822ccc5eb05a90d8e08c83628b230fe439683f08b1734ec1058cda8b13136426e8cf48aff068438f457d8d4a47522b4ca3d14cd158e2ad856305a90c3627283d50c7e3344186455f818e207c12788e28a9b109c88745398732104a218c0790861148e275857484070194601408d811a151410140c5818a00b2290c1a7102d147e1b98a7889a7137401984d180a2033c6fc8c62899f086494544cd80d200b2265c77d0f91131e7ab8e7f006a3e0461b8f6882f310cc25181790dbd131609f80a11339001e00386ce897b001c3b944b5800e157a24dc00723ed0e7e003839e82a3001c0a84253800e094a24bc0070c650cde0038336828f001c0a34003800e000a24ac00713cd04ee003813a88f7001c4d94439800e285a1b2c00706c910ae0038a628853001c2c543b9800e34b21d6c0071a390e0600390ea86d7001c88f435b800e452a1a4c00721f10c06003862685b3001c84742d7800e22e2016c00700590b5600384d282931cdc39987210e4e0522166c63f0aa50af633e85b6830b0614412419d833a226a0acc3cb02b10a8616b917a853b130c1a4429b80762ada147c6a30935084e274836a835306a41094021810a0082000c00119110a360008d9684cf000462d424d80023842125c0011c1508d60008d0c846700046a84231800234d2117c001199908460008e16840300046f041e98002380a0e0c0011c3505c60008dc4817b000470340af800e08ac0639156804f0b9c3aa4025885e413a00bc1bd002e031c117802503d202ba012c025014a070200bc0250136005a00cc0bd0e01005e0b88231004e005c352801911de159c8784019802e0064446820111e6009c0de85670cbe08442fa84968403469c012417182e2009c00b81bd10360adc100880e82e306fc0de8027229a206411888cc802f0e5400f81bb002e1d92014c42f0d7a0c043d1402582e2009400b80a7005246540134231849e031a117c1bf037a009c8a688ce805f1a9c87840298052009c2b9895f005300a40e0820d041600ba0e0c0c7004e006c446825111461a942c440298052009c06381bd0382227447982290ad2094449e41c1805208c404e8029038211ec0df81bd004e453406382e90376223442c842903521a8c0988f911f5608bc14681750e760bba118c0c702e22234127880e838300a40df81bd004e453444581718542009a014c1bf037a009c8a6802904662332014c1bd00520af4057cf1f004e031c124824d043223dc2b38fb88053031c1248866804f009400b8029041208c405380270052031c0e09255015e07a446740af897e133401482090aea02bc0de8170838308c40e0891b046a219c23888f2846b00a4119c249018d08c604d8029018e0924125881a8383009c01480c70382092446641c1815e00a406381bd03d23ed2013c029018e092401341719e3e08647dc4027837e06f4155813d10ce246c01388ef08d622fc0bb812d055a19c430b80af018e0ba40dd84a11faa3ed47cc88f3051e08d434a866e815f246c0148209037e06f416282c904ce204c4334029875a00a4057402f818e06ec0de8f1f045a3c4a014c1bd0452031c17481bf0052246c34b82c70462029443f883910f6217c01382ad0556045c2fe835110e6185c33e812d030611f4166870110d500a648d81bd0452152434b817104621f7439b8735005e1f3432380290c9500be0df81bd0c2e186c30e82ad10c620f445e88dd03822354180802f085e235a014c17104621f7439987270d2e031c17481bf0bbe18e4145802908fa118c14d81c1026a0294151883910f6217c08b811504661ada14dc1bf037a0ab415582d50ce205dc2508876805305c40148231834a06844038099107100a60b88029014a217a014c029014a21ea014c7dd0e6e1b540df85df051603d40de8229014a20e40148873022e1ff420d842710de0e641a983f0838303d4431883d117a2374085811b11a505c634b81bd0452152406382e9037e066c84e873b0e661cd437087cd0382191c2ef828b01ea05540b8812d02620aac45e88dd0ad617f42be88da838306fc0de86170c3a0ab404e856b1032096c46d40af91fe22340e080af119a009c16a88ef10ce20fc47d81970d220d6a057c8bf11f620fc057819f032e206c04c8866815f0a6c08b88ff018e02bc11880a5018e0ba4433813102ea00046b742318bfa1a4430e81bd0452152406381bf0e461cac3fb82930c8e177c2f1828b11d2))) (q (q (ReplayFast.packedGroup 6 0xee14d803b032205fc0f180d681ff120c24282f106be11942318a7a807700ec18f830d02320ecc0a780ff1c3a366466784e5231d03fe0c88689048a046408580ff05110c7e1868119029e0fe2186c353007505ae241848702d60d646f68de7091a0ff45f1416b890612142448bcd179612342d44125890612246648cdb06b212345e640ff89061214244925d091a159c178403b8536121c244803b01fe09646ee40ff8076049407f86770cfe195c14d81190766139c1868401066232146ed8cc507d618fc6e58dcd0b7e0c7c2f287d70e9a1dd41a78dc108820cec006816a8803121c24482591b190c3601d829b090e1224186863f04b2376a186c12509ce04641d984250e8e1edc181803b05360bd4186814f07e10c36243848913d209646a642f589ce34fa01dc12501fe10742118401029e0bd408c85910b7610d42838d1f1a0a00ec186443589ce06cc08c83b3086a10946da85e90fae1bac29985351b2632d4695443589ce3342200c0ff024a107417a81b302320ecc6928e631b76141c48b84250e82053c2c885bb0801108e07f8483090e10d42118ca6886b03fc24184870c7e3284211c43d01fe049420e82f5036604641d985910b76108c48b863f1a4a36ec28384250e82100637585330a6a1002211ce630c860a0c6c2441d8cee19fc32b81190906121c20e8ca1198a0fac7168e4307fa108c1da441d823219dc33f8657090a10741f583dd194e18fc5f88c8f08820d3c643441d8cee19fc32b8483090e10746538e47198a0ed471983fd0847108c2318be28847121c2428be0883b121431f83b5192633145f8834f0b510ed65fe831f890e0c7c2118be8863f120c5fb412581fe19dc33f865705360464243848519ea32ac6778c7309be0ed40da863f024a0c7c664843505ee1b9c3a483311986107465e8cc507d633542de8cdb07fa309220ec11907660c1218fccf519de18fc1da84df196a32bc18f832b19850c7e09281b505ea141c10790ce81ff03fc67a8cab19de137c0da8125063e1074664832b19860bd428386e70e9242dc1a78cbc883b33d418f81b519de10d420e431f8b7e170418f8cd4886b121c24484f90a0e0ca4661441d85ee049467a84df0dd646fa092c5330a6a332465a8cae81ff03fc27184e71cc503fe14d841d1cc610d410c89e91ac6036c01b811907660b2c0e28dbb0dea0f743668e4701fe04940f18c6c886b03d408c8483090e10d220ec0f50232120c243841d071210d621e83f4883b00dc07a841d023200dc1d990d70de61bc43db87c508f218fc716843507ba036c2e08e4324ea32b42f3447982320ecc2f484b30b8210d410c855488df059c53d4435890e12146af8c7d1c59107608c83b307ee27a48c790d71b7636d46a586f30c7e170485e421d843a070c37986f10f6e1f142f484b3213d0ed62dd85bf0e5a335218fc9e919650a6e658831f001e06443448245053610741da88df06a210d46cc8ccf1a6e082c94544358322120c0bf848924ba169c06b809d013633745848435041608b43358cbc886b122469886e31a5d0ed6241848906aa32d421a925d0b4e027404d8b09076a33bc1058d44886b36646678e5b25151076007867f0cee120c2428cb106a6195c20e8ccf1c3208642cf863f162a30d461880a508ca2a6a20ec353069e0644241817f091249742d380d7013a026c66e8b09076a37f43718dda876b19dc33f86570906121410c863f18ee19fc33b865719de167c31f8a9a8537003c2c48cf5053636ec658848309120d4c70e8e6324ba1b7410c809d01362c2214dc1190766109401d874b0dee1e4414d8d470432237c73143ab92da259c231896886f315a453d42899b46336c945858b0432237c7214119a2720de4144841d023219fc33b818708f209ec66d8285166e19746bb8573042e2592144c3790906121c14483c1076a0eac21a84f524ce324a1d5c46f051319fc20e8677092219741bc8c8d0756367c1eb8289191d0eae1bc8c8d09ea0eac9338c8e87570de46468ceb075512461bc8c8d0922176c1a98d9e8bb70de4646849107ae0f246478c531c4112461a9846f87820ef41da83791906314c6d143798cee19fc20e83790cad107608c841d0bb62a2220ec483090a00ac20e846108ce2a6220ec485090600ac54a846d15210de608c8483090a12441bc841d0bf600ac2378567185517ee2428a72883b118423384691532159c54b43798922120c242837908d211bc5f543798922107408c84830bf60de453a45fb890612142448a7f08c229f220ec5fb1c0a31fc70e83d9083917ee1df8e1c892304642ed8a890ace15cc241849115f2306412b8baa8bb7046424184850bb62a0c54245db89061214238846b1829124624288f1023229ba20ec4910bb5046608c82850839178e01b8d10883b44e420e4491994e0efc1ea8c8f0922320a2edc3cb1925171e1a98e4288f3120c2438724883b046413b841d029a120c24387251c8e324c66d8d5707b2139c06d848e883b0a0c08c438b9aa60ff46a64119890a02942e3838b02320d8c57f846315ed0d8e2368461161504660c3817f02ce171c2ed838b182203d4242811908da118420e8a3506c61a6c6194119830e05fc0b385c70bb60e2c6088d710136178c23189cf0912300405881a7030e28c408c90fb02fe059c07a867f08f221341b182af0cce) (ReplayFast.packedGroup 6 0x26da0d5c00908f2161c2db867100de160c1c390a503060abc0bd8209010a454c0f28017007a481c0d5849a88f300241048e090176083c1c3830789d60c1a1c3c009042e0d4c1a8837314f207743ed8fe31fd63a4c2698fe0860f143c29741d383a6083e05b824483a7030c09941cf8ca206320d5c0e502cd01be10582170012434c1a88fb100de446c8428a791f5e0d841ac89b504aa2e42037c0090412382405b873880ab26ec23889c080133c740d582090012073c106821b1e5a48240428543155a026c02a92551f0e45dc03741cf8356002478e82091e9a083c78f9209010a150c556809b00aa49548bb8f4900df1a941c34009801206ac46f835306ce01bc1068aad0192078c73981df060e3c42037c1ab06a6014c46f836700123c7428e8f1f155a032423c8e77006a077c2958f13009e08b40378b27167e1aec37c8acf03a6073c79f84a5129a4ad40ca81af076604bc18b447983c60022183c04f006a01bc362874b1b5e0c1c79484e507ae3cbc1438eba8013002423c448f806202d2243c20d04363cb2004c4870356237c1a98367001208347958e7309b600d40f281ab041a39cc1b084d119523c8a004cf1d0356121c73b88df06a60d9c7a58aad01923c7c4ae8f1306c211740044487955a123c78e809b090d123e46f836103560d4c1b38f4b1e3e169c0ee8f13045a19aa244cf4106b23cfa243c4870586092452a448794ce159c241c2c9173d0e1e24182f086cf3cf41068f208357082410b820b04320d9c55684871f72482426084b903be14bc7cd81e3042e0864104820b1f72165431d85b50d4a085c10c90071d2a013c019820b1f7208249048543098202347fe80851b02032403786bb0d7e1abc3b68c411fea25340d58387202645dc2414487955a03241b3820b042e237c1a98fad03c6077c74582ff1f210d9e1b388df08f316cc78e4367955a086410582171f720d847db83531f5a3c741b381e508ba11e21b3c1dd1f2214041b3448599f60ff2241c30d168209245cf44798416085c1b08fb71d16134c7d7446f809e1404623445d8e1629e2004cf3f00120d447a0400989b6318c1ac80090f71115600b852b09d616b40a782d488a322a43fc443580ae4282041c2eb04de020c0164425a0ca08647b742d385d60b4c15486ab02fd108e4e3852e883b14ac2b141ed83da25da209c49708ad0dee33986830b6907b61bd8ade8037006c12281ed0a95100620c86730cf61a0c34385b503250dee1bd8ae487fb139c60943f3a1b60b3219dc4e309ce3c3a006c74d0eea0cec0068390876b168c49b43af85b2104a02ac58100a90e2e877834a830b11540c243818fca269a1afc9c117a60dec5fb4331892e1172195c4df0c7e1f1c166431f8a660bdc26f85bf21a2432218ec08f00590c36238846314e50c16075802c85f330ec192414583f605148d8824285eb13cc003429f80c6017c07e429782c203f2144c289052e3bf41ea8edc852f0ef41df8ee48513231c78442238bde12f2101c42d230507fe217869b1be6429c2b841f18d06145400c832c83b7138c0e1400f801e080a0e8c00f08a1072600783ae8367003c0ff4193801e27ba041c00f0105064600785d2831b003c5104187801e076a0bfc00f199505ae00785d482cb003c1c040eb801e03aa0a7c00f2381053600790b2824b003c4004123801e18a208cc00f2269038600780e081ff003c34640fd801e064a05ac35900a22c841c240b3801e080c196400f801e059203bc6ef0d624b1202ac55b0b6900ee2788222803f086449f400f829e007c00786370076015424184871152391c31f85c680ab046400f803b029e03f41fc400f81660a0c0a78119050a0fe433b867f001e0d4c32b400f823202cc141814f050a09dc02a801f076601dc01b81df076a003c7238d5705ea4a443f040b3823205fc0c3829f016a02cc07a815308dd02ce08c829f029e02cc03b40fd821603fa059c119021602ca05ac119053e053c1da8d7681670a7c07f4077876a324a02ac05500ee32f40a7801f039633d40e480b519de18fc05940b5869a049466740b380aa053c66d867f0cee195c1da407780aa053c08c83b306060fe42c885bb19ea139418287470f6e17a43218283196d015600f803b8396077c4d8401f803e053c02a8cda803f053c03b805503a2007c0078331007604642418487090a368c6e68c5d07de33c4649834f02d616a45118bef02462f840598bea80ef007c0f1800e80ab120c24388a8803f00ec144819104f633c408c83e9006e02d41d98483090e121427d801f1a02355c6a98055071635345f08be321ca119407e875680ab12141958d4f0882288a00fccf102320fa41878311016a07c42ef801f19ba0cac03b84dd03e2120c2438485091231742d485e3024625245f58bcb17c20dec311401f89f600dc26e80b503e214740d9811907661a24342851b031a38846ab8055038e123c17c85c9003e1bb40a686eb01fe14c42cc418d83e201de65685e280ab13ec0c6818701ea03cc01b84dd036604641d98483090a38846e681c7091e0be402a86ed052e1ab403b802c8513064407a81190766053c18e83f313d207446d18cad061907462bc8118832300ec08c851d03a20fbc1f686890322120c243824511520a2218ec1f10bc50c3665e8d011a950a6e01c831c844714fc32a82230ae9)) (q (ReplayFast.packedGroup 6 0x16dc354835307f208320c0c04d0b0e16dc01f90d3009a421453c8209000e071c16f90e7031208ac06386730d5210fc21e81810831071e026803f21ce060c0e3915d0ce20acc13b800683ef09bc15941c7800e013401f908503ae439c0c1822b018e09dc15986310ac5053629e863105a900fe02681f7007d022e23a860505a900fe02685b3043e083c104804d0b0e071c003801318160b4404582ed141606c40a68075007e010414283f9038e01342c381dd23e6282c20d806b0b6e1a3c11dc007056a081412a8a1317322d841c08fd0841f001c10481c7043e004c60582d1041d087e02681c703ba454a10dc1a70a4219a43f8421794de1c945ee8bd906ba2f5a0e3c04d0b66001c0e382d10b0508360978007056a081412a8a1317262d845cc8b9d04ba2e7a102c951134e26fc2bf899a83f7068c4a741c7809a16cc0e381e5009a161c106821703f6282c0d841fb83ae08ac063823905ea0824003820503aa001c1428277009a161c11580c705da08240fb85b705be19cc18881fb060a177210bc567041d08361048007038e079411c804d0b0e08345058285050606c41fc808b05da03f421e840d07ed08360e3804d0b0e282c106420f841e09545098a6717262d8452d8b9c841f25444b189bf136e266c29b89c0841b001c15a820d04aa284c5338b93173216945ce420d92a2258c4df89b70b4a26ea102c64f05520b7a0e3c04d038e16ca0ecc19107ed071e0038285050607941a981c707f2013492a81d7087a013411580c707ee0e6c2b141c7800e0d4c142828303ca013492a812f087e001c15a81c7143e2e4c5ee857f16d9071e026859503b20f1c7808a5109ba071c37786b1258a411c0e98ee683b3117402641d387b60f6481741ab87a20f4c1e6903883030284530416b9e060864762416982d22dbc08a8b9a82d3095c0898b608113022412040b59732095c5f9404d841202dc05a81dd009905967ab8ec507ae3dfa045c2a70116302a09ec2a701f902d610486c703ca072c8828c8b016a095c5cc8b6114262e74089c593047903ae23d865c80df0b2450d406d8eb610f2026c5c50d8d002e0bd91ba80130f5c14d4007800e04f4042800904120594005806d23e60134903806f24ba078c2d9406f807a45cc33a8133003a1252026c00900da002c003813d010a082405d8e2f009a0912036c1dd00170594003813d010a002c0048209022647cc0368e090b0e16cc4e185b514521a94909852b00de03ac73b848902cf033c4da4165800e002c699406d8012044c00b82090176073471782450cfa01b40b4836a8227001c08981df0b6501be10d8e831eea033c037411382263822092c117034e10bc398922c8227077c00380091916002c08980b5839602d45cd8a2716de04545fc400780120824003812503a60024003816502ce161c84290a50a7e06042c141678412002400381250d8d059600381e48097060c0bd8166800f0774004804b09d6143c0d585ad02ca16b4004858705da143c00b8563031a05ac63c84eb03b2001c050817b00be04e401641d98012161c63c820923ca0a2a0d5c30700970d4c00581ab0b2a076473b8f3d1e863d2c01a80cf09b6134479f804b14f1076600481ab0b0e002c1a981f70416083463c85b70412156c1a880a106e629e40ec820506c20d9c7398f2b1e4600d426d84d083b3005c40e85d904de158c0ec802c8417082c2418a6684170b141618a7a835715240058009041202dc0d58e771e863d2c06785a7137a02ec39c910501ae079c5f98b9b032a087c351870905dd06ae10480b700160024363835106e6082429d809b0e72441430580b522d6095c45b8b99172e299c2328f7081d715141a580eb08a6151489280eb114e0aba09ec00b090e0e82003c587002e439c0038583027a053a0b2c0170176001c2c3911b039a053c2c140eb810a1514892924d069502d653b82c3173501be4e082c5134d012e1ab877119ed002e00480170412085c105821900de3ee407581ab0176002c122806d00960daa026c67d002e00f406a807108560d94157404b8176021467381e3039a0e92005c009035603240758219042e082c0378fb900163fb480381e11d2a00cc1a783731ffa29e47fa8359016a095c5c8400b83ba3a54274823b0176032480380d7032a05941ab837523ba0fec2748d7f1b06083c3838daf2026403c3a087430016013402582fd0eea1dac8058383070a0ef41c883930926166c22184450b8642c2107c70720261d0c2468aba835703ac10c821700de0024104820f23e6401c1818fed03c60d3c74a8ffd019e1b1c4da8a2903550c0e7cd91f3045613a41818e95009e033c6d743039b8e1acc7fa420f83c23a5480380cf0fb63fb41a783731ffa29e44da81ab86b23fd2075c009041203ac0d581258176083a075c1ab0432085c105806f1f72002480b84dd01d63a5401981251fda3a5480b900709a23fd41a7851e82cb36bc53c80511fe9049609280eb847608e480b808505da00f402d84950b660354803816501d6169c76c900b06063fb41a790131ffa0f042208bdb02862fb2181c3c5232106ae03785b31c110496181890080df0024104806f0a7e11e42c3858303560494852818183061152092c5ad09d602142c185870a7e0bb400b82390a1e078416a818d02d6053c0c081cd024a0a2a1c3cb9304aa) (ReplayFast.packedGroup 6 0x2f7c1638a6e84e309c40a54289a0ee4a2c7f48ed107823f920e3d02125163dc2076c3c9079a3b6a074c0e901d906060c0828907b2071a1a5c4d506950dd64bd8af906fe2bea1b5c6830cfa17742144367877a41ba155c2711baa0aaa1b2c2c716e9087e10f8ad086c324ec80f435d86d6091211cc69d0a99046e348811a83a70f4c0e9420d8472083219ec303083908de34e823686370cf418d42fd8d3a0bf2186d25909350c1e17f839e82a312e40a8430585fe0eb2130c00704c1097e003825e84e318c41384145817e0512181c03f0abd0bfe3e8855e8233072c08c42fd884e111a17bc3df252905a61e4816883570bdc0d5868085ef40bc81a83d91dbd0bd661d8c7c841f00fc2af820e82d30f3c0b442f1a322407a0e3c3c1038e40b2156c191082903b607680fc84df09bc155427184e20ab2154c2a905150ba616c841485cb0ae45c0420f86b6083a0c0d14303024544144403f813a00fa168d1291b8e45fa045c08b01fd0a7e11e8ac284ab095408a421983960ccc02d81cd053d00fe01f821884db09b44fa424985d2045c09882490bfa18741c64219800e086404d9255057b290c5758ae51f7e2b42157c6a50cb9095e12b8ad8854f0e2c16a42a58136290a11dc23b13e900fe2b3803e84ff001c10b4203832e080a136ca01057627ca12bd0ff1621095615d8aca84931a7434b8b168477280416389e2843f2bac1638a428433001c20d9251042f2294574411986660462102c2f70a4d07f62338b0683ef136423741d985e20c3453d846517e1051e0a38458836706342fc416b88c22a520a6c2ad029504863b8910a8113142c303403f8d4a0482010c0d50365001e003816a801b047c0c48700800f008401f81f7000e16b4250817b03be4292003c03f0412001c00680210b5607dc63c84b106a60bb404485ad087e02d4010803f001a157c20e4089804200fc1a9852b001a001c56985ab0b5a13ac2af82b5041207dc1768c790962077c044908503fa05341a882d508ea06340c882d1042d0086010816b801a3822010c1f700421aa486f40b5831a0762010c209000e00fc0fb852d0a56077c85291f319d242140c4861902d610f421f802107ba1002010c43f087a001c0108209016a315c10240b5887a02d4102ca3906a905ae01f81f703be47cc29590a50c320824003800d016e31e4258855f02d601142da868f0ce61504212800d000e0ad411d80cf040905ae00389eb001a001c097838702d605940e98219050a41fa107c54705a907de0068aac8367034c07082d6833b139427489171f1d05a60d58f08825b13ac50689c70ca6193c0c940c784ee0a0c079400d807e078c00640b5887e430422f85b905bd003600680b5220a3c7205ac209016e003400382b51ee602d43d28f1d0b8a072c0b440498a1a29aa006d2550136082401f80b70a5a14ac0038811009210f400685490b5a159c1a882df22d60bac1078563029a11d2006c049087a106c047809b012e082405b8007056a16d44e186790d4a0b7c00680d501a60a9c0de81bf018e0acc124812d11e623fc0ce8866801b0824003809b007e02dc2da86a505be270c02481cd001a077c13b85c5056602341aa400d8412001c04d80b70b6a1a9416f8295087e0ecc21e83fb069e0f741f483eb04ee00340d981f709ce087c37690d707fa00cc736421f8e261dd410f85bf04aa0e4c06e8ece843f3bec6b58fda83ef3c3c840907520b607dc7ef41b39e723e3c12a8f7a801b086410f81b30b7e095475e8f31001a3cda0d9cf331ef206cc761421f9e763b2c7be80db0b9209b4937404981362044104803f016e14b42958007009215242d683530ace0d4416f916b05d6083c2b1814d031a064423a82b50506085a107c007056a031c12488f311fe23bc43386950201012601f81e3055e0824003809b016e16d435282df052a19cc047809700920d3c2d7916b041e198c2a0821f054a0a14141825684d3041c016420f852a00fc00382b51452113413b82850506083c12b4049807e0abc0038209016e16d4339808f012e0324024854103be0a14172821904fe39fc0288f608093073437f803f055e0824003809b016e16d435282df0cf219cc04780970a5a14ac15a894d02f6012409788a9133e10541ce802d00ce1714226820f841e0af2024c6ff019200fc00382090ff209a42e291d7050a44a4024827f05cb3e9c75a903305fe3e0213fc219122e3d5c6d78e7e84d332a48ee806703fa105401683a705a9095e0b5825720fe3e047ee83fd01b609fa12bc2191e6a3e0c0d98f7e84ab2aa4540926e841f092459c8b3b167e38e452a41f781b609a42e4826c8367036c2e087ef0eb219b2006c7ef088200343eb413d911203ca039c13d036500fe01f8aad0412001c12b820f0b6602dc2db86a504aa00fc46f807300e207da15ec8b5173907de0fb82af818e092447142a9a51a0fda153c42b05b203f214dc6a50b6107de047809b005a0b7c0a081f684bb06448964257807e2ab404d8209000e00fc10785b3039a237c2b3825505be09dc15942558ce20af210bc3f908ae0b9410b421f887a1142107c03f1e3901f62fe807c841b31d40bd8fcd0982061a026d1cf247d00fe026803f0b65071e1eb828883030a241ed9142807f01342b3822b018e013401f90e70412001c0e382df0872446c2c382850302)))) (q (q (ReplayFast.packedGroup 6 0x4f4064819d079104f68ca843f087a0fdc1ce8409099901ce01f82f301364654277834f11d614bc88691410b8a143447a920903f501b604e80ed00e609fc01f83950dfe073413b8097011e077c064820b033a0f2409e806d0999082e04d82df056a00fc277834f0a5e45ac285850d05a623d40fdc7f903f501ce076809d220a06bc37f81cd01360b7c13b803f05e601cc159867121f905361bc8ae882570d4c32f40ed81da0efc13b80c9013a465432f83530aba15b40a6812b07f204bc1db83c882570efc13b80ed025625bc1db83b881db026c07681e5039602741be40ed812e079437f81cd013a0efc13b803f035e441407682191096271c0418007007e06dc1ae824904161b020fdc3c315ca07ec52143c987921f6c7ce89491d2d0f267ab8f171ca239fa1e1cae51c1e2b42036c06d087d0efe04e828b03ca001c0e582b507050ee621f843d07ee229c204851a876f072c1bec00706f900b60a2802c87072ba455a8ad1022a27da1bec03f156a2ba457289f702262b9a1bccab50afe2b42124c19715562b6c55f8b13159a2c541248af286bb001c1ae8a4083ef00c40fb4251807e09420dbc007007e06da128c007016e2b5457d85c504a22a9a076c1cd01d90d960038ae08417227c105862d0d4e19621aec5a1149d01f65708ab515a22ba4521807d15d506760ce910286670d443008700855719f41554325913e44c4105423f847e1ad20fdc46515c506a60d481fa864306a4190819f135903ce0c480f301810c860d481fb14290c6e01b88908607008c1ce82e885f32b6c55f857f13f907ee0d381fa8277157c016813b014d088e11189f885e325fc4c08463130d0b963d689e4857f2a4c543846715350aae07f851b092d04ee09d80f2843b190410e4169883605a2150c2ff06b90a5618184c4841b060c106415185fe05420dfc55f007e244a041c1bf0105087626f821c82d711240b582f885130efc0c942718ade25e44c0837d15e1094e30086b884833a0474283d51cf108fe29f88852355089e4c08b0d04b62b62111caf9157208f457e42138e020dc42c6832e83eb4004802860d2011075e06084290e01071e0ea83b883770d4c02f400b893a002c24f41ad802a3f120a6c3b704263d7c26c8f5a80bf017c112809d029a1a2a031c44f00c609ca0c9c2f11edd061e01680c10ef5056628892a8829b00f409981dd003a02ba09cc0c104a60dc208ec3210809017e04e805f044a077c28482410d1504160b1810481fb1934328819281db061c0f240af815e08fa02fc22700bd02663d68a4880bf017c0f24063884e081a02fc09d0d16075c0ea85730376018c02f822521a602642f784b4813313c421d85f90f660254048c0a30059017e0ea81bb00be02640d681390121026603181d50376017c04c843301da0b1404a810c81db07cc0fa810d0551026603181d7039615cc0dd843b0132089486982bf14f20a2c14c811d0969018e0eb85730376017c03180ed0ed2088a076c1d50376017c1fc810d10621272031c1cb0412026403184f10bf209ec14385cd0fc603b4052829481db13c494a828881332e4c5ed8a1f17ba2db408a838301320562031c225014a018a033c31b054100e601a80391cc9017e112809d044e082402f8573014a0b9492e8067076610fa033c2c9038e0a5461d81d880bf089c1048573014a017c4e68063050e019c172925c80cf0d8407681c680c70c9402382ab0529017e1a880a3014a02542b981e5044e005c10483b300be0fe42f784b50a26145c28c836f0cc649741b28361038e0a544d58c3b244d017e1d981cb0666005c1438279020e0fc401681b100c6017c03380fd029a0dc4138836518760a52048c091013e00b21b2d25d05910b96869868a837706ec0f2429586f20b941b2829505820de2062cb9b17f60b1c53b40c181820312095c67302550efe830906707aa407a192c325077d0c06180865a82bb19c40ae43b78426139c26e903c86cf27045fd837d17a50b267a182cb1fc50b0e16182c906cd056612d89b6808f011c0ac4367949a3d7a172c2e5173d0b0e7c48a471eb1011e023836707aa0b0a1b3c04706ce40d2192c32507920f2c7f74325a0220f547f342f58ce60bd2155cc3b064a0aaa0acc3c302b240e41db9072877f403480a83cf1fd10ec609f845885f32a642338a9085eb19ec341808a857f09e415f818085930f541de8f7c829b105c29c867b029909c613883b0858b0a2c1fb82f505510b0e1df9026857f0be49464257857e1542059c25701662efc1648a6881670b141618a98801f003c07e80b3018200b21e3c0070df90e8601c8b4c81d71a9407541db8aa6436c0ed421f802a370a039cfcd00e501be03783a113c901be161806e8417082c10f43ad956a227c574831715a10e9e0d2831681d700fc2af80ea8037001c00d43a588f643720e8c40b03a10e8616289ec873f14cc00f4029834600a21c0c38117310afe8618308820b04140b0800f00590ade15b8a1b057e283a19bc5eb0be20b52156c04905aa0cdc1564323831a0c8a1c6c4ef24cd096627183f303890186030825886570efc1954347816e16d20bfc17f05a90ade16282b714210a9e050802c84d30d1c15340e181c20a62086c10d04d10e2e23589d2870f10a41b7416b805611b40b5416982d206aa1c2cb9f1732118c5cb43839726) (q (ReplayFast.packedGroup 6 0x69c05041eb834e0c8a007c1a7001d075e0d3825c81d3069c074408b834e022a0e4c1a70391074e0d3834881ff069c07f41d18dbe0e644c94123834e00fc2af90dd02460cda0b5d0031ff6404c1da8f48805705ac685802b182e11c460a411987ae04620e7c3e9235107360d091c4838f1d8429241bf9f4248e411b41bd838e0c3204bc1bd1da23b5404b8ed91d7e0d3c1da8ed2837b1f6c75f411987aa016a04bc353023215ac08c81bd007e165476b800715ca159c575846308da11c45718ae11486025c0f68ed4837b02dc08c800d1415046602f8119016e1b1c39c80288233017c08c41a98b0a01843ce40af83aa02ba0a3c1470db60b920d3c2ed0051043e0d6810e8333033c4e04197881210da0cac00715d5014e0d581d302d20f5c83d402180a600820c0c015060503ae00680ea82ef01048da40f1886603c20a7c14104dd050e190848b035100ee01f803a814f010c053816300a60a5a09cc03d0271041602181048143074412e40618a1a0182037c06f0475025e0df91a1233e0cfc3c9829517f619f41d8814317e6053c34a809707120e6405089bd17ca0ddc0d383150806289a0a7c09b24ba467c19f867d028623e4050c0a10181025e19f8018805300a401f8007013a28ba014c029032a093c0a789630d1605dc35289c10302025c4c24195878e06540528a54832b00a40c089850d1605dc3528b41012f44647df842f012d062e16384ae82ef1a2c03dc079031500a64d3868b00f2062c3548b990abe0f1c2be85650ce205dc2d9852b00f600a4067851d22322d840ff809680f72e645cf8471070a11b45339171027e2e4c03d834504d100a64d3868b00f2062c3548b99034e44641e3857d173e1a4424c814f14ce17fc5ba82cf16c200a404b418b8b6e00342da4181878e10c43454177839a1a2a0a7c0a5078d051e0cb81990336253a08cc6c70077046446f82ed0076012208cc119044a02da08cc8df017702ec0ee8244807713c42fb84f10a7e06f401d85ed05a900ee2b984f1098619443268119028e00ec13d823e828f02ec15040c9813a00fc0038894816b2e641bf8b9a810316341b783270a1a146400c813303c901ee19f919f06aa18bc02292970286075a02dcecb000e020476583530676016c0f18e6f1dea077c766804f035d01760dd86c680b70d4c78780b51cde0104786807b1dea1674784805b1e0a12340648bf3031e46d202dc0b51cde016c18984bf096e3c341a98f0f1dea16741a7805d1e123bac020807b01924aac77e814713bd032678683531e1e3bd41a78eeb1d963ba427f8b3107fd01767758ef500f6017421a86e31dd1016e77a8f09069e3bac78683531e1e167405a8e6f008201ec651830f07ba3bf422081bf17da051c22b805d00b619ec33882aa816b02d40678ef4816b3c341a98f0f0b3e001c0c089bd00f73b2c03d8e6f000e02d419d8033038a1bc43e28f0f0b2a03248648eea819303241a78ee4819302d42678f0e816b001c765835301034a2c772407b83c601ec77283530b6501ee3ed8eca801b0324006843f067a01ec2b583530ace00fc04085ef0b5616b405a83f705d64a041cd82df058901ee19e814f0b5a16ac085835300f5053e064843f001901ee03d80b4819316b425080c9001a05dc0ca91a70b5614742b5833d029e062a064c56b056a003420d80070191062e20d800707590206363810b23ca010c040855721ce0f1a0bec4710715038e15b826c80a7038c02980e30fb607aa071c1cf01c60fac21f40e38cf205f425180e3025e038c0c5868707ca105445441cf8cf205f4250417986c607f458840fd89e205e407e41b787d2280a0c8c8ed09da173c1ad418d8d52459a006c56b001a14ac0e785ad0b560d4c19e83510322063456983f100c21e74105400d839e16b42d584eb007e157c2b5833d0ab606440c6860303f600341a681b6841700fc20f800703da0da457041fb85ea10420e7c2ed007e07362b583c6801b1434030800d055906de02383f106c906ce27a83e9252d06be00380cf13fd01de26e80772125064e2708256830300fc04e8ae682ff090c2a541798d4a13b432685590b56073c0bf414d89da03fc23d81b2827b072c8f9412d95d22b9c4fb8ae5004a2ad2079c42f0346112c09440f1873205e4251867b1d5903b600381ec81af001c0e583c715ca2ad457489f706e607b411e40c9829a27da05cc71b0325025e502885112a101f60c180f280e70b9c1718b6080db29dc4b1825b14cd01a634d8028809301b402481cd013a077c141827900fa0bec04d809d0a3a001c0348811042e0eb2034c0170136023c37f81af232a45d41688069021a01ca03ec0bb0b8a0854717406d8092001c0f281cb04f20a0c0e6809b013a0c941c1404981da012403681df007e13ac04e82530b8a237c0e68353051601f4893928d05520604128407d89d600fc211406d81da0124145806d013a005c0ef80c900fa025c0ce8007042e0f2204bc03f012e13bc94b86ff0a5e0fd428680f100d20c7203ec09b013a106c32f8007057901b6036818e80e713dc03e406d883606bc04b80d70516027487980070dfe02e4041809b0a3a00fc1ae81b7032e0eb2024c09d01da00fc09680ed00da1bfc039841b232a00fc09788a907f20124277852e80e703b437f81cd00da025c047809d056a077c01f839500e6) (ReplayFast.packedGroup 6 0x417c07f8f748257042431f852d252e0f741a7800d1386115c094803f0abe177c1d2851d17fa04ac0ec80a5032904ae20d91a708662e7c53d8a2b17d2054c210412982520034084805b024e42442ca8007019e3bb41958ef28213280c093805b07d20d3c36483e900b6049c0068109019e41aa084c3e900b6049c2ca80cf003e14cc828405ba122078c296800d0b2a06cc94b834f07ba0424095805b1d0a04dc753412b8b2a04ac74f8e691cfa04de2998007063503fe01b80fe82571654003832a821339b475b8ea51d6216fc1f3877f0dee0ff474140c782120eaa049c093007e157c0d4876f05b2060c02580c70181049e093812987ba280a050c0a103ae0724198840b0309049e0d9852d001a14ac01f855f074a0466003803f0abe0d3c03d84130d5204241d580a505e104260be89d708ca276a081c007007e469c052898712fe118c7e340ff87fa1bd436686ed0eea0db40b9846b216903ee55a8ae9074e2b42079c6a900f5037e10f8298817b0d3c028c0bd25163a5c819901909c601440d78360817b39fc7ab8f811ec2014431e80cf06c1022e4cc8132811313944c54053a05e4a2c7bf400381160224029801509e21944052809b0bda05fc2af800d0005022e02980150caa0a1c025408980a6005404585828003000407d40278002009a03fc00124c1008e0008126803b00040ba401580a617d403f801505360b74075401580a6029416e809b017a0a1c02580df00a60a1c00380a52392026c0e58015003a008c9458f8707ae3b22011c0a500a6001c05e863701360b7404482870096077c8e481cb003a05fc305853109ae18542aa87cb0dee070c4c68164803b0dd4111401583ba077c16e8053050e012c00380a5017a022404d855f002a05fc042927b03aa0a9a00ac2dd00a60a1c330827b2392029430a809b002a008c00e813b01e610fc81940f385ba014c143804b014a026c079860b02fd03ce26b8053239218dc29889a10aaa0ea43e087cb07f61abc37b81c31cf23d6c7ab9279032e3d4206fce2f0a9502f6029808b84f6101a044c0530be64a5a03fc2dd02bd014e03f82dd0256022416e805301364724551804b0c0206ec04582a90c5a281c46f835101ae0912045c1bb1351022602991c90766022421f804e81130b74095407f8ace026c2af83a50d4a14a42d8405380a62a8a02cc05923fd014e08582dd0ace01fc04d805323920ccc92e843f025e0a2203fc10b0dc9014e1a9809b0abe4724081810b021210fc09780c10ace4974144404f82d206ac02981191dfd01364a585fd022e1a6c21781a312ea013405e807f0daa1c843f381cd02523e8414982371be6013c01885c107b213642f490bb0fbd01fe4ba804d130e037c4bf862b085e068c2af87370f46292414780b7056a01fc15786a50ab2158407f865b0b6e022c2e5808881bf25d405e804d130e10bc0d184651486037c3d1828f00fe1a942b3834681bf045c36a87210fce04a407a82dd037d02f608b842f1c1e455407982b50f4603d405e404d8bfa10bc0d187f11f7e25ec521810b009a25fc2318e0f22aa0ad43d180bd8e421f9c0df404d885e3efc52181a30bfa1fc44bd813f01be116c62b80bd071225f4026915481bf00042fe811705ce1a6c21781a30c2e18d44b982bb0faa1cfc738831705c2045439b87330daa1ec4094859703ed02f62178fbf148604fc22d8c57071225f417e923f0c8620b43c3407f8916260c2a58271027a044a000c07f017a00040b881b7051902f60ad80bd045e23f412640bd8382000609b807f0002037c05e81e907be102421d400180fe08bc143800103fe33ec2a741c180fe05c40e0926d051907060b8807f0366313a0b8c0bd026f08bc09b815b07a2464206fc0df02e1056e1468137049612041a9834f02b608441008d270e2a0702032c065003a010c0b08163001d04de03f82870001037e06f828d026e099c01a81ce826f04dc357874103f904de09b831903c107f606f828d0e0e08ba0e7c1fd0ea21abc3ae8741090211f418484a709c20cd4105821081bf037c0adc07f09ea4a5c1f181e881bf037c05e815b008a073c03f415b84320a3206fc225077600040ad80df0429089610c828d044a1de43ae824b09020d4c1a782310421056e3bc875d0eee1d3c10c848102b60d4c108824b069e08c6693820082b70c640ad8dac844b086403f8ac90002474c146421984320ef41e28231044a037a10ac21500fd08c664b807f0502356210cc2310e821abc10c423188fa11fc1128391071e001453242258eee1d3c10cc3190432078c126421983fa099a0f0c23503c209320ffc3c5159103c6078867303fd0856140823283ff19c40e841c187822b220adc13703fa340c0f08c4e81bf172406f839680ff070403f8211049607fc10a828d16521e643a3815a842b092c0ff807f042207041a78795040107fe03f8211038218fc26f83d507960f6414680bd00024244126834f0402167c4c74137890211fc09b407f838207fc1a8835304620804146824b00fe0f543a6874102b7056c117420b86a208020ffc00711be0894240847d06a20dcc577916b0b0507f6240847f158d07ee02881ae834f17cc2f6830481fb195400b80fc82ff02dc0bf41878abe087c3048187065903f60d380fc829b069c0a64049834e0122070c1a701c104160d381048143))) (q (q (ReplayFast.packedGroup 6 0x244548217030200d41cd8399012a0b5442082d9069e029410781b103f2052c00740098056001403d86a501e601e4296852b00020034022831106f6001c01f8595069e013c0f180550652016c2718009219214cc3e5893f0dee424c735405ba0ca41548228eb506b2059a02ac1e3069e0c441bd89c3000e00fc2af8595006a07441cd82d5041e14c404286631452016c02a8b8320ca033c75a405ba0f224fc7594055807e040c063404f807e157c027404580560014188800d06f601e4000803f0abe0d3c022804f8e0206a40c080c0808b00040028f7f001a3e047b7807b0d4a00ac079852d0a5600fc0f1835f1cfe18fc0678f8307c60462002c00d06f600ac0798079000e14b42958001007e157c02288a9042e06040518004808b0ecc003803f0abe165402283f90bde0b542988b83009d01460a88028809f3d5c1d08ec4808b3e041659032807324fc299905704b2414a015c52d252e00e403d86a5001a03cc09780070002011457080a506aa0cfc015902f05963dfa022c52d252e00e403d86a5001a03cc0278355067e00ac022404f807201ec352800d138603cc00380a5233e05e4022c52d252e00341bd80f3025e01e40008eff205e013c1e2812720d900e62958039065203cc0978079000e14b4000800d007e4a5c0288013035a00f424a8028807300341bd80f3025e01e4003852d0a56000401f855f023e049c94b803905aa01140f680950146198c30f834506a9011680f8f6f0e360b2a01cc29d0f6600e40f680b8807302541a58354806b00fc2af811f05d20d0c08f841503121dba018c007098e0b2c80e9033073e3a5a004d04b00c2078c82081fb1d4100160de802880030004003805a800300c400481e3006a00e400380010a5a0034295803f0abe16541bd8005225e2d3429882d500f217bc0494009801a000403c8093006a3b2413d8f3901b6078c74180310a5603cc7c3803f06f6270c7ba8123019e01540044035850e0002002c001007e157c0c883df024d0006003800d03c60004018805b011a06740028f8f1d060f5401a830b0e961c442ca8f75019e09841158028800b165400681e3000200c402d808d008a03cc0ce803f000a00d404487450f8a350c2a982cd1e5e19147a786fb044225da044c30b01120ecc16181971ecd00160798595001a078c000803100b6023403c819d0a5a14ac002404581e6165400681e3000200c402d808d00f20674296852b01b20284002ce8504820b343e087c90eea1d2418590b7000a3994022843d1cfa0fec68b40d9801a078c000803100b603cc0ce8e83006a0c243a086af087a0fec0ef90e51e35023607980310002078c02d8e81001a3e1c0ce8595011a3d8c050c0350612064c3a084ab0d5e3abc93b408d80b600c40f18e81006a00347c385951ee2033c090802906ae28a202dd28b0061011601f855f07c2039c050843e806300c40068001008a3b8c07980071eba10fc21e83b307f6016c1ef902b01ba023425483930efe1bdc92b408d800200c400680f3087e016c1ef902b087a0fec1d98f5d03c63a6c0198007038a1bb43ba827b24de3f6202dc001001a00c4079843f087a01147ae81e31d3606741fb8409203607ec8124045801a00040188f5d03c63a6c01980f3000e40dc21f843d050e0ecc1f083fb033a40fc81581c50dda1bcc3ba87b724de1d7c7ec827d1fd900c600081e3001a165400380f30062067402d843f087a0ecc1f083fb011a036474e83390de21f14141804481b3165410e80d91d323fa481483390dea1df4937827d1fad036631f81da811b001c2ca8f591ebe0cac7aa405b81b200340008031033a001c0f1841b0b2a14741aa805b01fe1bc438787c5008a0ad4110808d045603ec1304045800e154c022903909923fa202dc001001a00fc2af8031074a078c02d40d9801a0004018819d000e078c2ca80d90f961bdc38880ff1cf23c847a980cf03be09841168f1481b3350c2a98fbd0c7e3eea02dcf591cf23d7c7a9863f033100c61428079000e00040f1852d0a5600fc2af859501d60bdc02d83b307da00c427180ff0de21f142a8853101b103fe0e290930066399a018cf591cf23b0479e8f55006219140a980dd0aa646dc3e440d98bde0b52050c6a90141024e02d828501d5016e0f586a9087d011631f86451fdd007e80190091ffe03fc7a14001808a000401f855f069e1dbc06080d903520fec3ce852d252e0f741d981b7001a161402d909103c614ac0498187003e3c1c84090711f0e16fc2428392803f08242ca8129003e3dac7bc8f890a6616fc1c984df09961542000c10900b642440f1841b0a5a0034295803f0abe14740db9297069e0e941ee8413069e00fc2ca8129000e04ac07981ed019e000400f8a791d8e3dac2478f62800304a42ca812b019e0002095cf71073e4132000c03f06be31441c0861b0d2e0b8c01f8595000e07b400f8f6b1ef23c647c481b50c820c7c70785050a0600044ec401f800e00cc271801f038a14cc29a86f120b23f043e284c9044205aa094ce811d560ed475141278a5a00fc2af814d0d4a4a52084c05b212200340938f0702120f74094412780b60034093812981e610fa093c3e92101042602d800d01e610fc21e83b307f641c42df80dd07261dfc37b83fd1f0d016e006812700b60424094852d252e0f7409583d9019e) (ReplayFast.packedGroup 6 0x7e07a800302162fec005811b1399005e2af80290d8e010c008803d1336268c00b89630006042c4e0800b139a0aec216857e802f157c01486c7008600444d1803d0bfa1e0c0cd82b914921cdc39986d5002e06f4083800b139a045c10140178aee19d42c7807f13820b6c18381b9002d00460f982cf029e0044016401b8d8e096c014801b081e2fb200dc6c7059e0064036825b00521b1c0f981a50abe051400d82b102820044048401b83e618b45fd86970681006605286c6801f2dd412d8b7e8003000400285b2801b2e645b08b9d00d2284a005ca13144e096c4a84009813a003a002c02900120034005803f000206340768004801b15ac005c00d003206ec00540198036012400c81bb03ca072c006837c80370d4c00680070089003602e90fd0cea0034014401980020d4c02f803301fa148a00bc01706010056054816f1006091a008c011015d004e21980f08017002c2a5400f803e00a2002c00715d2002c0008595003e08ac05b80070b6e050c3478005056a085c0038013001e27ec13589f480272af41358ab2801f001c2bf81ef15b2097c00c823d1ad21c32004c35106e500160058005214a002c00f801506a2035a002c00b016e000400f85b70d4a19c40a182ff000e030c05f80090026001400740098306072c10682b1001227ec4fa89f1140238f40c5810d0096290a004c00900362af412a8ad8803708f45598ab105761f52004c29f1621001600580b70002007c2db86a5000e0014035801300122b0c0778a008013007c0058013000a01ac061818902f602a405b80010b6e1a940a180090036034435e401b80de038c01c881c8013007c0058013000a001c004821b0591006607787d51565004e0038abd003227ea005c01f0d96001c00d801f0042050c015842f0016013400982b50afe2b6c1bf8c2d022600943d181cb00d61f9c2f081e48027007c003801300d2072c8f982708017001c00589708057001c70a89fc8043001c113401f816e17140e5837d220a02dc05d401b8d3a1a6456d4019816e005c00380010b6e1aa43528fc7214a006421c804a8033001c56c80b3042e15fa009c12500d1002e559825b157d0026023800907de025c1f1926d0032078c1a98017001601c40ee834f00a200ec0648fd31ffe3d0c80390051fee3e5c2e48037000e013a005c00b000e0d4c0f186c100a5002e1a98209008e00241f7809724da00640f185b30d8207740bb8013003e002c34540139e86401403b8ff0801300240108013003605dc0ee804707ca0fac00c81e306a6010403580170cca0ebc8c086c103ea007c24e800b00c609cc5cd868f16e639c2010c04706a6004c00d802107ca00640f19181241e1b047ff900320120cac80340098026006c00440218412002200dc04700260fac01a81e303ea0082009c013008e0ecc1a981e3003600ac01ac019031e0322009c01b0032078c1a98047076601040358017006a16cc360802b241e077424e801302ee002c3398663173609cc11c8206806b006c00c81e306a6011c1d9801f0057025c3608f43201240140fa8037000e00ac25685d6803f16cc92e401b812e00640f18353008e0ecc03583dd03ba01647a28057003616cc02a401b87ba025c1d9801f0866197c1ee841b211a16cc907801b014a0d3c0a3803506ce2e6c04c873b0dc2289c4c4823902da2a3c91e8c2080b3011c0f1835300d600fc02c84330d82001c04e8b13160627f411c8ada80b3011c00c83dd012e0ecc064801e80ab497400f4021807e078c1a980170042199436080071625013e28082048033011c00b804f003201641878041069e10a421a805507ea0e8c1cd80c1042501561a784350d0601041f2836b00aa03940ac813880b30d3c21a8041002e013c02383dd00320c3c1b5807500770354047803a80330d3c00c817706dd013e020801724da474c58d84f5069e10d40278081255201540f8813280ab0ba4047808a80a716cc5734051831e3d12027c38706e2173c2e8807c808f001c027804700821b64931803f012e1b0404e8afb13fa03e4152404f8082498c93280470e2e12ec36c86c10b660d3c003865f035a2b9c052828b02d609d48b58833057e1844239811c808f010436c9263008e043c01f809d000e1b0427b82f91625011e052809b00110116035805f025900f64df8bf904b62e7201dc2d701a603a2019c4c1097200ca01cc03d010500d622c815d08ad00ce000852e806304c400e872b054500ae26e81c6802b00042d9400d80761ce2002c1e500030004569800d000214ac00281df0a5a00fc2af812f1152010c0038217012a0b644c8805105a9003e0268970801b00fc03c80050086077c00681ad0029003601f80f3001e02940d88079000a077c0068043020e00561868028801b000400280a5041214ac0068595071a03841438015006211dc05e4015800a010c0528a45071a0004023400f800a00fc296852b000200342af85950012001c03c80f3001e0e34015803101be00540b0833102f2014a015c03f000e010c2af8087017a4794032847702c6074c197400f807e001c2af85950766003c0188087017a04148f2400f807e001c021859507ca0fbc1a7837b006a013c19481ed00b63dbc754803300710026009805923fe015c053400580560014188800d06f6270c07980070a5a14ac000803f0abe)) (q (ReplayFast.packedGroup 4 0xc3638005014a299a002c00316c2002c08b800500521b1c4198b75007a01cc4d3800f0262001c5cf82db001a00bc4e28b97139a11a410186d302ad003605a800c800f045c0cf88e50052001c16082910046099407b80110196033405580b1015a2e4464e91f303ba39ea008c2c10c3a04c408b86990062009c0f3857b21a62e42007cb9b0007005c008800f04b6000c5fd861d0d2e00640d2802905c60bbc0058b6f007a1cec39981170bfa04542bf872700fe072c0888e75084e15dc5f280150026007409a8bec80071b1c16d801704b60044007801900062fb401e800b000a00bc5b78e750afd000e3638573002e00440078625000601b409886c705b6096c00c822903ce0a8c39586e1138a13f423489cc80330aec15c8bfb000629da008c01704b61b1c014855f0036019c00880c4802f1b1c01489bd003e1a8400c806d002e268c033840f106627044dc8549058e040200bc0171382187400c806d02620ae400589bd0d42007c01482e3153a266c01e873b0e66045c2fe8727003a451403f4017803201b409882b90016007c4de86c700520b8c16d8a9d1336005c39d81170292007413180a9034e0a2a008c09f0021007e0d0800a802f00f402180f50d8e00a42af8011002e003c0d2825b16de007c03682b90262292439d86e102a9) (ReplayFast.packedGroup 0 0x90002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25824 : (runProg 6 (evenMask 217) (s25824,get4 s25824 0) p25824).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h70 h82 h84 h88 h90 h92 h100 h102 h104 h110
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u92 (R u90 (R u84 Z1422 84) 90) 92)
  have u96 := (R u92 (R u90 (R u84 Z1431 84) 90) 92)
  have u76 := (R u92 (R u90 (R u84 Z1434 84) 90) 92)
  have u124 := (R u92 (R u90 (R u84 Z1435 84) 90) 92)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25824 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3885,(R Z7713 u104 104),(R u1 Z3 1)⟩,⟨Z1071,(R Z4951 u76 76),Z1071,Z1071⟩,⟨Z2198,Z5822,Z2198,Z2198⟩,⟨(R u63 Z3037 63),Z6628,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4188,(R Z7851 u110 110),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u90 Z1324 90),Z5169,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6131,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3256 127),(R (R Z6760 u82 82) u110 110),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4551 u96 96),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5404,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2598 49),Z6254,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3506,Z7164,Z3506,Z3506⟩⟩,⟨⟨(R u79 Z747 79),Z4795,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5671 u36 36) u100 100),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z2834 127),Z6526,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3716,(R Z7285 u82 82),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4012 u36 36) u100 100),(R (R Z7750 u104 104) u110 110),(R u65 Z27 65)⟩,⟨(R u70 Z1110 70),(R (R (R Z5015 u36 36) u76 76) u100 100),(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨Z2246,Z5854,Z2246,Z2246⟩,⟨(R u63 Z3138 63),Z6656,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),Z4300,(R u102 (R u70 Z291 70) 102),(R u102 (R u70 Z291 70) 102)⟩,⟨Z1470,(R Z5316 u96 96),Z1470,Z1470⟩,⟨(R (R Z2504 u104 104) u110 110),Z6164,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨(R u63 Z3273 63),Z6858,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z567,Z4628,Z567,Z567⟩,⟨Z1791,Z5447,Z1791,Z1791⟩,⟨Z2658,Z6290,Z2658,Z2658⟩,⟨Z3575,(R Z7192 u82 82),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z764 15),(R Z4837 u91 91),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2116,(R Z5726 u96 96),Z2116,Z2116⟩,⟨(R u24 Z2874 24),Z6551,(R u24 Z2874 24),(R u24 Z2874 24)⟩,⟨Z3759,(R Z7381 u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4082 u36 36) u76 76) u100 100),Z7771,(R u65 Z65 65)⟩,⟨(R Z1177 u88 88),(R Z5077 u96 96),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2300,Z5942,Z2300,Z2300⟩,⟨Z3195,Z6683,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4432 u36 36) u91 91) u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1510,(R (R Z5350 u91 91) u124 124),Z1510,Z1510⟩,⟨(R u113 Z2530 113),(R Z6199 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3355,(R Z7043 u82 82),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z656 79),(R Z4716 u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u102 Z1900 102),(R (R Z5472 u36 36) u100 100),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2739 113),Z6339,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3632,(R Z7240 u82 82),Z3632,Z3632⟩⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R Z4867 u36 36) u100 100),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z2143,(R (R Z5750 u96 96) u124 124),Z2143,Z2143⟩,⟨(R u49 Z2921 49),Z6572,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3810,(R Z7464 u110 110),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4140 u91 91),(R (R Z7823 u104 104) u110 110),(R u65 Z127 65)⟩,⟨(R u24 (R Z1205 u20 20) 24),(R (R Z5128 u36 36) u100 100),(R u24 (R Z1205 u20 20) 24),(R u24 (R Z1205 u20 20) 24)⟩,⟨Z2349,(R Z6016 u110 110),Z2349,Z2349⟩,⟨(R Z3229 u110 110),Z6711,(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u65 Z434 65),Z4512,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1553,(R (R Z5375 u36 36) u100 100),Z1553,Z1553⟩,⟨(R u49 Z2547 49),(R (R Z6220 u82 82) u110 110),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3456,(R Z7133 u110 110),Z3456,Z3456⟩⟩,⟨⟨(R u70 Z702 70),(R Z4757 u96 96),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1998,(R (R (R (R Z5598 u36 36) u91 91) u96 96) u100 100),Z1998,Z1998⟩,⟨Z2790,Z6447,Z2790,Z2790⟩,⟨Z3670,(R Z7260 u82 82),Z3670,Z3670⟩⟩,⟨⟨(R u84 Z1006 84),(R Z4903 u124 124),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2166,(R (R Z5774 u36 36) u100 100),Z2166,Z2166⟩,⟨Z2976,(R Z6603 u104 104),Z2976,Z2976⟩,⟨Z3849,Z7688,Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z3976 u76 76),(R Z7717 u104 104),(R u1 Z7 1)⟩,⟨Z1076,(R Z4962 u76 76),Z1076,Z1076⟩,⟨Z2217,Z5827,Z2217,Z2217⟩,⟨Z3073,(R Z6636 u104 104),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z232 65),(R Z4264 u91 91),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1333 90),Z5177,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6143 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3260 127),Z6778,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4568 u36 36) u100 100),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5409,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2621 113),Z6262,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3531,(R Z7169 u110 110),Z3531,Z3531⟩⟩,⟨⟨(R u79 Z751 79),(R Z4802 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2083,Z5692,Z2083,Z2083⟩,⟨(R u127 Z2846 127),Z6534,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3726,(R (R Z7289 u82 82) u110 110),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4032,(R Z7755 u110 110),(R u65 Z31 65)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R (R (R Z5019 u36 36) u76 76) u100 100) u124 124),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2254,Z5859,Z2254,Z2254⟩,⟨(R u127 Z3152 127),Z6664,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z300,(R Z4326 u96 96),Z300,Z300⟩,⟨Z1482,Z5323,Z1482,Z1482⟩,⟨(R u49 Z2511 49),(R Z6170 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3298 127),(R Z6864 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z588 u28 28),Z4648,(R Z588 u28 28),(R Z588 u28 28)⟩,⟨(R Z1812 u100 100),(R Z5457 u96 96),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6310,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3593,(R (R Z7198 u82 82) u110 110),Z3593,Z3593⟩⟩,⟨⟨(R u15 Z768 15),(R Z4852 u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2130,(R Z5733 u96 96),Z2130,Z2130⟩,⟨Z2880,(R Z6556 u110 110),Z2880,Z2880⟩,⟨Z3763,Z7395,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z88,(R Z4096 u76 76),Z7794,Z88⟩,⟨(R u24 Z1184 24),Z5082,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2304,(R Z5963 u82 82),Z2304,Z2304⟩,⟨Z3200,(R Z6691 u110 110),Z3200,Z3200⟩⟩,⟨⟨Z353,(R Z4452 u91 91),Z353,Z353⟩,⟨Z1520,Z5356,Z1520,Z1520⟩,⟨(R u113 Z2534 113),(R Z6204 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3413,(R Z7051 u82 82),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z660 79),(R Z4733 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1911,Z5491,Z1911,Z1911⟩,⟨Z2753,Z6410,Z2753,Z2753⟩,⟨Z3639,(R (R Z7244 u82 82) u110 110),Z3639,Z3639⟩⟩,⟨⟨(R Z889 u26 26),Z4884,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2147,(R (R Z5762 u36 36) u100 100),Z2147,Z2147⟩,⟨(R u49 Z2932 49),Z6579,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3816,(R Z7473 u104 104),Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4152 u36 36) u100 100),(R Z7830 u104 104),Z139⟩,⟨(R Z1256 u26 26),(R Z5144 u96 96),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2355,Z6023,Z2355,Z2355⟩,⟨(R u63 Z3237 63),Z6742,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4526 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5380 u36 36) u100 100) u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2551 49),(R Z6225 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3465,Z7144,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z726 15),Z4764,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2016,(R (R (R Z5606 u91 91) u96 96) u124 124),Z2016,Z2016⟩,⟨Z2794,Z6500,Z2794,Z2794⟩,⟨Z3689,(R Z7267 u82 82),Z3689,Z3689⟩⟩,⟨⟨Z1025,(R Z4916 u76 76),Z1025,Z1025⟩,⟨Z2176,(R (R Z5778 u36 36) u100 100),Z2176,Z2176⟩,⟨(R Z2990 u26 26),Z6610,(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨Z3861,(R Z7693 u110 110),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3987,Z7726,(R u65 Z19 65)⟩,⟨Z1081,(R Z5001 u76 76),Z1081,Z1081⟩,⟨Z2236,Z5838,Z2236,Z2236⟩,⟨(R Z3095 u28 28),(R Z6643 u104 104),(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨(R u70 Z281 70),(R (R Z4274 u36 36) u100 100),(R u70 Z281 70),(R u70 Z281 70)⟩,⟨(R Z1364 u28 28),Z5183,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2467,Z6150,Z2467,Z2467⟩,⟨(R u63 Z3265 63),Z6792,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z512,(R (R Z4576 u36 36) u100 100),Z512,Z512⟩,⟨(R u102 Z1756 102),Z5414,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2632 113),Z6270,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3551,(R Z7173 u82 82),Z3551,Z3551⟩⟩,⟨⟨(R u79 Z755 79),Z4810,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2105,(R (R (R Z5709 u36 36) u96 96) u100 100),Z2105,Z2105⟩,⟨(R u127 Z2852 127),Z6539,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3739,Z7296,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4040,Z7760,(R u1 Z37 1)⟩,⟨(R u24 Z1136 24),(R Z5041 u76 76),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨(R Z2263 u36 36),Z5867,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u127 Z3163 127),Z6671,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4332 u36 36) u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1497,(R Z5340 u91 91),Z1497,Z1497⟩,⟨(R u49 Z2517 49),(R Z6182 u82 82),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3320,Z6872,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z621 15),(R Z4668 u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1817,(R Z5461 u96 96),Z1817,Z1817⟩,⟨Z2700,Z6320,Z2700,Z2700⟩,⟨Z3613,(R Z7219 u82 82),Z3613,Z3613⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z4857 u96 96) u124 124),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z2135,(R Z5737 u96 96),Z2135,Z2135⟩,⟨(R Z2907 u88 88),Z6562,(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3769,Z7436,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4106 u76 76),(R Z7802 u104 104),(R u1 Z92 1)⟩,⟨(R u24 Z1191 24),Z5087,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2338,Z5992,Z2338,Z2338⟩,⟨Z3214,(R Z6698 u110 110),Z3214,Z3214⟩⟩,⟨⟨(R Z375 u6 6),(R (R Z4476 u36 36) u100 100),(R Z375 u6 6),(R Z375 u6 6)⟩,⟨(R u90 Z1532 90),(R (R (R Z5363 u36 36) u96 96) u100 100),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2538 113),(R Z6210 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3432,Z7118,Z3432,Z3432⟩⟩,⟨⟨Z683,(R (R (R Z4741 u36 36) u76 76) u100 100),Z683,Z683⟩,⟨(R u102 (R u70 Z1960 70) 102),Z5495,(R u102 (R u70 Z1960 70) 102),(R u102 (R u70 Z1960 70) 102)⟩,⟨(R Z2776 u38 38),(R Z6423 u104 104),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3645,(R Z7248 u82 82),Z3645,Z3645⟩⟩,⟨⟨(R Z939 u20 20),Z4891,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2151,(R (R (R Z5766 u36 36) u100 100) u124 124),Z2151,Z2151⟩,⟨(R u113 Z2947 113),(R Z6588 u110 110),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3829,Z7486,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4168,(R Z7838 u110 110),(R u84 Z173 84)⟩,⟨(R u90 Z1268 90),(R (R Z5151 u36 36) u100 100),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2364,(R Z6103 u82 82),Z2364,Z2364⟩,⟨(R u127 Z3248 127),(R Z6748 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4536 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1659,Z5393,Z1659,Z1659⟩,⟨(R u113 Z2572 113),(R Z6230 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3491,(R Z7155 u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z734 15),(R Z4786 u91 91),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z2025 u104 104),(R (R (R Z5616 u36 36) u91 91) u100 100),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u102 Z2798 102),(R Z6508 u104 104),(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3694,(R (R (R Z7274 u82 82) u104 104) u110 110),Z3694,Z3694⟩⟩,⟨⟨Z1048,(R (R Z4939 u76 76) u91 91),Z1048,Z1048⟩,⟨(R Z2183 u110 110),(R (R Z5782 u36 36) u100 100),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3008,(R Z6616 u110 110),Z3008,Z3008⟩,⟨Z3868,(R Z7698 u104 104),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4002,Z7736,(R u65 Z23 65)⟩,⟨(R u24 Z1089 24),(R (R (R Z5010 u76 76) u96 96) u124 124),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2241,Z5847,Z2241,Z2241⟩,⟨(R u63 Z3126 63),(R Z6648 u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u70 Z287 70),Z4296,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨Z1454,Z5189,Z1454,Z1454⟩,⟨Z2478,(R Z6156 u110 110),Z2478,Z2478⟩,⟨(R u63 Z3269 63),(R Z6844 u110 110),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4584 u36 36) u100 100) u124 124),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1786 u36 36),(R (R (R Z5433 u36 36) u91 91) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2636 113),(R Z6280 u110 110),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3559,(R (R Z7184 u82 82) u110 110),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4827 u91 91) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2110,(R (R (R Z5713 u36 36) u96 96) u100 100),Z2110,Z2110⟩,⟨(R u24 Z2866 24),(R Z6544 u104 104),(R u24 Z2866 24),(R u24 Z2866 24)⟩,⟨Z3746,(R Z7349 u110 110),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4050 u76 76),(R Z7765 u110 110),(R u1 Z44 1)⟩,⟨Z1167,(R Z5053 u76 76),Z1167,Z1167⟩,⟨(R (R Z2291 u76 76) u124 124),Z5890,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3183,(R Z6676 u110 110),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z331 79),Z4360,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1503,(R Z5345 u91 91),Z1503,Z1503⟩,⟨(R u113 Z2526 113),(R Z6194 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3328,(R Z7037 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z645 79),(R Z4704 u124 124),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1894 u38 38),(R (R Z5468 u36 36) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2719 49),Z6330,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3617,(R Z7225 u82 82),Z3617,Z3617⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4863 u36 36) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2139,(R Z5742 u96 96),Z2139,Z2139⟩,⟨(R (R Z2911 u88 88) u104 104),Z6567,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,⟨Z3793,Z7442,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4126,(R Z7814 u110 110),(R u65 Z116 65)⟩,⟨(R u24 Z1198 24),Z5097,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R Z2343 u110 110),Z5999,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3225,Z6703,Z3225,Z3225⟩⟩,⟨⟨Z406,Z4500,Z406,Z406⟩,⟨(R u90 Z1543 90),(R Z5369 u96 96),(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u49 Z2543 49),(R Z6215 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3443,Z7126,Z3443,Z3443⟩⟩,⟨⟨Z694,(R (R Z4749 u76 76) u124 124),Z694,Z694⟩,⟨Z1978,(R Z5506 u124 124),Z1978,Z1978⟩,⟨Z2781,(R Z6435 u110 110),Z2781,Z2781⟩,⟨Z3661,(R (R Z7253 u82 82) u110 110),Z3661,Z3661⟩⟩,⟨⟨Z962,(R Z4899 u124 124),Z962,Z962⟩,⟨Z2155,(R (R Z5770 u36 36) u100 100),Z2155,Z2155⟩,⟨(R u113 Z2956 113),Z6595,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3843,Z7595,Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4176,(R Z7844 u110 110),(R u1 Z206 1)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R (R (R Z5155 u36 36) u100 100) u124 124),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨Z2401,Z6112,Z2401,Z2401⟩,⟨(R u127 Z3252 127),(R Z6754 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z472,(R Z4544 u96 96),Z472,Z472⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5399,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2594,Z6236,Z2594,Z2594⟩,⟨Z3498,(R Z7159 u110 110),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z743 79),Z4791,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2038,(R Z5659 u96 96),Z2038,Z2038⟩,⟨(R u63 Z2811 63),(R Z6518 u110 110),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3701,(R (R Z7279 u82 82) u110 110),Z3701,Z3701⟩⟩,⟨⟨Z1058,(R Z4945 u76 76),Z1058,Z1058⟩,⟨(R Z2188 u110 110),(R (R (R Z5786 u36 36) u100 100) u124 124),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R Z3012 u124 124),Z6622,(R Z3012 u124 124),(R Z3012 u124 124)⟩,⟨Z3879,Z7707,Z3879,Z3879⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3886,(R (R Z7714 u104 104) u110 110),(R u1 Z4 1)⟩,⟨Z1072,(R (R Z4955 u76 76) u96 96),Z1072,Z1072⟩,⟨Z2211,Z5823,Z2211,Z2211⟩,⟨(R u127 Z3056 127),(R Z6631 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4254,Z7852,(R u70 (R u65 Z225 65) 70)⟩,⟨(R u92 (R u90 Z1326 90) 92),Z5173,(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6132,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3257 127),(R Z6762 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4552 u96 96),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1712,Z5405,Z1712,Z1712⟩,⟨(R u49 Z2607 49),Z6255,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3517,Z7165,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z748 79),Z4796,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5684,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z2837 127),Z6527,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3719,(R Z7286 u82 82),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4018,(R Z7751 u104 104),(R u65 Z28 65)⟩,⟨Z1111,(R (R (R Z5016 u36 36) u76 76) u100 100),Z1111,Z1111⟩,⟨Z2248,(R Z5855 u124 124),Z2248,Z2248⟩,⟨(R u63 Z3139 63),(R Z6659 u110 110),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u102 (R u70 Z292 70) 102),Z4302,(R u102 (R u70 Z292 70) 102),(R u102 (R u70 Z292 70) 102)⟩,⟨Z1471,(R (R Z5317 u36 36) u100 100),Z1471,Z1471⟩,⟨(R Z2505 u104 104),Z6166,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3274 63),(R Z6859 u110 110),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z576,Z4634,Z576,Z576⟩,⟨Z1808,Z5450,Z1808,Z1808⟩,⟨(R Z2668 u36 36),Z6291,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3578,(R Z7193 u82 82),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4839 u36 36) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2119,(R Z5728 u96 96),Z2119,Z2119⟩,⟨(R u24 Z2875 24),Z6552,(R u24 Z2875 24),(R u24 Z2875 24)⟩,⟨Z3760,(R Z7382 u104 104),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R Z4084 u36 36) u76 76) u100 100),(R Z7780 u104 104),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1179 u88 88),(R (R Z5078 u36 36) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2301,Z5943,Z2301,Z2301⟩,⟨Z3196,Z6684,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z343 79),(R Z4440 u91 91),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1514,(R Z5351 u91 91),Z1514,Z1514⟩,⟨(R u113 Z2531 113),(R Z6200 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3357,(R Z7047 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z657 79),Z4720,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u102 Z1901 102),Z5484,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2744 113),Z6342,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3633,(R (R Z7241 u82 82) u104 104),Z3633,Z3633⟩⟩,⟨⟨(R (R Z886 u20 20) u26 26),Z4880,(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨Z2144,(R Z5751 u96 96),Z2144,Z2144⟩,⟨(R u49 Z2926 49),(R Z6574 u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3811,(R Z7469 u104 104),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4142,(R Z7824 u104 104),(R u65 Z128 65)⟩,⟨Z1235,Z5131,Z1235,Z1235⟩,⟨Z2351,Z6018,Z2351,Z2351⟩,⟨(R u63 Z3233 63),Z6712,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4514 u36 36) u96 96) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5377 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2548 49),(R Z6222 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3458,Z7135,Z3458,Z3458⟩⟩,⟨⟨(R u70 Z708 70),(R (R Z4758 u36 36) u100 100),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z2001,(R (R Z5601 u91 91) u96 96),Z2001,Z2001⟩,⟨(R u102 Z2791 102),Z6448,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3680,(R (R Z7261 u82 82) u110 110),Z3680,Z3680⟩⟩,⟨⟨(R u92 (R u84 Z1016 84) 92),(R Z4905 u76 76),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨Z2170,(R (R Z5775 u36 36) u100 100),Z2170,Z2170⟩,⟨Z2977,(R Z6604 u104 104),Z2977,Z2977⟩,⟨Z3854,(R Z7690 u104 104),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3978,Z7721,(R u1 Z9 1)⟩,⟨(R u24 Z1077 24),(R Z4963 u76 76),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2218,Z5828,Z2218,Z2218⟩,⟨Z3082,(R (R Z6639 u104 104) u110 110),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z237 65),Z4266,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5178,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2454,(R Z6144 u104 104),Z2454,Z2454⟩,⟨(R u127 Z3261 127),Z6782,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u90 Z504 90),(R (R Z4570 u36 36) u100 100),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R Z1736 u36 36),Z5411,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2622 113),Z6264,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3542,Z7170,Z3542,Z3542⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4803 u36 36) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2084,Z5693,Z2084,Z2084⟩,⟨(R u127 Z2847 127),Z6535,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3727,(R Z7290 u82 82),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4034,Z7757,(R u65 Z32 65)⟩,⟨Z1129,(R (R (R Z5020 u36 36) u76 76) u100 100),Z1129,Z1129⟩,⟨Z2255,Z5863,Z2255,Z2255⟩,⟨(R u127 Z3153 127),Z6667,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4327 u96 96),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1494,Z5324,Z1494,Z1494⟩,⟨(R u49 Z2514 49),(R Z6172 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R (R Z3316 u96 96) u124 124),(R (R Z6865 u104 104) u110 110),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨(R Z590 u28 28),Z4652,(R Z590 u28 28),(R Z590 u28 28)⟩,⟨(R Z1813 u100 100),(R Z5458 u96 96),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u84 Z2680 84),Z6312,(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3595,(R Z7199 u82 82),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z786 79),(R Z4853 u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2131,(R Z5734 u96 96),Z2131,Z2131⟩,⟨Z2886,Z6558,Z2886,Z2886⟩,⟨Z3764,Z7412,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4098 u76 76),(R Z7798 u104 104),(R u1 Z89 1)⟩,⟨(R u24 Z1185 24),Z5083,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2313,Z5966,Z2313,Z2313⟩,⟨Z3201,(R Z6692 u110 110),Z3201,Z3201⟩⟩,⟨⟨(R u24 Z359 24),(R Z4468 u91 91),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R Z1522 u26 26),Z5359,(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u113 Z2535 113),(R (R Z6206 u82 82) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3417,(R Z7052 u82 82),Z3417,Z3417⟩⟩,⟨⟨Z669,(R Z4735 u76 76),Z669,Z669⟩,⟨Z1923,(R Z5492 u124 124),Z1923,Z1923⟩,⟨Z2768,Z6412,Z2768,Z2768⟩,⟨Z3641,(R Z7245 u82 82),Z3641,Z3641⟩⟩,⟨⟨Z917,Z4886,Z917,Z917⟩,⟨Z2148,(R (R Z5763 u36 36) u100 100),Z2148,Z2148⟩,⟨(R u113 Z2940 113),Z6580,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3817,(R Z7479 u110 110),Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z141,Z4158,(R Z7832 u104 104),Z141⟩,⟨(R Z1259 u26 26),(R (R Z5146 u96 96) u124 124),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2358,Z6027,Z2358,Z2358⟩,⟨(R u63 Z3239 63),Z6743,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4528 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5381 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2568 113),(R Z6226 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3467,Z7151,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z730 15),(R Z4766 u124 124),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2019,(R (R Z5607 u91 91) u96 96),Z2019,Z2019⟩,⟨(R u102 Z2795 102),Z6502,(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3690,(R (R Z7268 u82 82) u110 110),Z3690,Z3690⟩⟩,⟨⟨Z1044,(R Z4917 u76 76),Z1044,Z1044⟩,⟨Z2177,(R (R Z5779 u36 36) u100 100),Z2177,Z2177⟩,⟨Z2997,Z6611,Z2997,Z2997⟩,⟨Z3863,Z7694,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3992,(R Z7728 u110 110),(R u65 Z20 65)⟩,⟨Z1083,(R (R (R (R Z5002 u36 36) u76 76) u96 96) u100 100),Z1083,Z1083⟩,⟨Z2237,Z5842,Z2237,Z2237⟩,⟨(R Z3096 u28 28),(R Z6644 u104 104),(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u102 (R u70 Z282 70) 102),(R (R Z4276 u36 36) u100 100),(R u102 (R u70 Z282 70) 102),(R u102 (R u70 Z282 70) 102)⟩,⟨(R Z1366 u28 28),Z5184,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2468,Z6152,Z2468,Z2468⟩,⟨(R u63 Z3266 63),Z6829,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4578 u36 36) u100 100),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1762 u100 100),(R Z5415 u124 124),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2633 113),Z6272,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3553,(R Z7177 u82 82),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z757 79),(R Z4811 u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2107,(R (R (R Z5710 u36 36) u96 96) u100 100),Z2107,Z2107⟩,⟨Z2855,Z6540,Z2855,Z2855⟩,⟨Z3741,(R Z7303 u110 110),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4044 u124 124),Z7761,(R u1 Z38 1)⟩,⟨Z1141,(R Z5047 u76 76),Z1141,Z1141⟩,⟨Z2269,(R Z5868 u124 124),Z2269,Z2269⟩,⟨(R u127 Z3164 127),Z6672,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4344,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1499,(R (R Z5341 u91 91) u96 96),Z1499,Z1499⟩,⟨(R u49 Z2518 49),(R Z6184 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3322,(R Z6874 u110 110),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z622 15),Z4676,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1871,(R (R Z5462 u96 96) u124 124),Z1871,Z1871⟩,⟨(R u49 Z2706 49),(R Z6322 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3614,(R Z7221 u82 82),Z3614,Z3614⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4858 u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2136,(R Z5738 u96 96),Z2136,Z2136⟩,⟨(R (R Z2908 u88 88) u104 104),Z6563,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,⟨Z3771,(R Z7437 u104 104),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4108 u76 76),(R Z7808 u110 110),(R u1 Z100 1)⟩,⟨(R u24 Z1192 24),Z5090,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2339,Z5994,Z2339,Z2339⟩,⟨Z3218,(R Z6699 u110 110),Z3218,Z3218⟩⟩,⟨⟨(R u70 Z380 70),Z4486,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u90 Z1533 90),(R Z5365 u96 96),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2540 113),(R Z6211 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3433,Z7120,Z3433,Z3433⟩⟩,⟨⟨Z690,(R Z4744 u76 76),Z690,Z690⟩,⟨(R u102 (R u70 Z1969 70) 102),Z5496,(R u102 (R u70 Z1969 70) 102),(R u102 (R u70 Z1969 70) 102)⟩,⟨(R Z2777 u38 38),Z6428,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3647,(R (R Z7250 u82 82) u104 104),Z3647,Z3647⟩⟩,⟨⟨(R Z940 u20 20),Z4894,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2152,(R (R Z5767 u36 36) u100 100),Z2152,Z2152⟩,⟨(R u113 Z2952 113),Z6590,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3830,(R Z7581 u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4170,(R Z7839 u110 110),(R u84 Z179 84)⟩,⟨(R u90 Z1271 90),(R (R Z5152 u36 36) u100 100),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2367,(R Z6104 u82 82),Z2367,Z2367⟩,⟨(R u127 Z3249 127),(R Z6749 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z455,(R Z4538 u96 96),Z455,Z455⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5394,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2573 113),(R Z6231 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3493,(R Z7156 u104 104),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z737 15),Z4787,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z2027 u104 104),(R Z5640 u91 91),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u102 Z2799 102),Z6512,(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3696,(R (R Z7275 u82 82) u104 104),Z3696,Z3696⟩⟩,⟨⟨Z1051,(R Z4940 u76 76),Z1051,Z1051⟩,⟨(R Z2184 u110 110),(R (R Z5783 u36 36) u100 100),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u90 Z3009 90),Z6618,(R u90 Z3009 90),(R u90 Z3009 90)⟩,⟨Z3874,Z7700,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4006 u96 96),Z7739,(R u65 Z24 65)⟩,⟨(R u24 Z1091 24),(R (R Z5011 u76 76) u96 96),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2242,Z5849,Z2242,Z2242⟩,⟨(R u63 Z3127 63),(R Z6651 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u102 (R u70 Z288 70) 102),Z4297,(R u102 (R u70 Z288 70) 102),(R u102 (R u70 Z288 70) 102)⟩,⟨Z1464,Z5191,Z1464,Z1464⟩,⟨Z2479,Z6159,Z2479,Z2479⟩,⟨(R u63 Z3270 63),Z6846,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4586 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1787 u36 36),(R Z5436 u91 91),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2645,Z6284,Z2645,Z2645⟩,⟨Z3560,(R Z7186 u82 82),Z3560,Z3560⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z4828 u36 36) u91 91) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2112,(R (R (R Z5714 u36 36) u96 96) u100 100),Z2112,Z2112⟩,⟨(R u24 Z2869 24),Z6546,(R u24 Z2869 24),(R u24 Z2869 24)⟩,⟨Z3747,Z7351,Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4052 u76 76),Z7766,(R u1 Z45 1)⟩,⟨Z1168,Z5073,Z1168,Z1168⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),Z5915,(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨Z3184,Z6679,Z3184,Z3184⟩⟩,⟨⟨(R u79 Z334 79),(R Z4362 u124 124),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1504,(R Z5346 u91 91),Z1504,Z1504⟩,⟨(R u113 Z2527 113),(R Z6195 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3351,(R Z7038 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z646 79),Z4708,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1896 u38 38),(R (R Z5469 u36 36) u100 100),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2727 113),Z6332,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3618,(R Z7226 u82 82),Z3618,Z3618⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4864 u36 36) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2140,(R Z5743 u96 96),Z2140,Z2140⟩,⟨Z2912,Z6568,Z2912,Z2912⟩,⟨Z3794,(R Z7449 u110 110),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4128,Z7817,(R u65 Z117 65)⟩,⟨(R u24 Z1202 24),(R Z5100 u124 124),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2344 u110 110),(R Z6003 u104 104),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3226 u110 110),Z6704,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u1 Z414 1),Z4502,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1544 90),(R Z5370 u96 96),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u49 Z2544 49),(R Z6216 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3451,(R Z7130 u104 104),Z3451,Z3451⟩⟩,⟨⟨(R Z695 u6 6),(R Z4750 u76 76),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1983,Z5507,Z1983,Z1983⟩,⟨(R u102 Z2782 102),(R Z6436 u110 110),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3663,(R Z7254 u82 82),Z3663,Z3663⟩⟩,⟨⟨(R Z969 u91 91),Z4900,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2156,(R (R Z5771 u36 36) u100 100),Z2156,Z2156⟩,⟨(R u113 Z2958 113),Z6596,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3845,Z7621,Z3845,Z3845⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4182 u124 124),(R Z7845 u110 110),(R u1 Z211 1)⟩,⟨(R u92 (R u90 Z1318 90) 92),(R (R Z5156 u36 36) u100 100),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6120,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3253 127),(R (R Z6757 u82 82) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4546 u96 96) u124 124),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5400,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2595 49),Z6242,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3500,Z7161,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z744 79),Z4792,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2039,(R Z5662 u96 96),Z2039,Z2039⟩,⟨(R u63 Z2814 63),(R Z6520 u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3703,(R Z7281 u82 82),Z3703,Z3703⟩⟩,⟨⟨Z1063,(R Z4948 u76 76),Z1063,Z1063⟩,⟨Z2189,(R (R Z5787 u36 36) u100 100),Z2189,Z2189⟩,⟨(R u63 Z3024 63),Z6623,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3880,(R Z7708 u110 110),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3934 u36 36) u100 100),(R Z7715 u104 104),(R u1 Z5 1)⟩,⟨Z1074,(R (R (R Z4956 u36 36) u76 76) u100 100),Z1074,Z1074⟩,⟨Z2212,Z5825,Z2212,Z2212⟩,⟨(R u127 Z3061 127),(R Z6632 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4256,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u92 (R u90 Z1327 90) 92),Z5174,(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6136,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3258 127),(R Z6763 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z492,(R (R Z4560 u36 36) u100 100),Z492,Z492⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5406 u124 124),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2609 49),Z6256,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3521,Z7166,Z3521,Z3521⟩⟩,⟨⟨(R u79 Z749 79),(R Z4797 u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5688,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z2840 127),Z6528,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3722,(R (R Z7287 u82 82) u110 110),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4020,(R Z7752 u104 104),(R u65 Z29 65)⟩,⟨(R u70 Z1112 70),(R (R (R Z5017 u36 36) u76 76) u100 100),(R u70 Z1112 70),(R u70 Z1112 70)⟩,⟨Z2249,Z5856,Z2249,Z2249⟩,⟨(R u63 Z3140 63),(R Z6660 u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u102 (R u70 Z293 70) 102),(R Z4306 u124 124),(R u102 (R u70 Z293 70) 102),(R u102 (R u70 Z293 70) 102)⟩,⟨Z1478,Z5319,Z1478,Z1478⟩,⟨(R u49 Z2509 49),Z6167,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3292 127),Z6861,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z580,Z4638,Z580,Z580⟩,⟨Z1809,Z5453,Z1809,Z1809⟩,⟨(R Z2669 u20 20),Z6292,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3579,(R (R Z7195 u82 82) u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z766 15),(R Z4847 u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2121,(R Z5729 u96 96),Z2121,Z2121⟩,⟨(R u24 Z2877 24),(R Z6554 u110 110),(R u24 Z2877 24),(R u24 Z2877 24)⟩,⟨Z3761,(R Z7388 u110 110),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4090 u76 76),Z7789,(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1180 u88 88),Z5080,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2302,Z5959,Z2302,Z2302⟩,⟨Z3197,Z6686,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z344 79),(R Z4444 u91 91),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1515,(R Z5352 u96 96),Z1515,Z1515⟩,⟨(R u113 Z2532 113),(R Z6202 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3359,(R Z7048 u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z658 79),(R Z4724 u124 124),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u102 Z1905 102),Z5485,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2745 113),Z6344,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3635,(R Z7242 u82 82),Z3635,Z3635⟩⟩,⟨⟨(R Z887 u20 20),(R Z4881 u124 124),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2145,(R (R Z5752 u96 96) u124 124),Z2145,Z2145⟩,⟨(R u49 Z2927 49),(R Z6575 u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3813,(R Z7471 u104 104),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4144,(R Z7825 u104 104),(R u65 Z129 65)⟩,⟨Z1247,Z5137,Z1247,Z1247⟩,⟨Z2352,Z6019,Z2352,Z2352⟩,⟨(R u63 Z3235 63),(R Z6731 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4515 u36 36) u96 96) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5378 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2549 49),(R Z6223 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3460,Z7136,Z3460,Z3460⟩⟩,⟨⟨(R u70 Z714 70),Z4760,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z2002,(R (R Z5603 u91 91) u96 96),Z2002,Z2002⟩,⟨Z2792,Z6494,Z2792,Z2792⟩,⟨Z3684,(R Z7263 u82 82),Z3684,Z3684⟩⟩,⟨⟨(R (R u84 (R Z1019 u82 82) 84) u88 88),(R (R Z4910 u76 76) u96 96),(R (R u84 (R Z1019 u82 82) 84) u88 88),(R (R u84 (R Z1019 u82 82) 84) u88 88)⟩,⟨Z2171,(R (R Z5776 u36 36) u100 100),Z2171,Z2171⟩,⟨Z2986,Z6607,Z2986,Z2986⟩,⟨Z3858,Z7691,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3980,(R Z7723 u110 110),(R u1 Z12 1)⟩,⟨(R u24 Z1078 24),(R (R Z4964 u76 76) u124 124),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2219,Z5831,Z2219,Z2219⟩,⟨Z3085,(R (R Z6640 u104 104) u110 110),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z239 65),(R Z4270 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1355,Z5179,Z1355,Z1355⟩,⟨Z2465,Z6146,Z2465,Z2465⟩,⟨(R u127 Z3263 127),Z6788,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4572 u36 36) u100 100),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1737 u38 38),Z5412,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2623 113),(R Z6267 u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3545,Z7171,Z3545,Z3545⟩⟩,⟨⟨(R u79 Z753 79),Z4806,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2095,Z5694,Z2095,Z2095⟩,⟨(R u127 Z2849 127),Z6536,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3729,(R Z7291 u82 82),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4036,Z7758,(R u65 Z34 65)⟩,⟨(R u24 Z1130 24),(R Z5037 u76 76),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2258,(R Z5864 u124 124),Z2258,Z2258⟩,⟨(R u127 Z3154 127),Z6668,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4328 u96 96),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1495,(R Z5325 u124 124),Z1495,Z1495⟩,⟨(R u49 Z2515 49),(R Z6174 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3317,(R Z6866 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z618,Z4660,Z618,Z618⟩,⟨(R Z1814 u100 100),(R Z5459 u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u84 Z2686 84),Z6314,(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3596,(R Z7200 u82 82),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z788 79),(R Z4855 u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2133,(R Z5735 u96 96),Z2133,Z2133⟩,⟨Z2896,Z6559,Z2896,Z2896⟩,⟨Z3765,Z7434,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4100 u76 76),(R (R Z7799 u104 104) u110 110),(R u1 Z90 1)⟩,⟨(R u24 Z1186 24),Z5084,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2315,Z5968,Z2315,Z2315⟩,⟨Z3208,(R Z6695 u110 110),Z3208,Z3208⟩⟩,⟨⟨(R u24 Z363 24),(R Z4470 u96 96),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R Z1525 u26 26),Z5360,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2536 113),(R (R Z6207 u82 82) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3418,Z7067,Z3418,Z3418⟩⟩,⟨⟨Z671,(R Z4736 u76 76),Z671,Z671⟩,⟨(R u102 Z1956 102),Z5493,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2774 u38 38),Z6416,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3642,(R Z7246 u82 82),Z3642,Z3642⟩⟩,⟨⟨Z935,(R Z4887 u124 124),Z935,Z935⟩,⟨Z2149,(R (R Z5764 u36 36) u100 100),Z2149,Z2149⟩,⟨(R u113 Z2943 113),Z6584,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3823,Z7481,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4160,(R Z7833 u110 110),(R Z162 u20 20)⟩,⟨(R Z1260 u26 26),(R (R Z5149 u36 36) u100 100),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2360,Z6028,Z2360,Z2360⟩,⟨(R u63 Z3242 63),Z6746,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4531 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5391,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2569 113),(R Z6227 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3488,(R Z7152 u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z731 15),Z4767,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2022,(R (R (R Z5610 u36 36) u91 91) u100 100),Z2022,Z2022⟩,⟨(R u102 Z2796 102),Z6504,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3691,(R Z7270 u82 82),Z3691,Z3691⟩⟩,⟨⟨Z1045,(R Z4920 u76 76),Z1045,Z1045⟩,⟨Z2178,(R (R Z5780 u36 36) u100 100),Z2178,Z2178⟩,⟨(R u90 Z2998 90),Z6612,(R u90 Z2998 90),(R u90 Z2998 90)⟩,⟨Z3864,Z7695,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3998 u91 91),(R Z7729 u110 110),(R u65 Z21 65)⟩,⟨Z1085,(R (R Z5008 u76 76) u96 96),Z1085,Z1085⟩,⟨Z2238,Z5843,Z2238,Z2238⟩,⟨(R Z3097 u28 28),(R Z6646 u104 104),(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R u102 (R u70 Z283 70) 102),Z4286,(R u102 (R u70 Z283 70) 102),(R u102 (R u70 Z283 70) 102)⟩,⟨Z1447,Z5186,Z1447,Z1447⟩,⟨Z2475,(R Z6154 u110 110),Z2475,Z2475⟩,⟨(R u63 Z3267 63),Z6837,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4580 u36 36) u100 100),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1765,Z5416,Z1765,Z1765⟩,⟨(R u113 Z2634 113),Z6276,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3555,(R Z7178 u82 82),Z3555,Z3555⟩⟩,⟨⟨Z758,Z4812,Z758,Z758⟩,⟨Z2108,(R (R (R Z5711 u36 36) u96 96) u100 100),Z2108,Z2108⟩,⟨Z2859,(R Z6542 u104 104),Z2859,Z2859⟩,⟨Z3742,(R Z7328 u110 110),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4046,Z7762,(R u1 Z39 1)⟩,⟨Z1142,(R Z5050 u76 76),Z1142,Z1142⟩,⟨(R (R Z2289 u100 100) u124 124),Z5870,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R u127 Z3166 127),(R Z6674 u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4354,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1500,(R (R (R Z5342 u36 36) u91 91) u100 100),Z1500,Z1500⟩,⟨(R u49 Z2524 49),(R Z6190 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3324,Z6876,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z634 15),(R Z4688 u124 124),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1892 u38 38),(R Z5463 u96 96),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2707 49),(R Z6323 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3615,(R Z7222 u82 82),Z3615,Z3615⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4860 u36 36) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2137,(R Z5739 u96 96),Z2137,Z2137⟩,⟨(R (R Z2909 u88 88) u104 104),Z6564,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,⟨Z3773,(R Z7440 u110 110),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4116 u76 76) u124 124),Z7810,(R u1 Z104 1)⟩,⟨(R u24 Z1196 24),(R (R Z5092 u36 36) u100 100),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2340,Z5995,Z2340,Z2340⟩,⟨Z3221,(R Z6700 u110 110),Z3221,Z3221⟩⟩,⟨⟨(R u70 Z390 70),Z4494,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1534,(R Z5366 u96 96),Z1534,Z1534⟩,⟨Z2541,(R Z6212 u82 82),Z2541,Z2541⟩,⟨Z3434,(R Z7121 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R Z692 u6 6),(R Z4747 u76 76),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),Z5499,(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R Z2778 u38 38),Z6430,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3649,(R Z7251 u82 82),Z3649,Z3649⟩⟩,⟨⟨(R u84 Z949 84),(R Z4896 u124 124),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2153,(R (R Z5768 u36 36) u100 100),Z2153,Z2153⟩,⟨(R u113 Z2953 113),Z6592,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3832,(R Z7584 u110 110),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4172,Z7842,(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1287 u91 91),(R (R Z5153 u36 36) u100 100),(R Z1287 u91 91),(R Z1287 u91 91)⟩,⟨(R Z2369 u38 38),Z6106,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3250 127),(R Z6751 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z459,(R Z4540 u96 96),Z459,Z459⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5395 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2575 113),(R Z6232 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3495,(R Z7157 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z741 15),(R Z4788 u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2028 u104 104),(R (R (R Z5653 u36 36) u96 96) u100 100),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2801,Z6514,Z2801,Z2801⟩,⟨Z3697,(R (R Z7276 u82 82) u104 104),Z3697,Z3697⟩⟩,⟨⟨Z1052,(R (R Z4941 u76 76) u96 96),Z1052,Z1052⟩,⟨(R Z2185 u110 110),(R (R (R Z5784 u36 36) u100 100) u124 124),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u90 Z3010 90),Z6619,(R u90 Z3010 90),(R u90 Z3010 90)⟩,⟨Z3875,Z7703,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4008 u96 96),Z7743,(R u65 Z25 65)⟩,⟨Z1094,(R (R (R Z5013 u36 36) u76 76) u100 100),Z1094,Z1094⟩,⟨Z2243,Z5851,Z2243,Z2243⟩,⟨(R u63 Z3128 63),(R Z6652 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u102 (R u70 Z289 70) 102),Z4298,(R u102 (R u70 Z289 70) 102),(R u102 (R u70 Z289 70) 102)⟩,⟨Z1465,(R Z5314 u91 91),Z1465,Z1465⟩,⟨(R (R Z2501 u104 104) u110 110),Z6160,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨(R u63 Z3271 63),Z6847,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4588 u36 36) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1788 u36 36),(R Z5437 u91 91),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2647,Z6286,Z2647,Z2647⟩,⟨Z3561,(R Z7187 u82 82),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z762 15),(R Z4832 u91 91),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2113,(R (R (R (R Z5715 u36 36) u96 96) u100 100) u124 124),Z2113,Z2113⟩,⟨Z2871,Z6547,Z2871,Z2871⟩,⟨Z3756,Z7357,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4074 u76 76),Z7767,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1174,(R Z5075 u91 91),Z1174,Z1174⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),Z5918,(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨Z3188,Z6680,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z335 79),(R Z4422 u91 91),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1508,(R Z5348 u91 91),Z1508,Z1508⟩,⟨(R u113 Z2528 113),(R Z6196 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3352,(R Z7040 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z647 79),Z4710,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1897,(R (R Z5470 u36 36) u100 100),Z1897,Z1897⟩,⟨(R u113 Z2731 113),(R Z6336 u110 110),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3619,(R Z7238 u82 82),Z3619,Z3619⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4865 u36 36) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2141,(R Z5746 u96 96),Z2141,Z2141⟩,⟨(R u49 Z2917 49),Z6570,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3799,Z7452,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4132,(R Z7818 u104 104),(R u65 Z118 65)⟩,⟨(R u24 (R Z1203 u20 20) 24),(R (R (R Z5117 u36 36) u91 91) u100 100),(R u24 (R Z1203 u20 20) 24),(R u24 (R Z1203 u20 20) 24)⟩,⟨(R Z2345 u110 110),Z6012,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3227 u110 110),Z6707,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4506 u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1545 90),(R (R Z5371 u96 96) u124 124),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2545 49),(R (R Z6218 u82 82) u110 110),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3452,Z7131,Z3452,Z3452⟩⟩,⟨⟨(R Z696 u6 6),Z4753,(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1989,(R Z5508 u124 124),Z1989,Z1989⟩,⟨(R u102 Z2787 102),Z6440,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3665,(R Z7255 u82 82),Z3665,Z3665⟩⟩,⟨⟨(R u92 (R u84 Z1004 84) 92),(R Z4901 u124 124),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z2164,(R (R (R Z5772 u36 36) u100 100) u124 124),Z2164,Z2164⟩,⟨Z2961,Z6600,Z2961,Z2961⟩,⟨Z3847,Z7625,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4184 u124 124),Z7846,(R u1 Z212 1)⟩,⟨(R u90 Z1320 90),Z5167,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6126,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3254 127),(R Z6758 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z481,(R Z4549 u96 96),Z481,Z481⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5401 u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2596 49),Z6244,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3503,Z7162,Z3503,Z3503⟩⟩,⟨⟨(R u79 Z745 79),Z4793,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2040,(R (R Z5667 u36 36) u100 100),Z2040,Z2040⟩,⟨(R u63 Z2815 63),Z6524,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3704,(R Z7282 u82 82),Z3704,Z3704⟩⟩,⟨⟨Z1064,(R Z4949 u76 76),Z1064,Z1064⟩,⟨Z2191,(R (R (R Z5788 u36 36) u100 100) u124 124),Z2191,Z2191⟩,⟨(R u63 Z3025 63),Z6624,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3881,Z7710,Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3974 u76 76),(R Z7716 u104 104),(R u1 Z6 1)⟩,⟨Z1075,(R Z4960 u76 76),Z1075,Z1075⟩,⟨Z2214,(R Z5826 u124 124),Z2214,Z2214⟩,⟨(R (R Z3068 u91 91) u124 124),(R Z6635 u104 104),(R (R Z3068 u91 91) u124 124),(R (R Z3068 u91 91) u124 124)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4262 u91 91),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u92 (R u90 Z1330 90) 92),Z5175,(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6140,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3259 127),Z6777,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u90 Z495 90),(R (R Z4564 u36 36) u100 100),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5408,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2610 49),Z6260,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3525,(R Z7168 u110 110),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z750 79),Z4798,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z2056 u36 36) u38 38),Z5689,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u127 Z2841 127),Z6531,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3724,(R (R Z7288 u82 82) u110 110),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4024,Z7754,(R u65 Z30 65)⟩,⟨(R u70 Z1122 70),(R (R (R Z5018 u36 36) u76 76) u100 100),(R u70 Z1122 70),(R u70 Z1122 70)⟩,⟨Z2252,Z5857,Z2252,Z2252⟩,⟨(R u127 Z3151 127),Z6663,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u70 Z294 70),(R Z4308 u124 124),(R u70 Z294 70),(R u70 Z294 70)⟩,⟨Z1481,Z5320,Z1481,Z1481⟩,⟨(R u49 Z2510 49),Z6168,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3293 127),Z6862,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z586 u28 28),Z4640,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z1810,(R (R (R Z5454 u36 36) u96 96) u100 100),Z1810,Z1810⟩,⟨(R (R Z2670 u20 20) u36 36),Z6306,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3589,(R Z7197 u82 82),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z767 15),(R (R (R Z4849 u36 36) u96 96) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2125,(R Z5731 u96 96),Z2125,Z2125⟩,⟨(R u24 Z2878 24),(R Z6555 u110 110),(R u24 Z2878 24),(R u24 Z2878 24)⟩,⟨Z3762,Z7390,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4092 u76 76),Z7790,(R u65 Z70 65)⟩,⟨Z1181,Z5081,Z1181,Z1181⟩,⟨Z2303,(R Z5962 u82 82),Z2303,Z2303⟩,⟨Z3199,Z6688,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z346 79),(R Z4446 u91 91),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1516,(R (R Z5353 u36 36) u100 100),Z1516,Z1516⟩,⟨(R u113 Z2533 113),(R Z6203 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3395,(R (R Z7049 u82 82) u110 110),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z659 79),(R Z4732 u124 124),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u102 Z1906 102),Z5490,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2750,Z6348,Z2750,Z2750⟩,⟨Z3637,(R Z7243 u82 82),Z3637,Z3637⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),Z4882,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2146,(R (R Z5761 u36 36) u100 100),Z2146,Z2146⟩,⟨(R u49 Z2930 49),(R Z6576 u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3814,(R Z7472 u104 104),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4146 u96 96),(R Z7826 u104 104),(R u65 Z130 65)⟩,⟨Z1248,(R (R (R Z5138 u36 36) u96 96) u100 100),Z1248,Z1248⟩,⟨Z2354,Z6020,Z2354,Z2354⟩,⟨(R u63 Z3236 63),Z6738,(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4516 u36 36) u96 96) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5379 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2550 49),(R Z6224 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3463,Z7140,Z3463,Z3463⟩⟩,⟨⟨(R Z720 u110 110),Z4763,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z2015,(R (R Z5604 u91 91) u96 96),Z2015,Z2015⟩,⟨(R u102 Z2793 102),Z6495,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3686,(R Z7264 u82 82),Z3686,Z3686⟩⟩,⟨⟨Z1023,(R Z4914 u76 76),Z1023,Z1023⟩,⟨Z2172,(R (R (R Z5777 u36 36) u100 100) u124 124),Z2172,Z2172⟩,⟨(R Z2989 u26 26),Z6608,(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z3860,Z7692,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3986,Z7725,(R u1 Z18 1)⟩,⟨(R u24 Z1080 24),(R (R Z4991 u76 76) u96 96),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2229,Z5836,Z2229,Z2229⟩,⟨(R Z3094 u28 28),(R Z6642 u104 104),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u102 (R u70 Z277 70) 102),(R Z4272 u96 96),(R u102 (R u70 Z277 70) 102),(R u102 (R u70 Z277 70) 102)⟩,⟨Z1356,Z5180,Z1356,Z1356⟩,⟨Z2466,Z6148,Z2466,Z2466⟩,⟨Z3264,Z6791,Z3264,Z3264⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4574 u36 36) u100 100),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u102 Z1755 102),(R Z5413 u124 124),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2624 113),(R Z6268 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3547,Z7172,Z3547,Z3547⟩⟩,⟨⟨(R u79 Z754 79),Z4807,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2104,Z5698,Z2104,Z2104⟩,⟨(R u127 Z2850 127),Z6538,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3737,(R Z7292 u82 82),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z35,Z4038,(R Z7759 u110 110),Z35⟩,⟨(R u24 Z1135 24),(R Z5038 u76 76),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2261,Z5865,Z2261,Z2261⟩,⟨(R u127 Z3162 127),Z6670,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4330 u36 36) u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1496,Z5326,Z1496,Z1496⟩,⟨(R u49 Z2516 49),(R Z6176 u82 82),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3318,(R Z6867 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z619 15),Z4664,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1815 u100 100),(R Z5460 u96 96),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2694 u100 100) u124 124),Z6316,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3602,(R Z7201 u82 82),Z3602,Z3602⟩⟩,⟨⟨(R u79 Z793 79),(R Z4856 u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2134,(R (R Z5736 u96 96) u124 124),Z2134,Z2134⟩,⟨(R Z2906 u104 104),Z6560,(R Z2906 u104 104),(R Z2906 u104 104)⟩,⟨Z3767,Z7435,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4104 u76 76),(R Z7800 u104 104),(R u1 Z91 1)⟩,⟨(R u24 Z1190 24),Z5085,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2318,Z5991,Z2318,Z2318⟩,⟨Z3212,(R Z6696 u110 110),Z3212,Z3212⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4474 u36 36) u100 100),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u90 Z1531 90),Z5362,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u113 Z2537 113),(R (R Z6208 u82 82) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3420,Z7105,Z3420,Z3420⟩⟩,⟨⟨Z678,(R (R Z4740 u76 76) u96 96),Z678,Z678⟩,⟨(R u102 (R u70 Z1957 70) 102),Z5494,(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨Z2775,Z6420,Z2775,Z2775⟩,⟨Z3644,(R Z7247 u82 82),Z3644,Z3644⟩⟩,⟨⟨(R Z938 u20 20),Z4888,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2150,(R (R Z5765 u36 36) u100 100),Z2150,Z2150⟩,⟨(R u113 Z2946 113),(R Z6587 u110 110),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3828,(R Z7484 u110 110),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4166,Z7836,(R (R Z164 u20 20) u36 36)⟩,⟨(R u90 Z1267 90),(R (R Z5150 u36 36) u100 100),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2361,(R Z6102 u82 82),Z2361,Z2361⟩,⟨(R u63 Z3247 63),Z6747,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4534 u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1629 u28 28),Z5392,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u113 Z2570 113),(R Z6228 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3489,(R Z7153 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z732 15),Z4784,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z2024 u104 104),(R (R (R Z5614 u36 36) u91 91) u100 100),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2797,(R Z6507 u104 104),Z2797,Z2797⟩,⟨Z3692,(R (R Z7273 u82 82) u104 104),Z3692,Z3692⟩⟩,⟨⟨Z1046,(R Z4937 u76 76),Z1046,Z1046⟩,⟨Z2182,(R (R (R Z5781 u36 36) u100 100) u124 124),Z2182,Z2182⟩,⟨(R u90 Z3001 90),(R Z6615 u110 110),(R u90 Z3001 90),(R u90 Z3001 90)⟩,⟨Z3866,Z7696,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4000 u91 91),Z7730,(R u65 Z22 65)⟩,⟨(R u24 Z1087 24),(R (R Z5009 u76 76) u96 96),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2240,Z5846,Z2240,Z2240⟩,⟨Z3124,(R Z6647 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u102 (R u70 Z286 70) 102),Z4288,(R u102 (R u70 Z286 70) 102),(R u102 (R u70 Z286 70) 102)⟩,⟨Z1452,Z5187,Z1452,Z1452⟩,⟨Z2477,(R Z6155 u110 110),Z2477,Z2477⟩,⟨(R u63 Z3268 63),Z6843,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4582 u36 36) u100 100) u124 124),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1783,(R Z5417 u124 124),Z1783,Z1783⟩,⟨(R u113 Z2635 113),(R Z6278 u110 110),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3557,(R Z7183 u82 82),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z759 15),(R Z4826 u91 91),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2109,(R (R (R Z5712 u36 36) u96 96) u100 100),Z2109,Z2109⟩,⟨Z2865,(R Z6543 u104 104),Z2865,Z2865⟩,⟨Z3745,(R Z7346 u104 104),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4048,(R Z7764 u110 110),(R u1 Z43 1)⟩,⟨Z1155,(R Z5051 u76 76),Z1155,Z1155⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5887 u82 82),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3177,(R Z6675 u110 110),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z320 15),Z4356,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1502,(R Z5344 u91 91),Z1502,Z1502⟩,⟨(R u113 Z2525 113),(R Z6192 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3327,Z6883,Z3327,Z3327⟩⟩,⟨⟨Z643,Z4696,Z643,Z643⟩,⟨(R Z1893 u38 38),(R (R Z5465 u36 36) u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2717 49),(R Z6324 u104 104),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3616,(R (R Z7223 u82 82) u110 110),Z3616,Z3616⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4861 u36 36) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2138,(R Z5740 u96 96),Z2138,Z2138⟩,⟨(R (R Z2910 u88 88) u104 104),Z6566,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,⟨Z3774,Z7441,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4120 u76 76),Z7811,(R u65 Z115 65)⟩,⟨(R u24 Z1197 24),Z5095,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R Z2342 u110 110),Z5996,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3224 u110 110),Z6702,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4498,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1535,(R Z5367 u96 96),Z1535,Z1535⟩,⟨(R u49 Z2542 49),(R Z6214 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3437,(R Z7124 u110 110),Z3437,Z3437⟩⟩,⟨⟨(R Z693 u6 6),(R Z4748 u76 76),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1977,Z5505,Z1977,Z1977⟩,⟨(R Z2779 u38 38),Z6432,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3651,(R Z7252 u82 82),Z3651,Z3651⟩⟩,⟨⟨(R u84 Z950 84),Z4897,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2154,(R (R Z5769 u36 36) u100 100),Z2154,Z2154⟩,⟨(R u113 Z2955 113),Z6594,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3842,(R Z7593 u110 110),Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z194,Z4174,(R Z7843 u110 110),Z194⟩,⟨(R u92 (R u90 Z1315 90) 92),(R (R Z5154 u36 36) u100 100),(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨(R Z2372 u38 38),Z6108,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3251 127),(R Z6753 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z470,(R Z4542 u96 96),Z470,Z470⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5398,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2593 u82 82),Z6234,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3496,Z7158,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4789 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2029,(R Z5656 u96 96),Z2029,Z2029⟩,⟨Z2806,Z6516,Z2806,Z2806⟩,⟨Z3699,(R (R Z7277 u82 82) u104 104),Z3699,Z3699⟩⟩,⟨⟨Z1053,(R (R (R Z4942 u36 36) u76 76) u100 100),Z1053,Z1053⟩,⟨(R Z2187 u110 110),(R (R Z5785 u36 36) u100 100),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u90 Z3011 90),Z6620,(R u90 Z3011 90),(R u90 Z3011 90)⟩,⟨Z3878,(R Z7705 u104 104),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4010 u36 36) u100 100),(R Z7749 u104 104),(R u65 Z26 65)⟩,⟨(R Z1101 u6 6),(R (R (R Z5014 u36 36) u76 76) u100 100),(R Z1101 u6 6),(R Z1101 u6 6)⟩,⟨Z2245,Z5853,Z2245,Z2245⟩,⟨(R u63 Z3137 63),Z6654,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u70 Z290 70),Z4299,(R u70 Z290 70),(R u70 Z290 70)⟩,⟨Z1466,Z5315,Z1466,Z1466⟩,⟨(R (R Z2502 u104 104) u110 110),Z6163,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨(R u63 Z3272 63),Z6857,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4624,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1789 u36 36),(R Z5443 u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2652,Z6288,Z2652,Z2652⟩,⟨Z3572,(R Z7191 u82 82),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4836 u91 91) u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2115,(R (R (R Z5716 u36 36) u96 96) u100 100),Z2115,Z2115⟩,⟨(R u24 Z2872 24),Z6548,(R u24 Z2872 24),(R u24 Z2872 24)⟩,⟨Z3758,(R Z7373 u110 110),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4078 u76 76) u96 96),Z7768,(R u65 Z63 65)⟩,⟨(R Z1176 u88 88),Z5076,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R Z5939 u110 110),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨Z3194,Z6682,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4426 u91 91) u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1509,(R Z5349 u91 91),Z1509,Z1509⟩,⟨(R u113 Z2529 113),(R Z6198 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3353,(R Z7042 u82 82),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z648 79),Z4712,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u102 Z1899 102),(R (R (R Z5471 u36 36) u100 100) u124 124),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2733 113),Z6338,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3620,(R Z7239 u82 82),Z3620,Z3620⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4866 u36 36) u100 100) u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2142,(R Z5749 u96 96),Z2142,Z2142⟩,⟨(R u49 Z2920 49),Z6571,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3800,Z7459,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4138 u91 91),(R Z7821 u104 104),(R u65 Z126 65)⟩,⟨(R u24 (R Z1204 u20 20) 24),(R Z5127 u96 96),(R u24 (R Z1204 u20 20) 24),(R u24 (R Z1204 u20 20) 24)⟩,⟨Z2347,(R Z6015 u110 110),Z2347,Z2347⟩,⟨(R Z3228 u110 110),Z6708,(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u1 Z426 1),Z4510,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1550 u96 96),(R (R Z5374 u36 36) u100 100),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u49 Z2546 49),(R (R Z6219 u82 82) u110 110),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3454,Z7132,Z3454,Z3454⟩⟩,⟨⟨(R Z697 u6 6),(R Z4755 u91 91),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1990,(R (R Z5587 u91 91) u96 96),Z1990,Z1990⟩,⟨(R u102 Z2789 102),Z6444,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3666,(R Z7256 u82 82),Z3666,Z3666⟩⟩,⟨⟨(R u92 (R u84 Z1005 84) 92),Z4902,(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨Z2165,(R (R Z5773 u36 36) u100 100),Z2165,Z2165⟩,⟨Z2965,(R Z6602 u104 104),Z2965,Z2965⟩,⟨Z3848,Z7632,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4186,Z7848,(R u1 Z213 1)⟩,⟨(R u90 Z1321 90),Z5168,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6130,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3255 127),(R Z6759 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4550 u96 96),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5402,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2597 49),Z6250,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3505,(R Z7163 u110 110),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z746 79),Z4794,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2050,(R (R Z5669 u36 36) u100 100),Z2050,Z2050⟩,⟨(R u63 Z2826 63),Z6525,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3706,(R (R Z7283 u82 82) u110 110),Z3706,Z3706⟩⟩,⟨⟨Z1070,(R (R Z4950 u76 76) u124 124),Z1070,Z1070⟩,⟨Z2197,Z5818,Z2197,Z2197⟩,⟨(R u63 Z3036 63),Z6627,(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨Z3883,(R Z7712 u104 104),Z3883,Z3883⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25824 ok25824)
