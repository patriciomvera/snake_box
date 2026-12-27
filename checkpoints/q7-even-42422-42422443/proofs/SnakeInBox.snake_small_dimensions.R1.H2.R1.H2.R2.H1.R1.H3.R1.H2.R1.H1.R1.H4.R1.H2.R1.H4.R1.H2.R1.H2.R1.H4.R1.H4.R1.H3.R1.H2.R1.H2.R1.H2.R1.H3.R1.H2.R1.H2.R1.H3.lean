import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s29358 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391803) (lf 846770193803214890) (lf 90117)) (node (lf 1368227) (lf 1008900884195442704) (lf 1368227) (lf 1368227)) (node (lf 860241) (lf 8855301942174068244526) (lf 860241) (lf 860241)) (node (lf 8121098345) (lf 122609640030256) (lf 8121098345) (lf 8121098345))) (node (node (lf 756683911430455428) (lf 3375485) (lf 9003002007648207601732) (lf 756683911430455428)) (node (lf 129205167038635) (lf 105564659515416) (lf 129205167038635) (lf 129205167038635)) (node (lf 133605361377491) (lf 9150566958536455831630) (lf 133605361377491) (lf 133605361377491)) (node (lf 1990771) (lf 122609640030288) (lf 1990771) (lf 1990771))) (node (node (lf 82209907429036952849072136) (lf 783718705078321192) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 2007229) (lf 1008900885000749084) (lf 2007229) (lf 2007229)) (node (lf 794709) (lf 1044957718224109576) (lf 794709) (lf 794709)) (node (lf 16980598971) (lf 1044909887320621064) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537051025429) (lf 1008919577168183374) (lf 33537051025429) (lf 33537051025429)) (node (lf 16980123837) (lf 8855364989270316662824) (lf 16980123837) (lf 16980123837)) (node (lf 1843297) (lf 1004411579561197604) (lf 1843297) (lf 1843297)) (node (lf 17248952545) (lf 6567788577942053109796) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1335435) (lf 3293509) (lf 945859281344233520) (lf 1335435)) (node (lf 88859811120685952419553314) (lf 8855301925681393827856) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8634058124478159274122) (lf 9298023804341949300790) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1958123) (lf 1004411581171810364) (lf 1958123) (lf 1958123))) (node (node (lf 13624500363) (lf 756694357259911184) (lf 13624500363) (lf 13624500363)) (node (lf 1433647) (lf 954868679756480536) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 9150666041026793046100) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727597867109) (lf 1098999268176199772) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14161240211) (lf 119858311487578) (lf 14161240211) (lf 14161240211)) (node (lf 12282388631) (lf 9150449837458353291292) (lf 12282388631) (lf 12282388631)) (node (lf 104576584825608357357895706) (lf 1004411577950584844) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599029) (lf 990868890009862156) (lf 16980599029) (lf 16980599029))) (node (node (lf 8117414157133615939732) (lf 1008926174237950042) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564855) (lf 9150666016837537234984) (lf 1564855) (lf 1564855)) (node (lf 106994141370981130044981282) (lf 105014500917286) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326221) (lf 7305757420083579682852) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11074084997) (lf 3440987) (lf 120952453726256) (lf 11074084997)) (node (lf 22542605918217) (lf 8855401004873196158992) (lf 22542605918217) (lf 22542605918217)) (node (lf 100949364644899552838074382) (lf 9298276008120105762874) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980517037) (lf 945863686705791044) (lf 16980517037) (lf 16980517037))) (node (node (lf 9731940485) (lf 92369915805720) (lf 9731940485) (lf 9731940485)) (node (lf 26941189333009) (lf 1080980466318344216) (lf 26941189333009) (lf 26941189333009)) (node (lf 117112149942421) (lf 9298276029010826690656) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023543) (lf 6125057697579801018376) (lf 2023543) (lf 2023543))) (node (node (lf 14295408773) (lf 1080959579020197934) (lf 14295408773) (lf 14295408773)) (node (lf 33539064487979) (lf 9298167905236374257692) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057749) (lf 122605479002132) (lf 68725987057749) (lf 68725987057749)) (node (lf 115457138689183988937637950) (lf 738671708118220820) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269903) (lf 963849490866044944) (lf 1269903) (lf 1269903)) (node (lf 1728707) (lf 1135009372222488634) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 1044940128051331110) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440927) (lf 846767993437683750) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208302727) (lf 3285391) (lf 8560181066288524214332) (lf 11208302727)) (node (lf 128104447402121) (lf 963856087935844376) (lf 128104447402121) (lf 128104447402121)) (node (lf 6510223377) (lf 9150666030031676768320) (lf 6510223377) (lf 6510223377)) (node (lf 16175194287) (lf 1004423676470984774) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892722831) (lf 138549404860440) (lf 13892722831) (lf 13892722831)) (node (lf 12282388627) (lf 1135043453861691416) (lf 12282388627) (lf 12282388627)) (node (lf 135804116164807) (lf 860290892048072712) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872528070710259515496) (lf 990866690986606600) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1269787) (lf 1008908582051905594) (lf 1269787) (lf 1269787)) (node (lf 68723839311931) (lf 7084333443002902364200) (lf 68723839311931) (lf 68723839311931)) (node (lf 16980386013) (lf 1044940126843371540) (lf 16980386013) (lf 16980386013)) (node (lf 8658067577) (lf 9002857866071852417044) (lf 8658067577) (lf 8658067577))) (node (node (lf 4362346513) (lf 9297861653864642740240) (lf 4362346513) (lf 4362346513)) (node (lf 5436399685) (lf 981902378054402134) (lf 5436399685) (lf 5436399685)) (node (lf 1892455) (lf 1004423674591936554) (lf 1892455) (lf 1892455)) (node (lf 3309867) (lf 8560136018197622521894) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 155659) (lf 3277117) (lf 990885382684540970) (lf 155659)) (node (lf 1315106069458231330) (lf 6862972500923845558288) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1663051) (lf 8265096203806836424750) (lf 1663051) (lf 1663051)) (node (lf 136905372803303) (lf 134148203995184) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 92368641532038) (lf 3539325) (lf 1044946171204337738) (lf 92368641532038)) (node (lf 8633859947400709554314) (lf 131952938975256) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8929188018558074372242) (lf 9298167932724164952142) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8255332403) (lf 127556167467088) (lf 8255332403) (lf 8255332403))) (node (node (lf 79724123619464) (lf 927833893154439208) (lf 79724123619464) (lf 79724123619464)) (node (lf 12684927125) (lf 7084333436405832597532) (lf 12684927125) (lf 12684927125)) (node (lf 696345) (lf 1004384090159480844) (lf 696345) (lf 696345)) (node (lf 16846250171) (lf 666609713886167052) (lf 16846250171) (lf 16846250171))) (node (node (lf 51131384569877) (lf 963886881576763476) (lf 51131384569877) (lf 51131384569877)) (node (lf 12684992669) (lf 9150539916047970631720) (lf 12684992669) (lf 12684992669)) (node (lf 140752589668572) (lf 90166329475108) (lf 140752589668572) (lf 140752589668572)) (node (lf 3162371) (lf 8117315080136474017828) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3260747) (lf 909834881834975280) (lf 7158066364012550996100)) (node (lf 127005338443943) (lf 7896134284241535614992) (lf 127005338443943) (lf 127005338443943)) (node (lf 1810635) (lf 7822284280641524072506) (lf 1810635) (lf 1810635)) (node (lf 16040943787) (lf 1004418178241675324) (lf 16040943787) (lf 16040943787))) (node (node (lf 15944059559941) (lf 837759150552727568) (lf 15944059559941) (lf 15944059559941)) (node (lf 61026184060967) (lf 1116998268757737496) (lf 61026184060967) (lf 61026184060967)) (node (lf 6241820693) (lf 8855446079352376918102) (lf 6241820693) (lf 6241820693)) (node (lf 13724936101522781798484) (lf 1099005867393450088) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 46731190542357) (lf 131954482970736) (lf 46731190542357) (lf 46731190542357)) (node (lf 1581239) (lf 8855364982673246896156) (lf 1581239) (lf 1581239)) (node (lf 9224371956933029675210) (lf 122604942393356) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224719069) (lf 846753701128798220) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 270363) (lf 1080987066810892384) (lf 270363) (lf 270363)) (node (lf 11806492703664705601584) (lf 864786797510000686) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1876163) (lf 882810541465698342) (lf 1876163) (lf 1876163)) (node (lf 3178773) (lf 7305793448880598712356) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221601413) (lf 3244381) (lf 1044956066809086000) (lf 13221601413)) (node (lf 57727112241161) (lf 9150566924451595370512) (lf 57727112241161) (lf 57727112241161)) (node (lf 1071978770998051014) (lf 7896161332227578953792) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1876141) (lf 990899676537126980) (lf 1876141) (lf 1876141))) (node (node (lf 10537246853) (lf 100066497314840) (lf 10537246853) (lf 10537246853)) (node (lf 62125695688721) (lf 1008923970718318616) (lf 62125695688721) (lf 62125695688721)) (node (lf 134704470204565) (lf 127558314950719) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130803) (lf 8560027915313891016712) (lf 16712130803) (lf 16712130803))) (node (node (lf 1677910023) (lf 864791194952532022) (lf 1677910023) (lf 1677910023)) (node (lf 94905178124558541550600218) (lf 783720904437121064) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12839492374438441861204) (lf 882810540257738772) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2105567) (lf 765693305882492948) (lf 2105567) (lf 2105567))) (node (node (lf 1564823) (lf 1116971880478343184) (lf 1564823) (lf 1564823)) (node (lf 14295801989) (lf 1080969475228827712) (lf 14295801989) (lf 14295801989)) (node (lf 7852564549) (lf 1099000915765919782) (lf 7852564549) (lf 7852564549)) (node (lf 3227941) (lf 91264834207782) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208417415) (lf 3506545) (lf 990895278289190972) (lf 11208417415)) (node (lf 15637749897) (lf 1134992876326060056) (lf 15637749897) (lf 15637749897)) (node (lf 50033618231379) (lf 8043735292514105196622) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040911023) (lf 1098987168514957382) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892706439) (lf 819744752848519196) (lf 13892706439) (lf 13892706439)) (node (lf 16308920467) (lf 7084306414808068325404) (lf 16308920467) (lf 16308920467)) (node (lf 1108007568553853078) (lf 891817738707189768) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303956283625) (lf 7231970428395444469768) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10537361555) (lf 927847087293972544) (lf 10537361555) (lf 10537361555)) (node (lf 12953559227) (lf 8855256902879259574312) (lf 12953559227) (lf 12953559227)) (node (lf 14832803997) (lf 1098959680724262932) (lf 14832803997) (lf 14832803997)) (node (lf 8658034801) (lf 8560172037099036901396) (lf 8658034801) (lf 8658034801))) (node (node (lf 12953329821) (lf 7084306408210998558736) (lf 12953329821) (lf 12953329821)) (node (lf 663623) (lf 1008926174841929818) (lf 663623) (lf 663623)) (node (lf 6912794663) (lf 105015977410608) (lf 6912794663) (lf 6912794663)) (node (lf 3244337) (lf 8560181054193896308774) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 882803388063301680) (lf 1204357)) (node (lf 11611218085) (lf 8264925050528321617936) (lf 11611218085) (lf 11611218085)) (node (lf 12175328519691862294538) (lf 8855401021365870575662) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1117024664621465828) (lf 1004411580500721714) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5033271307) (lf 3506559) (lf 1099005860212703312) (lf 5033271307)) (node (lf 11611234469) (lf 954858784151683096) (lf 11611234469) (lf 11611234469)) (node (lf 6241820755) (lf 8265105231896812109908) (lf 6241820755) (lf 6241820755)) (node (lf 16443662547) (lf 134155384815696) (lf 16443662547) (lf 16443662547))) (node (node (lf 1204243) (lf 1080956280485314600) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 7084387479601361141788) (lf 1499191) (lf 1499191)) (node (lf 8120967193) (lf 1004393985764278284) (lf 8120967193) (lf 8120967193)) (node (lf 68727732084829) (lf 6936714439023520940044) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 85837127663781805736280076) (lf 1080980469741125716) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9298023808194401632412) (lf 9150548923247225389096) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 843877) (lf 990896932388569124) (lf 843877) (lf 843877)) (node (lf 3293443) (lf 801730896981262372) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409392645) (lf 3490127) (lf 108857020432432) (lf 1409392645)) (node (lf 127005875298439) (lf 9150512881256066826256) (lf 127005875298439) (lf 127005875298439)) (node (lf 14832672909) (lf 9298023806540972556346) (lf 14832672909) (lf 14832672909)) (node (lf 16980517099) (lf 891820484734795844) (lf 16980517099) (lf 16980517099))) (node (node (lf 1206980094371930122) (lf 963859940119330832) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 91277957943850287122137102) (lf 981897974504865816) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327672045637) (lf 8855446081551400173658) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980549875) (lf 8117197971152999383048) (lf 16980549875) (lf 16980549875))) (node (node (lf 10182981046450943836164) (lf 819750800632234030) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16711688375) (lf 9298113862040845713436) (lf 16711688375) (lf 16711688375)) (node (lf 9224371956382669815962) (lf 1099000914021089292) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980549821) (lf 8117477196528920117260) (lf 16980549821) (lf 16980549821))) (node (node (lf 778263) (lf 1117024659922944112) (lf 778263) (lf 778263)) (node (lf 1153027620231151776) (lf 1080959579624177710) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1892547) (lf 909832139229970470) (lf 1892547) (lf 1892547)) (node (lf 3326229) (lf 8560181053094384680996) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2617319431) (lf 3473761) (lf 8560136024794692288562) (lf 2617319431)) (node (lf 57727649128457) (lf 9298167898639304491024) (lf 57727649128457) (lf 57727649128457)) (node (lf 8781650092016033906830) (lf 9298113881832055013440) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211023) (lf 1044957722250641476) (lf 7584211023) (lf 7584211023))) (node (node (lf 3154255887) (lf 116561319460888) (lf 3154255887) (lf 3154255887)) (node (lf 62126769446929) (lf 1008926169741606936) (lf 62126769446929) (lf 62126769446929)) (node (lf 1098995421161226388) (lf 1004392885984198664) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577880279) (lf 8560036922513145774088) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838921751) (lf 1080963977066709046) (lf 5838921751) (lf 5838921751)) (node (lf 138001260044443) (lf 927836092513239080) (lf 138001260044443) (lf 138001260044443)) (node (lf 139103322218715) (lf 1004413777510744084) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056415) (lf 891794094777827348) (lf 2056415) (lf 2056415))) (node (node (lf 8191210140627507527822) (lf 6862891436130552741904) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127008023109831) (lf 1008919577772163150) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443580645) (lf 882810541734133802) (lf 16443580645) (lf 16443580645)) (node (lf 3162407) (lf 6936777503711955402790) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122313) (lf 3309941) (lf 9003002003250161090620) (lf 1122313)) (node (lf 10994520702000933650442) (lf 927833887449874456) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 102158438020455122562727954) (lf 9298113889528636407886) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 62129454063665) (lf 122609103142986) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 26939175854093) (lf 963859940924637212) (lf 26939175854093) (lf 26939175854093)) (node (lf 1466533) (lf 9150341751067296202780) (lf 1466533) (lf 1466533)) (node (lf 8120885333) (lf 1004413776705437704) (lf 8120885333) (lf 8120885333)) (node (lf 1153058410315284712) (lf 8560136001704948105224) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12550627475) (lf 981890282822516800) (lf 12550627475) (lf 12550627475)) (node (lf 12685107373) (lf 9297996775047603634216) (lf 12685107373) (lf 12685107373)) (node (lf 794719) (lf 860280998322323492) (lf 794719) (lf 794719)) (node (lf 8657838145) (lf 1044916484390387732) (lf 8657838145) (lf 8657838145))) (node (node (lf 15101075617) (lf 9150341744470226436112) (lf 15101075617) (lf 15101075617)) (node (lf 581641) (lf 1117015864433901664) (lf 581641) (lf 581641)) (node (lf 15638257831) (lf 122608700391472) (lf 15638257831) (lf 15638257831)) (node (lf 3277107) (lf 801734195516145706) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 882808885621522480) (lf 1204359)) (node (lf 30239724216359) (lf 9297996761853464100880) (lf 30239724216359) (lf 30239724216359)) (node (lf 13893197963) (lf 9150593962542034059310) (lf 13893197963) (lf 13893197963)) (node (lf 1117024664621465768) (lf 1044940128856637490) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 11476770955) (lf 102265520676922) (lf 11476770955) (lf 11476770955)) (node (lf 12684992677) (lf 1116988373152940056) (lf 12684992677) (lf 12684992677)) (node (lf 51132995625029) (lf 9298140914424935563348) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315699) (lf 1098993770618060882) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570453523) (lf 102266125443130) (lf 5570453523) (lf 5570453523)) (node (lf 65424633159703) (lf 9297996768450533867548) (lf 65424633159703) (lf 65424633159703)) (node (lf 67626206978123) (lf 882810539720867852) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672658288700) (lf 846753699786522636) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506840682637) (lf 1080981569252753494) (lf 121506840682637) (lf 121506840682637)) (node (lf 516151) (lf 9150566937645734903848) (lf 516151) (lf 516151)) (node (lf 942183) (lf 1098983323445657636) (lf 942183) (lf 942183)) (node (lf 3178765) (lf 90165322580004) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630683653) (lf 3277139) (lf 1098987168514752560) (lf 4630683653)) (node (lf 8486322021408760414342) (lf 8855391997673941401616) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1695823) (lf 8265123232001670463546) (lf 1695823) (lf 1695823)) (node (lf 1925293) (lf 1004413780731969604) (lf 1925293) (lf 1925293))) (node (node (lf 9731940491) (lf 1116982327450206224) (lf 9731940491) (lf 9731940491)) (node (lf 1071961176664260750) (lf 1135020364117164056) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510330785989) (lf 9298239996915272777818) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712114389) (lf 7231790284410349322248) (lf 16712114389) (lf 16712114389))) (node (node (lf 14295408787) (lf 954858789453594670) (lf 14295408787) (lf 14295408787)) (node (lf 2039977) (lf 9150566931048665137180) (lf 2039977) (lf 2039977)) (node (lf 53332555816989) (lf 1004393986301149204) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056863) (lf 8560280119092047478796) (lf 1056863) (lf 1056863))) (node (node (lf 1319055) (lf 756683904919994384) (lf 1319055) (lf 1319055)) (node (lf 680003) (lf 864793394579767354) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 945860936248999974) (lf 1925283) (lf 1925283)) (node (lf 3440925) (lf 765703199339659302) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764917767) (lf 3162467) (lf 882808886426894396) (lf 4764917767)) (node (lf 92919941079177) (lf 94568469200920) (lf 92919941079177) (lf 92919941079177)) (node (lf 62128917192783) (lf 8265123235300205346880) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449731119) (lf 1004413780866187334) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301985295) (lf 123158389325848) (lf 5301985295) (lf 5301985295)) (node (lf 63225878470707) (lf 1080987063388209176) (lf 63225878470707) (lf 63225878470707)) (node (lf 5839151175) (lf 105012487651336) (lf 5839151175) (lf 5839151175)) (node (lf 16577650871) (lf 846751500763267080) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642887) (lf 927843788759089210) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150619963546) (lf 1080958479844114472) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832853149) (lf 945860935041040404) (lf 14832853149) (lf 14832853149)) (node (lf 2023615) (lf 1098959680723877908) (lf 2023615) (lf 2023615))) (node (node (lf 6509830173) (lf 8043483056850111528976) (lf 6509830173) (lf 6509830173)) (node (lf 963883583311200390) (lf 1008922876307046484) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1876165) (lf 1004413778987139114) (lf 1876165) (lf 1876165)) (node (lf 3162411) (lf 7305757421183091310630) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2751602697) (lf 3408249) (lf 1044942872669454404) (lf 2751602697)) (node (lf 102816082665643) (lf 1080956277062172696) (lf 102816082665643) (lf 102816082665643)) (node (lf 118211795902611) (lf 9150548944137946316878) (lf 118211795902611) (lf 118211795902611)) (node (lf 111225898279995991730552880) (lf 1044957722653294666) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 44533509398541) (lf 1080953531236483100) (lf 44533509398541) (lf 44533509398541)) (node (lf 16443138213) (lf 927836091707932700) (lf 16443138213) (lf 16443138213)) (node (lf 6510272537) (lf 1004418174752014344) (lf 6510272537) (lf 6510272537)) (node (lf 8255135803) (lf 891787498379329544) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698373275) (lf 1135012670153392192) (lf 14698373275) (lf 14698373275)) (node (lf 139100906021037) (lf 9150449844055423057960) (lf 139100906021037) (lf 139100906021037)) (node (lf 1843423) (lf 1004400584444756004) (lf 1843423) (lf 1843423)) (node (lf 17249050817) (lf 8560280123490093989908) (lf 17249050817) (lf 17249050817))) (node (node (lf 319523) (lf 837764098355052560) (lf 319523) (lf 319523)) (node (lf 5436383241) (lf 7084387489496965791790) (lf 5436383241) (lf 5436383241)) (node (lf 16577781927) (lf 12818448432) (lf 16577781927) (lf 16577781927)) (node (lf 3424567) (lf 990885382684278826) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155653) (lf 3440955) (lf 8117414162626811232298) (lf 155653)) (node (lf 1400995) (lf 1080958478233501712) (lf 1400995) (lf 1400995)) (node (lf 663561) (lf 9150449847353957941294) (lf 663561) (lf 663561)) (node (lf 66528037642281) (lf 120959097602096) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 79174032212100) (lf 3391869) (lf 9003056050843736145988) (lf 79174032212100)) (node (lf 102816082649227) (lf 116559775957016) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605092909203) (lf 9298140911126400680014) (lf 133605092909203) (lf 133605092909203)) (node (lf 7852679251) (lf 120959097602128) (lf 7852679251) (lf 7852679251))) (node (node (lf 88520417976457) (lf 819747502097350696) (lf 88520417976457) (lf 88520417976457)) (node (lf 1351829) (lf 1080958479038808092) (lf 1351829) (lf 1351829)) (node (lf 8120967253) (lf 1098953083654496264) (lf 8120967253) (lf 8120967253)) (node (lf 16846315739) (lf 1098953083654373384) (lf 16846315739) (lf 16846315739))) (node (node (lf 33537319477269) (lf 1008919579315667022) (lf 33537319477269) (lf 33537319477269)) (node (lf 106115557073053) (lf 9150512894450206359592) (lf 106115557073053) (lf 106115557073053)) (node (lf 6510321745) (lf 909832139095752740) (lf 6510321745) (lf 6510321745)) (node (lf 17248952513) (lf 6936723459416915230756) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1597579) (lf 3342661) (lf 990895278289027120) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 9150449830861283524624) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14832722117) (lf 8855364996966898057270) (lf 14832722117) (lf 14832722117)) (node (lf 2056427) (lf 909832140706365500) (lf 2056427) (lf 2056427))) (node (node (lf 7453250302387237781643) (lf 94568939913232) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189349415) (lf 963875879145439256) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327135158293) (lf 8265123247394833252438) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727597867093) (lf 1098999263142862940) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161436819) (lf 123156846370912) (lf 14161436819) (lf 14161436819)) (node (lf 12282290327) (lf 9298023790048298139676) (lf 12282290327) (lf 12282290327)) (node (lf 121510733439179) (lf 909832137485139980) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599005) (lf 1044912086343614476) (lf 16980599005) (lf 16980599005))) (node (node (lf 8117414157133615939724) (lf 1008926176385433690) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564847) (lf 9298239969427482083368) (lf 1564847) (lf 1564847)) (node (lf 1892581) (lf 860285396503117862) (lf 1892581) (lf 1892581)) (node (lf 3375377) (lf 846766895268331556) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221568645) (lf 3490139) (lf 127550328799280) (lf 13221568645)) (node (lf 57727112241189) (lf 9150548910053085855760) (lf 57727112241189) (lf 57727112241189)) (node (lf 131405532717255) (lf 8043708263219759530048) (lf 131405532717255) (lf 131405532717255)) (node (lf 1974445) (lf 945863680263340100) (lf 1974445) (lf 1974445))) (node (node (lf 95118293082253) (lf 11544059928) (lf 95118293082253) (lf 95118293082253)) (node (lf 62125695688745) (lf 1117009263874179096) (lf 62125695688745) (lf 62125695688745)) (node (lf 134704470319253) (lf 105014501302310) (lf 134704470319253) (lf 134704470319253)) (node (lf 8121147479) (lf 738665108900970504) (lf 8121147479) (lf 8121147479))) (node (node (lf 954848892909928580) (lf 1116988376039227438) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 32439015923739) (lf 9150666010240467468316) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555767837) (lf 860285395295158292) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105595) (lf 747678905225494548) (lf 2105595) (lf 2105595))) (node (node (lf 1564827) (lf 981863889643962384) (lf 1564827) (lf 1564827)) (node (lf 1613893) (lf 927847087897952320) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 1044926379995160614) (lf 7852597349) (lf 7852597349)) (node (lf 3490079) (lf 882796790993518630) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355786375) (lf 3375473) (lf 909830484191166524) (lf 13355786375)) (node (lf 11342749833) (lf 981870486713761816) (lf 11342749833) (lf 11342749833)) (node (lf 7583965201) (lf 9298239982621621616704) (lf 7583965201) (lf 7583965201)) (node (lf 16040943823) (lf 1044943978019749958) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745222795) (lf 756694358065217564) (lf 11745222795) (lf 11745222795)) (node (lf 16308953267) (lf 774711505353768988) (lf 16308953267) (lf 16308953267)) (node (lf 1108007568553951430) (lf 882810539452432392) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905775554793) (lf 1044909887320358920) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3959660571) (lf 1080966176089964602) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860061) (lf 8264925063722461151272) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101304989) (lf 1044916484390510612) (lf 15101304989) (lf 15101304989)) (node (lf 8658067569) (lf 882786896194338836) (lf 8658067569) (lf 8658067569))) (node (node (lf 6509830161) (lf 774711504548462608) (lf 6509830161) (lf 6509830161)) (node (lf 581701) (lf 1008923975818674262) (lf 581701) (lf 581701)) (node (lf 7047274567) (lf 1044940128319766570) (lf 7047274567) (lf 7047274567)) (node (lf 3326251) (lf 9002857875967457067046) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 8560280135584721895466) (lf 77978150488493595035746308)) (node (lf 10773348921001831055364) (lf 7084333429808762830864) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 58829979639883) (lf 8855392014166615818286) (lf 58829979639883) (lf 58829979639883)) (node (lf 132506789404841) (lf 134155384815664) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 92368641532036) (lf 3359103) (lf 9003056054142271029322) (lf 92368641532036)) (node (lf 8633913990596238000266) (lf 136350985551896) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8929206032956583854226) (lf 9150666037728258162766) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7718199347) (lf 127550328922192) (lf 7718199347) (lf 7718199347))) (node (node (lf 87970662170764) (lf 963862690173468712) (lf 87970662170764) (lf 87970662170764)) (node (lf 16443220117) (lf 8855220867485170778140) (lf 16443220117) (lf 16443220117)) (node (lf 8120868889) (lf 860277698176778252) (lf 8120868889) (lf 8120868889)) (node (lf 16846119099) (lf 666609716033650700) (lf 16846119099) (lf 16846119099))) (node (node (lf 51131384569869) (lf 981901277938794580) (lf 51131384569869) (lf 51131384569869)) (node (lf 16980091053) (lf 9298113868637915480104) (lf 16980091053) (lf 16980091053)) (node (lf 123709958095008) (lf 122606553006116) (lf 123709958095008) (lf 123709958095008)) (node (lf 3195139) (lf 8560036937906308562980) (lf 3195139) (lf 3195139)))) (node (node (node (lf 872488965) (lf 3293515) (lf 107757508788272) (lf 872488965)) (node (lf 127004935774343) (lf 8043708236831480463376) (lf 127004935774343) (lf 127004935774343)) (node (lf 14832722061) (lf 8265006138411358617658) (lf 14832722061) (lf 14832722061)) (node (lf 16846250187) (lf 1044940129527726140) (lf 16846250187) (lf 16846250187))) (node (node (lf 9887580933094851559428) (lf 864780748316999696) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 25841409253391) (lf 1135012667535654936) (lf 25841409253391) (lf 25841409253391)) (node (lf 7852433477) (lf 9150593984532266614870) (lf 7852433477) (lf 7852433477)) (node (lf 13724936103172250566740) (lf 5460866824533992112136) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10182728842672787832836) (lf 136350985904248) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1499305) (lf 9298086840443081441308) (lf 1499305) (lf 1499305)) (node (lf 8191345281055680184474) (lf 1044940126306500620) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249050845) (lf 8117414146134136815628) (lf 17249050845) (lf 17249050845))) (node (node (lf 778273) (lf 1117015863829921888) (lf 778273) (lf 778273)) (node (lf 11806492703664705601568) (lf 927837192293302318) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1876131) (lf 1004410480183771174) (lf 1876131) (lf 1876131)) (node (lf 3227925) (lf 882795692287361060) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221666949) (lf 3277149) (lf 1098999263142838320) (lf 13221666949)) (node (lf 26940786647049) (lf 9298140877041540218896) (lf 26940786647049) (lf 26940786647049)) (node (lf 999912930287337614) (lf 8265096213702441074752) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2072749) (lf 1004423676336767044) (lf 2072749) (lf 2072749))) (node (node (lf 11611119757) (lf 102265520603160) (lf 11611119757) (lf 11611119757)) (node (lf 35737416572945) (lf 1080981565829988376) (lf 35737416572945) (lf 35737416572945)) (node (lf 1098999269653364932) (lf 1004379691844468744) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712130791) (lf 747672308155727880) (lf 16712130791) (lf 16712130791))) (node (node (lf 3691192343) (lf 927841589735833654) (lf 3691192343) (lf 3691192343)) (node (lf 103916399583387) (lf 819749701456150568) (lf 103916399583387) (lf 103916399583387)) (node (lf 12839366271999406669852) (lf 882786897200971796) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2105535) (lf 8560054943508725055508) (lf 2105535) (lf 2105535))) (node (node (lf 1826967) (lf 1134986279256260624) (lf 1826967) (lf 1826967)) (node (lf 1026937276495052932) (lf 1116998272247857216) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852564517) (lf 105014769352746) (lf 7852564517) (lf 7852564517)) (node (lf 3260709) (lf 990883183661023270) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355901063) (lf 3539313) (lf 1044938474622943292) (lf 13355901063)) (node (lf 1044928033423917192) (lf 94569274605592) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 102158438020456222141603906) (lf 8265096221399022469198) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040714415) (lf 1099000917913403462) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892968591) (lf 837759151358033948) (lf 13892968591) (lf 13892968591)) (node (lf 133603213598867) (lf 7822176177757792567324) (lf 133603213598867) (lf 133603213598867)) (node (lf 9076798001593970114710) (lf 891787499385962504) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249018101) (lf 7305757404690416893960) (lf 17249018101) (lf 17249018101))) (node (node (lf 10537361547) (lf 954868685058244672) (lf 10537361547) (lf 10537361547)) (node (lf 106115557187757) (lf 7084387486198430908456) (lf 106115557187757) (lf 106115557187757)) (node (lf 16980353181) (lf 1099000914557960212) (lf 16980353181) (lf 16980353181)) (node (lf 8658034753) (lf 9002893894868871446548) (lf 8658034753) (lf 8658034753))) (node (node (lf 15100813469) (lf 7822176171160722800656) (lf 15100813469) (lf 15100813469)) (node (lf 7047094343) (lf 1080983768879988826) (lf 7047094343) (lf 7047094343)) (node (lf 16040927463) (lf 103360468844592) (lf 16040927463) (lf 16040927463)) (node (lf 3162419) (lf 8117477210822571278374) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1335429) (lf 3473729) (lf 909824986230177840) (lf 1335429)) (node (lf 11611185285) (lf 8855220860888101011472) (lf 11611185285) (lf 11611185285)) (node (lf 99740291233317385788735498) (lf 9150548926545760272430) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9150666052579048063144) (lf 1004413779524010034) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 2885804043) (lf 3539327) (lf 9003002015344788996178) (lf 2885804043)) (node (lf 103915460059277) (lf 963865983540641816) (lf 103915460059277) (lf 103915460059277)) (node (lf 5704933445) (lf 9150548947436481200212) (lf 5704933445) (lf 5704933445)) (node (lf 16577880275) (lf 1004423677276291154) (lf 16577880275) (lf 16577880275))) (node (node (lf 1543675923) (lf 1134999476013858856) (lf 1543675923) (lf 1543675923)) (node (lf 30239992635415) (lf 8264979100320919928860) (lf 30239992635415) (lf 30239992635415)) (node (lf 991257) (lf 105012756086796) (lf 991257) (lf 991257)) (node (lf 68727329235005) (lf 765688905688498188) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127663780156267462668) (lf 1117009268907638868) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564735) (lf 9298122875837170237480) (lf 1564735) (lf 1564735)) (node (lf 876645) (lf 1004423674189283364) (lf 876645) (lf 876645)) (node (lf 3318163) (lf 846766893926055972) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 3539279) (lf 945864778902454320) (lf 2483134469)) (node (lf 6715398561535624495238) (lf 9298086833846011674640) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1613965) (lf 8855364999165921312826) (lf 1613965) (lf 1613965)) (node (lf 1974507) (lf 1004411581708681284) (lf 1974507) (lf 1974507))) (node (node (lf 1206980094170578948) (lf 981874338628845584) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 96218744414351) (lf 1008919572671741976) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995510293) (lf 9150593986731289870426) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443662549) (lf 6051198663690790535176) (lf 16443662549) (lf 16443662549))) (node (node (lf 10182981046451145187332) (lf 837765199141748782) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 16711606441) (lf 8043744272225569259548) (lf 16711606441) (lf 16711606441)) (node (lf 1810525) (lf 860277698713649172) (lf 1810525) (lf 1810525)) (node (lf 16980353213) (lf 9002920912068589207564) (lf 16980353213) (lf 16980353213))) (node (node (lf 86441664369572614215221262) (lf 1135039058432458864) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 565315) (lf 1116988376643207214) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 1004413778718703654) (lf 1892515) (lf 1892515)) (node (lf 3424537) (lf 990882084149657636) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764803079) (lf 3490145) (lf 882803388868755506) (lf 4764803079)) (node (lf 10920940892388331929608) (lf 9150666003643397701648) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 6510223439) (lf 8265105220901695832128) (lf 6510223439) (lf 6510223439)) (node (lf 7584210991) (lf 1098986074036666436) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301739535) (lf 117658683621400) (lf 5301739535) (lf 5301739535)) (node (lf 11215908654132681310224) (lf 1080983764853276696) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 9003002017000365523092) (lf 860278797419986952) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880247) (lf 765686706665242632) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159251) (lf 1116992774085738550) (lf 12282159251) (lf 12282159251)) (node (lf 7010609527555859234970) (lf 954857690277511208) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 123709890977949) (lf 105013293219860) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056383) (lf 81369229557780) (lf 2056383) (lf 2056383))) (node (node (lf 2214830105) (lf 7084252365015470014480) (lf 2214830105) (lf 2214830105)) (node (lf 118211393151111) (lf 1080977171810222158) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638241477) (lf 1004410480452206634) (lf 15638241477) (lf 15638241477)) (node (lf 3211559) (lf 8117369124431514189862) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13745036271623) (lf 3342709) (lf 891820483728162884) (lf 13745036271623)) (node (lf 10994736881380318601250) (lf 954855485616750616) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 102158438020456222074355730) (lf 8043744299713359953998) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13577380161132323209296) (lf 1004418179181199434) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 26939175854089) (lf 963877533110681628) (lf 26939175854089) (lf 26939175854089)) (node (lf 1466517) (lf 9297915703657241051164) (lf 1466517) (lf 1466517)) (node (lf 5839167513) (lf 105012487913480) (lf 5839167513) (lf 5839167513)) (node (lf 2056315) (lf 7305793433487435923464) (lf 2056315) (lf 2056315))) (node (node (lf 14698111123) (lf 1008911880586788928) (lf 14698111123) (lf 14698111123)) (node (lf 12685107357) (lf 7822284270745919422504) (lf 12685107357) (lf 12685107357)) (node (lf 778331) (lf 105014366699556) (lf 778331) (lf 778331)) (node (lf 17249050873) (lf 1098959680724140052) (lf 17249050873) (lf 17249050873))) (node (node (lf 1008911880453062800) (lf 9297915697060171284496) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 7047012361) (lf 1135030262943416416) (lf 7047012361) (lf 7047012361)) (node (lf 16040911047) (lf 108864469516336) (lf 16040911047) (lf 16040911047)) (node (lf 3309875) (lf 846770192460939306) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 891816085010481200) (lf 1335431)) (node (lf 30239724199943) (lf 7822284257551779889168) (lf 30239724199943) (lf 30239724199943)) (node (lf 15772377291) (lf 9150666020136072118318) (lf 15772377291) (lf 15772377291)) (node (lf 1117024664621449384) (lf 1044957721042681906) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 13624254603) (lf 105564055560256) (lf 13624254603) (lf 13624254603)) (node (lf 11611185293) (lf 864793387331960856) (lf 11611185293) (lf 11611185293)) (node (lf 64327672045651) (lf 8855446078252865290324) (lf 64327672045651) (lf 64327672045651)) (node (lf 16309182643) (lf 1099000918718709842) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013707411) (lf 105564660326464) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578646) (lf 7822284264148849655836) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 51133398212635) (lf 882782499154460684) (lf 51133398212635) (lf 51133398212635)) (node (lf 14020102025499227422780) (lf 882782497342357516) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 121506572181645) (lf 1117010366271782998) (lf 121506572181645) (lf 121506572181645)) (node (lf 516143) (lf 8855446054063609479208) (lf 516143) (lf 516143)) (node (lf 942187) (lf 1098968476817285156) (lf 942187) (lf 942187)) (node (lf 3244301) (lf 990882084149395492) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630814725) (lf 3293523) (lf 111056043720752) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 9298113855443775946768) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535523139655) (lf 9298140900131284402234) (lf 44535523139655) (lf 44535523139655)) (node (lf 1974501) (lf 107764957970500) (lf 1974501) (lf 1974501))) (node (node (lf 95118293049483) (lf 1134996725959720976) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071961176664227982) (lf 963886874261880856) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134705007206611) (lf 9298276025712291807322) (lf 134705007206611) (lf 134705007206611)) (node (lf 16980549845) (lf 666607517010395144) (lf 16980549845) (lf 16980549845))) (node (node (lf 10537312389) (lf 963865988708352046) (lf 10537312389) (lf 10537312389)) (node (lf 16711688361) (lf 9298140883638609985564) (lf 16711688361) (lf 16711688361)) (node (lf 68725718605909) (lf 860280997248581652) (lf 68725718605909) (lf 68725718605909)) (node (lf 1007727) (lf 9003056020057410568204) (lf 1007727) (lf 1007727))) (node (node (lf 1564833) (lf 94567663861776) (lf 1564833) (lf 1564833)) (node (lf 1614019) (lf 1008908582655885370) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 1004418176765280294) (lf 1990851) (lf 1990851)) (node (lf 3490077) (lf 6936741474914936373286) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4765048839) (lf 3260771) (lf 8560172059089269456956) (lf 4765048839)) (node (lf 128104447402149) (lf 837755296490422296) (lf 128104447402149) (lf 128104447402149)) (node (lf 53331750412305) (lf 8855446067257749012544) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194347) (lf 108864469598278) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731956875) (lf 131952334995480) (lf 9731956875) (lf 9731956875)) (node (lf 11289920813158002606098) (lf 1117015860944044056) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 7986667603) (lf 74773166424072) (lf 7986667603) (lf 7986667603)) (node (lf 9150697582724241866934) (lf 882780298319101960) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429905047) (lf 954865386523361338) (lf 14429905047) (lf 14429905047)) (node (lf 9224227823600260169882) (lf 1116987276863143976) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101305045) (lf 945837291984273428) (lf 15101305045) (lf 15101305045)) (node (lf 1958111) (lf 8560090972305744085012) (lf 1958111) (lf 1958111))) (node (node (lf 2214797329) (lf 8264843985735028801552) (lf 2214797329) (lf 2214797329)) (node (lf 1035941177349128326) (lf 1080980470345105492) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1876133) (lf 105014769614890) (lf 1876133) (lf 1876133)) (node (lf 3195179) (lf 7453331373773036159014) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2751668233) (lf 3449251) (lf 1098986069003206724) (lf 2751668233)) (node (lf 96218878664843) (lf 1116985074618007576) (lf 96218878664843) (lf 96218878664843)) (node (lf 133605361361107) (lf 9298122896727891165262) (lf 133605361361107) (lf 133605361361107)) (node (lf 16175194345) (lf 1098989367538212938) (lf 16175194345) (lf 16175194345))) (node (node (lf 44533509398537) (lf 1116982328255512604) (lf 44533509398537) (lf 44533509398537)) (node (lf 16443138197) (lf 954857689472204828) (lf 16443138197) (lf 16443138197)) (node (lf 991319) (lf 1004423672310235144) (lf 991319) (lf 991319)) (node (lf 16980599027) (lf 8560181037701221892104) (lf 16980599027) (lf 16980599027))) (node (node (lf 8043618171440365453450) (lf 1135012667535679552) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139100906021021) (lf 9298023796645367906344) (lf 139100906021021) (lf 139100906021021)) (node (lf 1827035) (lf 882810541331480612) (lf 1827035) (lf 1827035)) (node (lf 17249018097) (lf 9003001981259928535060) (lf 17249018097) (lf 17249018097))) (node (node (lf 352291) (lf 864785696119324688) (lf 352291) (lf 352291)) (node (lf 860229) (lf 7822284274044454305838) (lf 860229) (lf 860229)) (node (lf 15503777959) (lf 6375997488) (lf 15503777959) (lf 15503777959)) (node (lf 3506487) (lf 1044928579018031146) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 286725) (lf 3506491) (lf 8560136020396645777450) (lf 286725)) (node (lf 1466531) (lf 1116987275252531216) (lf 1466531) (lf 1466531)) (node (lf 7047094281) (lf 9298023799943902789678) (lf 7047094281) (lf 7047094281)) (node (lf 7584161833) (lf 127556167467056) (lf 7584161833) (lf 7584161833))) (node (node (lf 756683911430455428) (lf 3416479) (lf 990900775847329862) (lf 756683911430455428)) (node (lf 6862972516324592599178) (lf 117659287601176) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8929206034056162730178) (lf 8855446074954330406990) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7852679219) (lf 120952655151184) (lf 7852679219) (lf 7852679219))) (node (node (lf 720655664502898824) (lf 837761900606865448) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 2007205) (lf 1116987276057837596) (lf 2007205) (lf 2007205)) (node (lf 6510256153) (lf 1099000913752653832) (lf 6510256153) (lf 6510256153)) (node (lf 16846315707) (lf 9003056017858387312648) (lf 16846315707) (lf 16846315707))) (node (node (lf 33537050976269) (lf 1080977171206242382) (lf 33537050976269) (lf 33537050976269)) (node (lf 139101174472877) (lf 8265096200508301541416) (lf 139101174472877) (lf 139101174472877)) (node (lf 106390194929471084095471648) (lf 1004413778584485924) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17248821441) (lf 7231871364596804927524) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1335443) (lf 3162443) (lf 1044938474622779440) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 9298023783451228373008) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663173) (lf 8265105215404137693238) (lf 1663173) (lf 1663173)) (node (lf 1925323) (lf 105015977574460) (lf 1925323) (lf 1925323))) (node (node (lf 1155085) (lf 783715955024183312) (lf 1155085) (lf 1155085)) (node (lf 26941189349391) (lf 1008911876090232856) (lf 26941189349391) (lf 26941189349391)) (node (lf 6241820741) (lf 8855419057754612645974) (lf 6241820741) (lf 6241820741)) (node (lf 13724936103172250681428) (lf 1099005865245966440) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 7748434236364146507923) (lf 123158389948512) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16577388711) (lf 8043708243428550230044) (lf 16577388711) (lf 16577388711)) (node (lf 138003542139091) (lf 105012756348940) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980598973) (lf 8560090967907697573900) (lf 16980598973) (lf 16980598973))) (node (node (lf 8117414155484147122316) (lf 1080983768276009050) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1581121) (lf 9298275998224501112872) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 1004400584578973734) (lf 1925349) (lf 1925349)) (node (lf 3490065) (lf 8117414159328276348964) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10000375941) (lf 3539291) (lf 134148203872304) (lf 10000375941)) (node (lf 26940786663433) (lf 8265123208911926280208) (lf 26940786663433) (lf 26940786663433)) (node (lf 113813078204559) (lf 8265069192104676802624) (lf 113813078204559) (lf 113813078204559)) (node (lf 2072805) (lf 1004418178778546244) (lf 2072805) (lf 2072805))) (node (node (lf 10537279629) (lf 13087637528) (lf 10537279629) (lf 10537279629)) (node (lf 35737416622097) (lf 1135023662652096536) (lf 35737416622097) (lf 35737416622097)) (node (lf 134705007206597) (lf 107764958093380) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121147447) (lf 6936714436824497684488) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 1135002774548742190) (lf 1237015) (lf 1237015)) (node (lf 67623924949035) (lf 9298239962830412316700) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725987057693) (lf 1004400583371014164) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105591) (lf 747678907372978196) (lf 2105591) (lf 2105591))) (node (node (lf 1826971) (lf 1008885487810838544) (lf 1826971) (lf 1826971)) (node (lf 11953940565910645915652) (lf 954868685662224448) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047258181) (lf 1044957720237375526) (lf 7047258181) (lf 7047258181)) (node (lf 3522847) (lf 891803990382477350) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208351879) (lf 3457393) (lf 8117477222917199183932) (lf 11208351879)) (node (lf 15637749925) (lf 1008892084880637976) (lf 15637749925) (lf 15637749925)) (node (lf 62128917192721) (lf 9298276011418640646208) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040943791) (lf 1044943972181205062) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892706443) (lf 94568940011548) (lf 13892706443) (lf 13892706443)) (node (lf 12550824083) (lf 6420223628153316507676) (lf 12550824083) (lf 12550824083)) (node (lf 999917328870719638) (lf 882780300131205128) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16712130805) (lf 1098953083654111240) (lf 16712130805) (lf 16712130805))) (node (node (lf 6107144219) (lf 1116994973108994106) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311901) (lf 8855220874082240544808) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103322218653) (lf 1044957719029415956) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067553) (lf 7748515297854340235284) (lf 8658067553) (lf 8658067553))) (node (node (lf 6510092321) (lf 6420223621556246741008) (lf 6510092321) (lf 6510092321)) (node (lf 7047012421) (lf 1080981569856733270) (lf 7047012421) (lf 7047012421)) (node (lf 7047274535) (lf 105015306240048) (lf 7047274535) (lf 7047274535)) (node (lf 3359023) (lf 8560172046994641551398) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 9003056036550084984874) (lf 1106053)) (node (lf 10773348921001831055364) (lf 7822203192758487072784) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12175256455500754599946) (lf 9150539919346505515054) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 136905372803301) (lf 882810542271004722) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1138699) (lf 3383707) (lf 1044950569250865232) (lf 1138699)) (node (lf 8633913991695749628042) (lf 138550008840216) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929206034056095482002) (lf 9298239990318203011150) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577896691) (lf 127558314950736) (lf 16577896691) (lf 16577896691))) (node (node (lf 87970662170760) (lf 981877088682983464) (lf 87970662170760) (lf 87970662170760)) (node (lf 16443023509) (lf 9297942725255005323292) (lf 16443023509) (lf 16443023509)) (node (lf 991329) (lf 1004392886252634124) (lf 991329) (lf 991329)) (node (lf 9298289549712696230074) (lf 8559955859918876213260) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85835946946058649289785356) (lf 1008922875703066708) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 16980091037) (lf 8265105207707556298792) (lf 16980091037) (lf 16980091037)) (node (lf 1153045214564941984) (lf 945860936114782244) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3260675) (lf 765702099828031524) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1409359877) (lf 3342667) (lf 1044942872669356080) (lf 1409359877)) (node (lf 100617059360903) (lf 8265069165716397735952) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663117) (lf 8855301948771138011194) (lf 1663117) (lf 1663117)) (node (lf 16846250155) (lf 1044957721713770556) (lf 16846250155) (lf 16846250155))) (node (node (lf 9887580933094851559428) (lf 927831143100301328) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 61026049810471) (lf 954876376337989656) (lf 61026049810471) (lf 61026049810471)) (node (lf 5704818709) (lf 9298167937122211463254) (lf 5704818709) (lf 5704818709)) (node (lf 136905641320661) (lf 6051162634893771505672) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10182981046451145187346) (lf 136352529481848) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 2039991) (lf 8043735265026314502172) (lf 2039991) (lf 2039991)) (node (lf 9224371956933029675162) (lf 1044957718492545036) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249050813) (lf 8560136003903971360780) (lf 17249050813) (lf 17249050813))) (node (node (lf 221199) (lf 1117015865977405536) (lf 221199) (lf 221199)) (node (lf 96718788228421268288176160) (lf 954858790057574446) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1925351) (lf 891817740720455718) (lf 1925351) (lf 1925351)) (node (lf 3277077) (lf 8560172045895129923620) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221798021) (lf 3318163) (lf 1099005860212703280) (lf 13221798021)) (node (lf 57727649128485) (lf 8855446040869469945872) (lf 57727649128485) (lf 57727649128485)) (node (lf 1071978770998050958) (lf 8855392024062220468288) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1135039063198040236) (lf 1044942878508122180) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 6346382602072256233604) (lf 105564055535640) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 62126769446953) (lf 1117010363385823256) (lf 62126769446953) (lf 62126769446953)) (node (lf 990909030104334484) (lf 1004384089891045384) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16712130775) (lf 6936723444023752441864) (lf 16712130775) (lf 16712130775))) (node (node (lf 5838675991) (lf 981884785264377910) (lf 5838675991) (lf 5838675991)) (node (lf 102816351084699) (lf 837764099965665320) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709890978005) (lf 1004410478975811604) (lf 123709890978005) (lf 123709890978005)) (node (lf 2056439) (lf 846758097833033748) (lf 2056439) (lf 2056439))) (node (node (lf 1564815) (lf 6198808649475800924176) (lf 1564815) (lf 1564815)) (node (lf 1630279) (lf 1135012670757371968) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 1004400584847409194) (lf 6778560549) (lf 6778560549)) (node (lf 3309861) (lf 1044926379994775590) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13356032135) (lf 3178869) (lf 1098981670956695612) (lf 13356032135)) (node (lf 1400875) (lf 783718697226534936) (lf 1400875) (lf 1400875)) (node (lf 102157552558725185994768402) (lf 8855392031758801862734) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8855513644349823500462) (lf 111063492853834) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7600842263877932630150) (lf 864780749122306076) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8929061901273685835922) (lf 8264898035527627112476) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510272597) (lf 1004411577682149384) (lf 6510272597) (lf 6510272597)) (node (lf 16712114409) (lf 846751502105542664) (lf 16712114409) (lf 16712114409))) (node (node (lf 12550643867) (lf 954868679756505152) (lf 12550643867) (lf 12550643867)) (node (lf 106115557187741) (lf 8855274917277769089064) (lf 106115557187741) (lf 106115557187741)) (node (lf 9298167940976811344028) (lf 860278799299035172) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8657969249) (lf 891794095449096212) (lf 8657969249) (lf 8657969249))) (node (node (lf 12953329809) (lf 8264898028930557345808) (lf 12953329809) (lf 12953329809)) (node (lf 5436399625) (lf 1135026964408533082) (lf 5436399625) (lf 5436399625)) (node (lf 16577798375) (lf 107764957872176) (lf 16577798375) (lf 16577798375)) (node (lf 3195187) (lf 1044926379995037734) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 97861903990832) (lf 1597573)) (node (lf 8412490009117514285188) (lf 9150368766067990708240) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14698537163) (lf 8265123225404600696878) (lf 14698537163) (lf 14698537163)) (node (lf 1080992019110461608) (lf 1004418177570586674) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 5033517067) (lf 92369916026920) (lf 5033517067) (lf 5033517067)) (node (lf 12684992683) (lf 1008901980485435416) (lf 12684992683) (lf 12684992683)) (node (lf 7852433491) (lf 8265123246295321624660) (lf 7852433491) (lf 7852433491)) (node (lf 16577880243) (lf 1044950569250971730) (lf 16577880243) (lf 16577880243))) (node (node (lf 3422724115) (lf 95669055676462) (lf 3422724115) (lf 3422724115)) (node (lf 65424633258023) (lf 8855274910680699322396) (lf 65424633258023) (lf 65424633258023)) (node (lf 1794139) (lf 122604942131212) (lf 1794139) (lf 1794139)) (node (lf 14020102025499227619420) (lf 765688907835981836) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 85837127663781805736230924) (lf 1008923975214694486) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 532543) (lf 8265123222106065813544) (lf 532543) (lf 532543)) (node (lf 942181) (lf 1044940127917113380) (lf 942181) (lf 942181)) (node (lf 3326211) (lf 882795691481890852) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630618117) (lf 3162451) (lf 990900775847247920) (lf 4630618117)) (node (lf 8486322024707362447522) (lf 8043735258429244735504) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1810573) (lf 9298113878533520130106) (lf 1810573) (lf 1810573)) (node (lf 2072811) (lf 909834889686761540) (lf 2072811) (lf 2072811))) (node (node (lf 1206980094371930116) (lf 1008895936393117712) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 855780147877691534) (lf 1080977167783411736) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327672045589) (lf 9298167939321234718810) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980582645) (lf 666607514862911496) (lf 16980582645) (lf 16980582645))) (node (node (lf 10537312403) (lf 864786796906020910) (lf 10537312403) (lf 10537312403)) (node (lf 1581225) (lf 8265105201110486532124) (lf 1581225) (lf 1581225)) (node (lf 53332555817045) (lf 1004392886789505044) (lf 53332555817045) (lf 53332555817045)) (node (lf 9445872513900345000124) (lf 990868890010124300) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1319067) (lf 1135043456478969976) (lf 1319067) (lf 1319067)) (node (lf 581699) (lf 1135002775152721966) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 105014501179430) (lf 1990891) (lf 1990891)) (node (lf 3375389) (lf 1044925280483409956) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617368583) (lf 3514795) (lf 1044932977064804402) (lf 2617368583)) (node (lf 10920940892388331913224) (lf 9298239956233342550032) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 7583965263) (lf 8855401031261475225664) (lf 7583965263) (lf 7583965263)) (node (lf 7449960495) (lf 1098986069003329604) (lf 7449960495) (lf 7449960495))) (node (node (lf 3154239499) (lf 117660831105048) (lf 3154239499) (lf 3154239499)) (node (lf 1466419) (lf 1117012562409111576) (lf 1466419) (lf 1466419)) (node (lf 1098999269653250196) (lf 1004393985495842824) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577781975) (lf 8560054936911655288840) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642899) (lf 1135007172595253302) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150620029098) (lf 963864889532268584) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832853205) (lf 81370236452884) (lf 14832853205) (lf 14832853205)) (node (lf 2023663) (lf 990873288056373268) (lf 2023663) (lf 2023663))) (node (node (lf 2214830097) (lf 7600761199080276983824) (lf 2214830097) (lf 2214830097)) (node (lf 127007486173319) (lf 1117005968829251662) (lf 127007486173319) (lf 127007486173319)) (node (lf 15638241445) (lf 891817740988891178) (lf 15638241445) (lf 15638241445)) (node (lf 3326247) (lf 8560090982201348735014) (lf 3326247) (lf 3326247)))) (node (node (node (lf 22541666230281) (lf 3252619) (lf 8560181070686570725444) (lf 22541666230281)) (node (lf 10994736874783047434250) (lf 963862685005709336) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 120410953392339) (lf 8265105228598277226574) (lf 120410953392339) (lf 120410953392339)) (node (lf 13577380161132323209264) (lf 1004423676739420234) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 26939175837705) (lf 981874339434151964) (lf 26939175837705) (lf 26939175837705)) (node (lf 2007219) (lf 783720903631814684) (lf 2007219) (lf 2007219)) (node (lf 794711) (lf 74773166686216) (lf 794711) (lf 794711)) (node (lf 8389615707) (lf 882780299124572168) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550627467) (lf 1080969474624847936) (lf 12550627467) (lf 12550627467)) (node (lf 16980091067) (lf 8265006128515753967656) (lf 16980091067) (lf 16980091067)) (node (lf 778327) (lf 122606552743972) (lf 778327) (lf 778327)) (node (lf 17249050865) (lf 8117513229723985657876) (lf 17249050865) (lf 17249050865))) (node (node (lf 1335331) (lf 783720902826508304) (lf 1335331) (lf 1335331)) (node (lf 663621) (lf 1117024660526923888) (lf 663621) (lf 663621)) (node (lf 16040911015) (lf 122608834625584) (lf 16040911015) (lf 16040911015)) (node (lf 3326259) (lf 882798990016774186) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1597575) (lf 3227973) (lf 909830483788398640) (lf 1597575)) (node (lf 56628540203047) (lf 7896071233846752313360) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698504331) (lf 7084387493895012302902) (lf 14698504331) (lf 14698504331)) (node (lf 1925227) (lf 882810542942093372) (lf 1925227) (lf 1925227))) (node (node (lf 11476787339) (lf 89619861536784) (lf 11476787339) (lf 11476787339)) (node (lf 12684992653) (lf 1116994970222805016) (lf 12684992653) (lf 12684992653)) (node (lf 51132995624981) (lf 9150593983432754987092) (lf 51132995624981) (lf 51132995624981)) (node (lf 9224480056519836713138) (lf 1044956066809110620) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161191059) (lf 113261241720910) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503480342) (lf 8265006121918684200988) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 104576584825608357357961290) (lf 1004410478438940684) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 14020088513050675216444) (lf 891789696731316236) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 6936696433977169445004) (lf 1117010368419266646) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1581247) (lf 9150593959243499175976) (lf 1581247) (lf 1581247)) (node (lf 876611) (lf 1099000915631702052) (lf 876611) (lf 876611)) (node (lf 3260685) (lf 1044925280483147812) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9463472261) (lf 3359067) (lf 1044946171204288560) (lf 9463472261)) (node (lf 1384489) (lf 8043744265628499492880) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929465358) (lf 9298167921729048674362) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175112365) (lf 107758515519556) (lf 16175112365) (lf 16175112365))) (node (node (lf 10537246859) (lf 89620666875928) (lf 10537246859) (lf 10537246859)) (node (lf 8781505959233624260750) (lf 981901273039798296) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510330785941) (lf 9150666047623862812768) (lf 121510330785941) (lf 121510330785941)) (node (lf 16443547861) (lf 8117233999950018412552) (lf 16443547861) (lf 16443547861))) (node (node (lf 117108525670533) (lf 981880387217866798) (lf 117108525670533) (lf 117108525670533)) (node (lf 136352328237224) (lf 8855446047466539712540) (lf 136352328237224) (lf 136352328237224)) (node (lf 51133398294557) (lf 1004396185324437524) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007711) (lf 738671705970737172) (lf 1007711) (lf 1007711))) (node (node (lf 1826977) (lf 783705503086870544) (lf 1826977) (lf 1826977)) (node (lf 1630403) (lf 1080966176693944378) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 990896932522786854) (lf 1990819) (lf 1990819)) (node (lf 3522845) (lf 8117333095634495160358) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9597689991) (lf 3309923) (lf 7453376421863937851452) (lf 9597689991)) (node (lf 11342766217) (lf 864776894657298456) (lf 11342766217) (lf 11342766217)) (node (lf 62127843434513) (lf 9150593972437638709312) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194343) (lf 122608834707526) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956871) (lf 136350381572120) (lf 9731956871) (lf 9731956871)) (node (lf 11289920815357025861650) (lf 1135030259721961496) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 7986667591) (lf 860285394489851912) (lf 7986667591) (lf 7986667591)) (node (lf 2039929) (lf 891787497708060680) (lf 2039929) (lf 2039929))) (node (node (lf 1677893641) (lf 963872585778118714) (lf 1677893641) (lf 1677893641)) (node (lf 1548349) (lf 1135001675372658728) (lf 1548349) (lf 1548349)) (node (lf 139103322218709) (lf 1004418175557320724) (lf 139103322218709) (lf 139103322218709)) (node (lf 1958079) (lf 846758099175309332) (lf 1958079) (lf 1958079))) (node (node (lf 4362346521) (lf 8855139796094808195088) (lf 4362346521) (lf 4362346521)) (node (lf 1035945575395639430) (lf 1117009267364134996) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547845) (lf 93464864358442) (lf 16443547845) (lf 16443547845)) (node (lf 3244331) (lf 846767994779959334) (lf 3244331) (lf 3244331)))) (node (node (node (lf 92918464454791) (lf 3187075) (lf 8117513256112264724548) (lf 92918464454791)) (node (lf 129204361732267) (lf 1134999473395925016) (lf 129204361732267) (lf 129204361732267)) (node (lf 120410819158163) (lf 8265123242996786741326) (lf 120410819158163) (lf 120410819158163)) (node (lf 17248952553) (lf 115461539381328) (lf 17248952553) (lf 17248952553))) (node (node (lf 82208726765350394861289480) (lf 1134996726765027356) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1548453) (lf 963864888726962204) (lf 1548453) (lf 1548453)) (node (lf 712729) (lf 1044940126038065160) (lf 712729) (lf 712729)) (node (lf 16980599019) (lf 8560199052099731406856) (lf 16980599019) (lf 16980599019))) (node (node (lf 1286173) (lf 963883580894396494) (lf 1286173) (lf 1286173)) (node (lf 12953559213) (lf 7896134297435675148328) (lf 12953559213) (lf 12953559213)) (node (lf 1827031) (lf 1004410480049553444) (lf 1827031) (lf 1827031)) (node (lf 17249018081) (lf 9003056024455457079316) (lf 17249018081) (lf 17249018081))) (node (node (lf 417827) (lf 927836090902626320) (lf 417827) (lf 417827)) (node (lf 565257) (lf 7896071250339426730030) (lf 565257) (lf 565257)) (node (lf 9076870068535266164902) (lf 14965932080) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522871) (lf 6936777505910978658346) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 155655) (lf 3522875) (lf 8560172049193664806954) (lf 155655)) (node (lf 1315073083908046852) (lf 1135001673762045968) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 860169) (lf 8855364992568851546158) (lf 860169) (lf 860169)) (node (lf 8121032745) (lf 134153237332016) (lf 8121032745) (lf 8121032745))) (node (node (lf 92368171745412) (lf 3506557) (lf 1044943972181082182) (lf 92368171745412)) (node (lf 8633913991695816810658) (lf 123156845821976) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8043744303020015894674) (lf 9150593980134220103758) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986896947) (lf 122610311200848) (lf 7986896947) (lf 7986896947))) (node (node (lf 720655664502898824) (lf 864783498371137576) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 2007189) (lf 6862972507520915324956) (lf 2007189) (lf 2007189)) (node (lf 991317) (lf 860268902083624972) (lf 991317) (lf 991317)) (node (lf 16846250203) (lf 6051198665889813790732) (lf 16846250203) (lf 16846250203))) (node (node (lf 51129237020685) (lf 1135020366734786638) (lf 51129237020685) (lf 51129237020685)) (node (lf 139101174472861) (lf 8855392010868080934952) (lf 139101174472861) (lf 139101174472861)) (node (lf 141302345474209) (lf 105014366961700) (lf 141302345474209) (lf 141302345474209)) (node (lf 9482761497348356702400) (lf 747687703466000420) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1597587) (lf 3244363) (lf 891820483057057840) (lf 1597587)) (node (lf 96218610196615) (lf 7822347307946563190800) (lf 96218610196615) (lf 96218610196615)) (node (lf 13624713357) (lf 8265123229802647207990) (lf 13624713357) (lf 13624713357)) (node (lf 1925291) (lf 103360469008444) (lf 1925291) (lf 1925291))) (node (node (lf 15944059559947) (lf 819744752043212816) (lf 15944059559947) (lf 15944059559947)) (node (lf 26941189316623) (lf 1080969471201902616) (lf 26941189316623) (lf 26941189316623)) (node (lf 7852499029) (lf 9150566962934502342742) (lf 7852499029) (lf 7852499029)) (node (lf 13724918087124272316500) (lf 1099005860212703327) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1220629) (lf 131952939393136) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 8265069172313467502620) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003407855819) (lf 76972189941772) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249050869) (lf 7305757406889440149516) (lf 17249050869) (lf 17249050869))) (node (node (lf 8117414157133615890572) (lf 1135026963804553306) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11806208975238779502624) (lf 837765199745728558) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1990885) (lf 860290894061338662) (lf 1990885) (lf 1990885)) (node (lf 3522833) (lf 8560136017098110894116) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11074117765) (lf 3178845) (lf 1044950569250865200) (lf 11074117765)) (node (lf 57727649128487) (lf 8855419019271705673744) (lf 57727649128487) (lf 57727649128487)) (node (lf 131405532684431) (lf 8855365002464456196160) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980418733) (lf 990899682979577924) (lf 16980418733) (lf 16980418733))) (node (node (lf 11611021453) (lf 95668450738200) (lf 11611021453) (lf 11611021453)) (node (lf 62126769446959) (lf 981902372551442456) (lf 62126769446959) (lf 62126769446959)) (node (lf 121510330671253) (lf 120959097626716) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986667575) (lf 738665111048454152) (lf 7986667575) (lf 7986667575))) (node (node (lf 1677910035) (lf 837769597188259894) (lf 1677910035) (lf 1677910035)) (node (lf 94905178124558541550665754) (lf 9298275991627431346204) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718556701) (lf 1004406080929234964) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105583) (lf 765693303735009300) (lf 2105583) (lf 2105583))) (node (node (lf 1237135) (lf 1080943082922508304) (lf 1237135) (lf 1237135)) (node (lf 15369674949) (lf 1008911881190768704) (lf 15369674949) (lf 15369674949)) (node (lf 7047258149) (lf 1098983323579875366) (lf 7047258149) (lf 7047258149)) (node (lf 3178789) (lf 909818389160394790) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355835527) (lf 3482023) (lf 945859281344397372) (lf 13355835527)) (node (lf 128104447385737) (lf 1116978477548142616) (lf 128104447385737) (lf 128104447385737)) (node (lf 1728595) (lf 7896161339924160348238) (lf 1728595) (lf 1728595)) (node (lf 16040911055) (lf 1044957722384859206) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745222791) (lf 783715955829489692) (lf 11745222791) (lf 11745222791)) (node (lf 16308986035) (lf 6862945485923151052828) (lf 16308986035) (lf 16308986035)) (node (lf 1108007568553951382) (lf 1004410478170505224) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712130793) (lf 8560090965708674318344) (lf 16712130793) (lf 16712130793))) (node (node (lf 6107389979) (lf 1135009371618508858) (lf 6107389979) (lf 6107389979)) (node (lf 1423172670715281436) (lf 9150368779262130241576) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 16980353237) (lf 1098983322371915796) (lf 16980353237) (lf 16980353237)) (node (lf 8658067521) (lf 8117450179329202356244) (lf 8658067521) (lf 8658067521))) (node (node (lf 10805813393) (lf 6862945479326081286160) (lf 10805813393) (lf 10805813393)) (node (lf 4765294601) (lf 1117010366875762774) (lf 4765294601) (lf 4765294601)) (node (lf 7986798631) (lf 122607492284464) (lf 7986798631) (lf 7986798631)) (node (lf 3506479) (lf 891803991053746214) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 846774590507466800) (lf 1138821)) (node (lf 1315106069256880132) (lf 7895990169053459496976) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12175328513094792527882) (lf 8265105211006091182126) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 136905372803241) (lf 1004410480989077554) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 2885787659) (lf 3441023) (lf 1044956066809086032) (lf 2885787659)) (node (lf 95119232770189) (lf 864786790262095896) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 8043744303011894837332) (lf 1744981) (lf 1744981)) (node (lf 16846332147) (lf 134148203995216) (lf 16846332147) (lf 16846332147))) (node (node (lf 87970662154376) (lf 1008898686447255592) (lf 87970662154376) (lf 87970662154376)) (node (lf 1098981675118133396) (lf 7084369465202851627036) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 794649) (lf 860278797688422412) (lf 794649) (lf 794649)) (node (lf 2072701) (lf 738667307924226060) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663781805736280084) (lf 1008922877850550356) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139100905906333) (lf 8855401018067335692328) (lf 139100905906333) (lf 139100905906333)) (node (lf 140752589668512) (lf 1004418176631062564) (lf 140752589668512) (lf 140752589668512)) (node (lf 3285391) (lf 6936741473815424745508) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483101701) (lf 3359055) (lf 1098986069003108400) (lf 2483101701)) (node (lf 127005875364007) (lf 8855364976076177129488) (lf 127005875364007) (lf 127005875364007)) (node (lf 1810629) (lf 9150449853951027707962) (lf 1810629) (lf 1810629)) (node (lf 15772246187) (lf 891820491177246788) (lf 15772246187) (lf 15772246187))) (node (node (lf 1206973497100812292) (lf 954852740864573456) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 91277957943850287122169870) (lf 963883575726948376) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7852433429) (lf 9298276023513268551766) (lf 7852433429) (lf 7852433429)) (node (lf 16712114419) (lf 6936606350433440595976) (lf 16712114419) (lf 16712114419))) (node (node (lf 10182981044251920580612) (lf 138550009159804) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12953510057) (lf 8265096193911231774748) (lf 12953510057) (lf 12953510057)) (node (lf 9224371956933029609626) (lf 1098955282677751820) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980549853) (lf 8560172032700990390284) (lf 16980549853) (lf 16980549853))) (node (node (lf 778267) (lf 1135030262339436640) (lf 778267) (lf 778267)) (node (lf 11806492703664705503264) (lf 1008901985586118702) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1990887) (lf 1004411579695415334) (lf 1990887) (lf 1990887)) (node (lf 3293461) (lf 891802891542118436) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1105927) (lf 3408225) (lf 846774591849726002) (lf 1105927)) (node (lf 57727112224777) (lf 9150593946049359642640) (lf 57727112224777) (lf 57727112224777)) (node (lf 1071978770998018190) (lf 9150539929242110165056) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1957999) (lf 1044942872669577284) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 113260637044760) (lf 1171471) (lf 1171471)) (node (lf 62125695639569) (lf 1135024762163740696) (lf 62125695639569) (lf 62125695639569)) (node (lf 1098999269653364884) (lf 860277697908342792) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712130743) (lf 747672310303211528) (lf 16712130743) (lf 16712130743))) (node (node (lf 3691175943) (lf 1008906383028650038) (lf 3691175943) (lf 3691175943)) (node (lf 138001260109995) (lf 864785697729937448) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101305051) (lf 1004411578487455764) (lf 15101305051) (lf 15101305051)) (node (lf 2056431) (lf 882786895388868628) (lf 2056431) (lf 2056431))) (node (node (lf 1826959) (lf 774704907478597648) (lf 1826959) (lf 1826959)) (node (lf 5839118407) (lf 981897980007891022) (lf 5839118407) (lf 5839118407)) (node (lf 1908965) (lf 860290894329774122) (lf 1908965) (lf 1908965)) (node (lf 3326245) (lf 1098969576328527910) (lf 3326245) (lf 3326245)))) (node (node (node (lf 7305658333200028598407) (lf 3277173) (lf 8560280145480326545468) (lf 7305658333200028598407)) (node (lf 58827831894059) (lf 864783491727163416) (lf 58827831894059) (lf 58827831894059)) (node (lf 102158438002440724053245970) (lf 9150539936938691559502) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1974385) (lf 111057050402890) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 927831143905607708) (lf 1187857) (lf 1187857)) (node (lf 1548467) (lf 8855193845887406506012) (lf 1548467) (lf 1548467)) (node (lf 712789) (lf 909832137216704520) (lf 712789) (lf 712789)) (node (lf 17249018089) (lf 8117414143935113560072) (lf 17249018089) (lf 17249018089))) (node (node (lf 14698127515) (lf 963875884313002048) (lf 14698127515) (lf 14698127515)) (node (lf 139101174472891) (lf 9150422822457658785832) (lf 139101174472891) (lf 139101174472891)) (node (lf 1826911) (lf 1004393987374891044) (lf 1826911) (lf 1826911)) (node (lf 8657969217) (lf 990873288056635412) (lf 8657969217) (lf 8657969217))) (node (node (lf 15100813457) (lf 8855193839290336739344) (lf 15100813457) (lf 15100813457)) (node (lf 860231) (lf 1080987067414872160) (lf 860231) (lf 860231)) (node (lf 15638257863) (lf 107758515421232) (lf 15638257863) (lf 15638257863)) (node (lf 3227955) (lf 9003056034351061729318) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 1044932977064558640) (lf 1138823)) (node (lf 1368103) (lf 7084387473004291375120) (lf 1368103) (lf 1368103)) (node (lf 15772278987) (lf 8855446057362144362542) (lf 15772278987) (lf 15772278987)) (node (lf 1117020816129425576) (lf 1004423675128807474) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 9597722763) (lf 11544059971) (lf 9597722763) (lf 9597722763)) (node (lf 11611234445) (lf 1080959575597105176) (lf 11611234445) (lf 11611234445)) (node (lf 5704933397) (lf 8855419056655101018196) (lf 5704933397) (lf 5704933397)) (node (lf 16846315731) (lf 1044957723190165586) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570207763) (lf 100067102187574) (lf 5570207763) (lf 5570207763)) (node (lf 65424633258007) (lf 9150422815860589019164) (lf 65424633258007) (lf 65424633258007)) (node (lf 51133398278219) (lf 860290892316508172) (lf 51133398278219) (lf 51133398278219)) (node (lf 14020102025499227619388) (lf 8560054939110678544396) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 121506572230797) (lf 1008923977362178134) (lf 121506572230797) (lf 121506572230797)) (node (lf 516155) (lf 8855419032465845207080) (lf 516155) (lf 516155)) (node (lf 876647) (lf 1044957720103157796) (lf 876647) (lf 876647)) (node (lf 3350935) (lf 891802890870849572) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 3227987) (lf 1044943972181000240) (lf 2483200005)) (node (lf 8486285992611741450374) (lf 8265096187314162008080) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 120959836651660) (lf 8265105217603160948794) (lf 120959836651660) (lf 120959836651660)) (node (lf 16980467885) (lf 909834883244310596) (lf 16980467885) (lf 16980467885))) (node (node (lf 95117487743115) (lf 1080953530431176720) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071961176664260774) (lf 1117005965339246616) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135043605) (lf 9150666044325327929434) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114405) (lf 6936642379230459625480) (lf 16712114405) (lf 16712114405))) (node (node (lf 117108525670547) (lf 927837191689322542) (lf 117108525670547) (lf 117108525670547)) (node (lf 2040001) (lf 8265123215508996046876) (lf 2040001) (lf 2040001)) (node (lf 68725987057755) (lf 860278798225293332) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056891) (lf 1044912086343876620) (lf 1056891) (lf 1056891))) (node (node (lf 1319063) (lf 702640708586242064) (lf 1319063) (lf 1319063)) (node (lf 614467) (lf 1080963977670688822) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 122606687223846) (lf 1925315) (lf 1925315)) (node (lf 3391773) (lf 9003056033251550101540) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617434119) (lf 3539297) (lf 7305793462074738245692) (lf 2617434119)) (node (lf 11342766245) (lf 756690501989793816) (lf 11342766245) (lf 11342766245)) (node (lf 5436465169) (lf 9150548936441364922432) (lf 5436465169) (lf 5436465169)) (node (lf 7449927727) (lf 1099000917779185732) (lf 7449927727) (lf 7449927727))) (node (node (lf 3154239495) (lf 123156241842200) (lf 3154239495) (lf 3154239495)) (node (lf 32439284424723) (lf 1135026961187029016) (lf 32439284424723) (lf 32439284424723)) (node (lf 1761367) (lf 860280996443275272) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 801715503818473480) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159239) (lf 864793393975787578) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150620029082) (lf 1008900885806055464) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980353243) (lf 122605479264276) (lf 16980353243) (lf 16980353243)) (node (lf 2023647) (lf 1044916484390125588) (lf 2023647) (lf 2023647))) (node (node (lf 4362346525) (lf 7895909104260166680592) (lf 4362346525) (lf 4362346525)) (node (lf 1035945575865442498) (lf 981901278542774356) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 2007269) (lf 1004411579963850794) (lf 2007269) (lf 2007269)) (node (lf 3424553) (lf 7231970444888118886438) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1677860873) (lf 3375481) (lf 990899676335702084) (lf 1677860873)) (node (lf 10994736881380117200906) (lf 1008898681950502936) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 133605092925651) (lf 8855401038958056620110) (lf 133605092925651) (lf 133605092925651)) (node (lf 13577380161132323012656) (lf 1044946177043005514) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 44531361882121) (lf 1008895937198424092) (lf 44531361882121) (lf 44531361882121)) (node (lf 16443220147) (lf 864785696924631068) (lf 16443220147) (lf 16443220147)) (node (lf 8120967255) (lf 122604673957896) (lf 8120967255) (lf 8120967255)) (node (lf 8389615675) (lf 8560172030501967134728) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698111115) (lf 1116998271643877440) (lf 14698111115) (lf 14698111115)) (node (lf 103916399599773) (lf 8855301938875533361192) (lf 103916399599773) (lf 103916399599773)) (node (lf 778319) (lf 860285396368900132) (lf 778319) (lf 778319)) (node (lf 17249050849) (lf 9002956945263654748180) (lf 17249050849) (lf 17249050849))) (node (node (lf 303139) (lf 819749699845537808) (lf 303139) (lf 303139)) (node (lf 7047094341) (lf 1135039059036438640) (lf 7047094341) (lf 7047094341)) (node (lf 16577781959) (lf 111063492804656) (lf 16577781959) (lf 16577781959)) (node (lf 3359031) (lf 93463857463338) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204363) (lf 3260741) (lf 103359462211632) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 8265006115321614434320) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129207314800843) (lf 7822284278442500816950) (lf 129207314800843) (lf 129207314800843)) (node (lf 7181262891) (lf 1004410481660166204) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476885643) (lf 734172510832263184) (lf 11476885643) (lf 11476885643)) (node (lf 846771849111306380) (lf 1135009369000722456) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 64327135158341) (lf 9298167936022699835476) (lf 64327135158341) (lf 64327135158341)) (node (lf 2007157) (lf 1044957723861254236) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 117659288232022) (lf 14161207443) (lf 14161207443)) (node (lf 12282388647) (lf 8855301932278463594524) (lf 12282388647) (lf 12282388647)) (node (lf 104576584825608357357961242) (lf 891817738975625228) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020102025498824769596) (lf 76971183046668) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 8117288054694580748428) (lf 1135024764781297750) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564859) (lf 9298167911833444024360) (lf 1564859) (lf 1564859)) (node (lf 942147) (lf 860280998456541222) (lf 942147) (lf 942147)) (node (lf 3293453) (lf 1098968476816900132) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10000343173) (lf 3391835) (lf 115454224498736) (lf 10000343173)) (node (lf 26940786663461) (lf 8265105194513416765456) (lf 26940786663461) (lf 26940786663461)) (node (lf 100949364644900102929432590) (lf 9298239979323086733370) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2072817) (lf 122608700489796) (lf 2072817) (lf 2072817))) (node (node (lf 95117487743109) (lf 85766403489816) (lf 95117487743109) (lf 95117487743109)) (node (lf 35737416622121) (lf 1008922871206674456) (lf 35737416622121) (lf 35737416622121)) (node (lf 134704470319301) (lf 9298240000213807661152) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298276040563618513108) (lf 8559955857719852957704) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14295474325) (lf 1008901984982138926) (lf 14295474325) (lf 14295474325)) (node (lf 1531963) (lf 9150593952646429409308) (lf 1531963) (lf 1531963)) (node (lf 68725718605853) (lf 105013292957716) (lf 68725718605853) (lf 68725718605853)) (node (lf 974943) (lf 6936714443421567451156) (lf 974943) (lf 974943))) (node (node (lf 1269911) (lf 864770297587499024) (lf 1269911) (lf 1269911)) (node (lf 1663171) (lf 1116994973712973882) (lf 1663171) (lf 1663171)) (node (lf 1597603) (lf 1004423674323501094) (lf 1597603) (lf 1597603)) (node (lf 3359007) (lf 801731996492890150) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10134560903) (lf 3342691) (lf 891816085681651772) (lf 10134560903)) (node (lf 15637749927) (lf 954848888546885656) (lf 15637749927) (lf 15637749927)) (node (lf 7584096337) (lf 9298167925027583557696) (lf 7584096337) (lf 7584096337)) (node (lf 16175194319) (lf 1004418178912763974) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745239183) (lf 136352529055768) (lf 11745239183) (lf 11745239183)) (node (lf 12550856883) (lf 1117024657037197336) (lf 12550856883) (lf 12550856883)) (node (lf 65426780905495) (lf 1004400582565707784) (lf 65426780905495) (lf 65426780905495)) (node (lf 8121131113) (lf 74772159791112) (lf 8121131113) (lf 8121131113))) (node (node (lf 10330320810210796666888) (lf 981886984287633466) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 35738222026781) (lf 6862972514117985091624) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709890928797) (lf 1004423673115541524) (lf 123709890928797) (lf 123709890928797)) (node (lf 9445859000902036996286) (lf 8560136008302017871892) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6509830169) (lf 9150287701274697891856) (lf 6509830169) (lf 6509830169)) (node (lf 8486466157489704943750) (lf 1135023665873649748) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15369543845) (lf 1004418177033715754) (lf 15369543845) (lf 15369543845)) (node (lf 3260715) (lf 8117414160427787976742) (lf 3260715) (lf 3260715)))) (node (node (node (lf 92918464454789) (lf 3219847) (lf 9002956971651933814852) (lf 92918464454789)) (node (lf 102815948431499) (lf 95669054717976) (lf 102815948431499) (lf 102815948431499)) (node (lf 133604958691475) (lf 8855419053356566134862) (lf 133604958691475) (lf 133604958691475)) (node (lf 140753663541480) (lf 115455096930384) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 82209907429036952849072140) (lf 94569275613224) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1548437) (lf 981879287236476956) (lf 1548437) (lf 1548437)) (node (lf 8120885273) (lf 1044909887320743944) (lf 8120885273) (lf 8120885273)) (node (lf 16980599003) (lf 990866690986868744) (lf 16980599003) (lf 16980599003))) (node (node (lf 15944730714125) (lf 981897979403911246) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559197) (lf 8265069178910537269288) (lf 12953559197) (lf 12953559197)) (node (lf 1827023) (lf 891817740586237988) (lf 1827023) (lf 1827023)) (node (lf 17249018049) (lf 747687701318516772) (lf 17249018049) (lf 17249018049))) (node (node (lf 1351843) (lf 954857688666898448) (lf 1351843) (lf 1351843)) (node (lf 7046995977) (lf 8265006131814288850990) (lf 7046995977) (lf 7046995977)) (node (lf 1908841) (lf 115461539381296) (lf 1908841) (lf 1908841)) (node (lf 3359035) (lf 8560090984400371990570) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p29358 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fa643a87e88f3721d43cd485990fa21623c4c87d0f1120d643e88348e83224c3a0485f91221d0242ec88f0e81216e44587408b43216c2d0485990b216823e2c85f0b411f0e42e85a083671f0c0d947c18f8a06ca3dfc7c103651e563df81b280171e5400547918f22002a3c6c78d00151e2e3c5800a8f131e240054347872e0d1a1a4c3970691147e2b9851e888315dc220443f8aee10fa206c3b7081910461db841088e30ee42384eb3895a3aca8a7c25b229d451e1cf914687970eec1e55139840244e2898c39f22610dee062837aa207078c88150d78ee2435a88cc61f223144260f69108a1eb1a6c87a50c78766431a86ac39721a942e61d190b8a1670e7c85942b787460ada15ec3a3057911462bf8450850b080c142428984060a22143c203050d14a62bd852888430efc210444b8afe112a224c57f0891113e2bf844e864f0e841934485878212121adc39f06b50d561cf835486a70e7c1a94239840208e211ac201046908ee100823a8517080c145448d87821232243c3c1090d08ce100823287bb0ef41ee44eb8afa13aa274c57d09d1139e2be84e685db0814176428d84060a321efc3bd07bd0f6e1de83da87af0ef41eb43d9877a0f62245c3c10915138e2be84e289cb15f427245318af614c2296c57b0a5914ae2bd852a8a5f15ec297458b8af2162a2c4c5790b1116362bc858ca27b0ef48ab51378bb644f2894c3c1226d16fe1019128803b16fc00e438783d20e1a85fc57d217d42d610090b490f7198433f47b390f61eca15cc233047217d415c5161856a039c06f80808faf21ec3eb47f990f61fe28afc27906a545760b6819ca2b707a41d851598f5e21c28abc06d0bf60f7a37dc2050e021bec176515581ce038c01451539eaa408c0c28f20a2a3168c10a514f83fe17c4879800d047145360eb835f2297058c0c7507d894641f28a4c5cf0c2d1ef640c87bca28f1c041aa43cb80860f2a8a2c5f10c2d13c6285850309e22b228a0c65d0cb6170275ed1411d573af40c4818b1d553af675e81851d61450e2f88612a2833adc75781871ddd44562ef9114977f3dec84084a1212505ae5df8b04817705ac05d819ca27f2aa41af8a9c977f2f2c1af8bbea27b011c14d8214803b16c400e823886af0e7c1ab47e390161f8a783d09b1e0e11a4655513ba26a44e60308238a26f15ec2be8484a26b17e42fa875ea26709e41aa42db83fa0b6a601c2c9180544c6380835689130f04244512f807e021a895c3bd0bde0f6a41bc2010be208d23f2c0d10732194c3b6846521ba19e441b87e48d0f034415845e78bce1a1c18a85a1044a1e5c42f437b83ce0dec2b5912a86b30e7c1ac512d873e1c041ac512b82da068a894c62f01420a2a893c1e70186042a15dc3a30575449607a912393ca27a416389eea2430adc88fc6690cca170288ec1fb011e09da88dc7630e3142be1db861f215e44660fd809504ed208642688208f5f21343d751178766061c86390d110461ec640587b0a22b013410a51138b5a16bc38650a38bf6428a226c57901c21132888c7850b19443e232876d0ca6214443388650ced44363c281f10761442e329839b05920344157510981be042a1c3c387220f1de41d851058ece0eaa881c5710eda11942c2510183da0ec287fc10f0f511bf637e87730ebd43f61de857f0afa0f7a872c1ef21c943ee3c2858ea1f31b9c377875ea1ef0574257812e8fd7025413a410f90fa1faa084c10f03720422505c2c3059a282a2c7c57903e2163a87ac12309190c6e1cc831aa1e7175410a50d7872a435a878c047042943661ca876d21b24374877c80d21db22343f250eb8376073408347b7910a1eda874c837105d1bf637e86fb0b81439e0f690e581be0432871cf991f92090476f421583fe085211bc201046d428e10090a2a1c317443768612a1bf059429050dd8ca6086415850b18afe03ac85850db902a214e42a8852a1b30e6486bc1e5075d435637c8167068d434e2bd839f0e161d7a0d3c0df03da04120d2c1a5036a069a868c4b7022a04c2106c5c70419433e01580f7015d4336126820a841f07dc019820ea19707dc1074825904a21f440d50c9802e003c04150c78b9200e425b83c4a18b19f433d875ea187128c08b8130a183172c10750bf8db2056c27350bd826242ee3e587ad90c21eb2374c82510fa1e62371c6e30dd21d7a85cc6610575022e04c80cc8113022c0068088a16f15e42c750b58be2097c1918069047142ce3848354a16319ac226487f87460ae241cc57f0cd611423eac57f08991e5e3cb87d4906f2234431482790fa2092002c0050006209a3ecc87d0fb11e3e3c78838904f0d0434282dc8fe31e3c3f847ed904e21d441b47d38fa621fc3f650af881e1e4c3f0482b90fe1f4a15ac3a305691e4e3c9882a8fb71f4c43f87da8fa321f43e850ad87760f2a855c7ef0fbb21d43ee50a982aa0564014415382ae054c01443b1873a0ec2853c0d1058a0402852c5cf0cfd428e0368238a14315ec20a844ca13f1ffc4468880875b0e541d6509d80fa01fc014509b8a0a140c2768acca133080400e85b10475082e0fb820aa12f1d2c3a1816d06ad285616382d114293c1e783850309e2328a783ccb309da329a759c493094a3dd2756cead1d6600ac0178f069d673ab475980331d553ab60168031006e3ab284ac1e50755) (ReplayFast.packedGroup 6 0x18489c80290b5a497c145817105ca0d5a92fc0c72211322e19a91090132037c1b4837d23720a2c2d68c8aa46b117c91a525d88be114c594525b82961b1418e525989fe142c64852579e5a061c7af5255a4a22b6c929c4fb1591494627e85131955493e5f88513150d4936287850d0a022b0a925c50f0a1a299a657c50d09ea329c29b8cae8243143c090524989ea29d2923c53714d1491637a919c8243143427a8acc823f048408f81d0a487010c043524188ea138a91fc00f002e021a91ec87f056a19a419a8329227148ee1c09106991744e48734a319462115c2318c8a9463294c22a8a30a14b1d0c3828709214a1702900cae10a6e2b5209ec569027a04dc014518f8512198c9004bd58aca463c5ea523988aa321a91ac4531915463e8c79234a46f19ac075844ea46b18fc2b29235149e117c529523588c6118465e4801869220044075233813248c6313828897ab192c5f8845317a945e60f291788c370784885876f21da20341d746198c32168c30d51118eda078c88847bf82a21b1c0d987fb063508b6073822d05751ee601e80cc81e711d427340f182c60e5c0ea80f3031a03c407a87bf0f66057a079c7b90f6a1ecc3ca80f302bd486e335921aa45f0ad40e38326a45b1bd438d522b859219da914c03f010504de0b48137033d489e0a681b2a44b056c2745223859e2d6a3fec7fd0e81488611391b8a33b1d948ce521fa2aa0aea20ec41d08ea1d34296521d87820efc295521b81d60aea20ec4750a56139c20e90a882ef10740bb852ea43310543a18747242f14bc90ac1c10fa9484e3de8190a4231e142ad858ca34b058c37b91a50321483e3de8718a41b09ec43f520b838214ba904c5fb00da0f728e9c36b23a5459e0759166a40f1e844115205807e4484014520383820432900c62f0fa947fe26490aca3fb05bc2a981a2a2eb07948ba51fb9e023b1c1218ecea3f310d42c651f7875a06448fac7bb1029444632880d3222115963bb8564a3a7475413c83b1036a06e48e951f38e9e46a20a4c7832201051e0a4814705b61fc43c651cf82c60d8c8e7510783da441a882c60500f244128f8c76706c203fa8f7c6d10ebd47b632c843ca3d71a543af51e98f060ec2157c659055d1f0e3a382ba8f271e4c3e151e7806a02ca8f2c0630105478e3848358a3c31e243e390caa3bf03443299110a3bb09e48d481c12259476e1b28767075947660ea91d7236b0d8c8da51d78a8a1d942c251d584f21d0c3a38359038246a2887c2c9221d474e8d4874f06b147460b191cf8dee0d228e6c627050d46f633080df0cfe46f408651cb8bba42b28e4c7812265471e3b391c2a38b1e0c33f51c3875a470638d91bf90de203a8dec261217111f623e8028a32305bc8c8413d819204f40cf51578eda455c88151a78ede469a8ddc7770ac245b28dcc2b50576199414551b781b210fa05fc70b0a6102de05f80b7005146d637b85450eca455a8d9c46505a245d28d8c0d3087e0fcc33c40ff875a45f407f51af81ba04328d6c653058e469a8d5c0df235309e443f51a7a30621ac33b51a58e361ef63de8888a34707bc070810ca343018411b519f885a1f528ced1570b0915960f585650b19466e2b0858ca26707ac899519982de14ba8cbc1c1020d46560b2853f23271bd42905191882a14ba8c7c0c503ce45fa8c6c0c50215462e20a918982f21c2c29751878252063a8c2c0c70215460e0eb91818ede0eb28bfc0e1021545f63d28814a2f7037c43f51798ee20eb28bbc1871ead45d63b883ad22e7436c2c2517190ca19e240cc771103145be32883cf087d21ae40b886aa2db07bc2c6516b85960e9a8b4c58510a621a28b3c66b10fd459632c82b0a2c717c489c51058202441433c515f8dea147a8abc71b10de213a89dc2491f3944ce2b1858ca243017402f81d0a22f06cc42f511181fe19dc882c7a710d543de32f844ea1bf005c040487d8dea21f286ec0d3020143667ca85c91f3d434633082b6a19b201c42b42b984020ae2783c4f11e0d179e0fc85e6a1830e8c89050af840244ea3f2c2cf0fc9429e01690f6a12b0b3486c4a0b85864372449c39f22bd224604a90ae8d0f0e6c343488f874644ca446c2cf1415222e2bc9110910b0e5488248838072445a3f5c61f0fd521f62b990de90eb00dc86048678b96432a106c1f70419215601c90d0909b171c866420783ee081a1d7c395075d0abe1cd82ae84e707ec139427783f609da13ac1fb04e9104e1db84129087078485345858ae2161218ec399063908960fc8224844307e4110422383f2088a10fc1f9043d0ac61cd82b0881f0edc207420983ee0822138c1fb04e10b760fe82dc90330e5484a43ab872a0eaa1d4c39507510e9e1ca83a6878b0ecc1e2446f877211ba235c3b908d511ce1dc847288db0ee423645218ae6148221ec577087914762b9851c8f8320643e048179032205a403c819100d1ff640c87fc8f4f20643d341b390aa06ca3ddc8550f7520c642a88309017215442147a590aa1e92005c80b00151f3e40587ce8f43202c3d047f590161fd23c8c84d0f211e7e426879e9077213441d486590ce2192437c885110520fe442883e90032214400485b911a216a3cac88d0f2920f6446883c905f223441747ff911a1ffa3fbc88d0fed2186430886e90972184425480990c22022424c8751091)) (q (ReplayFast.packedGroup 6 0x36f40cf818715ee0a549634bf98dbe12bc3534b11a5564a946b680d51b82171c954803721961f2c430848f0dbe1a9a404c0d51b821efe1fb8db4872703546e092a51ada06046d385c7255200dc86587cd0f5e4aec09884b706cf0c046e342a582fa1c3c1c84181a54a35b406a8dc10b8e4aa401b90cb0f9a1e7c093839f0376070c1d1839d06ba0a946d181811a1e06740c28b110682367c313828d011a02ca0c0c2a51b464a4c0c08341052e367a0c0d2a525520a946d181811b8e35b406a8dc10b8e00dc86587cb10121f1c08792bb073e0e7416e83670d1606246dc8dbd097630a40948a9a854b060417a8dc6830710c46d4418186ba4a946b680d51b82171c954803721961f2c43087cd0f5e1f1c41a92bb024e330c1cf839307420e8c1ce869f25560c3c16a92b71b72430c251846f030a06040c186a91a1e0d8c5dc8c1d17f20a5c3df8d9f054a368258dc7cd0f3e02ca06bc6dd0679035695492bb254a35b401b8127073a03542ca85cd0b9636a46e380d7183e04c43d48835189e308458d86bb18a130860dd81c3184131466de874b03760e7458d8b23097e16346dc8b1d0a6e11c2627c1bb03860e7421884c5178a2c6c1c4819c983f4a946b68c1f01a930c60be839f073a061c0c48d0f1b4e0a741c840d781aa035c9528d6d183f17346d492a9183e10bc6de4c1fa54a35b42e68da9030e0b662198d0e81af4a946b680d50b9a36a495481270376070c06b82d9183e3086219819e983f4a946b680d5180b17344bdc42f1b5125b60ce843103410b669528d6d0b9a36a41ce8b23085e1d2c0dd839d1b7a15042c68b1c81af4a946b680d50b96371c95481270376070c1ce872f0e6206843258af681ab4a946b692a9006e432c3e692b91b8e0b6495e87af25764a946b6803703ee330c1cf839307420e8c1ce812f0262074c06b8c5118522fec60f896d0d6a058c0a58c4f01aa496a06bc7af254a35b401b92bb026204bc0e981f719860e7c1c983a107460e7435c86bb18ca25ec6188c21180a496c0b1814b01ab1fec0d980d701aa1e4216cd2b91b8e4a946b692a9006e432c3e687af25760e7c1ce92bd0262315c16c83011b4e0d8c0c492711b790b661cf83a1073a30a460f836305b2369c17b8da2a57b4ae46e392a51ada4aa401b90cb0f9a1ebc95d84ad1b5212a49618dbd025610c495e52c7a546367a962c6910d7d4b0e247815d095a334c9448da8a57b343c96192a898af4ae46e392a51ada4aa401b90cb0f9a20843d787c7106a4aec0978131257a315c68792c3830a4b061808da698af14cc0e48759073a4afc35c84bb09ce144c27e8c56a57f02940e98cc3073e0e4c1d083a3073a2f146148bfb183e0d8c0b1814b1b4e064414987b51b3e36841528794a57b4aa495d92a51ada00dc3a581bb073a36f42a2853f078a11c46d48db9097e163462552b9a54a35b4954803721961f2c43087cd0f5e4aec95592bd1b7a12d495c52bda5564a946b692a9006e432c3e588610f9a20843cf87af218e36a495f92bca5571a149558da2a57f123c21884231a1e36d46d892890122433c66952bda5524aec9528d6d006e1a9c289812ea577045c08a8db9256e368a95cd2a51ada00dc1d0839d0d4e04bc36e833d04d2057466952b7873e0e84958c1230d360bb2955c39f07421a0434182ed024636e2954cd3705fe4aa41798da2a553369c9528d6d073e0e8c95592a9052e189c6878da1051a00cc04692b50f9a1e7c95852b5a54a35b486585cb25670c1c6e352b1a54a35b401980af01f236d2956c207254202ba954cda725564a946b68d9f06824ab42198da90b9a00ec86587c70fb24aa2957c001000609dc85582dca55b4a9414f52ab873e0e749558bb8a55344642168db0a5270e7c1ce8bb925264a761cf83a32539177e02685df21594a9695281cd0376070c17e830505e20c0c6d38dc71b4634dc9548d0f033a06149568da9222a098c6d08cd3020a03d44e752ad830a1a1408a88550f52043c16e92ab86824a9c6cf52a99b420bc46d182fd1b4e4a941cf81cd03760e8c1ce913704c64a9c6cf8341174e2ee4162810d13f14a9e1cf83a323994a9610891371b420c0c69b8d0f073e06ec0e1839d05fa0bc46d3819d1b4606149528b1106820a446cf52a59b4e08441cf83a30522367c1a08ae7057e2c1a951c08f01654a863cd87c8a3ff012c8ff529f8ba642b294ec09905094a6e09790bb04194a6601b812f2176082a8ffc5dd23fd4a5e86586a7252b21843e552938682367a948c04b21594a3e2ee83caa51b1a14353528b84963682944c5d307954a1e1d083a3250b0184119522b8ca648aa941c3970dee216a940c7f7101903fe3b781e105a203fa8f5c20304020ada34cc69923d549fe37b871aa41b00a48aa920ca4fb00dc103527b8f0245b213ec87f057609f411485c0a4f31d142745271a4e2156c615527783de49d63c090b6a4e706e43ea52718d721434617526f837e14c28f6c0d923d949b606281e7034549ae06d80dd005149963be9264a3371ddc8cd517da2fa0eba1a3c1630dee0d1a934c1f11115499e36b8326a4cb07ac2c6523d87060ec200ec0df003a48f487352638a8a0642401c7f91005498634f830ea4bf2b846458a9ca34b1514645c3632349007619483352212026410180df03da322c1d887430e8e0aec00e90e7007a) (ReplayFast.packedGroup 6 0x367a16cc2f51ca50a16048851708210356677843319de337441b80d516221d740e6874b03760e8c1ce8425089e042c33f82851a3e34946918b1b1a2619c421d8c47058a301a142c1cd19de10942178ce905b233742e380d516220e841d190990402070c62b928700c2010c11e823b041616b43e387cd104e1e7c14280a3005232bc0478d6d2546335c72d8e6d1986187c08e841119a6103a66bc08f01aa2c4407c8df319e637da657ccdd01aa2c446ea83eb1bb50a16677842f19d203541cf83a3050a0a54146808d015e02cc67e80f91c06062c6f44c578eba20dc3a58cef0cfe07340dd810b084a33a416c8cdd0b8e0354588839f0746315c1278caf04161f343cf8d6d015e335c0468dbc99fb3a0c0c58e2499af337406a8b111baa0fcc66b4cef99ba03545888cef19ba035458883f707ca396a679c61f0876103a674c0d519ba0b6401d8b1119d233be71783eb1c7533a606a8cdd05b200cc58884331a3e0fac6924cdd99ba0b6441b803b006639342198d2a99bb035466e9287047a20dc5888e6305b2081c6748d2b086639341f08e8899d320dc6778de3011e0b640198ce91c0933be06a83a107463374030823b0b5a20dc9438e05047a0b641cf8285051a0a5c0468d2b0066081c674c7cd0f3e02bc07c8e8899bb20dc67e883701aa2c4466e8e6299c310cc6f642d985b2338412b80d499c320dc6ca80d5162235fc1f58d8698af07343ae844f19d233646798cef0ce203e421d8a2e85b336c441b80d516224a1c16c8d951afe0fcc66742d981aa0b6462b829b073e0e8c06a83a1046a16b41198017051a20dc6f182d9250e335c0e681bb0c86372c0828e7c98af035494388371622315c7318cfd19bb0fb47444c57a2a2035416c8c57250e2c440e681bb020a190c14c912519d2338c66e8ce1084a448a892c39f0376070c73e8ded1bca37a4689842f0682068c7018caf0316274273ec3a3073a094473e912501f634928a8c0d505360b62891c34119e633bc21d88909cfb0e8c1ce8251224536c641b80d5162239f46d88d9507ca35fa73ece7d01a92a3e16482d1151d433e1cf83a31b8120de06a83a10746097c41b4e7d962239f406a8b1107ce0fe472d4e7d99d20f846794d77822a045c6bb92b71b19371e04780911ba2354c71a4dc1853e36f6313828c9b731f6413b42d987420e8c119800d07420e8c8a88234850b0e7c1d083a3050e0b641424db585224a9a6d8c259250d36b66d685c70b8a35ea6d6ce4d0b9a36526d4cb49058a2d3a6d3c2d105922fea6d1c5d70e5e1afa6d0c8610d4d315e1cf83a1074608cc11a801918ad367e04c828c9adb023c0574d53873e0e8c69bc62f01420a32687c61f081d334e21d8e830a2e39f2661ce83030e354a657c0f501ee37e262bc5af05d931462888ca2980b170c6024c4f89f232ca61ac5cb0415293e27f8511147d290e52189c909f2293a614c74b07421d641ce8c28986315dc06c81b298530cf435c86f09843045494d4c058d0a2fe258dc75d0e9619fc0e6844f1a56347c6918d13087619c45174b1187420e8c3dfc5fb00da08ea16cc5ad002e08ea06ac7bf1b524a946b680d500660b6206acdb50f7e36a421984251a1e36c404880d50f9a1e7c05780f91b41035606a92b51a6d1efe3df8dbd01aa34dc58884b125652c469528d6d12f700ec2e683c510461f3c86547bf92f636d406a8d370eba07340dd83f707c20fe46e08dad19a617bc01f806307b6020c3ea842b02150e4e8fa818e8307024458d40d581aa0e4c6e384b71b52176406a848f0726371c25b8da90796334c25a8dbd0862343c0c187cd0f3e2c421c9c0d5091e4aec9528d6d006e1d4c3a581bb03860e4c6028dbd096636a42ee83cb0f7e1f343d7812b030e150c29e8d0f084e14bc2c68ad0983f018c1ee4c1d812a187c2084c0583061f343cf80d5091e12b46d484310bba343c1e58cd31623108c6d88db50122433a1c9c0d5254a35b401b8129095212b46de8da9030610c43e68d0f08461e7c6d88181812202ca06ad2bb030236f40c187c7021e1f2c43092a51ada00dc3e687af026204bc1c980d51622371a06ac0d503ae4aac35486a706ca1d9c6d383ab10220bbc3fc8da324b60b6a588d2a51ada00dc95d81811b7a060c3e687af02621f1c08780d5073e1cbc18082f51b4e368c1af836505ba30d434584bb1b71202634082dc87274a946b68181180a36f20c1d2a51ada00dc60290ca83034a946b681f70302371c43a81811b8e4aac9528d6d0b964aec01b87cd0f961ebc430839283034aec9528d6d006e06043df87cd0f5e060c09847bf99a64a946b6928b24f906069528d6d006e06046d485cd0f7e1f3486547bfa54a35b42e6803706cf20841e241818a6607243a981c30eb217741e586b90d7612fc6dc852d09ce06040c1c1892581060695d92a51ada00dc09887ab109210946d88517195e152a06ac1811b4e0d9c0c18dbd254a35b406a8dc10b8e4aa401b90cb0f9621843e687af25764aac25a839382621aa43878c30830720240c18b111b8e4aac3df88090a664a946b680d51b82171c954803721961f2c43087cd0f5e4aec1c984b70d524afc0974b1183024b023dfc0d51b822c443df8da8962313145888dc6901320246d4842f1a1e06046d392a51ada03546e085c7255200dc86587cd0f3e049c0dd81c3073a))) (q (q (ReplayFast.packedGroup 6 0x1d5c3a486f1155e15e427d8ada9cc70c0c68b8d969573394406b8aaf09763a5c26c8e6714bf15f42bf83fd07b2018c68049cb8af215fc52f4733955e15e42be857b1e0e2ae2049c0d70e6610bc21a89cb1ca234b42b3872f006a36f47548e970b921a0c24f80928e671ccc6b24e2d9d522abc3a485790eae1bc42578ab9958613dc55f4a5f956613dc55b473381ae10bc21a8e511a5a272c2b3856b0e66398c716818514bd272e06b8e8d086a073c2bc81bd0afe2ae456e845b0216272a06bc0d71d3e15e42bd8e6d14c606f40e28e99060e068274cc30101ad3a0e8df871681af035c6b28ea91d3e15e42bd8e6d14c604fc17f8dbd1c5a3a5c389849b1589035e7548e9f0af215ec7368a6302fa06f40e28127096a068417782fd06fe386c6cb81150d0a00dc2e5812b0f521eb43d7810f0f9621c416d820b0d4e0c4411e80d69cfb15f42bd8db09cdb3a7c3a88749037a071473e8735060e06847364e7d8e1e0bbc39882ff05fa386c7548d651b2e045434284b50b9600dc09791590d512b5e0de81c50af62b5429c853514ce2b0c1c6813f03412a362bc857b14c606f40e285370a6a2b1409f819f01962a32531ca631cfa2b442a28ad69cfb14e429f8adc9cdb15e42bd86bb0d6244a474b8491157a2afc29c8a5e855f03641574e63896e12847548e2f9b9e3a5a565cacb075d389663a84551951388e2298c769bef1d6c3a4867e959745c44094aaf8eb61d2433f857f0afa2abc2bc8ac9159611647464ddb8dba15e42be851124a137560308086823b04742464dbd8afa15ec6de4d999b3234b26e7c691225136f608e84869b630f0487a4da186220b6a688cd21227a34426cfc06307b136662be857f07ca34841ff83d900c6332a6c8ce9f07f6392a6c6c7650e3d361e29b8b2c9b071c2c0bc835895370d941b18a9a9aff1d9c37a91c28d131a2437b82dc9aef0dd48984a6394c6491c5324d71897e0f2a6b3c1150d0a04bc87f82dc9ab306d48cb4a4f8efa45b2521ca4f1485350e2e18bf89a670cfc145483b8f5e20ec0978d2389fe11ba674c6150c2e197c87c4cc381f202ba238c59b08e11f8e09887ad0f39104630f808f082220b43f187a10f9e09d405782c10415315e0c290c296231c4c5984837830a42f4865482b812202ba404c31f04711e2e415878a8b4336842d047d384fe05d41a94277806e0d0408a82770fbe1f643f887c705ba1654865442b8076103e2e683c4854b144c59f4273987609cc215848f12f509ce215848f18760b647068d191a9209cc08a80d5053a0c04729868519860a92139ce0d01aa35243e98115006e387440490cb0b2616542078dd1068249f416e82190fde1f7413948099c3a38346a48115006e123c3e387cd106a1ebc098812f0312391c1878115091e12ec720868b19d11f4e06a8cc3022a00dc3e98e53101238741038115091e1f1c3e6810f0f5e0b6c098868b0312390425d8e46901300dc08a80d516220882215c8091a6610ac6a447d38b961a1410582db021e1f1a110c8370f8e082c2ca859105b61f4c11048378fa2043c62b442b987620dc68c8d591a8603546918dd103f212d472388750f8e1f643f5842b1c69356606a8d191623348c58848379a3220dc68c829d07462eb241bcd231ba220dc06a42a5806e172c152820a9a870c047294d33901234cc61d4d3ba3b61e544064d3392f612b418084ab1acd34960eb91f6854b0e7c1ce87cd0f961ebc4308131054a1aa2691c293253933f608c8cfc9a3f173468bc03b219533f63458470901330ec4048e1d19fa345a683cc3110bd33f601d85cd19fa1f1c2078dcf0fb203540fc8de905461fac2168e2299fb0354105823f1bd1202661d88091a32347c68347c581aa07e41cf83a3043a086c3e287890c3a0234146480998760b6467e8d491c1a0c3c691840f0bae37441a08ded022a03541cf83a3047e0a8c93e8b5f0f8e0ce408788090d7d348e6a480d5073e06ec0e183a3081e1cbc6e88e4703420d040c48837160d33f667e8d431a3f00ec2e690cb0f9a208425683c499fb00ec2e690cb0f8e043c3ec897b095a33f42078d3a99fb0d0467e827304e2166c685c00905b933f606a82a31a7d30ee67e8d7a963330ec61e8539163133f61fa8d8699e70b743fa87c497830d945e0436782621eb440f83c481271aa41b3887080ab07e40498055001533be08e814299d313f42374cd783c247c262bc2210b320b6a16cc2d905e2315c17a8d9898af0b641788d0b18ae103c6b84c5785b20bc46bd8d0b18ae0e7c1d082ed02224adc6c6849f0d0633a262bd2b71b1a127c34185b518ae35c466b8ce9886a10b46c88d83012a187c28b84710fda104266bcd7705e634ca147c28f253932be3e8822285b332bc2e685cb05b132be65782f319ae33a436e803b256e035467784b7218e208c40f87cf10c2082c353823f0d0637fa677c03b01aa12b41e288230f9e0bd4105823f1c0d33a695b8ce9094212dc17a8e98963700ec58d4ce987420e7419e803b047a2c6a66ec3a1073a0cf266bd2b71ab20bd46b3849f1a7e00ec06a823f1635334e0e681bb021532be17992b701aa39046a4803705b232bc1058cc3847e37b2657c6830946045c3e387cd0f9620d43d7886108de04bc27f86a698af0e7c1d18d9e9637082c1b387cc9623374441bc2a31bd9103e1cf83a30c4e) (ReplayFast.packedGroup 6 0x33e41ab82f919e133e6313809905161d6c3a48375199133c604c92310c4e1d443a481bd038a068439a808b237a1932664c67f0c99024e02a8093189e109452f842500aa3324666cb311c7d3326212842900aa2cc405281bd038a35f472583091c3e068c0c58cc901f237c2664c0a500aa073c0de8cc90216273a664c1cf037a190c6f8810b0ce22772661c6830d4d31be2348c6a98a331445814c4f80aa2cc40498425189e37c2628c5790af62fbc29c8bea989f00cc02a80930af615fc42687cd0f3e18942128421166202346618e3e8127024c02a842f07f6313a426c0331099313e2008e3e9667189c1454b3187fe0f941fb8b2d9cba2ab467b4abd897a36f255cc5e50bc635bc89e8d808127024c2054a5f9a9a297c6a78aad07fe333252fc3e51a991e362be857f0bca178c69c913d1a9d102e02a8d5707d6353c55684051999024e049878d0816297c55c80550e921d5c37885a1955e168428b840707de33e45568e5e95731e34049840b14be2abc02a86df0af215f42bd8e9b0a2e143427d8ca294bf015420383ef19e22ab472c46898afa15fc2f285e31b6644f472c451b8afa15fc2f285e31b5644f4719430d876e0c3408c868888171e3404980550e921d5c3788a5f1c72395c36f851b1b56102c2d0c5790afa15ec6538cb309f22b52205c5e503f21b7c25385c3076e145c722811d08161a042d0451b8afa15fc89e83ef1c65146628d8519222d297e1fd8054939700fc42ac25d1ba921062be857f1b9244f4735440b8af215f42bf840b190e31e427c89ca823b15f42bd811c900f018c897478d80aa136620383ef19f62ab473044c380960bde2ec90ac841f15f42bf85e50bc636fc89e8e608127024c02a820f05ee1042237c6270c991046052843685ef1774948420f9b9e02940de81c51abe35440cf8d5d0a2e15e42bd820f17ae2bfc2a18be8841f145c107818b1a8e0a6469a85c705ed083e2bc857b165a2cdc2a0864b1675024e02a80931abe083c6a842f780660a5469e84111a81083e048848f08de20d41828d350b8e00cc10787cd0f3e208405983c5031635346a384bf05ee35741868d4488df1f1c10783051a69083e2e3820e861b145c67e409380aa123c26484c301261e3404781fb061a3a4c73a8e4b0772187c2e28035078a206c411883505f6385c08c868b08de002c42c84d9009e178487e8e60861b015424784c90986024c3c6808f03f60c347398e390b8a00d41e2881b104620d4403859b10820bec7094841898639cc1dc848f0afa15fc08c846f0016136402783d91cb1201e41a83b9011e07ec17d8e1302321a2c237800b10b2136402785e121fa3962186c61f061a391428b828510521e3c67e82fb1c1d0c3630f85c5006a0f1440d8823104e1f3c142830d1b1e2134700478d9ba637646ef8de10b8a00d428b83c5103620d467e82fb1b99024e26184c9091e0154049830d1afa364c6c78d850b8a00d41e28517103620d467e82fb1af1024e26184c900aa024c14a8d9107f615e42be857b1c8a38e428b8be909ea2f82049c48f0992130c052857d037a07142bd81a30126391471c8e4b1c3e145c0c58b330d722ae2049c0330b8e0f142e388230f9e345a02ac05514be394202ac4330f1a015425f8e97012613246b2815d1a022ab473384d9098a3a7c2bc857d037a0714696819f030e1f062878b348f631ec42bc857d192613e464e47b18af215f428892588f1b015452f8e510bba2af402a8a5f1ca21774049815d0796340228fc56b0341015628f80550866394228fc0551ca2147c696878d0eae1d243788c4f0f62109473c47b1955a399c04987b11d3e1f0474b84d9100e10ec74648078afa15fc6ed8c788f83024c2be857f09723a3421d8c6f09fe319a3d8c091155a399c1da8043077615f42bd85171d2e43d45578e1b1aca07f408a8031030e04c43d487ab0f121e6c027805b015a3714077825d01011e363a487570de234046968093039e15e42be81bd1d1a041c07b8a428d131e3c3c6451f9d52147c2578d648a3f3aa455784951d2d01567548055091e2cc202ac055007200ec6b283031b2d015675485c9078a207c43080550d061a9c75480550a3e024c34185c9078a206c41a81171a45147e75485c9078a208c3e78e631ac901566278ea90b920f1440f88611036043c4118093199215f42b7857b1d2e0f0487a8e1b0d0a01546b28dbd097a1a9c74f8ea90d0a024c27f85110af215f4354853f027e2cd202ac6850f6217241d98855022a1aa435381d302ca1a2416e82db0a7e147c1b1814b108221143fc88070f82496c02a91d0989f024c3a485790afa1d5c2bd86f118a2313c6534c518af215f42bd84ff18a1326603190fc966312dc24f8e6d1ac92ab62be857f1b3d297e52f8aac957b4a446b2479d81661e743d68132957315e42bd8b3709ee2ce2557c4c11b792ab61f18e668e6715e42bd8b31193214e464f456d8af615fc26dc0a10c5e108206bc0170199024e55c87331c5e024c5578ab9157a1bd4399869f0af215ec06b870f0ada14cc664875b039e15f40de81c50ade15fc26c84db1cce44f42348abf155a1d947168e99033a0d7438c888110b6196415d8a909d3310d406b4e2d860e1cca55ec5790af62b442768abc8e672ae43a487571c5a1bc46b287331cdb36f474b4ab981ae10bc55784f51572)) (q (ReplayFast.packedGroup 6 0x2a02749c2cf05a22d3a746c16d06ad39e65ae82cf140d214606f82b48ce7214443286729ceb0b145d84e599cb22d62186c091061939ce3cf80aa9cdb079c0ce4e6780c60f6a731c66b1a2139663008b5a9ca30bc41ab40b3801202ca725c2cb179139164e789f906c6281a717c1b506ad2b5e2318ad6861b07f41864e2da3d6483213ed11f04f9387e3a790a49c370b248ef4837806620da70bc5372489308601b8c209c2711748884e1183b2498a707c76f2359369694390ae9a6736944514b318bd634ca278c4f116613786019820a9bbf00dc1054c578062315a6edc035078930c61cd8c308c370b4430d4dd988aa45ba6ebc1e32365374e0ed916a94170e6c5054d718bba35c21a3c363068d373e0eb91da9b9b07c49084dc983d647f26e2c1d923ad15662ac9190911707b444547eb83f61faa43ac1f710e935460208d509b7f0a5c9194dbb81c243da188c3111b8936de19a83909b6706d40e0810a9b5736ac6d9896706be23f26d9c36106ca23aa6d5c95712f20d8c4764da5858223fa6d0c91b057e23fa6ccc41901ca112a6cbc6d92449364e2f585ed0ebd36460fb8d8f8f1236163e382069adf15148ab4d6583d248f218dc6c50635357e13c8d829abb026404b887e9aaf10cc0844d5184ce43ca6a3c16f0a5935160f5858a9a833504230845718f935065228453145534f602180829a731d543a7869d2281321603583d8945f28bc69c845708c6321269cca2f145a11545264d338c42173c2e04a2f88c2117c2298a2e9a2f09a40444d118be60f6a684c06703a12b165628c9f0a122b72562c5010a1e2b12680c1e701ba074267ecd1119fa34241f98d0099fb344467e8ef507d63bda688cd111a2d34b613180889a2334246888d009a2f33f47794d119a1210148394d019a0241e2684c3f91a1117962f282229a130ffc1f390869a0310141f6907499fb33f478083e51df133f61fb83e11df532ae06a8241047e336246ac57f01c20742469c8d311aa170264cc6dd24a2494a4cdc99b09f226aa627c1e503ba2b6a5fcc5710aea32aa598d09b15b6426c2798caa95af1944069881510261e9441888652362040255ec6630b812ae62a78415243216340da81b90a5e2a363a787d490db034c22e8651087d210604c828a90131dcc37847b183de042a3c6c0e10d1307b48c245e383b2063a2d0c3ef0135146e08b81151c2911c61678100881700dc85e820a8773145c23882848623026c1f58db68527098c043409b8136101c66a411d90c2301204dcaad013604741828d80823b2ab41498e21023a340459884331c650a4e180809a823b026c18885af0bfe171c627811d006e20dc2478dcf092e342208ec57d0af6044408b848d1a11026e18885b110820474556809a823b15f42bd86830d0a342487a85e28137146c6c081f71b5e018442085c3062216cc2d885af0b5a04bc2ff85a10d12024c205878d1a0200fc08e809b1a1239641dc88590c3e375c04c80290222046c14985e28d13146c6c08841006e170c6fa824d04161f2c4308bf88b4336bc2e187c710da1a2401b820b0bc238cc25b86070d4d0c4618885a10bc515b625186a6852715b472c83b705aa07f404c87b10526043c0fe885905ba187469947b1813215b472c83b70ea207141ab82090f8e216430e829705150c4664c8daf19fa0c4428d8d8086231a246d7825d00c215f42bd85c7006e37d4126820b0f8e043c18886810d1634242468011010d1e361268df48d1336bc2ff89cb0815178e2be857f1a211786021885486230c4418f8e11022a0b6a28dcdaf04c601046ea420fa52a082a097cd170a36178c2f2878d10821b7c3ab85ff0e921bc455e812f08162b0c263820e825f146c2f185e50f1a210436f87570bfe1d243788abd025e083c25c8ac2841f15ec56a857915b6083c56b8a8c825f146c2f185e50f1a210436f8abd0b22166435388710f5e342408b90a71a5a04bc66a8ab90062098c89b8d008a37178c2f285e10a36057469c8cd50b432ab46d7825d00c2202228dc5e50bc61d5c2ff87490f1a1bc455e87b110821b7c049840b1a020fec28d84c7084e083c2d086889a73178c2f2878d10821b7c55e85910b321a9c436810f0bc2057466a8aad1b5e384467e81151b411e362f185e50f1a34246e784bf1a2d34b601b812e8f1b345c2338abd0bc617942c885990bc2072c0e28305060e0bd41808ab90f1a049401b81171a5a04bc3d487ad021e1f2c105824f19aa2ab46d78e111b4233f2696c03707761d6c0e7815d19aa2ab40218daf1c42080412e8061234220dc0148d01013221fa691c30709992af62f185e5091e2af44208dcf1a463424249851a957b178c2f285ff092a129c2578d09041e2af42054d23891e178c2f285ff1b9e342424b84910126083c2188d009a2f0fec28d4d119c2244f46d24d098afa15fc6dd913d1cbd33562be857f19da44f466a4d018afa15fc6884cfd84ba44e2664c70f19912ae62be857f157133ee2198d7c99f302641444cf198d215046414b199b32347252fc0612485026e2bd857f0136108217cc30300aa2c6417c843114bd2c6604983031a110be604983031a120be418282f11ad634f46af8751038a35141ad8b1905fa351a58cc7510e9215e40de81c50af60d74389834103421cd458c42f9853644dc02385db0ea2071431380990516) (ReplayFast.packedGroup 6 0x2bd296fcb5d05862ed296dc5eb0c2143de5ab82c3175d3df633786190c023df277dcbb305862d6a74bcbad05862d4a6ecc0d91bb12af63338abc925301ec3378e93066a3bea03dc6611d2e163c03d8a890cc2249c494911f0cd619a487b875525a501ee3308e9717b601ec19c86611d2e4b6c54452dd85ce0d5a96dc6611d2e4b662858bf4a5ab2c0c1b28bf6a35b2a0c2778a84a2db158c8b64e9780f60ce474b516f8ab645b274bd2d5235a3a5a5eed16f151614245ee516f8a264b62445c55b11153a5e8b790db22de3a5a96cc50715054b5e0b68d76a5ab01ec96a8339249d4b5633286690cd6163c3aa850f0a0213d45428ec925a62a0a728c2fd1ca14b4e23b92d189ce138c0ac83daa59f0f041de84e2a44708141e0869b0b8145be19a807aa1eb4b249498a829d93230c46285c097a724ac49685c0924b248c49285c080f719842c786690c2a01ec72592cd17a624a488f8ec921e943de27e8be4a1eb19848c850cb807a021a5e9cbd300f619848d68e4a9d931d1c3aa86af0de12f4e03d90f524460b342878bc6976f45bc28684fb17c501ee00e807a872f142405ac50f17b101ee330858f0cd21854335864f259e0cdc88690f700f6432c861808919fe432c87b80b5072e280c5e981db176d0e5e67f82cf072e0bf411f8ec8816b2d641c0836906fe0ca405a52cf8cc243dc03d80890b1e19a430a866b145e3c0486183372195430e30090c2a59b080c1008850a59742a427452c98a16140c54350f7a1ee2a22865d0cb17e94ad615f8bac940b28141628bb29fcf4ad45004faf9f5e08fc7f349fd88a627f28fcc4e923f2138a963c09d05114b0e29881bf09d54b0638c87bd8f7a063a95fcbaf057e2f1a95ec24d047e3b4295dc11708154ae695c92ba94ff29ac15f8a7ea5773ed411f8feca57309341238f869f170944122824b1f15163e31d858ea56b2f1c1628bae9b5336a495a89fb057e27d295ac9e31b5336a416582c1175142660ad832697e707c48cd458fa132163c5f992b5066a43da95ac01d22d70cd48b552b3a1e646e2954c07104d542f6232845913f92ede0698bb6a15f448409e458f97e61d1c2c790af25523a4c33580890bb6173c517922522b142be5f992a903da16942d1801d0cda038485e90af007a10b404392ab80c6112a954c33517e546360f3918ca54b0b7c18752718a1e2fba91ec54f0b1146160da852ca137144c65e4bf397e642662e785d70e8e1d548c286f117e92fce5f985cf0bae1d1c3aa86f12136144c87a50918ab616225f9c5cf0bae1d1c3aa86f117e648f274bc51321312fce5f985a50b461d1c74b866d01be42428fcc155091542463d8843522d93a5e0f7874701c247e40854bf39d2e0b1c5f9845f175e19ac22a8bd097e70ce45f98a8b0a1e2fc25f9c5d70b9e17642ed86450a1a2fcc3008fb520f249c48484e979d2e2f1a951c2df1aed48969128251049a3b1a950c1bf064d12260a5831a82e714bc2948173091148967da824b1e0145ce3b89173103139d677d8a031cea2f225a7d225169e2f2415f8bb0a53b2a0453f82c715114a6e01d83c4988b115462252938a0a14445ee528b8a262fd25f3c4fd17cd4a0619c9251a4a22a2c2868a86a4fb0b1c5d752718d4625ea931c45f1401496601d820a995f32bc3e352538032020a928c50f249d491e0db90b6a48b118c22a89fca47b426428990daa467075c916c365110920fe41f880ea44b2d3c5ac5223a2b229aa852c45916ad39e60198b4b1ad92d36019800116974a8410541a982ca484c91641958a222fd20c9c193035206524fbc747216d21768528dc4872f0cdc19490f7219627dc3b483990d8a144492d8a010ff2443442e8369070227e437b8e78816b02d44f18b511cf22d345358b5b169607542bb80d30ec60e5c0b186f7237948468868337241b2d5c8feca6b0a222d6a8a8c4b712f502d605a8ae29d2745445ac8a0305822ec2725ce9316b2392c50151f787b6039c15a4e63a3ae01b473151f180d208e255dc4fb0a0e2aea857c5a50b464424857810aa3bf04849288ad8a3b729e45c38ca18a0a2e6a560cac115be32842828cbca3af01b411b4ec19d82091c7644c47988e114c62d515780d2455a879c0e321e544463b581dd2221474619a86189583474456c850315814746288850b1935470e2aa84750995326664c8c9c976f0da41c0837f06522ef45fb8b03176e0e5c0b186f7237f1d848dec6c50296445a8d9cbef2363143c54451ad8e8e43f28cbc06100be0c9a06bc00d01ad46465fa91858a262a228b8c7470eaa1bc28b7ca8b17e213e45f35151a2a20b0c16789f4a2d729fc1618a6aa2b3143c5ab50bd8b4a168c85e47db8fb6088a8abc323047145464f182c9169101ee03b807b13c544be4f1807b1375449654082c714fd448e87f8bcaa223496c94083aaa1ff0b1c5d94b5596aa2d4287ec1ef216d2d561e78b54a1ef26ec1678a6aa1eb29ac1668a80a1e7026415a50db95020b444dd50cba44628125a7cb4f058e0b345a44b4f969e0b0c5d450c38c0e2d6285ed0e7021a42be070866ca14b436c40c509b97960b345ad509997963c1e1688a049df73bec16482c713f53bee5d482d113e902d616789ce81632d5c53584f916a9000605a800101613aa6031912a9d3f116c5e94e939d2627ec16689e29d330cdc30c4e978a1e)))) (q (q (q (ReplayFast.packedGroup 6 0x173c30a4c5b8c9610cc03d92da97ff316c1618bfea61f2db41af8aee96c72e6c1638b62a60740b44bd8f9ca5b74b6c975cedf20860ffc81552dba5b60fdc2028edaa5b73b8c1fc902ca55b0c9c19e51ad804a08140a1830e872f0e5c8d64b91972213ec2868b8ca3f70cf41779098993332648fd4fc59f8a46e62868fed8a1e29ea7e2ca770a262e727c3c6b510113da67b483f91d7d326664c8249049e3e1a64ccfb504823fb254bc05300a23f1234dc69b152d317604792ac988f0f9c81843e587ca4c4c81683e1206d0f96815903107ca410a622d30318ba32625decbbd160523160f281dd11ad19b67ba849f1ecd0ba6623845f1889008e336866b0cd22314733807f259a46ec3aa833905d2008c60d42e9918a192c19c866d0cd619a473392cd0c8a46ec3aa911f0d620ba4891931685d301fc06f92cd0eba1d3c3ad87550172040c84e82e9023e1a72462c66d01be4b34322864b0c7e042421980b925b623141de8cfc918b19ac88f88c506ea46e49758cfc8cdb4c6c084807d23761d54891866d1a220ce498b466da63636cc89186210c9618fc3368645261e0a1c33380e10eaa04248dd833924aa13a4273844301464c7c62fcc5f0a26143446b531f8b82120c84e531d8b8e39e298dc435086646ec19c931b193b493464e8abf0a0e2b6a98dc6bb25c60bfc26a52db86724b6a98cc76f075d4c5e2749254a62b1dbc33b531387d60fdc81353118236050a987c37522d64c3c1028abca61f0dd4173916aa61b32749268aa497772eec580530b886a041a984c76f0ce94c1e3b7867510d646025dec35f17792eee1af8bbaa2d7451c8b59130a60b1434927530398ba07740eb8a64987b30f41b08365162530f661e835f16814c0613c816d06ee0d623dec6f702c61ef297fc38b04f20b9c8a352fd814a0a7a3dec7bd0e3548e606387b0a46b07740eb8a66a19b0bb41874cbd9b8a43348e74c41a46a48e465e4b1798820d841b28b1698832d1c1af8c40a5cb274c5124a4d80f6190c52651878406427e0ff829e844b115c593405b80b608926d3c13f0349304609f92e4942f151c8c349d39822274c1b18a1698ab15349344c2da13e473a60dd2cb24a930461b0836513a12ff66d38bfd1899300e0ee81d313a52ff61628c0a949b0cd45264a0d943628e41638a0c952f048c245403d807a020a3b4c76b0ed22882547c8b7058e22aa526cc2d1483285428989bc943b19ec96d4a0f948228745074a11949a2842520ca4105920b1462a4a4d951e0b4497f4a4197fa0b446084a119422293250eca1d058e2902547cc5b058a305a50aca8f142a31841628c1a942b28546014a8fa5fa294a4deca97151e26fc16389bca5ff0b245ff4a97954e271c1628a96943f155424684d0942328441638a1ea5fb28545114c9d8a263272609c4f918254bee28884ff181d4be6108826aa5ef0e2409a819ca5871d3c3aa92c2985b30b4321807aa5eb117c22a8ab2985b1d1c87e8c2ca5e70dc416f87d2985b0cd461652f184fe028a970c1ef22fd317e4d5850f11b930ae4d88977058e250a336c3bd0cd92c7658e8c2b06c6317a82dc6bb0e690f7e2f983de8cdb0efc33680dd81c2112a037c0dd00dd324e23c84e698bb07940ec81df14b92b3656683fb080e3ba2566d05b07fa3bc255dcabb09fa144c2848c9295772aec56184ef159930b66168c5d0a264b82616c50f0a1a30b2977cd9724a94bb60f380c30209318e2f983d6985b4bb456f4b1f98c62c7c1b18c2ca5db2aa41638a98a5d701b468852e195b22a941638a94a4ab048492a52cba59e4b2a892c1b72249326655281d3163913c6278924d19314b7e0638108a5b7173c96d52c98e9e1d542dd869d08fe00a2336c5b10cd9317665e8c5d058e3062960c06707b518a6314828897232e7427a8b90a40706d49014c9d8a1e142464e52a9803e050a917c1c106b548862aa8528a2df17fc9545123836e448a84fd09f24fd3bee0a283269d1b005c07391b885d316f42dd82e905ce488401448c58d621d3c3a384350e6919761b982e71d19196e1018201040a48ba03dc07b0672231203dcefb0cba197c32d858f0eaa4b2496f807b24ee2a1c49292d314ff13f45f1407b918a01ec53f807b258214248b752df918a01ec2878a7f94fe0cdc54052c9918a01ec19b8da89d9f3b3c1258f869df701ec4628efb25830cdc4624be78bd61852496c46113f924a600d83da918b24b45458bdd12522a2432f858f118a230c8a0865d0eaa4b4c27d8a84925b144c5ee892917ea197c2c7892d1256450432e875525a62f9a95ac55d0b1145be8b78b52a52706dc27350f1a1e208540208108a2df4ad45e2516b82ea0a22892c1c7021904de06285690212042c6d98137033e00fc9355123838e042a502ca05179543de23b84e6a1eb06d41d84f7d8a8e4b025f8cf7d15164a4c5f84f7da59243d45ec492980f624a4892807b125245aa77dc339169d19b62db866c925301ec77d866f169e0ce44944efb866e24a274bc47b082a14a2494c07b1252144c891492980f63bec87b8747125245b487b8929237643dc3a3892903da0ec403d833505fe0c0497092df1efa45bc74b4f7d8d4604a47be50f780f643dc77dc3351df543de03d83350a2243da974c6210c994b9e0b6837305be0d5a972c56903494b8e3a787470ace1cd2970cae30586) (ReplayFast.packedGroup 6 0x15cc4d0857718fa15d465183c10f32356c227939f957a11dc9cecad12553142464a4d5b8ae215cc4d0857718fa15d46518799038e4df427487550da211246a5c4170b81127e24f8e43096e356a24fc49f1a953a562478e95093e128c954539b8892112c3aa81c709d5352e2518d4aa7334e5c2ba85710aae32b251fc44901ba197c51f84631951482e224844b0e9e482a9cbc5290a561d3c90a40bf82f202fa9cac55513194e4e2ba8571132a15dc63a85731946265c3a78abd08f648829c8cab918f539ee2bb85731cf54b0e9618448a71f28d42318c968e071c0c38385c0a71b197c3ea538b8b96126c3898edaa71339941f08e4ea70b038422751978ae215cc2bb8c7d1962118c52280e1067618545f391969d3b3a7425884b52553393c9488d62a32f17bc227411ba32e3a8c854814309d6046c2f7869d0b81465e009802502853a9e00792a89d4717b436885c09cf732043518c829cd3011c0664e5587d638c2704c77d0b11366e31285c0882715dc2b980950c3e104a149c04105251e662ec87989ad31ddc2c44d2f8ef64d9a206c5770ae61032403c5730aea1a0c235479987ea173c2008e4e881b0244206426784ce0fd472a4267900e099c6b480430f31340e0c3854a8f3315dc2b985710bb210cc8568d2f085e10942478ea31cf6061c048854b0d171034413884684cf1a2c72a804b270a39ec9c4879908023a9c20183e90866340c7348d2f232e02441338e091b3603e401980aea71315dc2b98827081a02442198d2e98e7113c63953878f0216229c2c68b084a3952345c68b100f100c681468b87ee3a9c1f08e6904d2201a16dc68b05b54e0e14892309baf15141b28dd6a2e707948b946cf87421b3c3af537f80da4dfa9c0c60d0c1217029bfc5fb07b54df636a84e881c7198485c80e3056d4dee2d685a50c2d4a5e2e59296a6f30adc43f80e704711a4e34b86930ebd038e071828aa6ef1a3c346875ea6eb097c8a24e978e063a5a9b9c135027645529b8ccad06c230da8b2c0d922c94dbe32c82190d0d4db62e78610a6d71b2c36485c0a6d3194422e8676a2fb07848be53678d9a1bc29b2c1c7089d45f68be8100a6c70b4498c5361814a06729afc6cd09d12ff609d80c903492d964f48b6513de0b145bb4a0d97fa2832210c62508414d762fb875e96c3364c30849e993d20b4416389e493d32d8416489e898c7482415d866b18c54d6e8f5802922aa018415d535996f227c41688ba0a6af080415e53558026006c042535383c246b29a8c1e107594d360f0876f26994d3e0f0934d95ae0eb29a5c037041642ec09553498ca6216a4ffc9ff178a0b445ed49298b6624a29a3c5af25814d162d185ad0c994d0e042805d00c6113a07fc45d01fd4bde1ee80670fa91286823902d09423d5a736c1b90382030c73692f7027649aa9a0c6230c994cfe166865108aa19e299ec0cb03494cee10c8fc0a6731d0c3a686f08b43168402a53378efa42da099c60f025b1dec33f40038266000c09653358bde1852999c5cf0b5a188c87c86129b1f07dc12080511b1d2b965728aef058e2ba2573c36115cd4cc60c3818b1e9945de8bb8f22a43b0df488651d7877a4cc261ecf9d1f320fac7cb4b6b95d22dec1b18b6a97ff0d845a24b1d987a2c72536cbff14d9300e0ed8c02a1ef1b4487b51b78cb246da32ec7050cb944162fd91d68a3315cc28c4cf383fa33ca41dc117107533a62bf8ce8883b487420e4e6388c644120a3c14b028d17d62fa8e62a62f19ec98b53318be6170297fc0110032021a95ec0410429266e95e899b11b94af695e88d709fe265295ec51109ee234a011c63f004502d605a8a82a32f018c04345eb8bd6174c30a4fcd9f9a12ac2568f5884a7094c3eb88108047192c0115087a10e41cc1f79078a10f0fec1f19086a27f4ae489f50a5a5fe447a011d23b0045316e009801b010d008e8cb866b0046316c85291bb0eaa4c5c7c38755193a49548fd92bca65b018c9215197a476008c98b8c5b265e19148cb92bd07964cb2997c0631a214cb603d83e4a32f1d5401193171f0e0cf462d807b05de465c0438d112657010c1f2532987c60fec1fa9086a64f09ec14f53258a0a236a98ac5f30886399a852c061227521260df852c903b1524424881c815b42945ac4009830e04c400480aca2d33b7481242158bb60852605c2bf059a302a89fcf992086090c7e44edd9f26090c7e04ec185e20c9a11ac5f50469305e89f8a6690d721ac98c4bff97fe0afc1668c1696eb1db48b4867696c73b0476e4a6d96c62dd2339ca7914de0b1c53645858eda19cc2c25309a61e2dda971c2f5064d42968528b5097772eec5e3486b90d64c2295ec6bb25c546b68c0886b2629343e04a8d0ea127125c25490929eeb12bc25384951ee92ef65de8bc89f17004c8d64c5b98b60422760cf8b257a3b027dbc5c91f6d4c8e46d899909f226a2990c2c3059a24d298fc31f061d44ee2fa8236a1b343642e585cd205d3f3681784af1e9d3b767d38ee31dba3b0a7d3cfa722763dfa7d3c24f04823f3276ec24f04863b2a76dc6830d513b1676d8ef11d8a090c7664edb9db63e9c1248f829db709041278fe0988f311c815931f1db5311e623931f07c23b72623cc471dbd4c7e1f683f9204d4c6e98d840307ea3b6a98dcedf07fa40aa62dc63f0046316c98bc5eb2627)) (q (ReplayFast.packedGroup 6 0x2af224ac11b091e019c2b787d5089e099c1e883d3092a12e422183bf1a9512e62b985710026268424290fd010512561df85dd215a004c6a54481877e175c6cd411b82364282133d3770d221a340e484e682371e6403382670d221d5496786630cce046c2e044438ba21132133c7550886047a08dc5711572142446b40678236019c91e811b00ce153c4c5811b00ce12543a28a2909721e043a182670aee162c0da81ef0a5e12046368463144d262e08d8067092a1d1451484b90f3242b42a7800d0026162c0db84e913160f6a514c54d01e614c60db858a8a4716bc2d983d108f91256033811b0aee15d424a85230efa2ae463c452380ce48f408d449580ce046c13385770aea125429186a30a62162485b85510372428463d453184ce148c3518067023615dc2ba87772721148e033811b0aee15d425c8c670a9a16242c5878103de31dc2318a288973019c55c811a892b019c08d87472479120625584a7092a39242918e4280cf046c3cc85770aea15c40338c751302260c25c849f0a6228fc1e5855508ea1b5420dc7030902170420d8528947f0fa42018cea8a6315c42bb8067097215d463a811b248231ac2848ab28903120451f44b98ae215dc03389810aea31d44c584b90a6228fe36892d09317046c20087990daa17bc226840319fe0f2c021855501e606fc20e45318ae215dc0338983130215d463a811b0f321c0c2e084b925a21b34643853108364882298c5710aee141c63544b987b60034733811b0f3211d4856848488fb2af4224844f083e071c211d37d0b81019e211811b00ce120423a83c10f3211f424f90ad082a004c55e8448893f0fa41fa8e3088fb046c20a806707a2108c08d848108ea0f043cc847d215a004c55e87030faa0704217852e88fb42c403383d10846138408d847507821e642b8844d07ea121423e87d501c212e43088615093e37ba25cccc50ade32743bd860f0ebe4d54381449f8676284223ec65f04d22f9a033c11b082a11f4033844d0bde307c242447d8aea15c451f406782361054211879907d2100c033920b19d612e41e54067823610542ba8571132a108c200879908fa0f740068067215a4e4c3ea447d8782199c2f783d50faa33fc07283cb008611f2211c11b082a108a242c40307ea3392211c5750ae2108c08d84010f32099c9cc84850a6207043ea865f272632443518e9517f20ce45f3448582364e5c2ba8571084626544cb84010f32099c3a78703089217bc74a8555192111160df81c7151a14c2211c11b023e108c3aa84438e9e110c93784e68847046c21181c72141108e08f811b09ce1d34850815983821114298411f89ca138c0e38755089d046e08d8485023615cc2b8811f1966144c568411f823e15cc2b885750236328c36684e7134215dc63e89a30806056424f898b0846133a4c5c04b083242a224fc5730ae215d408d8ca30aee31f408f86cd09c60f4427381c70f321f5485887470cbe30549b38cb1232e185462c8269058e336a0acc571023615cc1fa8403023e15d465186cd09ce056422684d119ca00fc1348086890b15cc2b8939c823715cc2ba811b090a329c3be9091158e142464744858aea15cc08d8513158d046e367811f08021e64133898b091e12141de8c731cf60f449d18e950c2249d43c0865f036e07ac2c487d509ce105c20c84230e9a3a8c24f8013023531ce99b86cd2525262e4c58c72990347041d54c73823e139c0db90b70f021d1c99b858b038e138c367879904ce156c9cf83d10faa1844569c4230899262e2bb85730e8a1d542c490b70372262c3ea855b18d1262e08f8745216e06dc27283bd0b121b5436686d10d9e1e64133855b1315270e8fa83aa931715cc9cf898b1a951b3e3bb85610b11161e3bb92b4890b15dc2b98485036e06e4274935f0eaa113c6348c810a162ac2242d337216e1d143a3877709d24d949cf411f8d9e1e642bb85730aea4e8c08f855b0b12162c3a3877d0f0206dc0f784850c2217bc9be8c72890b1004226840307d20f2467f91e51cc911362008586823f1b3c9d184010f32099c2b7848521fa49dc8dd81ef0e8e1d2c3be858b023e4e7c245844d0b5e108c308858787ea393a242c6cf04ce15cc24285890efa1e043bb8cb8890b1b3c9d187990aee15cc2b78587216e06ec4e184851562142463444858cbe12124e1c573271e270c2848ad2938715cc2318509138512161e08693089e1f54242848b07a2105c01285c08b0f1b3c2b093a308021e6413385730ade1d1c3a5877d0b0e1e049cf8d5b023e113c3ea8463090e0f4464b86111d394e8e13385730372162c99b90b70f021ddc2ad939f01c232e66ad8463192e32dc3518cb8a73f15dc2b98e7b18d1356e51a8a490d46292a367c3c10f3215dc2b985750ae2328c63e89a11ab60f449cf86cf039a0384522846319622e542b9856f0ae24e94349877b19652e5631985c08d9f15dc2b9857118fa4e7c3ea85751946356c27083d107a626841e084010f32099c2b784170832170423b8697090632540148e9d27464e94659877b0c1e1d7c3678b9507460354613821918294e962b985710aea328c23b850719294e8e2b88573196218542318a4501824e8a74ece9d084612ac72753a38ae215cc4d0909d02114e7e2b985710aea328c4d0857718fa0f043cc939ea74314245684d5b8ae2) (ReplayFast.packedGroup 6 0xc6c2c985910fb609d218dc20b06361f1c2cb87d904e90c6e657820a86174414133c0eb26fd07ae0b781eb0aa606820d8d1410cfd046e7369126817f118c59440678bde0f5a024c04900ce046c05f854f04ce17742c58589036a1df40d881ab8d2212fc35f40bf80ce046c02480bf0e7a15dc2b981af03561ce418584c518d243ec621869f0ac2158c6418b250fda2ac2185c577017e15cc02490fb1886019c34f873d03561ce42c58d450b1207bc59287810eee28ac63f8c8305a20d9474183ae84cf1ddc2a88588836314b43a185888093046c3cc81b1215a0f2c0248109017e15dc2b88a2f0c862f420d8c571017e15dc3cc8983130215d463a857318fa019c26284750792106c20e86d5037e03ca0b9c38323d1046e05f8485089a3aa424f40bf8f3202fc0d8817302361d2c3a3874300ce15bc2b89219082a156439485550faa1afc13381c101c21dfc371831b061632fc2318a508637326c2318a36861715c40d880bf08221d0c033869f0e7a06bc0d587390636049c17d830b1efa0d5c58e431b8ae206c420883bf0635104659e846313b50efe09484011ac50c6e56c84631389099e3bd87750d7d06c655c817382e6104413380bf00ce1a7c39e857303621ce42b8831b1962118c1df8a450f1a2fa218dc7750f0632d418d8c588823019c34f873f0e721004370431b8e8621dc43c87f710de1c5c1ae836506c22cdc61c909725ce0b5418d8c26877f05cc36e80bf00ce19bc393878684cf02fc2b985750f02099c6528463147a038491c8be084cf02fc3bb878102e61b7408d874500ce1e6435f8267093e11341e8861084cf12fc262853109cd05ce0b980bf00ce15cc2b886eb196505ce08d80bf00ce15cc3be87810eee32dc3cc84630d7e29240acc55b023f07bc2c5411b817e047c3be811b02b215d42b98ac70aea15cc2898ca682b302fc08f87810efa019c34885a70b5e1d1c3a284e70c2206dc0e3858b15a61f5208fc11b00ce15cc2b88ad10d6615cc2b892a88237019c34880bf0e8e1d0c20a844902b21f5205fc067017e046c0b9811f0d221a341df8267088a139a133c0670ae615c413343bf80ce047c08d80bf0ae615c420a82678d66325208fc79902e6047c1df8267023602fc2b78571272a10421dfc3c1077e0ef49614411957a148c23e87030b82107c3ea81cd0e0e1d7a08fc26702e6046c05f80670ae615bc2b889a3192a268425d84c5023e0f442268799157a1704208874d0eb21b343198b608823139c0e381c90faa18ac3af426780ce05cc21183d10822046c2b8857304ce268405f8c950d66268c20b86bd0b81108e2b980bf0ae2046c1338c9500ce1acc08d817304ce15cc2b88443082226844d18abd089e071c20b8422888712540334411823615c42b982671342268c0b980670f3210449cd84490d222af2208c11b04ce15cc05f8571192a019c359811b04ce1e642b885731342268c55e857104ce046c2b9817307a226844d180670faa038452284631962175c5ca426782e6046c05f80670ae210549cb920b07821a4423a83d1131a099c90b85d70e05099e033866323ae12e4221417382e602fc08d85710aea32444ca89970ae6328c03384111d2e10542eb8abd242a099a208c5730ae215d465184150ae615c42ba8ca300ce4e5c90584bf0bde1132133c7030b82107c2974173823615d42b880bf192215cc2aa8ca2823716242ad811b017e15cc2ba8ab9191d046e55c8589023642dc2ad81b701de02fc03385730ade4e3c32f856104ce175c51486be82371624033811b098a43f42268d170909046e05f857321fa2ae451a40bf888e289c36e811b091e019c2b985750ae2328c0b980bf08222cd4239868f0d22351a208c5750ae232b4247856f0a8e331c208865f26ee11ce2eb86be882315d42b8857319461cf40d781ab195232b434f841523164e5c61b869106c61afc2ab85dd082102fe08d85750ae205cc65685731946289c36e848f00ce1a7c39e81ab0e7214cc6d187150d021a4444087ff151a2cd420a842f086a02fc61b83630f7a0d1c2568472951b1a3c2b985710aea2a322abd213223505ce2b985710aea046c65180670aae15cc2b8857519461bfc247841502e61a449cb4bf982f21c2c1ab4a8d8ab2328a513c11b088e2fe403385750ae226544cb869f0e7a06ac39c86b70d6a1abc19b8cad157a314c5138a3f8e2e222440b8884944f15d42b88995132e15cc651835d26e22f8c6c1828126d6434a223cab9088d1fb61b287ec888f046c2b985750a122b1a08dc48f023606e40e381cd01c2111c51390b700ce15cc2b78571148a32cc2318cb10cbe4ddc514c6cd00ce139c24580112396197c22684850c1e4d0a513c4470236289c24780670bae07342b780670ae615c40708a4508c632c432f93770dba18fc35f4a27823606e485b47078e9a13840ac44479572123c64e8447082a11241e883bd023607342b7806726ee03a407081c7091e1b343af87070972139c2928437007a1212223c11b038e1d5422384e8892b177424a498b8b5616f435f47ed8a8e483c50b44b98bba42b400985c0892b17449c483f71ca911ce2b985751c6e390c68d811908e61fb4206411b80ce15cc2b8811b092a1d5425c869109ce06dc85b93a089731d549678663091e019c8fc83d309721774856801323ad12e603384b90886))) (q (q (ReplayFast.packedGroup 6 0x2fd2394ca39170e0b2c6264715859e0b445b947079ed6129c7b346e18d9a139a35ecc0b17f60b0c626458f8b1e4ba204ec62701391a3e3478f85048e3eb2347c24d047e3f92331c88d0d1e198a34cc1b905751a3e16082bf1441198e50982cb180118ae3ba867e8c27287c26a44818d22120214ec29d154117963a287550cfd125e24b883a813b2ccc143809d0575165e31382970c99164e0c28f2487bf197c1ef459181be0aea2b7c0e12719158e3138297108115763be90fc8ab344bc03c807714d5155e36c909882ff15743bb858c82bf0a8c05d40fd81a615dc40888150f661e940d9815f02fe03f20c8c16306c606420d4c53f0351154e2a989f305a22dea2a9c2cd059e2892298c0cb034514b62588dda8a471f643e38d1e851f0a3c139449f83a646fa0bbc81310ca4da209ec177027905ce2be91ee827b05cc554813d13922a2c168864315bd04f609e8a6701be4632239c36510b904f6570817315520d942398adb0a8a04f406f887f04da1d9454591ab185a2a7223ec0a51c2105ce0b9801d139105ce570847315b61d9454591d3153a127c427886f02e611f4533449f9516474c2398adb093e05cc533449f83c62b843b285451b8a03e492f417382e62b7c19a82cf14f5125634c82ec88e7148c4e4847315be190c545447385a22aa490e8a8a8183037c15d87b121ca030442a413d827a2aa424a8472827b11cc1ae866115be19ac55b876f093e04f456d852389b22a2a25cc2d108ba46b2239c66115be04f456d847315522a2c26c89c905a212e226cc0df247112e60bb8ae10972299c2398aa91b9e198456f92350ede19ac56b8ab6897319ac55b866115be04f456d8473155205dc5708a8b0ede1d3c3a39301153a0d848b6849f93920b449a744858c8e4292239c13d221a2b6a09ec66115be19ac55b874f0c9e1db422c813d02ee2b8423984850a6615149008a6702de466493684091392034c21e882f10c619da239c13d0b020d742398aa9092b0df45454485827a198456f866b156e11643a3864f16ea07640f28a6722b62aa20bbc64b151504f609e817715c104f63308adf0cd62adc22c807b027a299c6e28857102e213c43781d90eda11f454e91d3245a2aa223ec54504f70d8c93f413d80f6198456f866b156e11642c0874f0e8e35949808aa9153a313c09e83610dee46720bbc66115be008c4e482d1059e2aa419a8a7a827b198456f82d11392037c1668a7b00f62b6c3a7827b10a2089c09e864b15c104f629988df11ba1c3c2a285412402299c561817702de032c0f3813c88e72b6c3358ab70cc22b7c22c864f189e46b213dc26d15b619ac55b866115be11643ad83a311be2374168807b139209e413d864b153a2b849008cbd0a82299c561816f01964bb40f390ae82e707a40b9444f86e2357a226c4a9094e3d62221c0d5199e09146b944218ece059429f8d2481ff034c07f431b8da60b8c19342db86be460c0b18800853b0a74541837d05b6443455f42db8dba493216cc70525b90b5e392875e85a70df40a4429d866e2b0a08cc11905b509d6210843684e316cc2d58610844717147db42218b6616ac309421f84064d5a10dc5631a8906061d187810cc21d7a087c74f06ad02ee3c58222815f03d405740079bda0e7c0dd81c307460e7413a835d000e4a9c6e8844317522e9c1a0835f1c1a2bd4179936105b1001e13a8ded000e0a4414d8dd1088602ec1788e0c817734641ae839f0376070c1d18341060635240ce8185160d001e13a8ded073e0e8c00384430c4e0a5c1468d191af600cc22180d5047e081c3e387cd0f9e1ebc3cf821f1c1a02ec0c0817d0316391c08783a3073e34dc71a83b71d4e0c1c25e8e531c82172c34281190f8a0b6a0c0cd7b00660e8c1cf84431a6e060471a40bb87460e7c2218d371c6a02441db835d01aa07e40dd83a1073a352405d8185022a02ac3c482c504362c3a10fc39f07424ac417a82f31c82394c62b8d48800f37b46bd8275073e0e8c1388dd11a6e189c14b8e35051a34641db8091000e00cc06a823f06ba0e7c0dd83a3073a352405d8185040e2c24583836105a62c3416886411615001e68c80331bda035411f82f31c1a0a7410382210f8e001c3e8821e853b34640198ded01aa08fc10387c70fa2043c16b829d060e1a1472942d781aa08fc019820705ae363c67182d301de4322169c7c90fd21f343cf82d306be02aa14ecd191bda03541cf81cd03760e8c5af82dd000e1794726826919c6041407a8a0884e337b406a8d7b047e0d74136829f014a0b641398e0d06820c1c72985cb0d0a08243e387d9021e342c13842759bda035413a8ce3048a014470e844f0886374417e8d7b005e0bfc18d827284eb37b470e844f088603541d18275053a35446bd823f04d22d2214ec44f0886374406a829d053234646bd844d006608fc71a87eb0fb2361213ace1d08e60bf46f68e1d089e110c6e88dc71c9a35ec42683010f8e1f2c72987d910c209d42cd82ff1a863522239c2fd05fe09ca227c295254d11366a980a51af603540e681bb074637b4221823f1c76042c13480f913c9111e3ae81cd0fa9110e06a82a31ba1108e9988f0903123c6220fc1cf0af206f42bf841d821628ba20dce8709b2015420883e91cc1105e1488214882315f42bf8066877f098452f420f8b96083c76d431b811e) (ReplayFast.packedGroup 6 0x284a41cc337118e144c4a1470b86a606d441c835482f305e43854737840a080c1ba91468e3f1dc4165917c8e3b1c7c39b871c890b0054242411b802a046a130c5f104c244e24c4c35706a618b467c48f38b9a17147ce48df889a3d5246cc6cb0bf90216021808491a7236446983f507c63be2384c0150e0a1c249c048d991a63bcc1f48ef491a70fc420183fd20e5234629e85470a8632d2449c42322a521e67949069030e3d72385c20504061c2c1ad47eb83ae075445547298a8a1c6a331c66316c91c5639487150fd627aa3c5c76f15951e263c4878a8b77031c89145b795ae4d8a2d8c4651c3516a68d481c1112513be3a7873489c30e540b28d3a899b1d3439a44b9804616421b6c36d143512461678e6287830d8c8a543bd8cb2341a1ddc0cb0fb500561de83c109c2005496784e50e8a06dc2c688d8804f194425c401589c216ec2d485b70b62234427788d3132e005493284cd133a142c4c4401589c20eec1e080151a46132a00ac4ef11e616dc2d885a90b76234c2708027077600541e08989028604a47598f6709223d92277c4e111be21e427748df89fa13ec46f48d18b7616a42db85b109ea2922270c4e109ea13844d68a528ce7112451744e189c2156c4d68a45132d138627088d10b7616a42db85b1131e19cc52f8988931f264c28389ad13391386270898e9507100483a4a6f879e46da513c76f058e19e2468c55b09df13f427788d0935b26b446c458588b219442c249ad935a156c53788d0935b19cc2ad8a6f144d236633988d90a1e144c4d648d98ce6236428688de94df1424339850711bd297e28488d294a716ec2d485b70b6229221c9c39326a1292628788d2948b13f446c49939326144c4684a3d848208fc76b418f83ae05940c74a398dea1d9c38c4a29812200cc2e6861f078a36e440d4a278a26264a512c1c50ebd288e2e6925894430d0416e90ab2231287e3218614943705b41a941f783ee00cc04891e08bd3173458d405b8bd2016a509c0c7053d28262998c8a88e3008c8bd432583b601d42384239864a08e24f2c925138f143c76444cd87760f0409f84cc90f30eec1e086b9099520e63a183b08db346d46e246918ef20dbc87a91308ce71b3496744e18a02142446c430b81d620e20b4c169026a06820add0a3243504f633986d902b621e41d18aad21461384348830b0ebe1dec0c0924f260a143c09e430b90f20c2c3168879061647ac1de89c686174344185887e938f17ec91f8e1f051526e657b82cb139d1a46321815a8beb482490d8d9e82b7056c3398ea92436458c19686188a4f486c68882ba82b71b649bf85f50616260c4dc86730db2428c270808900c6432c0438043007e4bfc556937f077a080418585fb2412428c0ad84e70d22135497085f507461f548848527065a1e1a293c75f0a4e0b5a4dcc3bd0ce61b64100830b0bf64824851815b09c2139c348937f0112018c86592e1010e010c01f85f507462ab440489a309aa32724d1c72b0e461d7a4c1c4290fa91a4634889018bae1fa241dc36318591e1619690a28db319cc031921b1a220aec06f80888ce7048404442d78d26122a169c37722b9048609082d70f1a048416b878500c6021c02089830ce6441416991b925721604620845308be0c6e2898ab485af268c090c7850ce647f4339878502420c6c33991051306018c04380410f0a160403d82d707a2160489f845312022f0a18dc673220a260c3c2858100f60b5c19e883b18b60ef460f8e6702b615bc18d86250c761702270c5f70db2307a16bc063010e010c01f90cb073a07b416b87450bee0ec460f84e1060213445f842d783da2ab44e382d70b4626e24e3c1ed0b5a26e68bf8e6685af0b5c8e2864c85af1de416b91068f0b018c043804118b6432c4c18673220a0ef44dc878513ca0f6c2d185af1412271c5098bab1762115495c4a1385864642504c07b175e0afc1618bc7238a2fba4f2c0e125c2042c0f692be8f0b26e403190cb0f0a4b845ab478593722d5c03183db0b5a17dc2d785a30ce601ec62d8983220a2ab41de89c710760e743c2875f221a48ec1b4870d18aa2f724dcc9b91345271e3c081b0937319cc90e8fc50ce648744dc82c305a6426c56c49b98ce6268c90e8c190a262a524d1c063010e010491f90cb0ce644144d18d9f25c249524d1c33d0db2155c8fd82df1b8105d60ba92f0931b0d8493f49838ce617bc8a44901857e4c145d948dd8bee1b3460f48778a4a1c32339c877066e19ca3f6c0f30fd921de03183bd0ef621e433f85ef1d52307c070856f0c4a21da43cc65f265d21de3bd90cb18b6448c08593810dc206ec34b81728ce719cc42bc5cf266919ce03191050aba021c021804114da215c33983f50d1d215e0438041227e19ce287867290ab244448082c7120d213e31086230ebd20ee41d8b4e9083241c45082c512011a6634c83b09077392c400c07b0b211e263c482cf059a26fa3fbc6490c7217023f6c4bb04e91fae1668a1a8fd3447c2e0862710fd12063e28481085213323edc38903491e2e3c58a788fa30c0c17f829e8f9307bc2c5843502151f1621484d48f7b2c7c3de8b1506ca30fa3dec35f17fd1ece5018e9f17dd1e663be91328f17271c1658aa68f1326e453782d114f11cfe3668c928e7b4d6439e82cf059a288a39eca530596318239ccbcb1e0e)) (q (ReplayFast.packedGroup 6 0x2392002c00510cd19460678149040a080c1a9816d03d2148c1b6852f043205e40ff8365123625c429f829f1236033c10084351f960b04298c0c7115514be4a4836511d1148e483836511c507a60a480cf0a5e07a410c852311fd14be102820306a605b41aa86f306da05e40678949129a240c47482bf03ae088629f91c683d30814101835302da05e40a481e90442148e102820306a605b40bc8907121a238c3b381d7111108860a4833f02f20814101835506a605b41008fbb036a05843a180cf044223b447a82bf0ece0ea440a880d101643b48b285231122464a291c5330a6e11662c688f6844308040ff8f8304063eec19f82211fbe10a42178fdb1fae148c88c4331857e075c8e34221840a080c1a981b506aa1d0c0bc85330a8a14fc2c689a083d3033c6d0891b1242239429f81d71afd0526102820303d205244c7833508b20cc449787630a5e0d5437982208a5f11640f4898f125e1d8c19883350292246437b8221819e23fc10c86530736080419b82211256230c30186c524b6370c3fe433183d2263c48b81e9131e081410085571186247c19884ff125511660f48149131e249a1b6c2050402080c1aa83530e9a4a820f4c3350a5e4d540f4864303fe080419b822116c507a62978643221a116406788a11222244c16481e30ca611941b689050ca2238c0f48b750a6614dc486816f0a61194637b83631add0db623280cf040a080c1b6910f1b8a238a03cc07911fd14be88684590a3316f42d585b90b66271a26ec1ff13163e2a22cc8b5121e235c03a89230c860cdc4d5890f0036004c4d4808111ae088410080cf040a180c27f8ed1132a08642ab894e887b006c0ff820100263e4c7e0808104823b621cac9490aae25ba192c5bd040a16ac2dc82010b66155c196899a843f07fc1008b62831f17fc33c886911861e94192415189ba22c2067c18f0ca2033c966845911ce116c4a188b6819f194449f818f02a208141008203259a47ac86882b511421d54327874f116e033c0e0865b06b60cd43b688a31156079445488a70ae2087c1ca838b117621741c4889e872b0e6410282010406413c80089f71fb9087e1ae89ad127505460a8893f031e080410191eb056a1d1c0dc821f120e0ec41be88fe843f19440a8833502ef0ce4466851112ed05463288571031e245410082030ee2087c0a882d1072a45e40bb91eb056a1d5432780cf0cb6284c4a54395831e194410f815105a20e52189c3130656245a1cac205040640541a08ff682a3239c4a1815106c2249c32589b282a3034c0f18201040647ac15a87550c9e1d3c0e081c70cb625443b88395103245cc40a8533106210fc21e83cd081213a42978999134a1b1c0a88518843f063c328821f040a080410191eb21a20ad43a7922f12c5239e48a8201040643444c2421f8ee2245410282d1043e45d48bc817712b205e44bf85390a6e23bc96b898682ef0b440bb421f922a0d7410f89591232461c0528e128ca3239c0c78915130224fc4878943135219442bb82050402080c96691eb056a22d422c87550e9e033c0e0865b06b6253c4b08a13066a25ca509c399040a080410182d10ede078480a8ff71f9227de1a18945868a0c4c18a91169287080410190d0927f063c100820321a224fa4a0c6c1064d24fe0c78915259a24fc4a08459116e116c4c249418b5616cc11e81ff0402185489f493f831e4b3411e88e703fe08041018013135222d4167845922c2438a22cc8e7031e245449f8459116924fe473818f122a119422e8980927b228c2328922927722ac454835f113d116622c88ac92730d8448c45b783c21dbc2db493791ca0d7c48c493591462474493891b11ca24bc3b781e115ae373a10fc20504060d4c1aa81c10e9e087a499c45d12d124c61b09350922b03ac335821e91cf063c8f5820104060ad40dc89f6914b0574610418f831e2452444c1ff04060a7c05281a8831f190c0c747b78f6e203c1d3418f8c96063a41cc20504060de48a346c38dfe1cd20c7c945107224d444488e706ca075c361820503fe48b440a87bb114a0c3c0938931126605e449e853f031d24c641c893506ca075c0b1818d118f02948c348a5928a222447386c312820dc449982ff118e081410088a51262155c196893b09fe250a452c839126a075c916880d0dee203c43783650ede24e438d8839126a0d943b785330a8a14fc0c3893f127a2ae449b85770ca203fc94188a50d8a293c4a14939907224d40eb922d102a1eec1b28163142e24e48a685330a7e24f4267847509fa24ea444c889128926b606591869113265c49986f7107224d41b086c312821dbc10281ff07120c3c09f88c712720774442880f10de1c6c2a0853b127e24f40658dc88d8720e449a864b128a1b0c1b2836111ce265c49946c39282192c4a2869f107224d43b781ff04061b0c4738997071224cc37b87171112205c44281e1114a030c14f46c38c96251434f8839126a1b0c49e89ad13391b0e41c89351282192c4a2869f0ede05e449986f70d861c644d6c889102e48ca361c17912661bdc41c893503ae1dbc1ca85450a8e24fc49c8ab90d7224dc4a185770ca21b0c49886c510b6203491646c3907224d41ca82050402155c49d86c310b62034919499d8a7e28e24cbc20504060ddc50d49938186461a401c48910060d1a4c7c1ff0406) (q (ReplayFast.packedGroup 6 0x10b415181df2039009e0a4891b230e009c1378149123625e4002823d019e0e6c1028203067e05e41aa835306da265c21689710de605844a488ed0ae614fc21a80fd05520a9c19c88cd093e25da07ec20503fe08041018feb1f123ef430f91190fb21f1c10482070b2a4abc7e940278292246c8c381490a6205244bc826f0406461c102817906aa0d4c4cb842d12e21d3c0e088ed0c8610d429f87d512ea24cc82040058292033c00d81ff0406004c002802701fa241c48d8957230e04846d580c311560b040f4824b06823e3412080811da5092e102801b03fe004c7c88081147907a6102820104063ee41a08fbe824305244838409019e0a840ff820103d20b0c1608975115615bc4b482db1f06092c76681211fb210ec7ee42db819e07fc10182a3047e3e3a0f4d1870292241c063843c81fb0b6c4c780cf03d20afc00281490b7a16ac2dc85b3125e246407e87671bd60ea440a880d072a077476442db819e07a415f800502920b6c4978919114603f43b381e126a237ac22042db819e0afc0a49187087a032c6d541e9800a0524067839b054208141008203122623fc48282db0ece263c42088a11f8237ac7f9900f01a2078449882ad0686205440681b32506051418b86c1064e240a0efc3b70dee0d1c8e787170d0a187c3c98c1c835b23144b981df119903f649c891a804f00140a48027035a07a40a4826f029203f48c3842d203906b60d68027000a052448d892f11ca24641b08201019e23fc6d081ff0b5616cc8e4847d8c2a45a20d6c0050292033c0d68da1123624bc47f891912461d9c1b0857103ca45e4220c815101a0e56067839b040a08041018fc11fe6403c10c82ad05560d0c48b928303660cc63608efa85b7244c1b0890484df26b46d541ad804e05240d681e9935a23b20d6c027035a26b447e41ad8292009c07e8005230e032c05280cf11d623dc063889f01a2118466b40fd819e0a8415f8841230e030c4714027800a0524067817d1b5603f4013826f03d206b40b18957120a258416d82bf0a8a203487683310e760ac410c8325128d0cc619880ce83d30524002817d1b5603f4013826f03d22054443839505b7033c3b381d71b9e0afc8c38905121e02948d241e9829200140be8dab01fa009c13787bb03d21ffc4068881072a0b6c6e7439592ae25cc37b87650e5107a63dd8149000a05f46d580fd004e09bc0ff820303d225cc97e8e1083d31eec137820503fe0b6c6e7880f10de07a44b085450bc6049c9308d8c83d31eec16d81e9239d0b6e06782bf230e11f448741e983d2151448781e90a8a151c0eb80cf0c8611044d48219055a4c1c4a78603065a26aa137c0cf040a07fc6d0891b1232248c3b38dcf0dee058c2a28815101e1eec43782db0bc5009e07e8149000a05f46d580cf004e368448d891903ae373c0b18815101a1ffc13791ce85b71c6413bc12724c109be47f80cf1b4208047e080cf0736081410082190556245c2ab891f118601662ba9226804f03f40a4800502fa36ac06782770a42016416d853f04de257c4ab89631572075c15f8653260e256401386031152293c4b242db819e08041018fdf20060a8c811426f819e0814100853f04de25d44b88763157225a406c82db10d2218c41890ed09be282c1ca44df9bb2033a16dc0cf05424c84329867526d2180c4558a4f12ed09be29f854702c6033c0eb82bf1b9e205440688130ffe21948e78441055a0b6c1378ab9134911060ff82011f063f6c212897b1fad0b6e4188767019e08141008219055a0aac1378951130a155c2bb8c310882266426f928284df033c15f876703fe080476e867480b3033c1508895120e241448888550ece075c6e786f702c6194c16d81e9102a2034407826f0a7e20c487687ff10de24341a38ab9121215dc06c8c31088245949838717250601642e185e68a4307fc1018435053d09de0a4817d1b56033c13b8957120a0afc6e7881510161484291887d0a9e257a290c7810a8e42444ad42778f02052413b8651118e14842a3909112d5148648385210a4519460a4852f83a62332291c1ff04023f7c7d2927b04824d54777452182c606443da883d2326153c4b842778292033c150876703ae09dc15f8841230e49ec0528a0884ef1e040f485330b1107a66e7880f10de1d9c4c640fd829200140be8dab01fa244c067814912f20afc8118429203903f60a4897903ae244c06782bf040a080429981e912aa155c07e89af0a72269c290898708a609da290c533003616cc20a83dd241503f60a4897901fa261c1d08913040a006c0ff85ab040216cc009858b036e07bc19380810e9a33a476240fd840a08042ab899f03ae244c06782bf0736162c0f788bb11c2374c03a814d01f909de06791ed1066205c1d341e9829225e448980cf057e080499d40058292033c102820302f20d541a986f30e8605840da816d03d225e448989a711fa0afc0eb800504ee148429985390b1a26ba13bc845102e435c98c89af24ea26ca002c1e912260db44aa833f019e08640a48979057e08140ff8201040600147e041e9840a080c1a9816d06da0cfc0a480cf03fe08040f485230a5e086432888ed057e196c36380059efe3ee47df91190c3e025413b87df0fb23d0c3f887c7060e00147e746c7819e0afc10c8201085a3f1a32dc20504060d4c0b68651213e) (ReplayFast.packedGroup 6 0x12266d080ce88fb01246aa4459809237ea220c0491c7910f60248cf4877b012474543ab80923a121d4c0491bb90e660248d88872b0124693436d809239ba1a4c0491cfd0d160248e8e865f005415080cf22a90c761cc91bc801300c400441fd8b7a4b220a3c1fd028d0c5e0198c5c85b7074c50b42778b5e4b4a0f5c4af2125077e1bf800482ef0c04002402186fe246a002c2db04ee05dc01080cf073616f42d585b90b66077c0f5834513260d24002891b124e245c329832f0ede0c5c491857122f22034936816f12421be442d86c506390c5e18b81de800b00842b5800486930cac1a2c1df0042264c0f58177019e07fc2d582010b66368423e88fe83d707ac0efc021000a0e1c0ef426f819e09bc16282c912e909be54780ce83bf09bc0bb81df04ee033c1cd82050402080c45189271236034432982c903c21dbc8c08ff31f8237ac4068343068a1e544a2885b028a250448b4177804205dc062817700420014198c56b1b6649b2197c021000a033c163838712350c7619c8bd2855303843ea414d840a08040a5814d1206155c48542718c86246a0bbc0050c7e05da0f4c2050402155c4ca814d11ad05de0108005070e05da0d6c01b03fe080400981e882ef008400280cf054215940bb8a110cc60ce44de8511185505de1548021000a1594138801b03fe080400981ad12e605dc48381e981022d8a0d6c021000a15941028203228e033c0ff820103d209ac19c832b00e206b498c8811102a1fe43d2831d065e0cc44b088b511ae186c1a084888663033c288889d08ca210a197c021000a033c5ea884311710c7646489530a22253a0f4c021000a15940f48325063907a61028203000a451c06781e912c222a448280d1212907a63b780cf03d2086448788a111fe07948c380a50b610c7606781ff0402253c453890301a211947d3871e855300840028565040a080c8a380cf12c60aa448881e904320c944a842a99352236c19c8511136109c60108205000a033c15081ff0bfe09c435a830f027e0ce419686630aca06b418e82a912e622ac48387e512910c764d4932513210aa6067865310d50086010826f11c9008613782a91146008418bd1bb00090aa6010910d05520b6e31f8004855b259427d895c8553033c15682c505520b6c3298463234d0b6e00282ab8c96249a154c2a905560d7c156c26f12350aae1028203000a451c154895704de24da154d10d0041076687782b0835f255c0b188ec804309bc0108205040600148a380cf040206bc48c88e51246058c0ec82db03be3f041a282ad05560c5c48b82a91236441c197843d11fd0c5e06782ab055a15c41cd8219128a23fc3b8802485b708141018005228e24dc48d83370587230c288892a855315c4067839b040a08043b89179102a20340d9833110b506be0678005035e228c883891b058e0a9e31f8926835f033c07782c51a66009619a891a804300140678021002606bc883826f019a009419a8d32804b239400280250406004c7f98f13031606147fc8f470ace050a0d7c2a7040a080c0029147019e09bc48d8da1035d0a9e13b8005019e080c153892312e623dc1af8ff30c820b1c4d442a78552263c13b8571040a080c0029147019e0e6c100891b11ca24dc0f2877102c63eec7fe8ff3054e0c4c0d9881507550aa61028203000a451c067826f1236228c49b82c51fe509de1028203000a451c48c826f8c9600120f5d107000906be49b8ff2832723b42a28972831b064c2a2818c832723d429b88f6831b14fc4d04161901a43b440a839b01a207843438149863206ca07fc76726a2373c44f40fd805e363a013c0cf07360cac19c8917118624ac3629111055a216a002c027000a16f42d585b90b663b2419c85131255009e00280270406461c0a480cf07360814195833901fa03fc3b38365032626b46d588bd11f623a40bc835506a6052c362842d11ea1bcc3a78161038215cc1de87d511dd03f607e80ff91c2144c4da40fda30e1d9c07e8193110a203c07f886f0e2e063438d40ff840a080c37986f50dee0d5447588cb12ca03fc4af81eb0a2225820c6c533230e03f40c98885101a1ffc0ff80cf0736081434f8711061e06342b98537035e03fc0b389ad069222f447d88e9029644441558794835f0814101835506a6265c3a181b508b1064e0f081dd113a030c45e418d81fa06344d688fa831b1a7c2999187135a22f426e88f509fe23c423a8433099503fe47588cb12ca04fc285895a81fb1d9c0ff8203230e0294067839b040a075c9198889102a203440787bb10de03f42a280ff0e2e1a7c1878127031a06bc0b0816306a6251c4b286430d8a4d244b140ff814a081410186f30dee0d544b0895f018e190c55c88a912c603fc4ac40fd840a07fc0c982770e39009e002814912f2246c01380fd12ae05e44cb897111da0ce4466897703a61d8444440fd829225e407e876104970ce44bb40fd829225e407e8971135a23b4297888881fb03f40a4821d8656252207ec33901f9077e06782050402080c7fe900f05463f4207ec14912ee05248c388cd01fa076c0e988ab018623b207ec149230e14c40a58515029225e406780d101fa26b4067839b11da058c0d981218092389a07ec6c50ec21bdc0ff9187019e08140fa87fb100a221c18e8717043a1a7c35186a1061e25ac09f88ed239e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16c16480d90ca600141ae817926a623b20bcc005071206340a8805b000a0d740bc891c831b03640c680050706016c00d8013010619bc2d585b3031e18540d688fe831f07fc2d582010b6609ac19d8610831b00141be88e482a30364155889e81b3033c02d866f0ca605440c688ad1152228c0c788bb0ec6077c1378163019e03642bb800506ba081410087eb11560eb440a880d186243b4941814505621b0418c8327114d063e32588a2831b09c402d8151031a033c06882c90ca624bc3b182c311fe4d540c7821e858705f46db800484e3016c0c6827112362fcc4914271800a0d742d8891c831b00141c5818c8497033c1648653000a0d749a9418d800a0df40ea80cf01a2016c0a8817d0ca605844ab897912d206bc3b1818d0922241a0c6c7630dee07544668577019e0344329832b12920c741254161800a016c1ae80cf0592194c9a9415180b600141ae815102c206341b5883912f216c44c3418d80b605440b0800506ba2474497836f02f316c448d4161800a22ec1bc88a282a300140a8837111450546387805b0586033c164817d0cde00141b4893480b700140b0827100b605441bb837f02f20dc44b04179800a06340bc837d000a0dc44ab4179800a0d7406782c522ea151429c81790c82259a0bcc1791072269a0c6c00506ba033c47586c902f20dac47e88ed031a14b21bfc37702a2016c0b0837f124623941c7800506ba033c29c891b0a5b0b148ba437f82a20dfa1c7c91902f224821bfc00506d224621bbc1511152228c161c371000905460a8864304e10abe1be800483bf0e9433a415182c2054424f88a3019e0b14491891b06760b0a0a8c05b02c2228c0a8892323b223920a8c1611246054448e800506ba033c44e891a82a3196c002405b800a0dfc0ef827102c200141ae80cf00b622b445a88ab0aee19643b8917922ea20544068533106247b48db8409055e22ec2a08537115e22cc0b781790a5622a423a815125050abe002838f1145016e002805b055e0ddc4d7838f12450dde0028377130e0e3c48e4377819e00141ae889c855f00144bc838f1235016e102820106ee14b402d89490aae13d44b7405b800a0d740678205040245e48ba8815101a14dc3d2883121da210c02d894b0aae233c27c897c80b701c406781ff040247b48db82af22ca3074416879721c6016a296c00506ba033c102820112e626044a787670aae4d444ca8815106229ba1bbc00506ba033c444897313021d9c2bb865926a2205440687a521da210c2968071121e1b144b0837712451b160ff820125061b144d5860f04d52226067800506ba22248bc88150f4a20c4421888d0a1e233a444c8890009077e00280cf03be0aac16288898712246a199c2050402155c199896f09ee25da155c0050712228a138c161000a09c447c82ab04de0e0c49342ab800a0aac1bf8974855726a44c282ab136600141ae80cf22f245d440a85330a8214dc4188991134a47b40b784090a5611d499142ab800a0e3c4934271819e22dc0b089a9130a00141ae8271055626cc4448975113b45e440a87a51062210c446c3f1236d22260028385124d0aae002835d0a8a45d44584271911a00120b0c005111209c44c282ab02c22236446826e82c326cc47c8005113a26940bc89630dee058c0b088b1911a25d20b0c8b711f2075406786590aee00141ae839b040a08043b380ff102a2034618885b028a1b040b0832712a1227645b88f903aa00141ae86f50a7e22748e38974913b0014446c37d124d0aae15582718c7e09c2420c88d10820afc455414d829a2302433c8a1019e127c15f867484e309c4244c643114509c643380cf09120b141384489911212244338643000a0e440bc80cf01a2081410084591f92405449088e5125e246c18981d509c1225608a8d908913219c3218488911b033c15082c1108112269aa848903fe080487188fe90cf00141be8337066a4d54433821f11fd222600283892392249a443c8b708ae2612442c5cf0c9901ae0358d088c5f028431782888b43085c89a85f10b4122060748028907f05948af883f246521f688290b126fd21ae031808490cf16cc2d5861690bb15342c681b701e51fa62f9935c802b00543f44855802a24023fbc0150fed20f600a921e8e0700543814819802a3a8a0d8c01503611ff600a935a8ff700549b547f9802a4dca3f8c01527011f9600a8abc826f005409b47df802a34e23ecc01516611ed600a8e2c8f270054935427d802a09f23b2c015223d1d8600a9204816f005405b473b802a430237ec0150df9054e00a81528e3f0054854471d802a4272014c0150051170600a85c08e3336cc05147178d2e1494246460383fe08043018b628e23143449146c9800a20e41c788ea8d8f00dc351c685252d19d6002837d1155196e1c0892e80b300141ae80cf07360814100838b07120df44aa896711fa22ec60189790aae058c06883a7133e016440a4651800a187c1c588e08c3f16f42d585b90b663b2230dc1150d0a33ca301c23d18b5179e3a7867e8bc7070c51241ad847a06b22dbc2d10b6d16c6168934c8aeb0d944ce45678ca6289a298c0e1130514be1bc91dc88430d94210452d85824dba291c88d13d109de36482768a431df484844439956110a26fc03310cd13762e4852c8447173411141818af2060224fcd33019d) (ReplayFast.packedGroup 6 0x4c010837d06e20e244b3889912ae23ac6e7880d21da01244a3821902ee0bfc7df8f7f0d0e3f3c7a185cb0cae195430d4049840a08042ab832d05590086009800b019e009c16080d1004a016c21c800506ba08141018897125e24641c7837306d215cc47281191236108429f81650ece03fc27080a701520e4c40a880f101621bc8ca915f0aea224425186831fe2051c6b340138016009c11e805700f2033c00580270582004c11e801b0402008410c80588043008402b817d000a009419f83910652245a010c0570092008447240498016009c02b804900ea187a024c00b019e009c160823d00360804009804900b3020476540498016033c01382c1047a006c0ff801300b2002c067802703c2015c160823d000a0d74102801b0406004c1d3881501023b4c76b83430091015e005823d0b5616cc50f8602804f0094005823d000a0d744338027117500963258025000a0e344724025800a0e2c1c087370fd600940b18918804b00141c588a30e1e00141c580570026002c11e849f003607fc012861f00ea01660408ec2804b00141c5870f004a203487680cf00921a1c32982a68093033c06887a50736081410082190482187c48b81010aae0124913891e80af002c40a88a3004b00141ae80251ba61942005c0050016015c45d838b1145015e02b800500b20e34472814d0016015c002805907020e34012811902260d740998815074d04ce39b891902c600141c0838d0232033c068805b06ba0e6c3d28133124e194c3b79183101a204c87687ff10ca0ac40a28049127a06cc55c831321aa24820a2c0cf0ca603440ff82010cf245bc08041338cbe1b3c315860f0e2224aa08cc1e103aa23b202cc057001624ba02bc00b0226033c068814d00b600141ae839b07120dc41c5805712ce23f40f08163023226cc32f8459026626d43b59351102a06cc02c814b11c10166002837100b2194208cc16303c2033c068800506ba0e6c10282010ca61dbc8c18815101a43b43ff8687221604644d3857321aa1be40d9894510b605144a0895482332ae44d7846502a1044e06782c5004a015e002837d071625e2012c0050cb6246a005c14d019e002c08982c5004a015c0024021800a0e24010800482270014451805786fa190c137400b800a0d740058027891222dc3b188a30cea0e241b8889f01fe22a4407886f0dee016c002835d0e5209ec45a853f157222ca005c0270c86077c013805b000a0d741c48371001625d447c896303c21d9c1d686f7101e21bc02b89a515721ca44d440578dee0882005c005004e016c0ef8371071210e41ae80cf001623ac4ab91831bae20544068961101643b455c910b12be22448ca400b8ec6033c3298005004e016c0a681df06e20e24068843906ba0e6c10282010dee058400581e123022054406881721da1a1c02b88f50ae6059c0d9885b02920514360832711d1015e0678653000a0d740f09181101a43b43438817102a1bdc3b180d102c6015c22c80cf0736081410081b310b605240a286c1064e253202bc00506ba4604407886f0dee1d8c29f871a80171d8c06780d1000a0d741cd820503fe07d4100889b11da06bc4b881d50ae614fc0bc87bb101606cc0c883c1232a457c08980a70152063441687f50f9e002c1038057029e04647c0418d9a1e30b20bcc6f70ec6033c329839b0fce201442f8687068e0c5410e41618ec6033c329800500b60e241ae8ab902c206343f38805102a442c343918102f225ca0c6c00500b60e2455c8161019e194c068835d10a6063c8c0818d03b1063e4b9819322050636002805b07122ae40b086f70ec6033c32980d106ba0e6c8c08817031a23dc0b1818f009206cc0a481e9129d063e02d8ab9031d063640988650ec6194c232818c83bf0abc013c14d066a009c0ef85bd0b5616e42d985191249077e02d800506ba472455c891b11ca24840f081ad8a7e35fa013c14d019e116402d800506ba16f42d585b90b66249c48d86530ec607848c0881310ca009c49e8925031b063433c4027819e00141ae81e123022034876910b0ec62ae449086f5004d05e62b880cf01a20e6c002838906fa0dc44768957035e0ccc1a389451291053647f88a1000a0dc4482838911c60e2c489837d035a241c6e7880d02c61fac06780d1073605e4024814d0f2905e6002838911c60e2c489837d035a241c6e7881510a61fac02d8dc5121e2ae40bc890c835b033c1508840829305243a0418f935222d4125897282c3078c0ea88f682a3054406740d98a7e20fa02dc16101b2221c02d416182c2016c22b8643123905e629f800506ba35fa0b0c8a301b2190c45b40d980b6118c22a88ac80b700141ae80cf00b603640c782c9035a05e40b041ad83c60344164876d0ca620cc41787a710c60404203867882c3063c02d816101b2033c3b681ad10d248aa0d6c0cf000a06b44c38969070a24720d6c1e301a20b243d281ad0201063e0b080051176063c1c088aa831f0364067805b0ca600141ae81de82c3016c06c80cf0ca600141ae8161031e077e16381e52359063e33a88a282c303640f1805b0eda033c0b080d10592194c33b88690f4a04044188b750a8a063c0d6c3f110d9063e00288ef12d20e0c48e418d8592078c06888150f4a101c0804179a2f2054640a88130f4a219442184070acd03660c680cf02a2)) (q (ReplayFast.packedGroup 6 0xfd402a4081a40e431a02ac00907c604cc05480548013002420d842f0012106c21a8081083e38fa040c1471c7238fc0598d1d01022ab4719843b039e15e40de857f021637c407c8a2d0c8624b20a3c0090852106a0a2c5af0b4e1852040c145010201542008cf6810310440408cec828b101c1f8840300aa04ce2088e5c825f0b642e04119876e07e404a815e8077175c01d411381ee2d32082cd9f0bf9033e4e289c109ee2722059c009086a106a04dc827106a0ee2004c0cf0a6615f42bf8009042e44f4059809b00aa3974082840319a904164e5810509aa17443769374820b09741e48dd4816702cc0048749019e1ae43ab86f1065a098404040cd8be21852004c0a900aa002437680b38af215f492a40a988020fbc2038b2c8077189c39882950c990026004803b07c60fa471f40a780664a5a01dc03b001202061f883e919ed00ee0408433039e06f40858d1680130204054803b082210cc7358d811b5e39742c180b30822397469080330b96082c3e687cb0f5e1e7c4308009155e397c9c582ff1c41002669080cf091e14cc2bc81bd038a15fc6a7819f030e0894004403b8152029c6c08daf1cd6172c71980cf091e4a6c41187cf007630d4059c23f1be9029e2088080812732b42878ace810302a402a80810622033c29980cd014e04140898247016635f46868093024e220c2698e7d1af102ce08c80b31a39046602a80cf091e4a6c41187cf109a2c62089c055019e123c089410581520c4405380550102033c2478df7020a044e6ba8df104862c6a082c31100aa02a405385790afe041466640a78866029a082ca2f0ce20412053c0550102033c247857d0af6044c6ba8d150486024c0c3840b022a045c0538de6822737dc02a8081048e044c05981cf0af206f42bf841d1b15044e0e78579037a15fc20e8d2881670154067848f012600cc0c3884d0f9a102c3cf80b2819b01540408e0b1b3a09340668e57086634c40498187169a03e47484105818e031462840cd849a033c2478b1a8153073c0de811304ca098c188830305f207e41828145023202a4082805505f20c0c29981c5037a067c3a8874907fe04cc17e87348153044c13282f904c60c1418181450606033c29984d30eb6073c3a481bd021a19fc06682fd01510336023857d037a07142bd85db05360bf432681a10b6a033400f848c82330c0c067853309a639f402a812f05f2123c3ad87491a0a339c66f85c30766046444186851036207c665885910c2187435485db053633220a2cdf7028a073c2bc81bd0afe04345178cf6828b10cc29981cf0af215f40de81c50afe067c0828a2f1a5237f40c380f513ae13d44ed41338af215ec6f88d1d030e03d44f089d90a6e276a089c3050225046e300860515e104662e280390789044e3a4853302320c0c08980cf03961d5c26786f11cfa4ab208cc113019e14cc3ad81cf0af206f42bf8303060a135400984330216190c15d8663145e37f2089c749037a0bf41d841018dda1862067c101019e15e42be86b509e103fe0c58afe819f033c08980ff0e65044e2bc857b11a2044c29a853b1681044e2bd857911a22cec2a08b368203033c2bc857b0202044c08d81190266051446885430c7e32c20a2c5790af6114c59b41338a6a14ec29e8b410c7e2cf208cc1190a7a15e42bd857f164a150c63e411b8202044c2bc857b0afe046c29e854308aa31f208dc1010226033c22a81198af215ec2bf8b270a6a2c92089c4a71d21040606780ff0e66192c57d80cf01fe1ccc325857b020214e45eb4101819e03fc39985790c962f6207fc0cf0af215ec07f8d87165d03fe2bc857b0a8a14fc64a40d1904e3072067c0d10602033a068c0cf05fa0bbc07f8533038a06f4068819f01921d243ab86dd0de2044c69a8d6b0b96129c08086a710e2208494d929f1a99044e3a487570de21b740be84a9022604646ce803702621eb440f811b081e395a08dc7490eae1bc429981c5037a03440cf80c9253d046608984a90a6607140de80d1033e05f408081190262429c01c803719a24a246be41198f5a1ebc40f8871218e1a9c2e58cfa822715f42bd8111090e146a080c6810d061a148948e1481ff15e42be84f081a30bfc067c533037a07142bd81a30196033c06880ff17be14dc5eb40ff8a8214d45f640d1838a14cc0de81a3019603442bc857d0af62f8c5f4846917b103460688533037a07140d08dbd1d0103460678533037a07140d08dbd24da15e406880ff1c5204640808113193d04662bc857b196a044e38983071d3504062bc857f0a76322422b8a5081ff0714299926d019e03442bc857d0af615fc07f8c7d18de31d207fc0cf038a14cc93680d10af203fc22b8a3681ff034407f85790af615fc29d8d4081ff15e42be857b195a32d42348c9e81a315fc06885350a6e31c422d8a3a81a315ec2bf80d108b633c2068ca350a82292a067c533037a07140d08dbd0346032c93685790afe10b431f8433145e15ec7388e3f1d02145c24c8bd681531d443a4905a814f36c470040818b86171c6ce40799536296c1b08a5c80eb18cc31d85c080b715ec01187730dfe1d7c02cc6350c8a1fea02bc00f21bd012635b86af0b81009e1c4811a804b00945488511181900962818505153100868828d968027099488a400b8016033c01382c1004a001410281ff0402) (ReplayFast.packedGroup 6 0x2a414e8c4909f2312a054c0a90a0a13cc629436b895a12bc254908086bb06cc1ed434b86ea158c08443478dae1b4c2e040cf9486033a1a1c6e50dd6051a19fc09d056d0cee31385c0829f18d40a743338696027c599431d8e4a1cb40a342ab85560c7477583e11dd10c761f683f920ad0c668a2832d229d0a2e33287650cba0a2a18ac02325d10c4e0dd81cd02190c461898f2885d30ba477883111dd90ba6174906107da41aa174c31105d10c4e83490631eba07fc833431187d6101477542f98b7e0662175d06b1dda0ba61f9905e83331f540cc42d783721f0a162c2c51e510b361da83b720b90b1607c80f51dd90b0e2ed846e847317e411c42c181f63c520a7c14f0c990afe00c87fc83334dfc67e41978332065c09b42b1837205a2157c4270fa90ab617585c08557417c77683e720b1053e3fd814e854f1c9c0c642a184ba4682138c04323c909560f6810a84a743243dc424780ba4aaa0e7c2ad055505269a2861080eb182c03a41278e0614a2068c05f0b76020a058ca1509f6283a00dc3bf01624a242478ea904d2490c00d805d00be094c0e781491a2e03bc063813324721a24068842f084a4c5c321864b14da03fc0938093043341a48318f290a1e081a093cea904d20efc921805d04a6345c077814924721a2406893170c8603fc325835d0532086207fc24703a103462e983bf04d2490c02f8d1700ba052434482a72512006c09980c701de3aa40e780190162049c247842f084a190c26786190c2a16bc2469189065a0bb406882fd112603fc80a8f1f043b045401840ffa4720872068c42f084a3aa4134924300be073c00c85d3077e345c02e81490d120a9c94480b1024e133c32186150b5e12348c48619002e094c00d81330c960cb41768639051a145436e9239188a123c2ff8071061e09c41ae82a105d20e9c40887d704aa03fc36388751fe2404c06887c6829309a40a48088855b24b422b8bd0855727f450041498ba60efc134924300be0174219810b03da0a9c0dd87b12512006c75481cf003202c42178148854f1bb430b833d0bda4b8a0a4c5d3024e133c92a86e70dde0a9c30a86330b821a5c0a442a78b5e18240b3848d0dfe4d02150c0ef018e1ec4321931703a10a262e58dde816309a4058427b81721c72137c0f900662d2c0f242258a4228ba110c71f09c90796019882a81ff0fa481c40b1811210cc921805d00c2094c0f280ff1d52017c0e787b1021607b492a92890d721b740dd8d51003604cc24780b1169e09bc260827a81631ae424785d3016201ec13784c105e61f7a058c77b0c661fc434085d30ff6182436e8205029e08841c88225054202c41f48fa0816300cc14480b085430fa480d4289847e4a5c7f141e5a48603fc02e806104a61a2491c81e50512190c1234289818e490c02e923925123aa402f81cf01fe123c13784c90982495436e827b87d23c7481990390d06029c1818f9684df0fa47a841e5a4863aa402f81cf2486017491c81e501ff490c02e806104a6017c00d80171d52010c04480ff1ea63d1413d8f41047e09bc7b68b5516924d7c151937b05123d22137cf6d247209bc9af824a84f74a240998043222a48e413786b91ee610bc0638f0b1ea63dbc325829105323d247ae82a30e26062c586426f8ba6185c2f68c1a81ff0c0c94484c7023e3aa4921805f039e006c09984c109920174030825324aa1b9c377833705fe0bcc13782710c962d3c80f9289098240fc2639041086610946d9852b207603fc78f42719d52490c02f81cf24aa0cdc10c8093812613f427a8a6515ba0d94552409384e209ec1b2809284f72a8c2878c5284e31f04530426f9d52490c02f81cf24aa006c2e987df040a18fc110821884a742e42f582ba8497092c5c6850f14e9092e27a82528433092c754924300be073c10c4253879e2dfa10cd24300c23aa410c84fd09ea2acc53b83cf1f5e40c210cd24324aa018402e85ff00e2094c5648b8d166a32b463a81d3066e314c3b392331026219499f8ca92172303c15f8219065a3092129c50f14c22b3c2a29173066e2a8a125d2432512006c0998088848f0ba453682bf059a114c6034241830a00c601887e3000108961f48f2684432c7428784f500f22b3a10ed25d043a087e22a8b26843b2b6427e8ca8843308643b38253075d081e048818700621e72102c39f0e12051a0ffc117030e00c404d87a9026103fe28b80fe83eb05c401441d98ba607a402181d883d3197c5f341cfa6fa4d7c0e741e583ca114c53884fd16f9079653b80af89fa2e32015c02b015d078e2c58589036e49e20f0c3e5265e4b6a0efc42d0add07669c2934283a3074422f845513da4e145bf41d1973627bc2299385170100562ec8014839f174c30b406980d2019409b41cb8396073c7bb84b11ec9073e24c849b1ed5072e3368f7a838b1c041b78734837b1acc42a406b8eaa17dc15483da8013002403541b380121fa20d7c009109d068600482d6833f00244d14193801212520c8c00916c1063e0048692831b00249bb417980124cca0bbc0091a01059e0048d9282c700243b04161801244820afc0091b49054600490f8829f002437e414d80121b8a0a4c0092189051e004875e826f00240e8413383ce04da059c1d706be270c8a640a9954a13b455140558012080439087270c6a44d42e040098012))) (q (q (ReplayFast.packedGroup 6 0x4bc6e041d180ae123c04480ef00421b7486c8277006a40bc7ca8f1b09be00cc3e686a30f3e40440f282f30f8a40a201ac97b1e1e3e7c01a83c51046207c3d0886100024a340c28f9105e63cf202bc48f04c2008404480ef25fe316c02486dd05de0bfc14a80810ade4cb4021842501a21e4c9af87b103b21b7404480ef010215bc9968c3d00ae03742bd9171057207441259030857330f489f824307d240da040c97b1e1e3e7c7c68f3d006a02046b6426180420cb46ea90a304c24caa0f5c1eb1eea3d8213ac77307a5057e3a7869c8247080c09192b104fe00a20a7c9d31465016e22688df095e412a02bcf431f9e1b1c7df4049804201242bd85cf266a07640448c5b247e2f9c30a8cd3270a1b2c9a2819f00b609d2024c02102be0224010855d00420cb40448cd318b615ec024802300ae0ae42ec932d11b2053a15ccf8711ba0f92024c0210112448c6698c5b0af64d1402482b9265a0b969af852a80931bac02442df9e363e547fa8161062d0ae6010857b268a022489192ff18b645c41f2806311ba399c1ee808705521054273803f0c4a1204245829d8b4e19320afc07b0af60cb419b8e4b169e164489c934500af1dcc89c85fb250a057c91b87010dfe1c8c2f0843704ea16fc0de805682c30ae4816402180420a7404481ed073a36cc0b08292853b15ec30c802106520b9409e829d0042022400e928506fa44043a287470bfa00140f68db30216036c1928dc0853b0b942bd8021011204f400e8329250a07b4077839d1b660584043804305be222c14e8b5314d6142c5ad42df80f60b7c14e81d08237046c5a1860715dd0b9601084a306fa02248808743003a07b40028db30216036c6e0835705ea0bcc1728793008613c67e6930307f6100481544a38042022491d857b268a07b41ce8db32246058446a8e672656021a192c2d90fed0b8e3b282ba85bf44fc90642b99f86090c7ca41bda50e018494280df057100860de833d011207bc3d8858b01be156c2a78abb217e1a6c01041f7822a07da0dec32524a20cf416f830505ea0c1c14f864b24aa175c00290bf0aae00840de92c485bf0cf42be8325000a494431c8649068e0b7c01f84a285bf0014324833d0c720d1c2bd864b0f0e0b7c02084a285bf00141d0830f05be0c8417182e10b8213c49be81b3193a470c3864325864a49422bed32d25dd0c9692a833d064a192431c834705de0a546cb91fb0042459c9bf4487a2d2121a2bdc1df01110ebe0ef807b075d00561db8014840b1dec10240558c8a015228ac0db0e310c560ef831480eb145403a44858e6e12122bcd1eb107909f61db827c8aeb0edc39d45438e0a150a0ecc1d900350b0e14882c2838b1de40e24333852a0cca0aac1550e7d14560ef800a876f4b3400541f9842e145205dc1f901750a0662f8c1a83ef0edc0fb41798c4205e20ded31f056608bc0de40ed81da04da0b8c17105011066252841886d70dac383441989561062278c61309e115be81790111f2a1b1c7a7424da03e3e8c126906a893b00a43c9871886ff12741bf907e8acf3bbc811825120dd0d660c784e68503001414083588947021c03184a287c3159c5b5836506be2dc214ec29d227e093411f868f07c23fa22b3caf315ce2ba22a1c2e706a915063b38c808a5b1d9c51f42ad94ca13f459a428185020ab41ab43c187820c3a28dc71f09cd0de65df837920fa072a0efc64303bd124624884d489a74ac418744c9852a0a4418743e7a2563aa48d7417382e6051a0efc3e703be29ac93b915887cf0ce428d43d38ff60f9c390814687731324269423780d208da13bcf9312f640620efc1df0a3505be0b783b883bf49dc29580b50d7234bc304860d047a18cc0ef827713c9077e2b78dbb03be0f4c21281090f8a0504043452b8a5614b454340b5816a14042848a868a770d8c5dc453586be2f02296c52b14fd04ee09a813b00510ee60e185e302da0ee2295c4f50a1e2a1228dd27724a1146628c84998806126228cceed07e2417a1f1d05f07c641620a1c03f25fe050a28ac0d50b410f5e642910524ce0f5a010c0210aad07fe9b384bf0dc106fe24e81fe814706fc051815280931b94024450383c219fa279c4f3209113e65c98a7d09f22e7a279cee107e640d2276d08726520fa454144e18daa17f20f0c65f03c1136e3fd820489a740c41f1902a89930fd41f49026896f3d2c80684b52015128e91f8c1a893f168c2d786be89330fa477544958c5a0a1a248c71709a1123603c8a688913001c66c83ff1c090fae81283eb2035121e7c98b1b2031064e1a7819288d31004816445ba5a2071c3ea443989b610da210c62f086d107e0e390b5057510769248a76879f173c1e7441b952a4bec60c441986d63dea012c02518122a542858c188823173c9b693450e5a1c940c8412585de0bfc092440f8bde4df21fcc13900510f9e3fd86f0809306bc02443cf835e19321e0d2b109a50efe19a8e74877306bc38643b38b7216ac32643afa38a36a21c8c4190fa90d6e1c882ef06b50eb63a185e6801300241ee43a78f7e33f21cdc347028d0e4e9a2858f26f10afe00b82be871f00241ec438580ee27ba1c0c2ef064d0dfe25981ca86f3072c25b8bbe86ef188c38285c0857f003415f417382e61b542e0436f9f5610047d6429d853a3ea41f78fac853b0fec1f18fb08153) (ReplayFast.packedGroup 6 0x234a0a7c46308aa053a226c44d13c1120603c851300bd0f6623d92f881d7459c24040e798c6039c07583d8899b3d8c7b883ff1d751206240937f0b4647da264c4bb258912361328618883715a40f24245883609142468a98848b106c97d8c12802f05ec00b423f848a08fc763421385223b0410980a2831706240c58f0a83231c843938190865f061c0c58f5e856b0cbc15a436b86d633021c1c5671d7a224c128838289472e945ce854515e112468208f3501ea3bfa246c4f70a222a4a18bc88f0af20c5c3da448b85e62fe2242c4850a5d0bae517937f05d5121e091830e88f711ec8824323a41242fc3df40ed88961124074913a80d301a419180ec859f1ef41f08553059e274a240d16726fe15d49a382b488f70cac3df439b8fa60e6a012d30d15820b1c012446b97162e145c389eb16e6375c575424fa44a3e64821824f1dbd11a6197887e87a70f4c23483fb080e3bd2234c3d320f20ff478044538a2613ec53044518a2613ec4e0444d968a2c8c2db8b2a883b157c6a2441990ae234a156c2ad0a1e13d45304235844639e2119d105046608d40328450882b118422f89ee881f039444043f98e8e13ba1f5c74509990f8e1e884e086ff0dfc27343d388060fd42008ef6878b1c8c34b88768737054c19343839ef2061479c42238446172c2e3908282e71d140b942bd800a150c1a98765057905ce3a6875502e505b60b6836e86ff1d343aa875902e50b167d28f3f030e3c420bdc2c501f203ec75740179e32407c07b8ed880130f74004801702f50de65ab846113c5028e0e380a286d714fc65943638f0242421acc40f0b8220641ac42d39b2e0b4a1a8c5d32521019e97b806680f301e42468aab06be2a7a02fcb1700bd0d3e3028bf4869b10bc9c3416782ce1702192c5d3228502be20e850f015d0c5e00b817b00d10b7e2e980cc857b070415e42d3a3e213a215fc6ab0b2a1a9215cd36921d221b214ec1dd26310a0e0a083f884ef037c96342758fca11220fac35506ae0a0c0fa405f80be30bc1b18c6484c34bcc0fa835284ab10641b5424b8b6a0a7210fc1891e1905b61fd8fb4825f1bec39a410386e24a92054c637025d017e58b8b2080430084044821f020602a402f877d0862163202fc21f0042432c031805f01124d7c063852a8153008404480c7043e0cdc010808903be432c0b680a8843f087c2198020843f0084865808903be186403184ec843b1d1c2c4421983be20045a741e78eb21d2c37841cb86f2072c25a837e83cb0e0c0d241d18bae06bc390864c837b07743c541b3906a11aa0c9c1510c3105de03d917b169d05be97a8ab508a62b620b6c07b057e2d3a0b1c3770d3905866cf8c1f0cce0aa20afc15f08d240aa0afc3f507f6410a0adc3a10735050e8348f35030a3dba097c64704e9049e0ad923681ff16b42d286148153018c1dc40939ea63e648229015095e1b1a043c3eb203d015e3aa815e80931e4c12a403588f6049a010c035027a008402486ed0bae1ae41e584ec809300d409e923f18b60224024802100ae17640ec80431baa36cc31c808705fe0c0c10f40878112316c97f805700861e4c01a813d0bb21094225912300420f2c9af848f085e01243258521004e37540ec833701de15ec0438299052245840498a6d22e203fc10c8f5c810f022462d8057008600d409e85d90042012431c8db31baa076491f821f0112316c97f805700861e4c01a813d0bb21094225912300420f2c9af842f0092192c29080271baa076419b80ef0af60a548b08a6d22e203fc89f824b15ca13e42a2908480af008419b8035027a022407792ff247e316c024857b00ae00fc17f8303010e1e4c867829f00be189c05485cf0dce2f9c0a892cb0ffa0a3432587b106a205dc9c280ff01260f8a054c04900ae48fc0448c5b1396008401a813d06060bfc14f862705e6050c14686491b66043c097405780420cb497f923f009215ec02b82f105de433c14f80a90092015c17882ef053e189c91f8021065a00d409e8c5b0112058414692850c920d3410f416185e20bbc14f832d25fe022413c82ed0b5e44e40a1d1710b21015e02484c9004200d42bd8089065a06f44288057066e1574536850f0a021af453940a98b9e1bbc5f3819302a1015e0108035027a4bfc04480490af61924669912309da4d7c5f3849102a101061f0901e806b0124010833704c200d434f86eb0dca1bb42eb86b50d5e1ae41828301060e0f2c1f2923f219e316c3fb92ff011206cc2f986f30b22015c6e090d30342448c2ae86e1188a2b1405480930a5900d604480ef25fe316c024857b006a01042ed829906060bc4149879300c60ee41e580270f621094217848f0896224c0f28f1f1ea6087480a405783ce06940ce81c3033e05ba01ac057006a02062ec83ca806b015c130808901de4bfc91f8c5b0092008436e857b006a173c30a86ef17ce164404090cf053e37040b3834f06a20c3c0a181e702c5020617782ff052a3f34040856e806b012491f802101124bfc13081d1219e316c8b885911b8200d40f382d302da058a01ac02100920224130805703a2436407786dd02863f34243803502c23c6c7a7818515d5074607782ff052a0b7c7e6808080af0984044923f18b601240108057053e189c0e885d9265a07646d9821fa2e204ba0f2d25d043e2cf2097c59111b2)) (q (ReplayFast.packedGroup 6 0x1962a182610462170202ed0b1220a03b2027d06b1dda21e412889cc806b01943258027085e10cc21280090bb20cac1dd8211012a010c134817501060f2c027805d048e018c01a80bf05de08740f940bf912611340438125145e078c09e8457017d00d601a8295056a290201ac48f042208f4005829f061e0b54520827905760b8c9588669006a04441888a3102da044c22b846318662ca46468ab51006308a089c113031614fc52384551455044602f87bd029e18048468f71211e3cdc0df9088812b0844013842f00120eec1958065047a192c21984250bb209ac7568611143a17bc2248111052a0bbc2708a41012a08765188a2f043a115c231831a843b078c228418b9466115452a41138a2626da04acf531dbe40c481d8f99202a3fdc54b8094822318442f784490222224c2268113002e406c80f901d08762752089c1251462062c38986a11e423e6c0898ee0831740e41f68ee4824b4114389904082230c3c520829f0c2217bc22485ed0b5e09e420f92b105da13ac0088111215a123c0928017059a0c440c5821d058a3af41f680fd1e4e024482e421d93ae13f44db418b9d9a0fb47ec416d9f4a3cac83890650b9609ba092c0790f7a053c092818b089a274c38980771e05049679a849104823dba032c21d024a0a5412b8009004e10cc12e825f0c7210bc21285d906560bbc277805304420f24279816303ee002c267820714621124225806502d9081e25a86df04fa40f4791815d040d087609282950012009c1958a4109de10bc0058229044e1fdc11083c9099e11dc23f9255043a1ed2110cc9d03c62aea092c009004e1094325842f044210cc1158257053e097c12e86390bb20cac18782e9024a224c99e81f702c613cc25a8b10844300240138425045610cc12b829f085e097c31c85d906560c3c1108125879204942674221861e08845208639001608a43fb92230d2a4b4455d422b84be09749bf90b107b1014e76f903100a607ca04ac095076a22520fbd04d20720fcc77241f3a0863d4c822903b1e3e3e6480a85c303ed036623380d882c73ad47ab83f31ea1051627184e50e8a491a092c1230456488a054c18b10f1015e23c812480833b8407b8f2080130b2409f802700960104004805700420b24260848f060610bc00585d905e604e42128433028a4c5c066885704ea15e4112866305410106013842f059213040049339001645c402b8c290152109429480210606012c2ec82ff05e60cb409c84330c7214843fd81f30d3a0c5c3fb866302c62d8c46c80af07a2146c11287d30081058e8518233044a0a4a004c0270866009c1648057067a0bcc17f802106061f4430c85d90016189c1a384c1217e04e4025842f084a192c00482d704fe0a0c0b182310735058e0b187f685af039c14984810931039e16782e880130e8443e80e707ae0c9c1cd840f036e111400485f30fa90a4e14982a08593130c0134245844e1ed2110d237089245c45264057804e10bc2ec830306720bfc179805704d2088421983510c222874212864b091e04fc26085ef08920a8451782450b12162c1648480848b406c1f88ed88443015c12f8339004e012c1a88a1d027215e452040d18372162a02bc2f305fe0ce41818027009610bc00585d9048a10cc17b84250c9618e409c84c101a2432491480630442017492a80570b12162c6e082c98e8638ba068c13f091e0bcc17f83390606002c13580d106460a8424c84810fa60a0c110822b24aa17041bb85890e8a1a72150cedf1f3240c4820901520763c7c81f802f00a60c32149d0452082126c81f427d9dca1b7c771424585e60ce4013804b0bb210cc17b813909820914864922900ba290402bc7fd00ae09f2122c3390606002c1358a4101a30c0c11380d0846b162416b858a804f1064013822384d20082104c279059d05d60089252804f009c276416d9b32199c3f2922303f904f64eb84fb13bd047681585e91f31009e01385f308324cbc33582a100420ce409e815e81a30bfc9938282804f1064122802100fe192c03180270bae0344063863904ba0a4c19c8301000a0a7c08e81590d6617042fb925509ce03cc1f184bb0871047635f849f258a1a3427383dc81b7170424182c8804f1064010825d048a164403f823d00c60a4c3258339066a192431c80c719a6009c06d815909aa13443c385310852155473389291b3e0d7423c91130e3a1e4c0ba40db818e334c6d980d101de32740f790fd0436047c2a787b125c20e3c3a280db1252146c233869b061e0a541c8811d07ea10041b78f2f046a401a08ec16d044608242f487cb20a63d8c83c811d20f50e46283850915522b8456a80d914cd009e010807f01a2031c19a833900c60a4c17982ff000a0a7c013839102b20a0c3c380a102c210dc25e837e872300146d98ea71b820d5c3a68743072243f492a43919d4e33bc28d42c98052103c1c842458832008419c84f0819f091406782c923bd13c620c802104ba098c031864b06560cd4864803d0106004401f84f109ee29040af44f780c617d4293921b038e4b042fb849f0fda139a278c4f7148213c227bc52724364d1c27b44f98672008227bc0eb04f20a54866413d827a4cbc90d8a4c871f23541c744f5a6fe4be2277c0eb0f7d13862e78a1d26ea0ada1ebc55707ad10661e9841906720f4c2e786110bde) (ReplayFast.packedGroup 6 0xdfc92a421d804204220f0c021021905e60bc88848397067c21b4193818e0a620c0c29508dd014e87b805282f7001c2f48c3a827301ec2348da8821f057c07cc2232635038e2a6847510ba16343a691848117176c148862701160854178800f1666038c330817b025a0a44313808b042a003c59980e30bb60c0c89b9115257a0bc410a81df02f6198400691c5021e19fc1d68181212e39440e090b925b604e467e887d085203e4906417b8cc200140bd867d0c2e4dd434c841f24ce0cf2071c291011608540078b3305e24af488a85db074611bc38081cb01c62f9c0c941cb8522022c10a800f16660bc42ed846f1aee4af489b8d5881c72ccc23786911c964b6a045c2910bb6022c071846f028b098c145814481c7095c1328627052242e407181c1075a39420d8c56b0349051612b82650bb60e8c18282f10226018c217813c8117098c13282910bb60014023856305e20a2c04592d70cba425c0d882c2825f01ec67e819904ce1efa031c06307a5040e17f848a80c7018c0b8928080c709740ba8d2d02e20cd419581cb028a07843bb8561020610dc1f28063262a48a418e81470e4204ba0f0c25d066a078490d8e7502bd07869a281a19cce13b20a2c6cf0eaa1d140b881cb268a05147338589216e10a49394145839605c49a283390656092c36d81750eaa1d142c481450ab6153c0d0410382061c0410f41cb82e20eb42f28781028e01ec0f041499cea1222097c12f061d04e64dc8ae2821f1d3411c82bb067e07041ab406f8ab208cc771406d89f62e3a022c339008a0524084920325be097c17f82f3066a01b44c492df24a2001408480c5017244940ef81ef23460f9c037828306a2311c155823f177a094410e406d81be164408792b2808b04240a48303086609ac022832b074e439464e4045860610cc05c804504d604e40368cfc82930ce414982b70212097c21a81df0b9e031c09e85911b7e480c219826506560cd41878149225a4ac41e081cb047e4c6a0a4c5cf03be052214cc0e124360a6215bc33925be0a4c0ef8410856b2f1c93e8bee80b3001402c880884ff2fc413f83968543117c58142998132463a149c33905264b7c9284293823e042421883d2851b1764013428ba5be0ce4872925084ff1b34404427da5aa2f22088ca630a26044211fc1df047d09d629d8bcc84c3077c94e4251858e2bd41af8ba68233014408c423f80f62f145ed8591058e2eb20d1c56b0345080611f8ece838b355c013417783be05da036c20100da00a20d3c1a7038a4732124ce730fc108c68598230848303b423742339cb2430c1a741d18e9a1d0c0e842318a8617020a9cb5d0a8a2d5a07cc0f9070501a6005815300d20c9a115c8f31f2a171c816401f803e11e428d42218ef6084a10fc07b1cea0e8c0a3421d9502142c5e5421387be19fa103c77b0d5a06c20b8c643004d053e00f8171051902ee15180ba81f3053c2114041892203e402041f78c8600220bdc60d02f505b6101816c83eb032c20d41f3876e0b8a0f5c6230789078e1958020838f080c19d418b8016077c488417b8ef6136a0b6c28b0c51058e17381f48223044459f8b470a6e2ce20aac7b3217a280422e8bd0829f3af4128832f043e3cb20a1c9d1162a1194589413d87f24ba2089c2bb067e0704898411186d6151429c8cba815302a40a140f981f603e4758410380f60cfc73a40ed8c4e45ac8e640db80f60adc73a409594022fbc1688bc681271ddc2a886c280f3061c83740658f7a118c97289d314320d7c4f0405b8802100c77840538faa112c33383dc809f10bc0134009804e10bc00483bb0c96109401a83390dba3824027805300b60a6417780930bd6215c339405b885e10cc21288930bd6215c2248a2f089a049480f4053809e009c01a83390bb2198c029829500b5014e01a83390cc6013c013842f00120eec3258433065a002c2ec8095059e014c032805b8bd6033415b4053899e07ac38a404f804e10bc01a8e0900120eec31c864b084a13e419c86dd001617648b8804f00b6014c14c82ef012628bc02e87d516c603a423580af0792133c1f180da80a7009c2178009006a45c402793391c12002c1dd864b0866109427c832d0672224c081804d05220bc41aa85df00a601e411287d5081e05541564079a03e01e476f4053a146014c51780ed010d040e0818b6314ae143c576410380a60bac51780ed824a1132027c027085e38242ec800b0c721fec325843309f20cb419c8663024e013c14c8295056e21fc85181c709d228bc91280ae809f0cb419c8663024e382400583bb09f20254167817b145e013a03cc07907c205747ab82491e85039e168930e810b018404240bfa0d61b7c83640a39e323d3480e9023037e408204ac2790a860a7c3b282f10b510196148827909a5014e851830b046500d600580270bb210942198639006a0cf41a38065052a014c1c091fb01460f2455d4053806a008400480270866019414c82ef085e1094192805d10fa025402981f702c613cc1038a30812b1cf4289878880cb009c2ec8639001600d419e8347085e00241dd80210c9610cc212861900ca084c14f810316c609b41f0801713e21da44e689f313ce27bc41d860124ad019601a8619004e10bc00483bb067a008431c864b0866109400585d910fa0c7c98f805d009a0a4403280e7017d)))) (q (q (q (ReplayFast.packedGroup 6 0xec17a82408047089c01d85d708de4a9c35882f50046015408980ec81bf037c0f94227852e04220e5c701067e1252091c7e50551015e27c805724a1012613d804880af00840b8807f05ee05bc010807f03c605c4131822700fa077c1e380570c96072c6b884c10246060418741cb804201f406391230395015e06391231b660a7c21280570939089e063912312524d7c62f41cb89ce13942fb83da82df077c0b781cb09fe13e46204221866a00820e5ce2508be388a07bc433004d039677180f72085033e75f83f71d7102be07280af0cce11242f780cf0806100477140af8cce11241e880e50faa06e40e593370bde17ec64c826b015d084e05482ac8397039433384490bde17ec13580e50cce11242f785fb16c6199c3ea81b908920f445c88abb0ab6162a072c66708920f541548d3d0426168c2d68667088e0aa422485f70faa039411380270f72072c32642138426199c22483d107aa17bc11042278cce11241ea82a904e2084c3ea83d10bee17bc2238221037207042d685a3007a089c18e80270c99084e333844907a2084c92a4227a4520672109c2130cce0aa422483d51a7a05c2109c5a30cce1f540dc85ad233649d432640cf8cce11242f782a92162033c10983bf04cd084e8588667055211242f780cf07a20f541108213238a1e0411340cf819e190c333844907aa17bc2fd82a925f2020c0218026819f199c3ea81b908920f44154825b0c86198c1be8663221a0ec43bf80ce84cf0ebc749425ba43617ec91b41d98baa076212cc23d004109460ef806700c608fe3a5875d0cfd08de0d28168845302a4069419187da3b820b5c16b0a1a2eea014c0bd005105ee21a8307046e3a8418181910452001c255817a846f06440038229060612940bd4229860606be11e8021088506460d78191040307340dd81e0832306441d1839d035e198c1e18ce0835f1d2c0dd90b7067232740e48759098208020c8c75d0e9606bc33f4039822a0624259803906cd059e2eb8167032107c63ae87470eaa19ec1e7418f8f0221ea0c6d1f3111d05fe341856c82ef07bc0bf407589da399c1e9406780ce4e1c03a80b50c1e4952033c075016a09a4305867b085210bc03388d280eb063405a81af0cfa19ec2e781df001601d43198429031e1b440bb418d816a183c0d7867d0cf6173c0ef800b270e01d4319818f031a1b440b981f1084a132c64e417783e2138a0b9c17309c502d60ef808902ee02d44694177869a05da102c643222905de0ef8177035e19f433d85cf0016190c31980b5040a05cc271818f0fe24942102c6430a5506be32183a301aa085c1ce8205024e37e40ef8229035e0fd4435800684530e8c06a8217073a049c6fc83e91be5081633e81bb216e07243078643040a01d2113ca050a1a3f9a102cbb721ee2fc205ac1df0c8602d41ce83a31b5206be66c816d880637e205ac5ef0b9e185c37386ed0cfa19ec0ef800b02a206bc0b6869703e210942149387099602d20f8c5ef00ce116c1ac41d984b603320e3c25d0041066612f82de800712a40c48002801f003c0bcc08b270505de43581d882ab098c0104153a176000a09bc2630089049e10c8da8815b02b4749812707260ca472541278042189c44282c3015a392c749807b024e0cfc5b18204824f092c9a281c70bb2189c44282c3015a392c749807b0566049c10282f8824f3a4c15983a31c9648948ab8127221a07c41998136824f392c74981550652049a056c07b004204242168433015a189c6df888501be06642c840ad8042042489b831324064d140bb8153015a05e45b1415380f605dc8bd81ed046d02b6535802100f62d64062842d086610d406982a924d2054c0e98b5116ae02b42c2907707fe3bfa102c36924210806273925483d7084401041bda5460cf20c1c033030637820b6c7f1267105a644980d282cf1dd42e887210c6219ec153816682c70804871414780124d020a2c0990bb6095c04592bd222a459c9bf8cfd04ae0c6204cc0470bb60edc90d8099067e3a343a3874f00f619843b2866902d21ac417e8735085e05141ed92bd188d026617e85db05e2022c15e40478bb60edc89b8047037a051c2b1862701321c041ba8163097239a421a816d03d5058e113822902c617020dec047226e176c0b48d5d037a077c2198e69086a07ac12c825b07a507ae19f857905760dcc15841bd8bb644dc125846f04ae15d20b4c66125d1051e2388433086a44dc2ed83b7028e01ec3b286b107f20e3473490f304b2096c96d4147808e357443f84691cd206e41c6816881a7296413380d309fa2bf2069c513160a034c2ae89ce81a706f45818513160a1b343be80d3266e43ec2c48c73037206ec57b853308ce051c16885b70de6149457c8aff0faa102428e8845102e0a720dec513160a239406986cd0efa4cdc2c48c730376051c0f58205085e13e41e940d381a62c142898a5881a71d1c069823f160206f457c865f1606118c87e89ce837b115c22a825081a729640698b0300f6193c19c833715c62bdc30281bc81a70a0c580807b0c9e077c32f8661139e2be457a80d314b201dc0ed90dd0f4620bc537843f15fa0f349af81b7266d0a0e2c08a5904cf143c580423f8542118411f4251960608fe0ef89ce833f01f4111843519a610a421781df02be13b403d806b0a62067c9a283da8473) (ReplayFast.packedGroup 6 0x2ef42318df880eb05ec06a839f0376070c1d1839d05462e9c5d4807506be0d8406981a3176901d60bd83a3073a01ce715807300e3019c73a4031806234fa009c07105fe004c000817104e60294039875d0e960e8c1ce80491ce9004e17f8d3f000e00046b9801312f501ce11190ea80e30bfc00380011b2a358418091511d4901460bd800104e5013632583871c9500b60ef8a7880470b2c0734013895a001a000c0230002098c95e40018046004c00082fd060610cc21781a51d7a034a009c0130046176c17e90f1028a014401182fd028a02d41d792da80470a4414d82110002013417e82f1060a08740b880c3040a0cdc01084250c3200b477e8ed51de23b9c03a8f04801f019c096400180e2077c000802302e2003c2ac4071800205c40388023001e0872038c00102e2000417e8023001e01c40a280519d26011e96d8857188d003e0008071060a0cd412b8265001e02640318251029100c60c28de8804700040389137002709941e94001886600c412b8335002609b4000807105fa0bc41828303001e03741088099085e17fc0b4807b1cea034c33f83ad004602a43ba878106aa03ec5038e451fce27ec4fc86f70a8a1502018c00100e200c2009c00100e2004c018d137043a00b688a913705fa0c1418180c30bbe081419b81f5085e0332009c001009a01c41828211006210cc0078013005a03d4160402d82ba26ea009c4051fed003e875813680030c141818013001e0994018804708660134178826500623ffc08a82fd200a00b478b8185000204c2018c2650422176c17e82f102f2022c04f8241239a0eb41ab40018f561e6c1328f171ff603d4000400f8026013417e82f1060a0c0c89b800f01723c5c7ff90051ff6061407a81150062011e21784b68027013400980790172011c178830500a2445403980ab1e4a061407a821d01d902ae2cd802d0d0a0d0479d911d030a023c07a824880e74134342901680a3004c05c804d008e0c1411e821104ae01cc3428051209901ce026801300f202e4178859301bd01462cc859f005a04543428f3b1fde023c02880ba8027013401680470b320c1414d9137019e10b4009823d04ae04543428fef21160464826404785fa0c140398079053644dc023801304ae38ac8128fe1026e0a8c055906a80f3013417e82f10172414408a8f2d204a03d42ef842f091e01e40184073809a01c41788073019e02e4792818501be405c07a810901db084417e82f1060a0c0c0619055040a10bc88681e513ba117c4ed40df85fa0c0c06e80d2819f0bc4182829b226e011c0098257202e38647ea813705464154055c0fb13e901ce026802d060a04541a082dd0fe61fbc3d787dd223201cc0558131031210cc05c842f1e7102e61828265043a081474c80c2815710cc21784251e6212d479940738f3e1ebc0fd802d030a023c88e80ab025616740398790809b013419c802101720c0c067804d06720cdc89b8305043a030e0619114801f0a44007404d82aa02e417e8303009a084406f85df086610bc60880ed0452101475b8eab01a503b67868f79065e034a06fc0b90606033e26680cf1ed1037621781a4809b44dc10e8155009a05c406e40cf899a101406740dd81720bf40a2826725b5013689b815501720c1418182fd05e2013488a85df040a105c2178c11001249a438580cd1ebe3c347ad8f4b1ef23dc41a0832f0285033608d8ebd080a02a2061c205001102e605c8067091902e6033826505fa0bc41828337004202e401380670baa4c5c0ec80ff0c9a044c5a7931a8173099489b8013043a0022056c0e103de0782050c4031eb9027602e8a2e80eb04543428a20803f1f2c43087cd006e1a0c24b817e8023004400f40478536011a035c63d051900760ef801c80ab077c02a40598422077c061838900ab007414f404980ce19fa011c1d303aa075c4df401d8c4e00740f78023009209dc985811e80934b7c011c023003a056432483cb004d008e00e862704ee1f2200ec04900aa11bc00e802300b2008412e819f027a164404e8dbf0c5e03b41bd82a900ae0bcc114405980d60dd48e64055809217642d1801d0446189c13b802100fa13b403a825d0326149c0cf8420803b015406e8627009209dc9538023040611bc18a8045019a016400e87230e56056c056833c803b037400e809f24da0124313846f004603740668059254e01141f5801d0172069c04f81bd050e0cf418a80a10552003c7e2925501be3b14117937f05a50076011804908de03740668059254e0114313827724622ccc00e81bd036a043206fc023009211bc06e80cd00b24a9c02280b9013e069c0de816a801f003c10a40cd80924a9c011804508de0c5406f8151019a072a06fc049254e008c022861881bb012402a834b08dd015602492a7004617643228055263502b687381ed1b7e041a024c22700420cac14b9123004201f403f86490c960a5414880230c4e071c01383cb009213e41e582030f0e08e42608486809301fc1118203009244043c691090e8a1d0c3a3801f020a053a035c02104ba12e202ac045015900ee11181088047175c02a85970c4e11bc011802100fa00ec1018027085e109494791ff1ae2334c891813302b203740b0806b09cd037606e817302de084a02ac5d70c4e080c02a86b10b81015632585d70b5e1c9c39081f901be)) (q (ReplayFast.packedGroup 6 0x2e60f484488123024487d8091066e494204bc33721f606545f74091812200840848091004208640ef8b4f224a439404b842710fa037204bc097014300841e94097812200840ef8219012e0b7c3c288d2812f02440ef82190be2438405c40919c96019c6d48e4b00f604b40c79250809f013c9344069844a28c2028c49b19850136033826a8093061c7a94035846600a4821402b805603c200cc0190d76159400c86b50c962fc2014c04908c2118c5f74019871a006401481b0803318fc219856b00a200640268029018a0e1c26a803513fe4c6c134815e80a300a4219856b04a9013619c8018805300642b28339027e327200cc019027e00a4026863f00420d44023404d818a019c02640298032192c09f856504fd006600c838d0361006600c80c5070e00843258433067a024472580468033032400c8097037207041c680c5001600a40cd813505e61fe41f5840f00d100a600c81b903820e3428f4019803203140058029017a04ea014c019071a014419082e101422ff4062800b005100661c680c5070e1594006801902ae02841fc822d1b7e078c196864b027210cc066863f145e186497540c5818a0e3419840dd85ca494206ac1090216038402b40cf80f6019c8e2409188660242066c0e9233d0246033877b0c8604b403d85028057033421e8223012200aa066c3fd00571104219802a811f1f642e8936d011e1702046c0e30e8a0232048c3fb077900ae04883bd019e00aa048c3fb005711042128441072a0db406691ff08fa033422c8091251e00aa048c0cd091e131404883aa811b1d0c046408f8c46023a067c3fd044610f2048c0910aee15cc34580de819b035406e80cd068a0e5422085c90956033a06ac0d506d9037e2b985711a05037606a80cd068a17641ca836d01ba10bc1d540dd8ae615c420688290f1e212c06e847d096a340a06ed2910982123c403834881ab03540668345072a0374212844081bb039c1de80df0ae615c426e84b101ba208c40f87130f9e212c090854b030e11f41848399109a1162073c62501ce019c44240e78e1e037406fc429075503762b9857109ba12c440e40d5819a0d1422c8171072a10941b680d5005710f4048840d0dd200aa06ac5d90ae615c41e5842f091e10341d588290f1e212c403854b0692061c260847c819f10344128dda819b0d1406685730ae210b421a843307520db422083ab082612c441488271096206c2a490c708561c4c23e839906120482066cdbf052e15dc2b9842d21622f3c2b184352311030e423854a81770ce464e40b983be088c022861880071cc40028002816f08dc05ac07b10fe39d2037c08900dd02ae23d826a8007000c0b340a7800605ca022c0030089018e001806280d3000c03440a18006065a04fc00303a102660018342811f000c0a6408d81e611d4424408b882a27b42318b9a80f3034c29a827480eb000c0a84073848a15e2038c18502a6137a02fc23d004200045b1405180020c3a018c0511ebe0284018405188023d72024d263140500c61118eb6804b0b446e7401f81124b6a009c27906a607040c64011a4960a94532400789820d42001c01f0026001c0e481cd0e9606ec3ac80250006043403e810b044600c402b8e8907de396c4948d9f03fe004405b92508063001c3ae81cd055d00963a581bb216d000e001839d07461d743a58049137a143c508401f873a0e8c00180d5042e049c10086430cc5004e00181cd03760e8c1ce80310026078433140138062007c0008003000e035410b81cd07460e74135928f0026079c5ee92390049004e1ce83a30006004c018c23f003f019c0039289000607340dd83a3073a0434009c9bd0a122832001c00101aa35cc001824300ea3812001c01f1c0e0c0400f8e07000e35cc028805f1c0a171c0098d3f05ea379408a8de90006142c2058837031201c2001cde9003e381c0038d73002634fc17a8de5006e017c702820d0f9a1ebc2e381152696000c01880719c0610c4689405f803e381c0098d3f000e0c041118cd902ba10cc00981c30376007c703800712da34fc17a8de5022a35cc06a8d1300be00c404688bf01f9017e6898013000e0e7c0dd81c3074625b46e0807280a3004c69f801f1c0e001c1cf81bb03860e7402886ed060237a44b6805f0d764a2466c839f073a057460b401f9ae6004c69f85cb07420e7425780711c0a01d414487cd0f96007c3d788611bfe4adc6f28115251a429c36e8cd904d20cf203ac223088501c66b980131a7e172c01b80d5048608343e5801f10c237fc60292b71bc9004e6b9801300a338142008df880270bcc6f2817b1a26001c00986dd0dda381c34280a7091e0d42009ccdd02da09a466c400780a2001c00983f71bf1014602887530e961d641ce8075004e01c203ac0130bfe08fa038ccd3043d004e009807500e2378c0458d2b07460e7c69b8e7700f206bc6ca8dad04de3a2203cc01300ea01c46da8de280e301e4038408b814a05ec147407980ce009a028c0a500a101c60388223062501c61d1839d00e101d6009839f0746372c0b891cc80e700c40694013800201d4136801301aa0e7c0dd81c307460e7413980a5033a0a7c069803105462e9c5d4835f00e501d61368013000e0e7c1ce817b000206bc14f80751c0a37a46b98d1300ce17345118e79011e1f343cf91e702fa) (ReplayFast.packedGroup 6 0x20e5c38a7900ef0cdc034c50b004900b6016804316ed00b604c8aef00ee2e1c1d2802d00d2009419e808302ee02345d18b9701b242fa04dc64b16b1026603b8b87031604ca03bc06900ee0092034c55d005b00b42878b9a8073491400d402f805e00e437680ad01d900e618082f5000200bc03483070071023e0628003110900e6824902d204a405c7ab822b007101a601785d70e5e05c4214843500d24d1423783b304964ba404f808f01320c0417a8307000240b481e8f231ff61324812901709423e741a08a2880d310d4033802f03be018c00f402f885e02c4017806923fe10cc7ab91771e4612a40038e090b06109481e809b208e35c425f810901ca28da04dc1170a2e026c0614069886602c401791ff22ee01a4325801901a501a6212903d23fe3d5c2198f230bae06ac0df9046805f175c3768223015a001c01780c50006109450e91ff086616cc24f81ab089204241808da7014e019c449845300d102c682486ed015a40d40038223032102b62f780dc812f17b406e401b80362a249388097083a2f6c96c8799012f034c0e980b117ee025c5e4827d015a14245ed40ada3622fbc05e80ad035902f60468bea81631b3c8d940ad9512024419c928a8107077c03640778a1600b2029c05304c100160028230804b2d6c7f68b9d243a00945c4850914f500967f68b9d0d9e01dc7f68b9d083a009203bc64316b5009653d8ba1174a2de4578836503ba00945ce84a308be45d4163808316ce1b6470b8b6f089e2e62012cb79174a00944f88ba100ee2e0c22a80ad16ce13645ad40ad86ca383a03bcb79004a02b44f8402597420d9403b84631f8a00942d8881517061e944058ab910862e645b39195081242c203dc38514f101ce6e7836523ea0b6a030c3891b4d01469a2846f0461012e5178006807f00fc0258170807f050401f404980e639d201fc07b00a202c40248051007e025403040b180a200fc04a806700c327fc39c850b00c100fe048803f060e011204ac3350121021e321809081072fd439c8bcb00a643fa040c42d216101ce029809100e60ce439c407380a602542888061a1b62a22029c05124a201ec060405186720242024c67f0f022fc2021c0010086031c1be805480870cdc92882210086077c8e8404382124434934843106020884022809125b500de7948fa320d64c748004033846a02c200dcbe509fa2a22007c01b001e109421980430002091c02a80828037003c321842f086602040218005003600cc02881590b161624043802104e243240ba81b50e8a1d1c03085fd00e61fdc10882d91b8100ce00d800f085e10942198081091e41ac7949063009240041488fa3049a171c0198183006e02a42cd91ff017e4a5c83640498866003c13681eb053d00de79490691bc2060c3e380a9104e13041429066801f10bc21284330bb202040078037048e021c02491ff027a014a043c1591a7900de007842f0866021c02880bd23fe00da043c081001e088c2ec8dcd0b0e056423781c704e2036c04340bd800202040078223085e109421985d9091e014483590691e52418c8368fa30092001c260884d0a56419c3e384d70d06145c0d940718122001a029c247055248a2028c057145d012600280370052087489180d500ae01f40dc80530245003e03385d901020014007820700ce1794040836303be0122007c0670bca02041b181df001e0126021827121920a0201bc1a5045100be2e880bc800f0144822830500a2411417a8071208600dc0289045021e177480a83cb005e123c0108f9900e2410c0038f531dbe093c452402f80e2410c01b802f00a24114947810e806f101c76f402f806e3b7c038802e806f00dc1318f98806f08f403890430b8e001c7a9803700a2411408784bf207e045c2629041091e4a6410692bb0f8e012441a84272076145c27e846c80e3043c1118edf00a2411437685dd07e203a2028c0512636096402880071ea60004257811c80a3001c7a980011f32014411e82890f9a1ebc0648edf00e2429c80f811501e103260008f990b96001c7a98051047a0a243e58861006e12bc34f822320861b7c07982bf01ea407a028c051202a0bbc80f80c900e3001c7a980011f3212bc0ae843300e23c7a028c0011f32001c7a9811500a21eb43e5887480a3001c7a990a70191001e1818007208603ec02886df01f9014607d843301f603e480a82fb208a10bc82080071f32410c2e38105098240fc0288f991e3e00cc00380ff041a410a082c4c301f503e607d800701fe03e47cc904301fa171c94688730f9e30d401984331e3d03fe11e8021049d03e607c80fb800e057a07cc307208a129c2179040805f101c8214007800e40fc017848f092603ea017c2231dbe00bc82083fd2056174c2639290805f00bc07c40e981d240c2017c007207e3e642e9806723fe088c76f802f0332058c82285cb0a66083c105870f024a1f1c212901f104e40ec0c08517183a3fda07ed1ff2089001e00380f881f70d4481540f5885e0492079c20d0f96218494680f185de4052076c223188d03a62f780bc81cf009c27c925081c7091c01e40e1a6260ce49b6400f80ce45c4007409d80be027412740dfa0123ecc79a931d211d03762e780bc80a34a54028408d8a9a0232024c0491e3d03260108ede806b024401a40c58b5a169405ec0670c21))) (q (q (ReplayFast.packedGroup 5 0x9c04280310002007c1278013000e03dc325842f084a0064020887d007d0086010801f006600040188c99004a00a421784330046192c009802f006a010400c803f801247fc180829f05d206941044029803e05c40384025805e00cc00f80311932004c1e6805d007e0f4c023864b086610bc0198031003e00bc00c80eb00120a5413c91ff0052009202ec031003e32641e984250066004c01790b1008f001c020c0190a4500fe04889e316ae2d443b682b88067007c0194035803e001a018c01f006200ce0438006806300bc011810100320022011c071003f007c011802f0062073a011c023006200bc02e805f06f1007e0188023084a0244017801e804700bc2e78067145e008c212802c806301ac01781710c861094517808b00ba008c02f402f83be00bc01081c4805f087421980910042077c023402d814205c4048802b80ce215c1dc4029834a0f82012ceed080e41aa011c8570171006619b80190f06019c33f865f0086190c067800721f6073a00cd0fb008600643258095003700a40034019803205c4212804321f60cd40108619000202747e24019a1f60064021833500690066033888503e2188c03a80c4800717fc017825f04ca1bb42e8806706020cd400c808f012e000c0568433085e06ac27180550066495200cc0270dda023a009c01b14f200945c3806914f2004c5778025170e14143cc8b9a8027006453c8025170e004c1b2807716ed004e0128b8714f2004c04c8ca0802700ac53c8025170e04a4018817d003200b45bb802316da004c039816502062e5a009c663007e4c440094023803229e40128b8700462dda015c01914f200945c3801b06fa0e241b88b7715de2db4011c7670252151c0594019974600641c58b58803300948ed8ba300322bbc0128b8700da01845bb8a79025200b44f7832d16d2052c03d80910cc60104011802b16d901ee5d1806d0d6a00645778025170e024c5cb853d00421dcc03d87010e6a10bc023407b80c22ddc53c8025170e2e8c00c8aef025200b44f781db16da4c243db914c80db29e40128069170d0186012808280831214331402580c200940208b9b0a2229e2030c061066e2dda030c02d0082022c036807b15de15a4030407b81362e8c0208473173501b60388041005a022a020c0410a6635a4290802500da2e8c0208533011a2e5c6a2853f15dd008e0be8091005a27bc24280228083156c03d809f00822bba04fc55b00f60244030c0cb00c10106048864b008101ee016802100f63b82020c09916ee2e8c1b28767005a27bc0ea809f172e06a42ad802d13de0294020409f811a2e3c27e8a788083008402040999b9a) (ReplayFast.packedGroup 4 0x109418082f5067216240d591ff0e86003c00380a300ca0d5c0da858a801f29048ea90b10902003c27a82e8800b1b3c00680150436175c009934508de0c0417a8005066a000c03c801f1599005600685d700260ce412586bf0ab60c1c180833508de10cc06880b6801b004c01084330d9e10bc212926903ee00042ec864d08de4d1400b83cb215a00340a3824b0436009470480c504d60cac11d801503820d6c01182e8804b0f6c70490b1018a02aa00bc21b00421b3c2ec842f24d207dc974846f028e109400b835b038202d43ea8039000d005e00980210bb21b3c217926903ee11bc3268521018a0004219823d0046003c00b805b006d008e237864d001601e402891e305e6070405b40218d9e086c0098027268a0384031802101ae0f6c2764021804e4d14070802122661d1c000801300c610b4066803d216202ac2244021804e4d1407080010026007c2768063010202aa00fc01321921ee4031401380261b3c00f80130efa004c2c4842f0059007e01185d7003e008401381ab085e47fc07b802f0112004c934833d06021f6c17a90bf0b12162c3a28743036a06dc19383572412120428c4023803e004c0178021009e0022010c091005e007c30c806e803f007c21780130c8602443c0802b0122140a00fd387002700cc01780210046)) (q (ReplayFast.packedGroup 3 0xc00c8009000d0036009826900c610b40714007800a000c00c80490035000e0068013008a000c003800104d610cc00e832b09de13b2006c007086600140734007803a03bc0028013047a00ec084826300fe001c03580270c9601542178425215a0ce402c82ff06020bbc00680df099e044423a9254801b042403f90ad0a2a01f402b82a903fa317c09140078212010c006800700a60074009825d10a2001428782b4801b0424002805701ce176421283150551001600291bb001a10bc21a8027268a00ec97081a10211003608f8005801a001407b802723fe10bc3ed800d0026175c001800501ee009c325804f085e) (q (ReplayFast.packedGroup 2 0x190c0098003000a094400180130002077c129804d085a00140338007065604ba003c003000a019c96d400580060d3494080128007001c002801301760024006842f23fe10cc00980030016001419c80010fb60c043598425001e28bc05787f6801f02a4008400d8032000c002802700921064006804a8013) (ReplayFast.packedGroup 0 0x2004c00183392392190c92840018006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29358 : (runProg 6 (evenMask 217) (s29358,get4 s29358 0) p29358).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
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
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h76 h88 h90 h92 h100 h102 h104 h118
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29358 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3591,(R Z7437 u104 104),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4795 u22 22),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u44 (R u36 Z1835 36) 44),Z5461,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u36 Z2664 36),(R Z6380 u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R Z188 u76 76),Z3873,Z7765,(R Z188 u76 76)⟩,⟨Z1058,(R (R Z4941 u22 22) u76 76),Z1058,Z1058⟩,⟨Z2121,Z5830,Z2121,Z2121⟩,⟨Z2912,(R Z6632 u104 104),Z2912,Z2912⟩⟩,⟨⟨Z378,Z4194,Z378,Z378⟩,⟨(R u92 (R u90 Z1327 90) 92),(R Z5084 u22 22),(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨(R u44 (R u36 Z2253 36) 44),Z6020,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R u127 Z3154 127),(R Z6866 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z677,Z4634,Z677,Z677⟩,⟨(R u90 Z1539 90),Z5289,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2454,Z6200,Z2454,Z2454⟩,⟨(R u127 Z3298 127),Z7175,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3639,(R Z7516 u88 88),(R u65 Z29 65)⟩,⟨Z939,Z4856,Z939,Z939⟩,⟨Z1923,Z5607,Z1923,Z1923⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6500,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u65 Z239 65),Z3982,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1129,(R Z5005 u76 76),Z1129,Z1129⟩,⟨Z2145,Z5850,Z2145,Z2145⟩,⟨Z2976,Z6698,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z450 65),(R Z4294 u22 22),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u92 Z1370 92),Z5146,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2319,Z6068,Z2319,Z2319⟩,⟨(R u118 Z3208 118),(R Z6955 u88 88),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z720,Z4694,Z720,Z720⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5310,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2524 49),(R Z6238 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3380,Z7239,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3737,(R (R Z7548 u88 88) u104 104),(R u65 Z64 65)⟩,⟨Z973,Z4891,Z973,Z973⟩,⟨Z2003,Z5707,Z2003,Z2003⟩,⟨(R u118 Z2794 118),Z6546,(R u118 Z2794 118),(R u118 Z2794 118)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4054 u76 76),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1188,(R Z5039 u76 76),Z1188,Z1188⟩,⟨Z2171,Z5871,Z2171,Z2171⟩,⟨Z3018,Z6748,Z3018,Z3018⟩⟩,⟨⟨(R u90 Z505 90),Z4358,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1452,Z5189,Z1452,Z1452⟩,⟨Z2360,(R Z6116 u88 88),Z2360,Z2360⟩,⟨(R u63 Z3247 63),(R Z7046 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4745 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5362 u22 22),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2540 113),Z6282,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3463,(R Z7309 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3823,Z7702,(R u65 Z117 65)⟩,⟨Z1006,(R Z4915 u76 76),Z1006,Z1006⟩,⟨(R u36 Z2048 36),Z5750,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u127 Z2841 127),Z6588,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4118 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1264 90),(R Z5056 u76 76),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2229,Z5986,Z2229,Z2229⟩,⟨(R Z3093 u28 28),(R Z6802 u88 88),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨Z618,Z4498,Z618,Z618⟩,⟨Z1504,Z5211,Z1504,Z1504⟩,⟨(R u102 Z2388 102),Z6158,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3265 63),Z7127,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4767,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u36 Z1819 36),(R Z5403 u22 22),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2594,Z6336,Z2594,Z2594⟩,⟨Z3524,Z7350,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3602,(R Z7470 u104 104),(R u1 Z12 1)⟩,⟨(R (R Z886 u22 22) u26 26),Z4801,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1871,Z5490,Z1871,Z1871⟩,⟨Z2678,(R Z6399 u88 88),Z2678,Z2678⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3879,(R Z7800 u104 104),(R (R Z192 u76 76) u100 100)⟩,⟨Z1072,(R (R Z4949 u22 22) u76 76),Z1072,Z1072⟩,⟨Z2133,Z5834,Z2133,Z2133⟩,⟨(R u49 Z2930 49),(R Z6642 u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4222,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u90 Z1331 90),Z5091,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6032,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨(R u127 Z3165 127),(R Z6887 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z690,Z4652,Z690,Z690⟩,⟨(R u90 Z1543 90),Z5296,(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6207 u104 104),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3317,Z7184,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3666,(R Z7523 u88 88),(R u65 Z34 65)⟩,⟨Z950,Z4877,Z950,Z950⟩,⟨(R u118 (R u102 Z1958 102) 118),Z5656,(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨(R u113 Z2739 113),Z6512,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z258,Z4002,Z258,Z258⟩,⟨Z1136,(R Z5010 u76 76),Z1136,Z1136⟩,⟨(R u44 Z2149 44),Z5857,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R Z2990 u26 26),Z6708,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z472,(R Z4304 u22 22),Z472,Z472⟩,⟨(R u92 (R u90 Z1421 90) 92),Z5169,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨Z2342,(R Z6076 u104 104),Z2342,Z2342⟩,⟨Z3215,(R Z6985 u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z726 15),Z4710,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1628 u28 28),(R Z5316 u22 22),(R Z1628 u28 28),(R Z1628 u28 28)⟩,⟨(R u113 Z2528 113),Z6254,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3412,Z7248,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3745,(R Z7561 u88 88),(R u65 Z68 65)⟩,⟨Z980,Z4896,Z980,Z980⟩,⟨(R Z2024 u104 104),Z5732,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u118 (R u102 Z2798 102) 118),Z6555,(R u118 (R u102 Z2798 102) 118),(R u118 (R u102 Z2798 102) 118)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4070 u76 76),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1192,(R Z5043 u76 76),Z1192,Z1192⟩,⟨Z2182,Z5942,Z2182,Z2182⟩,⟨(R u127 Z3045 127),Z6761,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4426,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1471,(R Z5193 u22 22),Z1471,Z1471⟩,⟨(R Z2369 u38 38),Z6130,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3251 127),(R Z7075 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4749 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1756 102),(R Z5370 u22 22),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2549 49),Z6292,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3491,(R (R Z7313 u88 88) u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3831,(R Z7714 u104 104),(R u65 Z128 65)⟩,⟨(R u92 Z1016 92),(R Z4920 u76 76),(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z2084,Z5818,Z2084,Z2084⟩,⟨(R u127 Z2850 127),Z6599,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4138,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1271 90),Z5062,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R Z2240 u108 108),Z5994,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3108,Z6829,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z645 79),Z4522,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u90 Z1527 90),Z5244,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u102 Z2392 102),Z6167,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u63 Z3269 63),Z7134,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z787 79),Z4773,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z5408 u22 22),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u49 Z2610 49),(R Z6358 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3547,Z7367,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R Z7491 u88 88),(R u65 Z21 65)⟩,⟨(R u90 Z901 90),Z4809,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R Z1896 u38 38),Z5496,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2694 u100 100),Z6416,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u1 Z201 1),Z3885,(R Z7831 u104 104),(R u1 Z201 1)⟩,⟨(R u118 Z1109 118),(R Z4959 u76 76),(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨(R u44 Z2137 44),Z5839,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u113 Z2946 113),(R Z6652 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z406,Z4242,Z406,Z406⟩,⟨Z1341,Z5127,Z1341,Z1341⟩,⟨(R u44 Z2261 44),Z6040,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3183,Z6906,Z3183,Z3183⟩⟩,⟨⟨Z695,Z4662,Z695,Z695⟩,⟨Z1550,Z5301,Z1550,Z1550⟩,⟨(R u49 Z2509 49),Z6218,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3325,(R Z7202 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3686,(R (R Z7532 u88 88) u104 104),(R u1 Z40 1)⟩,⟨Z963,Z4881,Z963,Z963⟩,⟨(R u102 Z1968 102),Z5662,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u118 Z2781 118),Z6535,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4026,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1154,(R Z5031 u76 76),Z1154,Z1154⟩,⟨Z2153,Z5863,Z2153,Z2153⟩,⟨(R u90 Z2998 90),Z6727,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R Z484 u26 26),Z4318,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u92 Z1427 92),Z5177,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2347,Z6100,Z2347,Z2347⟩,⟨(R u118 Z3221 118),Z7012,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u15 Z737 15),Z4722,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1656 u88 88),(R Z5324 u22 22),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2532 113),Z6262,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3420,Z7262,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3761,Z7585,(R u1 Z91 1)⟩,⟨Z989,Z4900,Z989,Z989⟩,⟨Z2029,Z5737,Z2029,Z2029⟩,⟨(R u63 Z2814 63),Z6560,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4096 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1202,(R Z5047 u76 76),Z1202,Z1202⟩,⟨(R Z2186 u108 108),Z5964,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3056 127),Z6776,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4458,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1493,(R Z5200 u22 22),Z1493,Z1493⟩,⟨Z2377,Z6140,Z2377,Z2377⟩,⟨(R u127 Z3255 127),(R Z7086 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4756,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1808,(R Z5393 u22 22),Z1808,Z1808⟩,⟨(R u113 Z2569 113),Z6310,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3498,Z7321,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z141,Z3848,Z7729,Z141⟩,⟨(R Z1044 u22 22),(R Z4929 u76 76),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2108,Z5822,Z2108,Z2108⟩,⟨Z2878,(R Z6604 u104 104),Z2878,Z2878⟩⟩,⟨⟨Z356,Z4166,Z356,Z356⟩,⟨(R u92 (R u90 Z1316 90) 92),Z5071,(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨(R u44 Z2245 44),Z6000,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R Z3118 u108 108),Z6836,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z656 79),Z4534,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u90 Z1531 90),Z5257,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6174,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3274 63),(R Z7155 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z794 79),Z4782,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z5413 u22 22),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u113 Z2624 113),(R Z6364 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3559,(R Z7398 u88 88),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R Z7512 u88 88),(R u65 Z25 65)⟩,⟨Z922,Z4848,Z922,Z922⟩,⟨(R u102 Z1901 102),Z5504,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2698 u100 100),Z6438,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u65 Z226 65),Z3927,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u118 Z1120 118),(R Z4964 u76 76),(R u118 Z1120 118),(R u118 Z1120 118)⟩,⟨Z2141,Z5846,Z2141,Z2141⟩,⟨(R u113 Z2956 113),Z6670,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4266 u22 22),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1361,Z5137,Z1361,Z1361⟩,⟨Z2303,Z6062,Z2303,Z2303⟩,⟨Z3200,(R Z6948 u88 88),Z3200,Z3200⟩⟩,⟨⟨Z712,Z4682,Z712,Z712⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5305,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2515 49),Z6230,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3372,(R (R Z7208 u88 88) u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3703,(R Z7538 u88 88),(R u1 Z44 1)⟩,⟨Z967,Z4886,Z967,Z967⟩,⟨Z1977,Z5698,Z1977,Z1977⟩,⟨(R u118 (R u102 Z2789 102) 118),Z6540,(R u118 (R u102 Z2789 102) 118),(R u118 (R u102 Z2789 102) 118)⟩⟩,⟨⟨(R u102 Z277 102),Z4042,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1179 u88 88),(R Z5035 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2167,Z5867,Z2167,Z2167⟩,⟨(R u90 Z3007 90),Z6738,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u90 Z495 90),Z4342,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u92 (R u90 Z1435 90) 92),Z5185,(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨Z2352,Z6108,Z2352,Z2352⟩,⟨(R u63 Z3235 63),Z7031,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4734 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5352 u22 22),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2536 113),Z6270,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3454,(R Z7293 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3765,(R Z7690 u104 104),(R u1 Z103 1)⟩,⟨Z999,(R (R Z4905 u22 22) u76 76),Z999,Z999⟩,⟨Z2038,Z5743,Z2038,Z2038⟩,⟨(R u63 Z2826 63),Z6572,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4108 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1248,(R Z5051 u76 76),Z1248,Z1248⟩,⟨(R u44 Z2191 44),(R Z5974 u88 88),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3063 127),(R Z6795 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4482,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1497,(R Z5205 u22 22),Z1497,Z1497⟩,⟨(R u102 Z2383 102),Z6146,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3259 127),(R Z7094 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4763,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1813 u100 100),(R Z5399 u22 22),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6320,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3517,Z7344,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3859,(R Z7751 u104 104),(R u36 Z160 36)⟩,⟨Z1051,(R Z4934 u76 76),Z1051,Z1051⟩,⟨Z2113,Z5826,Z2113,Z2113⟩,⟨Z2884,Z6620,Z2884,Z2884⟩⟩,⟨⟨Z369,Z4178,Z369,Z369⟩,⟨(R u90 Z1323 90),(R Z5080 u22 22),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u44 Z2249 44),Z6008,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3140 63),(R Z6849 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4550,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1535,Z5266,Z1535,Z1535⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6184,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3294 127),Z7167,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4787 u22 22),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1831 36),Z5443,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2635 113),(R (R Z6374 u88 88) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3575,(R Z7407 u88 88),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3593,Z7440,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4796 u22 22),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u44 (R u36 Z1836 36) 44),Z5462,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨Z2665,(R Z6386 u88 88),Z2665,Z2665⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3874,Z7767,(R (R Z189 u76 76) u100 100)⟩,⟨Z1063,(R (R Z4945 u22 22) u76 76),Z1063,Z1063⟩,⟨Z2125,Z5831,Z2125,Z2125⟩,⟨(R u49 Z2920 49),(R Z6638 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z390,Z4202,Z390,Z390⟩,⟨(R u92 (R u90 Z1328 90) 92),(R Z5085 u22 22),(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨(R u44 Z2254 44),Z6027,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3162 127),(R Z6868 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z683,Z4636,Z683,Z683⟩,⟨Z1540,Z5290,Z1540,Z1540⟩,⟨(R u44 Z2465 44),Z6202,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨(R u127 Z3299 127),Z7177,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3641,(R Z7518 u88 88),(R u65 Z30 65)⟩,⟨Z940,Z4857,Z940,Z940⟩,⟨(R u102 Z1955 102),Z5629,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6502,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z244,(R Z3986 u22 22),Z244,Z244⟩,⟨Z1130,(R Z5006 u76 76),Z1130,Z1130⟩,⟨Z2146,Z5853,Z2146,Z2146⟩,⟨Z2977,Z6699,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z452 65),(R Z4298 u22 22),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u92 Z1375 92),Z5147,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2326,Z6070,Z2326,Z2326⟩,⟨(R u118 Z3211 118),(R Z6956 u88 88),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z721,Z4696,Z721,Z721⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5311,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2525 113),Z6242,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3392,(R Z7241 u104 104),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3739,(R (R Z7549 u88 88) u104 104),(R u65 Z65 65)⟩,⟨Z974,Z4892,Z974,Z974⟩,⟨Z2015,Z5727,Z2015,Z2015⟩,⟨(R u118 (R u102 Z2795 102) 118),Z6547,(R u118 (R u102 Z2795 102) 118),(R u118 (R u102 Z2795 102) 118)⟩⟩,⟨⟨Z287,(R (R Z4058 u22 22) u76 76),Z287,Z287⟩,⟨Z1189,(R Z5040 u76 76),Z1189,Z1189⟩,⟨Z2172,Z5891,Z2172,Z2172⟩,⟨(R u63 Z3024 63),(R Z6750 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z507 u76 76),Z4362,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1464,Z5190,Z1464,Z1464⟩,⟨Z2361,Z6118,Z2361,Z2361⟩,⟨(R u127 Z3248 127),(R Z7054 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4746 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1712,(R Z5365 u22 22),Z1712,Z1712⟩,⟨(R u49 Z2543 49),Z6283,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3465,(R Z7310 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3826,(R Z7705 u104 104),(R u65 Z118 65)⟩,⟨(R u92 Z1010 92),(R Z4916 u76 76),(R u92 Z1010 92),(R u92 Z1010 92)⟩,⟨(R u36 Z2049 36),Z5751,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u127 Z2846 127),Z6590,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4122,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1265 90),(R Z5057 u22 22),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2236 u108 108),Z5990,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3099,(R Z6803 u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z621 15),Z4502,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1510,Z5218,Z1510,Z1510⟩,⟨(R u102 Z2389 102),Z6159,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3266 63),(R Z7130 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4768 u22 22),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z5404 u22 22),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u49 Z2597 49),Z6338,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3525,Z7352,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,Z7483,(R u1 Z18 1)⟩,⟨(R Z887 u22 22),Z4802,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1885,Z5491,Z1885,Z1885⟩,⟨Z2680,(R Z6400 u88 88),Z2680,Z2680⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3880,Z7816,(R (R Z193 u76 76) u100 100)⟩,⟨Z1074,(R (R Z4950 u22 22) u76 76),Z1074,Z1074⟩,⟨Z2134,Z5835,Z2134,Z2134⟩,⟨(R u49 Z2932 49),(R Z6643 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4230,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1333 90),Z5099,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u44 Z2258 44),Z6034,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3166 127),(R Z6894 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z691,Z4654,Z691,Z691⟩,⟨(R u90 Z1544 90),Z5297,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6208 u104 104),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3319,Z7185,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3668,(R (R Z7524 u88 88) u104 104),(R u1 Z36 1)⟩,⟨Z953,Z4878,Z953,Z953⟩,⟨(R u102 Z1959 102),Z5659,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2743 113),Z6522,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z268 u22 22),Z4006,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1141,(R Z5011 u76 76),Z1141,Z1141⟩,⟨(R u44 Z2150 44),Z5858,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z2991 u26 26),Z6713,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4306 u22 22),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u92 (R u90 Z1422 90) 92),Z5171,(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨Z2343,Z6090,Z2343,Z2343⟩,⟨(R u118 Z3217 118),Z6988,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u15 Z730 15),Z4714,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1629 u28 28),(R Z5319 u22 22),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u113 Z2529 113),Z6256,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3415,(R Z7250 u104 104),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3746,(R Z7563 u88 88),(R u65 Z70 65)⟩,⟨Z982,Z4897,Z982,Z982⟩,⟨(R Z2025 u104 104),Z5734,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u118 (R u102 Z2799 102) 118),Z6556,(R u118 (R u102 Z2799 102) 118),(R u118 (R u102 Z2799 102) 118)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4074 u76 76),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1199,(R Z5044 u76 76),Z1199,Z1199⟩,⟨(R Z2183 u108 108),Z5956,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3049 127),(R Z6765 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4438,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1481,(R Z5195 u22 22),Z1481,Z1481⟩,⟨(R Z2370 u38 38),Z6131,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3252 127),Z7079,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4750 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1762 u100 100),(R Z5371 u22 22),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2550 49),(R Z6294 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3493,(R Z7316 u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3832,(R Z7715 u104 104),(R u65 Z129 65)⟩,⟨(R Z1019 u88 88),(R (R Z4921 u22 22) u76 76),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2104,Z5819,Z2104,Z2104⟩,⟨(R u127 Z2852 127),Z6600,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4142,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1280,Z5066,Z1280,Z1280⟩,⟨Z2241,Z5995,Z2241,Z2241⟩,⟨(R u92 Z3110 92),Z6830,(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R u79 Z646 79),Z4526,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1528,Z5247,Z1528,Z1528⟩,⟨(R u102 Z2394 102),Z6168,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3271 63),Z7136,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z788 79),Z4777,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u36 Z1824 36),(R Z5409 u22 22),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2621 113),(R Z6359 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3553,Z7373,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3617,(R Z7493 u88 88),(R u65 Z22 65)⟩,⟨(R u90 Z907 90),Z4810,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1897,Z5497,Z1897,Z1897⟩,⟨Z2695,Z6420,Z2695,Z2695⟩⟩,⟨⟨(R u1 Z206 1),Z3886,Z7839,(R u1 Z206 1)⟩,⟨Z1110,(R Z4960 u76 76),Z1110,Z1110⟩,⟨(R u44 Z2138 44),Z5841,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u113 Z2952 113),Z6660,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4250,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1355,Z5134,Z1355,Z1355⟩,⟨(R u44 (R u36 Z2262 36) 44),(R Z6046 u88 88),(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨Z3196,(R Z6932 u88 88),Z3196,Z3196⟩⟩,⟨⟨Z696,Z4668,Z696,Z696⟩,⟨Z1553,Z5302,Z1553,Z1553⟩,⟨(R u49 Z2510 49),Z6220,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3326,(R Z7204 u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3688,(R Z7533 u88 88),(R u1 Z41 1)⟩,⟨Z964,Z4882,Z964,Z964⟩,⟨(R u118 (R u102 Z1969 102) 118),Z5684,(R u118 (R u102 Z1969 102) 118),(R u118 (R u102 Z1969 102) 118)⟩,⟨(R u118 (R u102 Z2782 102) 118),Z6536,(R u118 (R u102 Z2782 102) 118),(R u118 (R u102 Z2782 102) 118)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4030,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1167,(R Z5032 u76 76),Z1167,Z1167⟩,⟨Z2154,Z5864,Z2154,Z2154⟩,⟨(R u90 Z3001 90),Z6731,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R Z485 u26 26),Z4322,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u92 Z1429 92),Z5178,(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨Z2348,Z6102,Z2348,Z2348⟩,⟨(R u118 Z3223 118),Z7015,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R u15 Z741 15),Z4726,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5325 u22 22),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2533 113),Z6264,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3434,(R Z7274 u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3762,(R Z7590 u104 104),(R u1 Z92 1)⟩,⟨(R Z995 u28 28),Z4901,(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u36 Z2035 36),Z5739,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u63 Z2815 63),Z6566,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4098 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1203 u22 22),(R Z5048 u76 76),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2187,Z5966,Z2187,Z2187⟩,⟨(R u127 Z3057 127),(R Z6779 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4462,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1494,(R Z5201 u22 22),Z1494,Z1494⟩,⟨Z2378,(R Z6142 u104 104),Z2378,Z2378⟩,⟨(R u127 Z3256 127),(R (R Z7088 u88 88) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4757,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1809,(R Z5394 u22 22),Z1809,Z1809⟩,⟨(R u113 Z2570 113),Z6312,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3500,Z7328,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z146,Z3849,(R Z7734 u104 104),Z146⟩,⟨(R Z1045 u22 22),(R Z4930 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2109,Z5823,Z2109,Z2109⟩,⟨(R Z2880 u54 54),Z6608,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨Z359,Z4168,Z359,Z359⟩,⟨(R u92 (R u90 Z1317 90) 92),Z5072,(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨(R u44 Z2246 44),(R Z6002 u104 104),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3124,Z6839,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z657 79),Z4538,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u90 Z1532 90),Z5261,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6178 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3291 127),(R Z7157 u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z810 u76 76),Z4783,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u36 Z1828 36),(R Z5414 u22 22),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2632 113),(R Z6366 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3560,(R Z7400 u88 88),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,(R Z7513 u88 88),(R u65 Z26 65)⟩,⟨Z934,Z4852,Z934,Z934⟩,⟨(R u102 Z1905 102),Z5506,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2699 u100 100),Z6440,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u65 Z227 65),Z3931,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u118 Z1121 118),(R Z4991 u76 76),(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨Z2142,Z5847,Z2142,Z2142⟩,⟨(R u113 Z2958 113),Z6672,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4270 u22 22),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1364 u28 28),Z5141,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2304,Z6063,Z2304,Z2304⟩,⟨(R Z3201 u54 54),(R Z6949 u88 88),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z715,Z4686,Z715,Z715⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5307,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2518 49),Z6231,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3375,(R Z7211 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3704,(R (R Z7539 u88 88) u104 104),(R u1 Z45 1)⟩,⟨Z969,Z4888,Z969,Z969⟩,⟨Z1978,Z5701,Z1978,Z1978⟩,⟨(R u118 (R u102 Z2791 102) 118),(R Z6542 u104 104),(R u118 (R u102 Z2791 102) 118),(R u118 (R u102 Z2791 102) 118)⟩⟩,⟨⟨Z281,Z4046,Z281,Z281⟩,⟨(R Z1180 u88 88),(R Z5036 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2168,Z5868,Z2168,Z2168⟩,⟨(R u90 Z3010 90),(R Z6741 u104 104),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u90 Z502 90),Z4346,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u92 Z1438 92),Z5186,(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨Z2354,Z6110,Z2354,Z2354⟩,⟨(R u63 Z3238 63),Z7035,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4735 u22 22) u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5359 u22 22),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2537 113),Z6272,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3456,Z7296,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3771,Z7694,(R u1 Z104 1)⟩,⟨Z1000,(R Z4909 u76 76),Z1000,Z1000⟩,⟨Z2039,Z5747,Z2039,Z2039⟩,⟨(R u127 Z2834 127),(R Z6574 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4110 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1259 u26 26),(R Z5052 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u44 Z2192 44),(R Z5975 u88 88),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z3068,(R Z6796 u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z557 79),Z4486,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1499,(R Z5206 u22 22),Z1499,Z1499⟩,⟨(R u102 Z2385 102),Z6147,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u127 Z3260 127),Z7104,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4764,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1814 u100 100),(R Z5400 u22 22),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u118 (R u113 Z2574 113) 118),(R Z6322 u104 104),(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3519,Z7345,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3861,(R Z7753 u104 104),(R u36 Z161 36)⟩,⟨Z1052,(R Z4935 u76 76),Z1052,Z1052⟩,⟨Z2115,Z5827,Z2115,Z2115⟩,⟨(R u118 Z2886 118),Z6627,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨Z372,Z4182,Z372,Z372⟩,⟨(R u90 Z1324 90),(R Z5081 u22 22),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u44 (R u36 Z2250 36) 44),Z6016,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R u127 Z3151 127),Z6853,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z669,Z4551,Z669,Z669⟩,⟨Z1536,Z5267,Z1536,Z1536⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6194,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3295 127),Z7169,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4788 u22 22),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u44 (R u36 Z1832 36) 44),Z5457,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u113 Z2636 113),(R (R Z6375 u88 88) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3578,(R Z7408 u88 88),Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3595,Z7441,(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4797 u22 22),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1837 36),Z5463,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u36 Z2666 36),(R Z6390 u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R Z190 u100 100),Z3875,(R Z7778 u104 104),(R Z190 u100 100)⟩,⟨Z1070,(R (R Z4946 u22 22) u76 76),Z1070,Z1070⟩,⟨Z2130,Z5832,Z2130,Z2130⟩,⟨(R u49 Z2921 49),(R Z6639 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z400 u88 88),Z4206,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u92 (R u90 Z1329 90) 92),(R Z5086 u22 22),(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨(R u44 Z2255 44),Z6028,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3163 127),Z6882,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z688,Z4638,Z688,Z688⟩,⟨Z1541,Z5294,Z1541,Z1541⟩,⟨Z2478,Z6204,Z2478,Z2478⟩,⟨(R u127 Z3300 127),Z7178,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3661,(R Z7519 u88 88),(R u65 Z31 65)⟩,⟨Z941,Z4858,Z941,Z941⟩,⟨(R u118 (R u102 Z1956 102) 118),Z5639,(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6506 u104 104),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨Z247,Z3990,Z247,Z247⟩,⟨Z1132,(R Z5008 u76 76),Z1132,Z1132⟩,⟨(R u44 Z2147 44),Z5854,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R Z2988 u26 26),Z6706,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z455,(R Z4300 u22 22),Z455,Z455⟩,⟨(R u92 Z1376 92),Z5167,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2327,(R Z6074 u104 104),Z2327,Z2327⟩,⟨(R u118 Z3212 118),Z6968,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨Z722,Z4698,Z722,Z722⟩,⟨Z1606,Z5312,Z1606,Z1606⟩,⟨(R u113 Z2526 113),Z6244,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3397,Z7244,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3741,(R (R Z7551 u88 88) u104 104),(R u65 Z66 65)⟩,⟨Z976,Z4894,Z976,Z976⟩,⟨Z2016,Z5728,Z2016,Z2016⟩,⟨(R u118 (R u102 Z2796 102) 118),Z6548,(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4060 u22 22) u76 76),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1190,(R Z5041 u76 76),Z1190,Z1190⟩,⟨Z2179,Z5915,Z2179,Z2179⟩,⟨(R u63 Z3025 63),Z6753,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z512,Z4366,Z512,Z512⟩,⟨Z1465,Z5191,Z1465,Z1465⟩,⟨Z2364,Z6120,Z2364,Z2364⟩,⟨(R u127 Z3249 127),(R Z7061 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4747 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1737 u38 38),(R Z5366 u22 22),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2544 49),Z6284,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3467,(R Z7311 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3829,Z7708,(R u65 Z126 65)⟩,⟨(R u92 Z1011 92),(R Z4917 u76 76),(R u92 Z1011 92),(R u92 Z1011 92)⟩,⟨Z2050,Z5752,Z2050,Z2050⟩,⟨(R u127 Z2847 127),Z6591,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4126 u22 22),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1267 90),Z5058,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2237 u108 108),Z5991,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u92 Z3101 92),(R Z6805 u88 88),(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R u15 Z622 15),Z4506,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1516,Z5219,Z1516,Z1516⟩,⟨Z2390,Z6160,Z2390,Z2390⟩,⟨(R u63 Z3267 63),Z7131,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4769,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u36 Z1821 36),(R Z5405 u22 22),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2598 49),(R Z6350 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3536,Z7359,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,Z7487,(R u65 Z19 65)⟩,⟨(R Z888 u26 26),Z4806,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1893 u38 38),Z5492,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2684,Z6410,Z2684,Z2684⟩⟩,⟨⟨Z194,Z3881,(R Z7820 u104 104),Z194⟩,⟨Z1075,(R (R Z4951 u22 22) u76 76),Z1075,Z1075⟩,⟨Z2135,Z5836,Z2135,Z2135⟩,⟨(R u113 Z2940 113),(R Z6644 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4234,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u90 Z1334 90),Z5101,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u44 (R u36 Z2259 36) 44),Z6036,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨Z3175,Z6898,Z3175,Z3175⟩⟩,⟨⟨Z692,Z4658,Z692,Z692⟩,⟨(R u90 Z1545 90),Z5299,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R Z2504 u104 104),Z6210,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3323,(R Z7188 u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3670,(R Z7528 u88 88),(R u1 Z37 1)⟩,⟨Z960,Z4879,Z960,Z960⟩,⟨(R u118 (R u102 Z1960 102) 118),Z5660,(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,⟨(R u113 Z2744 113),Z6524,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z269 u38 38),Z4018,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1142,(R Z5029 u76 76),Z1142,Z1142⟩,⟨(R u44 Z2151 44),Z5859,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2994,Z6714,Z2994,Z2994⟩⟩,⟨⟨(R Z482 u26 26),(R Z4308 u22 22),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u92 (R u90 Z1424 90) 92),Z5173,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨Z2344,Z6092,Z2344,Z2344⟩,⟨(R u118 Z3218 118),Z6989,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u15 Z732 15),Z4716,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1630,(R Z5320 u22 22),Z1630,Z1630⟩,⟨(R u113 Z2530 113),Z6258,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3417,Z7254,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R Z7565 u88 88),(R u65 Z71 65)⟩,⟨Z983,Z4898,Z983,Z983⟩,⟨(R Z2027 u104 104),Z5735,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u118 Z2801 118),Z6558,(R u118 Z2801 118),(R u118 Z2801 118)⟩⟩,⟨⟨Z294,(R Z4078 u76 76),Z294,Z294⟩,⟨Z1200,(R Z5045 u76 76),Z1200,Z1200⟩,⟨(R Z2184 u108 108),Z5960,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3050 127),Z6768,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4450,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1490,(R Z5196 u22 22),Z1490,Z1490⟩,⟨Z2375,Z6132,Z2375,Z2375⟩,⟨(R u127 Z3253 127),(R Z7084 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4751,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1765,(R Z5372 u22 22),Z1765,Z1765⟩,⟨(R u49 Z2551 49),Z6300,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3495,(R Z7317 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3842,(R Z7717 u104 104),(R u65 Z130 65)⟩,⟨Z1023,(R Z4922 u76 76),Z1023,Z1023⟩,⟨Z2105,Z5820,Z2105,Z2105⟩,⟨Z2855,(R Z6602 u104 104),Z2855,Z2855⟩⟩,⟨⟨Z349,Z4146,Z349,Z349⟩,⟨Z1287,Z5069,Z1287,Z1287⟩,⟨(R u44 Z2243 44),Z5996,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u92 Z3112 92),(R Z6832 u104 104),(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨(R u79 Z647 79),Z4527,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1529,Z5255,Z1529,Z1529⟩,⟨Z2397,Z6170,Z2397,Z2397⟩,⟨(R u63 Z3272 63),(R Z7138 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z792 79),Z4780,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u36 Z1825 36),(R Z5411 u22 22),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2622 113),(R Z6362 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3555,(R Z7380 u104 104),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,(R (R Z7494 u88 88) u104 104),(R u65 Z23 65)⟩,⟨Z913,Z4811,Z913,Z913⟩,⟨(R u102 Z1899 102),Z5499,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2696 u100 100),Z6428,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u1 Z213 1),Z3907,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u118 Z1111 118),(R Z4962 u76 76),(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨(R u44 Z2139 44),Z5843,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u113 Z2953 113),Z6663,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4254 u22 22),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1356,Z5135,Z1356,Z1356⟩,⟨Z2295,(R Z6048 u88 88),Z2295,Z2295⟩,⟨(R Z3198 u54 54),(R Z6939 u104 104),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z697,Z4678,Z697,Z697⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5303,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2511 49),Z6222,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3327,(R Z7205 u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3697,(R Z7535 u88 88),(R u1 Z42 1)⟩,⟨Z965,Z4884,Z965,Z965⟩,⟨(R u118 (R u102 Z1970 102) 118),Z5692,(R u118 (R u102 Z1970 102) 118),(R u118 (R u102 Z1970 102) 118)⟩,⟨(R u118 (R u102 Z2787 102) 118),Z6538,(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4034,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1176 u88 88),(R Z5033 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2155,Z5865,Z2155,Z2155⟩,⟨(R u90 Z3004 90),(R Z6734 u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u90 Z491 90),Z4326,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u92 (R u90 Z1431 90) 92),Z5179,(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨Z2349,Z6104,Z2349,Z2349⟩,⟨Z3226,(R Z7018 u104 104),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z742 79),Z4730,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5326 u22 22),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2534 113),(R Z6266 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3451,(R Z7275 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3763,(R Z7615 u104 104),(R u1 Z100 1)⟩,⟨(R Z996 u28 28),Z4902,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u36 Z2036 36),Z5740,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u63 Z2821 63),Z6567,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4100 u76 76),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1235,(R Z5049 u76 76),Z1235,Z1235⟩,⟨(R Z2188 u108 108),Z5968,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3061 127),Z6790,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4466,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1495,(R Z5202 u22 22),Z1495,Z1495⟩,⟨(R u102 Z2379 102),(R Z6143 u104 104),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3257 127),(R Z7091 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4760,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1810,(R Z5395 u22 22),Z1810,Z1810⟩,⟨(R u113 Z2571 113),Z6314,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3506,Z7329,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z158,Z3854,Z7738,Z158⟩,⟨(R Z1046 u22 22),(R Z4931 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2110,Z5824,Z2110,Z2110⟩,⟨(R Z2881 u54 54),Z6616,(R Z2881 u54 54),(R Z2881 u54 54)⟩⟩,⟨⟨Z365,Z4170,Z365,Z365⟩,⟨(R u92 (R u90 Z1318 90) 92),(R Z5073 u22 22),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨(R u44 (R u36 Z2247 36) 44),(R Z6003 u104 104),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R u63 Z3127 63),(R Z6841 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4542,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u90 Z1533 90),Z5264,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6180 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3292 127),Z7159,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z811,(R Z4784 u22 22),Z811,Z811⟩,⟨(R u44 (R u36 Z1829 36) 44),(R Z5415 u22 22),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u113 Z2633 113),(R Z6368 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3561,(R Z7401 u88 88),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3635,(R Z7514 u88 88),(R u65 Z27 65)⟩,⟨Z935,Z4853,Z935,Z935⟩,⟨(R u102 Z1906 102),Z5587,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2700,Z6494,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z232 65),(R Z3974 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u118 Z1122 118),(R Z5000 u76 76),(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨Z2143,Z5848,Z2143,Z2143⟩,⟨Z2961,Z6691,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z441 65),(R Z4282 u22 22),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1366 u28 28),Z5144,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2316,Z6064,Z2316,Z2316⟩,⟨(R Z3202 u54 54),(R Z6950 u88 88),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨Z718,Z4688,Z718,Z718⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5308,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2519 49),Z6232,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3376,(R Z7212 u88 88),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3733,(R Z7543 u88 88),(R u65 Z62 65)⟩,⟨Z970,Z4889,Z970,Z970⟩,⟨Z2001,Z5704,Z2001,Z2001⟩,⟨(R u118 Z2792 118),(R Z6543 u104 104),(R u118 Z2792 118),(R u118 Z2792 118)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4050 u76 76),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1181,(R Z5037 u76 76),Z1181,Z1181⟩,⟨Z2169,Z5869,Z2169,Z2169⟩,⟨(R u90 Z3011 90),Z6744,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z503,Z4350,Z503,Z503⟩,⟨(R u92 (R Z1445 u76 76) 92),Z5187,(R u92 (R Z1445 u76 76) 92),(R u92 (R Z1445 u76 76) 92)⟩,⟨Z2355,Z6112,Z2355,Z2355⟩,⟨(R u63 Z3239 63),(R Z7039 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4736 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5360 u22 22),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2538 113),Z6278,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3458,Z7303,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3773,Z7697,(R u65 Z115 65)⟩,⟨(R u92 Z1004 92),(R Z4910 u76 76),(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2040,Z5748,Z2040,Z2040⟩,⟨(R u127 Z2837 127),(R Z6576 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4114 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1260 u26 26),(R Z5053 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u44 Z2197 44),Z5978,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3071,(R Z6797 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u44 Z580 44),Z4490,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1500,(R Z5207 u22 22),Z1500,Z1500⟩,⟨Z2386,Z6148,Z2386,Z2386⟩,⟨(R u127 Z3261 127),(R Z7121 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4765,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1815 u100 100),(R Z5401 u22 22),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2575 113),(R Z6323 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3521,(R Z7346 u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z173,Z3866,Z7755,Z173⟩,⟨Z1053,(R Z4936 u76 76),Z1053,Z1053⟩,⟨Z2116,Z5828,Z2116,Z2116⟩,⟨(R u118 Z2896 118),(R Z6630 u104 104),(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨Z374,Z4186,Z374,Z374⟩,⟨(R u92 (R u90 Z1325 90) 92),(R Z5082 u22 22),(R u92 (R u90 Z1325 90) 92),(R u92 (R u90 Z1325 90) 92)⟩,⟨(R u44 (R u36 Z2251 36) 44),Z6018,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u127 Z3152 127),Z6860,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z671,Z4626,Z671,Z671⟩,⟨(R u90 Z1537 90),Z5286,(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6196,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3296 127),Z7171,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4791 u22 22),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u44 (R u36 Z1833 36) 44),Z5458,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨Z2645,(R (R Z6376 u88 88) u104 104),Z2645,Z2645⟩,⟨Z3579,Z7412,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3596,Z7450,(R u1 Z9 1)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z4798 u22 22),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u44 (R u36 Z1838 36) 44),Z5485,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u36 Z2667 36),(R Z6398 u88 88),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3878,(R Z7779 u104 104),(R (R Z191 u76 76) u100 100)⟩,⟨Z1071,(R (R Z4948 u22 22) u76 76),Z1071,Z1071⟩,⟨Z2131,Z5833,Z2131,Z2131⟩,⟨(R u49 Z2927 49),(R Z6640 u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z401 u104 104),Z4210,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u92 (R u90 Z1330 90) 92),Z5090,(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R u44 (R u36 Z2256 36) 44),Z6030,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨(R u127 Z3164 127),Z6884,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z689,Z4646,Z689,Z689⟩,⟨Z1542,Z5295,Z1542,Z1542⟩,⟨Z2496,(R Z6206 u104 104),Z2496,Z2496⟩,⟨Z3316,(R Z7181 u104 104),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3665,(R Z7522 u88 88),(R u65 Z32 65)⟩,⟨Z949,Z4876,Z949,Z949⟩,⟨(R u102 Z1957 102),Z5643,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6507 u104 104),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨Z249,Z3998,Z249,Z249⟩,⟨Z1135,(R Z5009 u76 76),Z1135,Z1135⟩,⟨(R u44 Z2148 44),Z5855,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R Z2989 u26 26),Z6707,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z459,(R Z4302 u22 22),Z459,Z459⟩,⟨Z1393,Z5168,Z1393,Z1393⟩,⟨Z2338,(R Z6075 u104 104),Z2338,Z2338⟩,⟨(R u118 Z3214 118),Z6983,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z723,Z4706,Z723,Z723⟩,⟨(R Z1627 u28 28),(R Z5315 u22 22),(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨(R u113 Z2527 113),Z6250,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3399,Z7245,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3742,(R Z7554 u88 88),(R u65 Z67 65)⟩,⟨Z977,Z4895,Z977,Z977⟩,⟨Z2022,Z5729,Z2022,Z2022⟩,⟨(R u118 Z2797 118),Z6554,(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4062 u76 76),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1191,(R Z5042 u76 76),Z1191,Z1191⟩,⟨Z2180,Z5939,Z2180,Z2180⟩,⟨(R u63 Z3037 63),(R Z6757 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4422,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1470,Z5192,Z1470,Z1470⟩,⟨Z2367,Z6128,Z2367,Z2367⟩,⟨(R u127 Z3250 127),(R Z7068 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4748 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1755 102),(R Z5369 u22 22),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2545 49),Z6290,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3488,(R Z7312 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,(R Z7712 u104 104),(R u65 Z127 65)⟩,⟨Z1012,(R Z4919 u76 76),Z1012,Z1012⟩,⟨Z2083,Z5817,Z2083,Z2083⟩,⟨(R u127 Z2849 127),Z6592,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4130,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1268 90),Z5061,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2238 u108 108),Z5992,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u92 Z3106 92),Z6815,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u15 Z634 15),Z4510,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1521 u22 22) u26 26),Z5220,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u102 Z2391 102),Z6166,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u63 Z3268 63),Z7133,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4772,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u36 Z1822 36),(R Z5406 u22 22),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2609 49),(R Z6352 u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3542,(R Z7363 u104 104),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,(R Z7490 u88 88),(R u65 Z20 65)⟩,⟨(R (R Z889 u22 22) u26 26),Z4807,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z1894 u38 38),Z5495,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2691,Z6412,Z2691,Z2691⟩⟩,⟨⟨(R u1 Z200 1),Z3883,(R Z7827 u104 104),(R u1 Z200 1)⟩,⟨Z1108,(R Z4955 u76 76),Z1108,Z1108⟩,⟨Z2136,Z5838,Z2136,Z2136⟩,⟨(R u113 Z2943 113),(R Z6651 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4238,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u90 Z1339 90),Z5116,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u44 (R u36 Z2260 36) 44),Z6038,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨Z3177,(R Z6903 u88 88),Z3177,Z3177⟩⟩,⟨⟨Z694,Z4660,Z694,Z694⟩,⟨Z1546,Z5300,Z1546,Z1546⟩,⟨(R (R Z2505 u104 104) u108 108),Z6212,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3324,Z7191,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3680,(R Z7530 u88 88),(R u1 Z38 1)⟩,⟨Z961,Z4880,Z961,Z961⟩,⟨(R u118 (R u102 Z1967 102) 118),Z5661,(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,⟨(R u113 Z2745 113),Z6534,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4022,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1153,(R Z5030 u76 76),Z1153,Z1153⟩,⟨(R u44 Z2152 44),Z5862,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u90 Z2995 90),Z6720,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4310 u22 22),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u92 Z1425 92),Z5174,(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨Z2345,Z6099,Z2345,Z2345⟩,⟨(R u118 Z3220 118),Z6998,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u15 Z734 15),Z4718,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1631 u28 28),(R Z5323 u22 22),(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R u113 Z2531 113),Z6260,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3418,(R Z7258 u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z88,Z3759,(R Z7581 u104 104),Z88⟩,⟨Z986,Z4899,Z986,Z986⟩,⟨(R Z2028 u104 104),Z5736,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2806,Z6559,Z2806,Z2806⟩⟩,⟨⟨Z300,(R Z4090 u76 76),Z300,Z300⟩,⟨Z1201,(R Z5046 u76 76),Z1201,Z1201⟩,⟨(R Z2185 u108 108),Z5962,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3051 127),(R Z6772 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z529 15),Z4454,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1491,(R Z5197 u22 22),Z1491,Z1491⟩,⟨(R u102 Z2376 102),Z6136,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3254 127),(R Z7085 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4752 u22 22),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u36 Z1770 36),(R Z5392 u22 22),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6306,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3496,(R Z7319 u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z139,Z3847,Z7727,Z139⟩,⟨Z1038,(R Z4926 u76 76),Z1038,Z1038⟩,⟨Z2107,Z5821,Z2107,Z2107⟩,⟨Z2859,(R Z6603 u104 104),Z2859,Z2859⟩⟩,⟨⟨Z353,Z4158,Z353,Z353⟩,⟨(R u92 (R u90 Z1315 90) 92),Z5070,(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨(R u44 (R u36 Z2244 36) 44),Z5998,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u92 Z3115 92),Z6835,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R u79 Z648 79),Z4530,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1530,Z5256,Z1530,Z1530⟩,⟨Z2401,Z6172,Z2401,Z2401⟩,⟨(R u63 Z3273 63),(R Z7154 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z793 79),Z4781,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u44 (R u36 Z1826 36) 44),(R Z5412 u22 22),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u113 Z2623 113),(R Z6363 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3557,Z7396,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,(R Z7498 u88 88),(R u65 Z24 65)⟩,⟨Z917,Z4838,Z917,Z917⟩,⟨(R u102 Z1900 102),Z5503,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2697 u100 100),Z6436,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u65 Z221 65),(R Z3911 u22 22),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u118 Z1112 118),(R Z4963 u76 76),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨(R u44 Z2140 44),Z5844,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u113 Z2955 113),Z6664,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4262 u22 22),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1357,Z5136,Z1357,Z1357⟩,⟨Z2300,Z6058,Z2300,Z2300⟩,⟨(R Z3199 u54 54),Z6943,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z706,Z4680,Z706,Z706⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5304,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2514 49),Z6224,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3328,(R Z7206 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3701,(R Z7536 u88 88),(R u1 Z43 1)⟩,⟨Z966,Z4885,Z966,Z966⟩,⟨(R (R u102 Z1972 102) u104 104),Z5694,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u118 Z2788 118),Z6539,(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨Z276,Z4038,Z276,Z276⟩,⟨(R Z1177 u88 88),(R Z5034 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2156,Z5866,Z2156,Z2156⟩,⟨(R u90 Z3006 90),Z6737,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z492,Z4338,Z492,Z492⟩,⟨(R u92 (R u90 Z1433 90) 92),Z5183,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨Z2351,Z6106,Z2351,Z2351⟩,⟨(R u63 Z3232 63),(R Z7019 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4733 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5349 u22 22),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2535 113),(R Z6268 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3452,Z7291,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3764,Z7688,(R u1 Z102 1)⟩,⟨(R u92 Z998 92),(R Z4904 u76 76),(R u92 Z998 92),(R u92 Z998 92)⟩,⟨(R u36 Z2037 36),Z5741,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u63 Z2824 63),Z6568,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4106 u76 76),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1247,(R Z5050 u76 76),Z1247,Z1247⟩,⟨Z2189,Z5970,Z2189,Z2189⟩,⟨(R u127 Z3062 127),(R Z6793 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4470,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1496,(R Z5204 u22 22),Z1496,Z1496⟩,⟨(R u102 Z2382 102),(R Z6144 u104 104),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3258 127),(R Z7092 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4762,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1812 u100 100),(R Z5398 u22 22),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6316,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3510,Z7343,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3858,(R Z7750 u104 104),(R u36 Z159 36)⟩,⟨(R Z1048 u22 22),(R Z4933 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2112,Z5825,Z2112,Z2112⟩,⟨(R Z2883 u54 54),Z6618,(R Z2883 u54 54),(R Z2883 u54 54)⟩⟩,⟨⟨Z366,Z4174,Z366,Z366⟩,⟨(R u90 Z1321 90),(R Z5077 u22 22),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u44 Z2248 44),(R Z6004 u104 104),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3128 63),Z6845,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4546,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1534,Z5265,Z1534,Z1534⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6182,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3293 127),Z7162,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4786 u22 22),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1830 36),(R Z5416 u22 22),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2634 113),(R Z6370 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3572,(R (R Z7404 u88 88) u104 104),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3637,(R (R Z7515 u88 88) u104 104),(R u65 Z28 65)⟩,⟨Z938,Z4855,Z938,Z938⟩,⟨Z1911,Z5601,Z1911,Z1911⟩,⟨(R u49 Z2719 49),Z6496,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3978,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1123 u88 88),(R Z5001 u76 76),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2144,Z5849,Z2144,Z2144⟩,⟨Z2965,Z6692,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z447 65),(R Z4290 u22 22),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u92 Z1369 92),Z5145,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2318,Z6066,Z2318,Z2318⟩,⟨(R Z3203 u54 54),(R (R Z6952 u88 88) u104 104),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z719,Z4690,Z719,Z719⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5309,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2521 49),Z6234,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3378,(R Z7214 u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3735,(R (R Z7546 u88 88) u104 104),(R u65 Z63 65)⟩,⟨Z971,Z4890,Z971,Z971⟩,⟨Z2002,Z5706,Z2002,Z2002⟩,⟨(R u118 (R u102 Z2793 102) 118),(R Z6544 u104 104),(R u118 (R u102 Z2793 102) 118),(R u118 (R u102 Z2793 102) 118)⟩⟩,⟨⟨Z285,(R Z4051 u76 76),Z285,Z285⟩,⟨Z1187,(R Z5038 u76 76),Z1187,Z1187⟩,⟨Z2170,Z5870,Z2170,Z2170⟩,⟨Z3012,Z6745,Z3012,Z3012⟩⟩,⟨⟨(R u90 Z504 90),Z4354,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1447,Z5188,Z1447,Z1447⟩,⟨Z2358,(R Z6114 u88 88),Z2358,Z2358⟩,⟨(R u63 Z3242 63),Z7042,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4740 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5361 u22 22),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2539 113),Z6280,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3460,(R Z7307 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3774,(R Z7698 u104 104),(R u65 Z116 65)⟩,⟨(R u92 Z1005 92),(R Z4914 u76 76),(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨(R u36 Z2047 36),Z5749,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u127 Z2840 127),Z6580,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4116 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1262 90),(R Z5054 u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2209,Z5980,Z2209,Z2209⟩,⟨(R u44 Z3085 44),(R (R Z6799 u88 88) u104 104),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R Z586 u28 28),Z4494,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z1503,Z5210,Z1503,Z1503⟩,⟨Z2387,Z6156,Z2387,Z2387⟩,⟨(R u127 Z3263 127),Z7125,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z765 15),Z4766,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1817,(R Z5402 u22 22),Z1817,Z1817⟩,⟨(R u113 Z2577 113),Z6328,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3522,Z7349,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z179,Z3868,Z7758,Z179⟩,⟨Z1057,(R (R Z4937 u22 22) u76 76),Z1057,Z1057⟩,⟨Z2119,Z5829,Z2119,Z2119⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6631 u104 104),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z377,(R Z4190 u22 22),Z377,Z377⟩,⟨(R u92 (R u90 Z1326 90) 92),(R Z5083 u22 22),(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨(R u44 Z2252 44),Z6019,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3153 127),(R Z6865 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z676,Z4630,Z676,Z676⟩,⟨(R u90 Z1538 90),Z5288,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6198,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3297 127),(R Z7174 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4792 u22 22),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u36 Z1834 36),Z5460,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2647,(R Z6378 u88 88),Z2647,Z2647⟩,⟨Z3589,Z7420,Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29358 ok29358)
