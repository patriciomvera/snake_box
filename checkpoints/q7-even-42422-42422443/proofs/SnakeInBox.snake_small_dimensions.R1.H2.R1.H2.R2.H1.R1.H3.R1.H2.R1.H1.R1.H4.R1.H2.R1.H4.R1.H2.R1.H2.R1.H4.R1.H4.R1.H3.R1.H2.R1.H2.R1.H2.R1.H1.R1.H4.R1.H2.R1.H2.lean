import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s18423 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12482773050) (lf 57349) (lf 57349)) (node (lf 102816082649227) (lf 111060607123476) (lf 102816082649227) (lf 102816082649227)) (lf 794719) (lf 3424553)) (node (node (lf 79174032212100) (lf 891817738707189768) (lf 79174032212100) (lf 79174032212100)) (node (lf 35738222026781) (lf 108863060230186) (lf 35738222026781) (lf 35738222026781)) (lf 9076870068535266164902) (lf 3285391)) (node (node (lf 14161436819) (lf 12819251250) (lf 14161436819) (lf 14161436819)) (node (lf 1712325) (lf 9002956971651933814852) (lf 1712325) (lf 1712325)) (lf 1085498367919587536) (lf 954870335063883822)) (node (node (lf 12684861589) (lf 1062977062656868447) (lf 12684861589) (lf 12684861589)) (lf 64327135043605) (lf 16980484285) (lf 117657408552976))) (node (node (node (lf 1335435) (lf 16912449600) (lf 1335435) (lf 1335435)) (node (lf 7315365901) (lf 8560235087493820203028) (lf 7315365901) (lf 7315365901)) (lf 876647) (lf 3375425)) (node (node (lf 1946296333) (lf 882782499154460684) (lf 1946296333) (lf 1946296333)) (node (lf 516143) (lf 107764756545596) (lf 516143) (lf 516143)) (lf 16108036324) (lf 3187075)) (node (node (lf 5838921751) (lf 15839518828) (lf 5838921751) (lf 5838921751)) (lf 113813078204559) (lf 9224480056519836713138) (lf 1080966176089964602)) (node (node (lf 1269911) (lf 97865662087176) (lf 1269911) (lf 1269911)) (lf 134704470204565) (lf 2056439) (lf 102265050841116))) (node (node (node (lf 13221568645) (lf 119861129461846) (lf 13221568645) (lf 13221568645)) (node (lf 11289920815357025861650) (lf 13556596772) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 1990851) (lf 3162443)) (node (node (lf 11745222795) (lf 1004418175557320724) (lf 11745222795) (lf 11745222795)) (node (lf 1728707) (lf 114362497499206) (lf 1728707) (lf 1728707)) (lf 16175177963) (lf 119857706909763)) (node (node (lf 1777825) (lf 1004418178778546244) (lf 1777825) (lf 1777825)) (lf 16174948559) (lf 8121147479) (lf 16912769148)) (node (node (lf 1319069) (lf 7231790286609372577804) (lf 1319069) (lf 1319069)) (lf 66526426882133) (lf 8657969217) (lf 442408))) (node (node (node (lf 13355835527) (lf 8855392031758801862734) (lf 13355835527) (lf 13355835527)) (node (lf 94905178124558541550600218) (lf 1099005860212703268) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16443613413) (lf 3440987)) (node (node (lf 114908697043081) (lf 134155384815652) (lf 114908697043081) (lf 114908697043081)) (node (lf 1035945575395639430) (lf 129756868477016) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16040911023) (lf 1080953530431176720)) (node (node (lf 8043618171440365453450) (lf 1004421477716131914) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 133605092909203) (lf 16980599003) (lf 1080983770423492698)) (node (node (lf 56628003282983) (lf 129751768203276) (lf 56628003282983) (lf 56628003282983)) (lf 14698569883) (lf 3522833) (lf 11677466670)))) (node (node (node (node (lf 155659) (lf 119859250413626) (lf 155659) (lf 155659)) (node (lf 1053937981793255562) (lf 127553281785876) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 1843423) (lf 3457325)) (node (node (lf 5033287691) (lf 1004418174752014344) (lf 5033287691) (lf 5033287691)) (node (lf 68723570860061) (lf 118758665027626) (lf 68723570860061) (lf 68723570860061)) (lf 66527500738601) (lf 3482023)) (node (node (lf 1243039678521843730) (lf 14966816828) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 15906513037) (lf 7969939304621831503942) (lf 15906513037) (lf 15906513037)) (lf 1990771) (lf 116561319460918)) (node (node (lf 270351) (lf 76974940848136) (lf 270351) (lf 270351)) (lf 14295916741) (lf 1056863) (lf 9664659472))) (node (node (node (lf 872488965) (lf 117661569302606) (lf 872488965) (lf 872488965)) (node (lf 11142328850567594819598) (lf 765703198936973348) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1892581) (lf 3506497)) (node (node (lf 10537246859) (lf 1004418175020449804) (lf 10537246859) (lf 10537246859)) (node (lf 1441222253865320508) (lf 115461338054716) (lf 1441222253865320508) (lf 1441222253865320508)) (lf 16846266603) (lf 3416479)) (node (node (lf 14429642899) (lf 1004410480989077554) (lf 14429642899) (lf 14429642899)) (lf 8781650092566125297806) (lf 112434676557187077582389332) (lf 1597504)) (node (node (lf 1237135) (lf 111059801817096) (lf 1237135) (lf 1237135)) (lf 47834326425623) (lf 2023615) (lf 113260167282716))) (node (node (node (lf 882786900221427845) (lf 138552827412566) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1089973376418857106) (lf 15570108452) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 7852597349) (lf 3244369)) (node (node (lf 13892968591) (lf 122606955348004) (lf 13892968591) (lf 13892968591)) (node (lf 1459221259480481796) (lf 134153707094086) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 1135039063399416036) (lf 89619861782544)) (node (node (lf 3959660571) (lf 1062972120760156228) (lf 3959660571) (lf 3959660571)) (lf 16175079633) (lf 16577781975) (lf 981897981551394894)) (node (node (lf 15100813457) (lf 846753699786424332) (lf 15100813457) (lf 15100813457)) (lf 1549304248956297300) (lf 17248952545) (lf 138546787123240))) (node (node (node (lf 7305658333200028598407) (lf 9298239993616737894484) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 138001394393259) (lf 103365233573926) (lf 138001394393259) (lf 138001394393259)) (lf 7047274567) (lf 3375457)) (node (node (lf 936836693155233932) (lf 1004410480183771174) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 12175256455500754599946) (lf 134156257230956) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 62129722695761) (lf 89620667088924)) (node (node (lf 10478020867438799962132) (lf 1004421478118785104) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 8929206032956583854226) (lf 2072701) (lf 123158389522528)) (node (node (lf 1035923583015338118) (lf 7748515293456293724172) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1794261) (lf 3293461) (lf 11677925422)))) (node (node (node (node (lf 1204357) (lf 9298167921729048674362) (lf 1204357) (lf 1204357)) (node (lf 2885984269) (lf 7748515297854340235284) (lf 2885984269) (lf 2885984269)) (lf 12987084341976450662480) (lf 3162419)) (node (node (lf 11476770955) (lf 122604942032908) (lf 11476770955) (lf 11476770955)) (node (lf 8389107741) (lf 7969840210036866383914) (lf 8389107741) (lf 8389107741)) (lf 13282196222757368004648) (lf 3277173)) (node (node (lf 1220755) (lf 14966931530) (lf 1220755) (lf 1220755)) (node (lf 1941645) (lf 9002947967751213940810) (lf 1941645) (lf 1941645)) (lf 7718199347) (lf 123158389325878)) (node (node (lf 188431) (lf 7748299118475156291592) (lf 188431) (lf 188431)) (lf 134704470319253) (lf 974959) (lf 8855391997673941401616))) (node (node (node (lf 1409392645) (lf 13825409102) (lf 1409392645) (lf 1409392645)) (node (lf 131403384938639) (lf 846770192460890148) (lf 131403384938639) (lf 131403384938639)) (lf 1876131) (lf 3195205)) (node (node (lf 702640716170477700) (lf 1099000914021089292) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1597507) (lf 108864805060676) (lf 1597507) (lf 1597507)) (lf 16040943787) (lf 3359103)) (node (node (lf 1237129) (lf 1004418177570586674) (lf 1237129) (lf 1237129)) (lf 62128917192783) (lf 13724936103172250566740) (lf 14228676692)) (node (node (lf 8191210140627507527822) (lf 129751499767816) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 118211661586583) (lf 8658067577) (lf 123155772080156))) (node (node (node (lf 4764852231) (lf 138553095848026) (lf 4764852231) (lf 4764852231)) (node (lf 1548437) (lf 1062952873400696868) (lf 1548437) (lf 1548437)) (lf 7315693637) (lf 3342675)) (node (node (lf 44531361882121) (lf 122608700391460) (lf 44531361882121) (lf 44531361882121)) (node (lf 1026937276495052932) (lf 115462680232016) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 7449731119) (lf 13087408144)) (node (node (lf 10537361547) (lf 1004418178912763974) (lf 10537361547) (lf 10537361547)) (lf 1080987069898670224) (lf 13872528070710259515496) (lf 1135020368882270286)) (node (node (lf 417827) (lf 6936741460621285212172) (lf 417827) (lf 417827)) (lf 15101272277) (lf 3219847) (lf 14630469672))) (node (node (node (lf 9740061023700435124228) (lf 9298167937122211463254) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 138001260044443) (lf 118758396592166) (lf 138001260044443) (lf 138001260044443)) (lf 16577798375) (lf 3490145)) (node (node (lf 1543675923) (lf 1004421475300212774) (lf 1543675923) (lf 1543675923)) (node (lf 13893197963) (lf 9002956967253887303740) (lf 13893197963) (lf 13893197963)) (lf 132507192107241) (lf 13087506460)) (node (node (lf 103914386186381) (lf 1004421478253002834) (lf 103914386186381) (lf 103914386186381)) (lf 64327403610195) (lf 14020102025499227553852) (lf 85771570872336)) (node (node (lf 57727112241161) (lf 882786895388770324) (lf 57727112241161) (lf 57727112241161)) (lf 1843413) (lf 3522845) (lf 524342)))) (node (node (node (node (lf 1204359) (lf 14630469696) (lf 1204359) (lf 1204359)) (node (lf 7315218445) (lf 9002902902068126203924) (lf 7315218445) (lf 7315218445)) (lf 15101272273) (lf 3391803)) (node (node (lf 13624500363) (lf 12818939916) (lf 13624500363) (lf 13624500363)) (node (lf 138551150198940) (lf 115460666966066) (lf 138551150198940) (lf 138551150198940)) (lf 131957033582820) (lf 3424633)) (node (node (lf 1220741) (lf 15570821224) (lf 1220741) (lf 1220741)) (node (lf 61028331806795) (lf 9002984000946279481426) (lf 61028331806795) (lf 61028331806795)) (lf 16443662515) (lf 927843788759089210)) (node (node (lf 1319063) (lf 91268592222216) (lf 1319063) (lf 1319063)) (lf 134704738771141) (lf 2105591) (lf 1134992876326158364))) (node (node (node (lf 4630683653) (lf 123159530176596) (lf 4630683653) (lf 4630683653)) (node (lf 1071961176664227982) (lf 11945787428) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1892515) (lf 3342661)) (node (node (lf 9731956875) (lf 1004400583371014164) (lf 9731956875) (lf 9731956875)) (node (lf 680003) (lf 118760409858116) (lf 680003) (lf 680003)) (lf 1941613) (lf 3539327)) (node (node (lf 1220745) (lf 1062952873400983612) (lf 1220745) (lf 1220745)) (lf 1513271053890756686) (lf 16980549845) (lf 15033983072)) (node (node (lf 6509830173) (lf 8560226073697495678984) (lf 6509830173) (lf 6509830173)) (lf 9076798002144061472918) (lf 8658034801) (lf 8265105201110486532124))) (node (node (node (lf 10134560903) (lf 16107110512) (lf 10134560903) (lf 10134560903)) (node (lf 11437512784544503480342) (lf 1098986069003108388) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 6778560549) (lf 3211609)) (node (node (lf 10035389081661512712200) (lf 122610042732580) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 118211393151111) (lf 134154378182736) (lf 118211393151111) (lf 118211393151111)) (lf 16175194287) (lf 981874338628845584)) (node (node (lf 14698111123) (lf 1099000917913403462) (lf 14698111123) (lf 14698111123)) (lf 102158438020456222074355730) (lf 8389615707) (lf 1008923977362178134)) (node (node (lf 6778331173) (lf 107761535320076) (lf 6778331173) (lf 6778331173)) (lf 12765570287405265141786) (lf 3293449) (lf 16912449576))) (node (node (node (lf 1188972292932182022) (lf 860280996443275272) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 9224227824150619963546) (lf 7969840207837843128358) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16040911015) (lf 3260771)) (node (node (lf 12013707411) (lf 1004418177033715754) (lf 12013707411) (lf 12013707411)) (node (lf 13624713357) (lf 9002920942854914785348) (lf 13624713357) (lf 13624713357)) (lf 132507057856721) (lf 119857706909736)) (node (node (lf 10805813389) (lf 1099000918718709842) (lf 10805813389) (lf 10805813389)) (lf 64327135158293) (lf 17249050869) (lf 9664200720)) (node (node (lf 3959808043) (lf 93468420816916) (lf 3959808043) (lf 3959808043)) (lf 1745053) (lf 3260709) (lf 16107044918))))) (node (node (node (node (node (lf 155653) (lf 1008908577555349562) (lf 155653) (lf 155653)) (node (lf 129205167055019) (lf 114359142055956) (lf 129205167055019) (lf 129205167055019)) (lf 778331) (lf 3457321)) (node (node (lf 1138699) (lf 1004411577682149384) (lf 1138699) (lf 1138699)) (node (lf 68723839311931) (lf 111062083518506) (lf 68723839311931) (lf 68723839311931)) (lf 1908841) (lf 3375473)) (node (node (lf 7748434236364146507923) (lf 14966734898) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 14027366541) (lf 9003056050843736145988) (lf 14027366541) (lf 14027366541)) (lf 1153054011731837136) (lf 102265520603190)) (node (node (lf 12684861581) (lf 1099008066416705644) (lf 12684861581) (lf 12684861581)) (lf 14564368595) (lf 9445872513900345131196) (lf 119856431841296))) (node (node (node (lf 1597579) (lf 1008923970718318656) (lf 1597579) (lf 1597579)) (node (lf 1351139265865924620) (lf 9002956945263654748180) (lf 1351139265865924620) (lf 1351139265865924620)) (lf 942183) (lf 3408193)) (node (node (lf 9887580933094851559428) (lf 1004410478438940684) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1564859) (lf 108864268189756) (lf 1564859) (lf 1564859)) (lf 7315742795) (lf 3219847)) (node (node (lf 1237139) (lf 16375513183) (lf 1237139) (lf 1237139)) (lf 131405532684431) (lf 2007157) (lf 1080971125435793466)) (node (node (lf 1269903) (lf 103363220307976) (lf 1269903) (lf 1269903)) (lf 9002984002601856041108) (lf 2056431) (lf 8264979100320919928860))) (node (node (node (lf 10000375941) (lf 123159664394326) (lf 10000375941) (lf 10000375941)) (node (lf 12550824083) (lf 13959299108) (lf 12550824083) (lf 12550824083)) (lf 8929278100447367282850) (lf 3195211)) (node (node (lf 13892706443) (lf 1062930883168428052) (lf 13892706443) (lf 13892706443)) (node (lf 1613893) (lf 118760544075846) (lf 1613893) (lf 1613893)) (lf 16175177957) (lf 138549404860483)) (node (node (lf 1777801) (lf 1004421477313478724) (lf 1777801) (lf 1777801)) (lf 14027448465) (lf 8121147447) (lf 16913031292)) (node (node (lf 10805813393) (lf 7748299120674179547148) (lf 10805813393) (lf 10805813393)) (lf 66526963769431) (lf 8657838145) (lf 12482723880))) (node (node (node (lf 11208417415) (lf 8265105231896812109908) (lf 11208417415) (lf 11208417415)) (node (lf 103916399648939) (lf 93469628776486) (lf 103916399648939) (lf 103916399648939)) (lf 15906676933) (lf 3490139)) (node (node (lf 114909770817673) (lf 12819152934) (lf 114909770817673) (lf 114909770817673)) (node (lf 8486466157489704943750) (lf 134154915053656) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16040714415) (lf 1134996725959720976)) (node (node (lf 1286173) (lf 1044946171204460618) (lf 1286173) (lf 1286173)) (lf 8929206034056162730178) (lf 16980598971) (lf 1135026965952036954)) (node (node (lf 56628540137479) (lf 134149814779916) (lf 56628540137479) (lf 56628540137479)) (lf 16846119067) (lf 3178773) (lf 116559910174766)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123157785346106) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1053944578863022218) (lf 129752305074196) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 1827035) (lf 3359023)) (node (node (lf 5033517067) (lf 1004421473286946824) (lf 5033517067) (lf 5033517067)) (node (lf 4362575901) (lf 127554758180906) (lf 4362575901) (lf 4362575901)) (lf 66528037642281) (lf 3506545)) (node (node (lf 1243039678052057092) (lf 13154902084) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1941701) (lf 9002956972751445442630) (lf 1941701) (lf 1941701)) (lf 8255348851) (lf 117660831105078)) (node (node (lf 778273) (lf 666607514057605128) (lf 778273) (lf 778273)) (lf 16443416787) (lf 1007735) (lf 138548129792016))) (node (node (node (lf 1409359877) (lf 119860592590926) (lf 1409359877) (lf 1409359877)) (node (lf 96218744414351) (lf 11140382756) (lf 96218744414351) (lf 96218744414351)) (lf 1925349) (lf 3522881)) (node (node (lf 9731940485) (lf 1004421473555382284) (lf 9731940485) (lf 9731940485)) (node (lf 11806492703664705601568) (lf 118759872987196) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 15906726091) (lf 3441021)) (node (node (lf 14429642887) (lf 1004411580500721714) (lf 14429642887) (lf 14429642887)) (lf 8781650092566125265038) (lf 13724936103172250681428) (lf 138549404860480)) (node (node (lf 1826967) (lf 114358336749576) (lf 1826967) (lf 1826967)) (lf 103367511432038939215151126) (lf 1958111) (lf 116558702215196))) (node (node (node (lf 1105927) (lf 123159932829786) (lf 1105927) (lf 1105927)) (node (lf 1548467) (lf 15838576676) (lf 1548467) (lf 1548467)) (lf 7047258181) (lf 3162451)) (node (node (lf 7600842263877932630150) (lf 1564708) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11953940565910645915652) (lf 118760812511306) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1957999) (lf 837759150552727568)) (node (node (lf 6107144219) (lf 1099000917779185732) (lf 6107144219) (lf 6107144219)) (lf 15101206673) (lf 135805928259798) (lf 1008919577168183374)) (node (node (lf 1335331) (lf 972854491231846412) (lf 1335331) (lf 1335331)) (lf 123709622509781) (lf 141304157569248) (lf 13825065000))) (node (node (node (lf 1122313) (lf 8265123247394833252438) (lf 1122313) (lf 1122313)) (node (lf 138001394393243) (lf 107763280150566) (lf 138001394393243) (lf 138001394393243)) (lf 7047274535) (lf 3408225)) (node (node (lf 936836693155233928) (lf 1004411579695415334) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12175328513094792527882) (lf 7748515319844572790844) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 13577380161132323242088) (lf 837759151358033948)) (node (node (lf 10478020867438799962124) (lf 1062972121565462608) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 8929206034056095482002) (lf 68727329366077) (lf 1135030264486920288)) (node (node (lf 126455045701766) (lf 9002893890470824935436) (lf 126455045701766) (lf 126455045701766)) (lf 16980336853) (lf 3326229) (lf 138550143057966)))) (node (node (node (node (lf 1335429) (lf 13825065024) (lf 1335429) (lf 1335429)) (node (lf 7315218469) (lf 7969876226739257507860) (lf 7315218469) (lf 7315218469)) (lf 12987084341976450662432) (lf 3326259)) (node (node (lf 13624254603) (lf 1004393985764278284) (lf 13624254603) (lf 13624254603)) (node (lf 12685107357) (lf 8707709972986590625834) (lf 12685107357) (lf 12685107357)) (lf 13282196226605860044840) (lf 3309941)) (node (node (lf 14295408787) (lf 14966980688) (lf 14295408787) (lf 14295408787)) (node (lf 1062963874826322060) (lf 9002983996548232970314) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 16577896691) (lf 138549404860470)) (node (node (lf 778263) (lf 9002677715489687502856) (lf 778263) (lf 778263)) (lf 14564368581) (lf 974943) (lf 9298113855443775946768))) (node (node (node (lf 2483134469) (lf 138552290541646) (lf 2483134469) (lf 2483134469)) (node (lf 855780147877691534) (lf 936842186350477348) (lf 855780147877691534) (lf 855780147877691534)) (lf 1925351) (lf 3227973)) (node (node (lf 3154255887) (lf 1004393986301149204) (lf 3154255887) (lf 3154255887)) (node (lf 565315) (lf 111063828348996) (lf 565315) (lf 565315)) (lf 16846250155) (lf 3383707)) (node (node (lf 1777815) (lf 1062972119552196658) (lf 1777815) (lf 1777815)) (lf 53331750412305) (lf 16980549875) (lf 14362894422)) (node (node (lf 1318945) (lf 134149546344456) (lf 1318945) (lf 1318945)) (lf 9076798002144061571270) (lf 8658067569) (lf 131951865233436))) (node (node (node (lf 4764917767) (lf 131956428636256) (lf 4764917767) (lf 4764917767)) (node (lf 2007229) (lf 945863679390810148) (lf 2007229) (lf 2007229)) (lf 7315693605) (lf 3359063)) (node (node (lf 10035172900632860393480) (lf 122608834625572) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12027736546106338197510) (lf 118761215164496) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16175194347) (lf 927831143100301328)) (node (node (lf 12550643867) (lf 1004421477447696454) (lf 12550643867) (lf 12550643867)) (lf 1728595) (lf 13872528070710259515480) (lf 1008922877850550356)) (node (node (lf 1368227) (lf 7969759128750899150860) (lf 1368227) (lf 1368227)) (lf 123159866687700) (lf 3285391) (lf 15033172008))) (node (node (node (lf 1188959098322862084) (lf 14965792804) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 7010609527555859234970) (lf 127554489745446) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 15638257863) (lf 3514795)) (node (node (lf 3422724115) (lf 1099000915765919782) (lf 3422724115) (lf 3422724115)) (node (lf 8634058124478159274122) (lf 8560262131081817030716) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 132507192107217) (lf 10939269160)) (node (node (lf 10537361549) (lf 1062964968028889170) (lf 10537361549) (lf 10537361549)) (lf 48933972369429) (lf 139105067245805) (lf 9664004112)) (node (node (lf 57727112224777) (lf 945837291111481364) (lf 57727112224777) (lf 57727112224777)) (lf 2072801) (lf 3359007) (lf 13825065014)))) (node (node (node (node (lf 1335431) (lf 15033172032) (lf 1335431) (lf 1335431)) (node (lf 4093943821) (lf 7748542319452104507412) (lf 4093943821) (lf 4093943821)) (lf 9445746397715736690848) (lf 3506491)) (node (node (lf 7453250302387237781643) (lf 14966423564) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 532543) (lf 118759201898546) (lf 532543) (lf 532543)) (lf 131957033582820) (lf 3449251)) (node (node (lf 14295408773) (lf 15571083368) (lf 14295408773) (lf 14295408773)) (node (lf 61028197556295) (lf 9003056058540317540434) (lf 61028197556295) (lf 61028197556295)) (lf 16577880275) (lf 927848738104918074)) (node (node (lf 1319055) (lf 7674593206973476683784) (lf 1319055) (lf 1319055)) (lf 16443416773) (lf 2105583) (lf 95667980976156))) (node (node (node (lf 4630814725) (lf 131955623329876) (lf 4630814725) (lf 4630814725)) (node (lf 8781505959233624260750) (lf 12616957988) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1990891) (lf 3162439)) (node (node (lf 9731956871) (lf 1004410478975811604) (lf 9731956871) (lf 9731956871)) (node (lf 1614019) (lf 127556503011396) (lf 1614019) (lf 1614019)) (lf 7584194661) (lf 89620667195420)) (node (node (lf 14563844233) (lf 1004411581708681284) (lf 14563844233) (lf 14563844233)) (lf 1513271052884099088) (lf 16443547861) (lf 16107462768)) (node (node (lf 4362346513) (lf 9002956938666584981512) (lf 4362346513) (lf 4362346513)) (lf 9076798001593970114710) (lf 8658034785) (lf 1008892086491807772))) (node (node (node (lf 11208302727) (lf 138554572243056) (lf 11208302727) (lf 11208302727)) (node (lf 1531963) (lf 1044949469739221028) (lf 1531963) (lf 1531963)) (lf 15906709733) (lf 3277145)) (node (node (lf 79724190736521) (lf 127550328922148) (lf 79724190736521) (lf 79724190736521)) (node (lf 1035945575865442498) (lf 129756465823826) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 16040943823) (lf 981891930814890000)) (node (node (lf 12550627467) (lf 1004417079669555274) (lf 12550627467) (lf 12550627467)) (lf 120410953392339) (lf 8389615675) (lf 1080981571400237142)) (node (node (lf 10773348921001831055364) (lf 114358605185036) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 12765696389844703002650) (lf 3244301) (lf 1008922871206674472))) (node (node (node (lf 1188972292932182020) (lf 12818907144) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 9224227823600260169882) (lf 8560226090190170095654) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16577781959) (lf 3342691)) (node (node (lf 14161191059) (lf 1004421475568648234) (lf 14161191059) (lf 14161191059)) (node (lf 1941707) (lf 9002947964452679057476) (lf 1941707) (lf 1941707)) (lf 141303419314385) (lf 123156241842216)) (node (node (lf 12684894365) (lf 1062968266563772504) (lf 12684894365) (lf 12684894365)) (lf 64327403610181) (lf 17249050813) (lf 1008885487811166224)) (node (node (lf 3154468875) (lf 103364025614356) (lf 3154468875) (lf 3154468875)) (lf 2072733) (lf 3309861) (lf 983094))))) (node (node (node (node (node (lf 90119) (lf 113262180548666) (lf 90119) (lf 90119)) (node (lf 837765199679471754) (lf 115458653700116) (lf 837765199679471754) (lf 837765199679471754)) (lf 778327) (lf 3375405)) (node (node (lf 2885787659) (lf 909832137216704520) (lf 2885787659) (lf 2885787659)) (node (lf 4094124061) (lf 114360618450986) (lf 4094124061) (lf 4094124061)) (lf 66527500754985) (lf 3441009)) (node (node (lf 1220629) (lf 12819333180) (lf 1220629) (lf 1220629)) (node (lf 1941713) (lf 9003074065242245660740) (lf 1941713) (lf 1941713)) (lf 1153054011731804368) (lf 107214866432054)) (node (node (lf 6936696433977169445004) (lf 5460866824533992112136) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 119311307530437) (lf 1056891) (lf 123154966773776))) (node (node (node (lf 1335443) (lf 1135030259721961536) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 8560262109091584475156) (lf 1433647) (lf 1433647)) (lf 942187) (lf 3440961)) (node (node (lf 86321394720907) (lf 1004411577950584844) (lf 86321394720907) (lf 86321394720907)) (node (lf 1564847) (lf 111063291478076) (lf 1564847) (lf 1564847)) (lf 7181262891) (lf 3375485)) (node (node (lf 1237127) (lf 16376389748) (lf 1237127) (lf 1237127)) (lf 8781650092566125297862) (lf 68727597867109) (lf 1135014320964337722)) (node (node (lf 1564827) (lf 107761266884616) (lf 1564827) (lf 1564827)) (lf 1761367) (lf 2056383) (lf 10469507100))) (node (node (node (lf 13221601413) (lf 131955757547606) (lf 13221601413) (lf 13221601413)) (node (lf 16308986035) (lf 14093533220) (lf 16308986035) (lf 16308986035)) (lf 1876069) (lf 3244363)) (node (node (lf 11745222791) (lf 1099000914557960212) (lf 11745222791) (lf 11745222791)) (node (lf 1459221260487139394) (lf 127556637229126) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 16980517101) (lf 734172510832263184)) (node (node (lf 972865490509791368) (lf 1044942872669577284) (lf 972865490509791368) (lf 972865490509791368)) (lf 132506252353743) (lf 7986667575) (lf 954876383787122766)) (node (node (lf 1319057) (lf 9002677717688710758412) (lf 1319057) (lf 1319057)) (lf 66526963769429) (lf 17249050865) (lf 524328))) (node (node (node (lf 13355901063) (lf 8855446078252865290324) (lf 13355901063) (lf 13355901063)) (node (lf 138001394393267) (lf 8560054953404329705510) (lf 138001394393267) (lf 138001394393267)) (lf 16443547845) (lf 3539291)) (node (node (lf 720655664502898824) (lf 14966636582) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1663051) (lf 129757942218856) (lf 1663051) (lf 1663051)) (lf 8855513644349823500462) (lf 1135014318145765392)) (node (node (lf 33537050976269) (lf 1099000918181838922) (lf 33537050976269) (lf 33537050976269)) (lf 8043744303020015894674) (lf 16846119099) (lf 1080987066810892384)) (node (node (lf 95668720124038) (lf 7969840193544191967244) (lf 95668720124038) (lf 95668720124038)) (lf 9224371956382669815962) (lf 3195157) (lf 119858445107246)))) (node (node (node (node (lf 1106053) (lf 138550948364346) (lf 1106053) (lf 1106053)) (node (lf 8633913991695749628042) (lf 134150351650836) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 1827031) (lf 3506479)) (node (node (lf 9597722763) (lf 1062954524547579912) (lf 9597722763) (lf 9597722763)) (node (lf 8389140541) (lf 129753781469226) (lf 8389140541) (lf 8389140541)) (lf 13282196226605860044900) (lf 3539313)) (node (node (lf 10182981046450943836164) (lf 14966882372) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1613965) (lf 9002983994349209714758) (lf 1613965) (lf 1613965)) (lf 7852679251) (lf 119857706909750)) (node (node (lf 221199) (lf 81372987424776) (lf 221199) (lf 221199)) (lf 14295916693) (lf 1007727) (lf 7822347307946563190800))) (node (node (node (lf 2483101701) (lf 123159127523406) (lf 2483101701) (lf 2483101701)) (node (lf 131403384971431) (lf 936839987327189028) (lf 131403384971431) (lf 131403384971431)) (lf 1990885) (lf 3547567)) (node (node (lf 10537279629) (lf 1062954524816015372) (lf 10537279629) (lf 10537279629)) (node (lf 11806492703664705601568) (lf 127555966140476) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 15906726059) (lf 3506557)) (node (node (lf 1237141) (lf 1004413779524010034) (lf 1237141) (lf 1237141)) (lf 8781650092016033906830) (lf 13724918087124272316500) (lf 13825064995)) (node (node (lf 1564815) (lf 118756383326216) (lf 1564815) (lf 1564815)) (lf 119311441748167) (lf 1958079) (lf 117658213859356))) (node (node (node (lf 2617319431) (lf 131956025983066) (lf 2617319431) (lf 2617319431)) (node (lf 1466517) (lf 16375513124) (lf 1466517) (lf 1466517)) (lf 7047258149) (lf 3227987)) (node (node (lf 1187857) (lf 1826852) (lf 1187857) (lf 1187857)) (node (lf 11953940565910645915652) (lf 127556905664586) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 7584211023) (lf 878304191582781456)) (node (node (lf 6107389979) (lf 1004413780866187334) (lf 6107389979) (lf 6107389979)) (lf 16174948497) (lf 66528306077785) (lf 1008919579315667022)) (node (node (lf 303139) (lf 91268860657676) (lf 303139) (lf 303139)) (lf 14564384981) (lf 3162371) (lf 14227767336))) (node (node (node (lf 22541129293831) (lf 8855446079352376918102) (lf 22541129293831) (lf 22541129293831)) (node (lf 102816351084699) (lf 108862791794726) (lf 102816351084699) (lf 102816351084699)) (lf 6912794663) (lf 3440993)) (node (node (lf 936836693155217544) (lf 1004413778718703654) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 14698537163) (lf 9002893916859104002108) (lf 14698537163) (lf 14698537163)) (lf 13577380161132323242064) (lf 89620667170844)) (node (node (lf 10478020865789331144716) (lf 1098992666072973375) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 1744981) (lf 14020102025499227619436) (lf 131954482544752)) (node (node (lf 22542605918217) (lf 9002956940865608237068) (lf 22542605918217) (lf 22542605918217)) (lf 2072795) (lf 3391773) (lf 9298113871936450363438)))) (node (node (node (node (lf 1597573) (lf 14227767360) (lf 1597573) (lf 1597573)) (node (lf 4093992973) (lf 8560172037099036901396) (lf 4093992973) (lf 4093992973)) (lf 12987084341976450596896) (lf 3424567)) (node (node (lf 11476787339) (lf 860280996711710732) (lf 11476787339) (lf 11476787339)) (node (lf 16980091067) (lf 103366038880306) (lf 16980091067) (lf 16980091067)) (lf 13282196226605860028456) (lf 3252619)) (node (node (lf 10537312403) (lf 14966997074) (lf 10537312403) (lf 10537312403)) (node (lf 1695823) (lf 9003074068540780544074) (lf 1695823) (lf 1695823)) (lf 16846332147) (lf 102265520652346)) (node (node (lf 86441664369572614215221262) (lf 9127100424) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 16443449557) (lf 115457138689183988937637950) (lf 85766202261532))) (node (node (node (lf 4630618117) (lf 117661971955796) (lf 4630618117) (lf 4630618117)) (node (lf 1071961176664260774) (lf 972870983906312228) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1990887) (lf 3260741)) (node (node (lf 5301739535) (lf 12819005460) (lf 5301739535) (lf 5301739535)) (node (lf 581699) (lf 114362363281476) (lf 581699) (lf 581699)) (lf 15772246187) (lf 3408255)) (node (node (lf 1319061) (lf 1004411581171810364) (lf 1319061) (lf 1319061)) (lf 62127843434513) (lf 16443662549) (lf 14631329882)) (node (node (lf 2214830097) (lf 7748515291257270468616) (lf 2214830097) (lf 2214830097)) (lf 8191327264458147414166) (lf 8658067553) (lf 10469965852))) (node (node (node (lf 4765048839) (lf 15033368672) (lf 4765048839) (lf 4765048839)) (node (lf 2007189) (lf 1044942872669356068) (lf 2007189) (lf 2007189)) (lf 7852564549) (lf 3408215)) (node (node (lf 10035389081661512728588) (lf 111057050353700) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 12027736550504384708614) (lf 127557308317776) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16175194343) (lf 954870333050617872)) (node (node (lf 14698127515) (lf 1062972120894373958) (lf 14698127515) (lf 14698127515)) (lf 50033618231379) (lf 13872528070710259417176) (lf 1080980471888609364)) (node (node (lf 1400995) (lf 97865930522636) (lf 1400995) (lf 1400995)) (lf 1794139) (lf 3211529) (lf 16107044904))) (node (node (node (lf 9740061023700435124228) (lf 134155384815679) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 9224227824150620029098) (lf 129753513033766) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 15638257831) (lf 3539297)) (node (node (lf 5570207763) (lf 12819185706) (lf 5570207763) (lf 5570207763)) (node (lf 14027415693) (lf 7969885260326791331908) (lf 14027415693) (lf 14027415693)) (lf 132507192074449) (lf 1335336)) (node (node (lf 12684861595) (lf 1062972121699680338) (lf 12684861595) (lf 12684861595)) (lf 64327135158341) (lf 16980599029) (lf 9664118800)) (node (node (lf 1333122667058085924) (lf 1098959680723779604) (lf 1333122667058085924) (lf 1333122667058085924)) (lf 1843357) (lf 3490079) (lf 14227767350)))) (node (node (node (node (lf 1597575) (lf 16107044928) (lf 1597575) (lf 1597575)) (node (lf 7315365925) (lf 7748569341049868779540) (lf 7315365925) (lf 7315365925)) (lf 843877) (lf 3522875)) (node (node (lf 1155085) (lf 1004400582834143244) (lf 1155085) (lf 1155085)) (node (lf 516155) (lf 127555295051826) (lf 516155) (lf 516155)) (lf 15638249700) (lf 3506553)) (node (node (lf 1745045) (lf 15839256684) (lf 1745045) (lf 1745045)) (node (lf 131405666967751) (lf 9003056061838852423768) (lf 131405666967751) (lf 131405666967751)) (lf 16846315731) (lf 1008908582051905594)) (node (node (lf 1564833) (lf 93467615510536) (lf 1564833) (lf 1564833)) (lf 14295802005) (lf 2105567) (lf 10469425180))) (node (node (node (lf 9463472261) (lf 14228062292) (lf 9463472261) (lf 9463472261)) (node (lf 1466419) (lf 13153894436) (lf 1466419) (lf 1466419)) (lf 1925315) (lf 3211591)) (node (node (lf 11745239183) (lf 1004411578487455764) (lf 11745239183) (lf 11745239183)) (node (lf 1630403) (lf 129755526299716) (lf 1630403) (lf 1630403)) (lf 8389533805) (lf 102265520676922)) (node (node (lf 1777813) (lf 909834883244310596) (lf 1777813) (lf 1777813)) (lf 1513271053890756624) (lf 1135041812513980628) (lf 16107724912)) (node (node (lf 6509830161) (lf 666609713080860684) (lf 6509830161) (lf 6509830161)) (lf 1777753) (lf 8658034753) (lf 9298167905236374257692))) (node (node (node (lf 13355786375) (lf 16912449656) (lf 13355786375) (lf 13355786375)) (node (lf 33539064487979) (lf 1098993765584617508) (lf 33539064487979) (lf 33539064487979)) (lf 16443580645) (lf 3359067)) (node (node (lf 114908697059465) (lf 129749620613156) (lf 114908697059465) (lf 114908697059465)) (node (lf 963883583311200390) (lf 134154512400466) (lf 963883583311200390) (lf 963883583311200390)) (lf 16040943791) (lf 1008895936393117712)) (node (node (lf 14698111115) (lf 945866978798223434) (lf 14698111115) (lf 14698111115)) (lf 133605092925651) (lf 8255135803) (lf 1135024766928781398)) (node (node (lf 1368103) (lf 118756651761676) (lf 1368103) (lf 1368103)) (lf 14698569931) (lf 3457297) (lf 116556286296104))) (node (node (node (lf 9731907719) (lf 14966390792) (lf 9731907719) (lf 9731907719)) (node (lf 1548349) (lf 103365502009386) (lf 1548349) (lf 1548349)) (lf 16577781927) (lf 3211625)) (node (node (lf 14161207443) (lf 1062972119015325738) (lf 14161207443) (lf 14161207443)) (node (lf 1663117) (lf 7969939303522319876164) (lf 1663117) (lf 1663117)) (lf 9445818464107210014928) (lf 138549404860456)) (node (node (lf 103914386137229) (lf 1062972122102333528) (lf 103914386137229) (lf 103914386137229)) (lf 48933972254741) (lf 16980549869) (lf 113259361976336)) (node (node (lf 7181033515) (lf 107762072190996) (lf 7181033515) (lf 7181033515)) (lf 1135030266031145116) (lf 3326245) (lf 16912449590))))) (node (node (node (node (node (lf 155655) (lf 116560715481146) (lf 155655) (lf 155655)) (node (lf 1053944579064422562) (lf 118757188632596) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 778319) (lf 3391789)) (node (node (lf 5033271307) (lf 936853734980976648) (lf 5033271307) (lf 5033271307)) (node (lf 8389107771) (lf 115460130095146) (lf 8389107771) (lf 8389107771)) (lf 66528037642341) (lf 3457393)) (node (node (lf 1243008891726479364) (lf 12617244732) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1712269) (lf 9002947965552190685254) (lf 1712269) (lf 1712269)) (lf 1153054011597586640) (lf 10939269174)) (node (node (lf 270363) (lf 630578717038575624) (lf 270363) (lf 270363)) (lf 134704738771155) (lf 1056879) (lf 131951059927056))) (node (node (node (lf 7158066364012550996100) (lf 116562057658446) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11142328850567594852366) (lf 9003056024455457079316) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 106994141370981130044981282) (lf 3473729)) (node (node (lf 9731940491) (lf 1004417075508805644) (lf 9731940491) (lf 9731940491)) (node (lf 1441187619047702560) (lf 114361826410556) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 16040960235) (lf 3391869)) (node (node (lf 1761431) (lf 1004406082942500914) (lf 1761431) (lf 1761431)) (lf 8191291231262545068174) (lf 68727597867093) (lf 1335360)) (node (node (lf 1826971) (lf 108860778528776) (lf 1826971) (lf 1826971)) (lf 48934106587207) (lf 2023663) (lf 1008892084880932892))) (node (node (node (lf 13221666949) (lf 14362280022) (lf 13221666949) (lf 13221666949)) (node (lf 16308920467) (lf 14496235556) (lf 16308920467) (lf 16308920467)) (lf 7315726437) (lf 3211601)) (node (node (lf 13892706439) (lf 122606686879780) (lf 13892706439) (lf 13892706439)) (node (lf 1459212463387459588) (lf 129755660517446) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 16980484325) (lf 89619861667856)) (node (node (lf 1269787) (lf 1062957271447494724) (lf 1269787) (lf 1269787)) (lf 132505178595473) (lf 16577880279) (lf 963883583041880142)) (node (node (lf 1843361) (lf 9395535884) (lf 1843361) (lf 1843361)) (lf 1549304248486510676) (lf 17249050849) (lf 116553870213160))) (node (node (node (lf 13356032135) (lf 9298167936022699835476) (lf 13356032135) (lf 13356032135)) (node (lf 103916399583387) (lf 97867675353126) (lf 103916399583387) (lf 103916399583387)) (lf 1892455) (lf 3318163)) (node (node (lf 936828446616682632) (lf 1004400584578973734) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12175328519692063694914) (lf 134155988795496) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 1974385) (lf 89620666974236)) (node (node (lf 10477894764999764770828) (lf 1004418179583852624) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 8929188018558074372242) (lf 9298289549712696230074) (lf 1080987068958376032)) (node (node (lf 126455515504802) (lf 8707709956493916209164) (lf 126455515504802) (lf 126455515504802)) (lf 1843419) (lf 3277077) (lf 123156980039726)))) (node (node (node (node (lf 1138821) (lf 8265105217603160948794) (lf 1138821) (lf 1138821)) (node (lf 4093992997) (lf 9002857866071852417044) (lf 4093992997) (lf 4093992997)) (lf 1827023) (lf 3522863)) (node (node (lf 10403029131) (lf 1004384090159480844) (lf 10403029131) (lf 10403029131)) (node (lf 68723839311901) (lf 134151828045866) (lf 68723839311901) (lf 68723839311901)) (lf 13282160193960349040680) (lf 3178869)) (node (node (lf 1243039678521843716) (lf 14966898758) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 15906414733) (lf 9003074066341757288518) (lf 15906414733) (lf 15906414733)) (lf 7852679219) (lf 119859854393398)) (node (node (lf 778267) (lf 7231790284410349322248) (lf 778267) (lf 778267)) (lf 134704470319301) (lf 1007711) (lf 8265096187314162008080))) (node (node (node (lf 4630585349) (lf 131955220676686) (lf 4630585349) (lf 4630585349)) (node (lf 131403384971407) (lf 11408850980) (lf 131403384971407) (lf 131403384971407)) (lf 1876163) (lf 3178821)) (node (node (lf 10537246853) (lf 1062972117002059788) (lf 10537246853) (lf 10537246853)) (node (lf 1441222253865320480) (lf 129754989428796) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 16040943819) (lf 3539325)) (node (node (lf 14563860629) (lf 1004417078058942514) (lf 14563860629) (lf 14563860629)) (lf 1712209) (lf 13724936101522781798484) (lf 13826023502)) (node (node (lf 1826959) (lf 127552476479496) (lf 1826959) (lf 1826959)) (lf 135804116164807) (lf 9445859000902036996286) (lf 119857237147676))) (node (node (node (lf 4764803079) (lf 14630715482) (lf 4764803079) (lf 4764803079)) (node (lf 2007219) (lf 972880879511109668) (lf 2007219) (lf 2007219)) (lf 7852630117) (lf 3277139)) (node (node (lf 44531361898505) (lf 122607492284452) (lf 44531361898505) (lf 44531361898505)) (node (lf 15369674949) (lf 134153975529546) (lf 15369674949) (lf 15369674949)) (lf 7584210991) (lf 89619861864464)) (node (node (lf 10537361555) (lf 1004417079401119814) (lf 10537361555) (lf 10537361555)) (lf 132506252353681) (lf 113643749955258445950943320) (lf 1080977171206242382)) (node (node (lf 319523) (lf 93467883945996) (lf 319523) (lf 319523)) (lf 15101272279) (lf 3187075) (lf 14362001448))) (node (node (node (lf 22541129293829) (lf 1008923972329013334) (lf 22541129293829) (lf 22541129293829)) (node (lf 138001260109995) (lf 114360350015526) (lf 138001260109995) (lf 138001260109995)) (lf 16040927463) (lf 3473761)) (node (node (lf 1204243) (lf 1004418176765280294) (lf 1204243) (lf 1204243)) (node (lf 15772278987) (lf 9002902924058358759484) (lf 15772278987) (lf 15772278987)) (lf 13577380161132323209296) (lf 10940022812)) (node (node (lf 10478020867438799912972) (lf 1099000918584492112) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 48933972369477) (lf 14020102025499227619388) (lf 1135039060579942512)) (node (node (lf 57727112241189) (lf 9932406804) (lf 57727112241189) (lf 57727112241189)) (lf 1794205) (lf 3490077) (lf 8265105211006091182126)))) (node (node (node (node (lf 1138823) (lf 14362001472) (lf 1138823) (lf 1138823)) (node (lf 7315365931) (lf 7748524305053594992660) (lf 7315365931) (lf 7315365931)) (lf 106390194929471083827036192) (lf 3359035)) (node (node (lf 11476885643) (lf 1004396184787566604) (lf 11476885643) (lf 11476885643)) (node (lf 16980091037) (lf 114361155321906) (lf 16980091037) (lf 16980091037)) (lf 131957033582820) (lf 3375481)) (node (node (lf 1286293) (lf 14967046232) (lf 1286293) (lf 1286293)) (node (lf 44535523139655) (lf 9002956978249003581520) (lf 44535523139655) (lf 44535523139655)) (lf 16443662547) (lf 13087752250)) (node (node (lf 1319067) (lf 936823494652755976) (lf 1319067) (lf 1319067)) (lf 14564368533) (lf 2105595) (lf 10469310492))) (node (node (node (lf 2483200005) (lf 119860995244116) (lf 2483200005) (lf 2483200005)) (node (lf 1071961176664260750) (lf 1044928579017981988) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1892547) (lf 3293509)) (node (node (lf 5301985295) (lf 14966489108) (lf 5301985295) (lf 5301985295)) (node (lf 614467) (lf 115461874925636) (lf 614467) (lf 614467)) (lf 9224444023324234301610) (lf 3506559)) (node (node (lf 14563942549) (lf 1004418178241675324) (lf 14563942549) (lf 14563942549)) (lf 62128917192721) (lf 16980549861) (lf 15033720928)) (node (node (lf 4362346525) (lf 9002893888271801679880) (lf 4362346525) (lf 4362346525)) (lf 9076798002144061571222) (lf 8658067521) (lf 138548935098396))) (node (node (node (lf 9597689991) (lf 138553498501216) (lf 9597689991) (lf 9597689991)) (node (lf 134153036513428) (lf 1062957271447273508) (lf 134153036513428) (lf 134153036513428)) (lf 7852564517) (lf 3424599)) (node (node (lf 10035389081661512728584) (lf 122609640030244) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 127008023109831) (lf 129756331606096) (lf 127008023109831) (lf 127008023109831)) (lf 16175194319) (lf 963877532305375248)) (node (node (lf 12550627475) (lf 1098987168514752575) (lf 12550627475) (lf 12550627475)) (lf 102158438002440724053245970) (lf 2056315) (lf 981902379597906006)) (node (node (lf 1466531) (lf 103363488743436) (lf 1466531) (lf 1466531)) (lf 67626072694859) (lf 3227913) (lf 983080))) (node (node (node (lf 1188972292462395396) (lf 1004393985495842824) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 9224227824150620029082) (lf 134151559610406) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16040911047) (lf 3162467)) (node (node (lf 5570453523) (lf 1004400584847409194) (lf 5570453523) (lf 5570453523)) (node (lf 1663173) (lf 9002902928456405270596) (lf 1663173) (lf 1663173)) (lf 141303419347177) (lf 1597480)) (node (node (lf 103914654638221) (lf 1098993765584617535) (lf 103914654638221) (lf 103914654638221)) (lf 46734814781461) (lf 141304224719085) (lf 102264245534736)) (node (node (lf 1333122667058085896) (lf 91269397528596) (lf 1333122667058085896) (lf 1333122667058085896)) (lf 2072789) (lf 3195173) (lf 15033172022)))) (node (node (node (node (lf 1204363) (lf 983104) (lf 1204363) (lf 1204363)) (node (lf 7315169293) (lf 7969939277134040809492) (lf 7315169293) (lf 7315169293)) (lf 942181) (lf 3350935)) (node (node (lf 1946263563) (lf 860290892316508172) (lf 1946263563) (lf 1946263563)) (node (lf 516151) (lf 129754318340146) (lf 516151) (lf 516151)) (lf 16108036326) (lf 3539321)) (node (node (lf 10537312389) (lf 15838576735) (lf 10537312389) (lf 10537312389)) (lf 131405532717255) (lf 16309182643) (lf 1008913531397734458)) (node (node (lf 1826977) (lf 7231889363602151653384) (lf 1826977) (lf 1826977)) (lf 16443416725) (lf 2105535) (lf 1008892084880850972))) (node (node (node (lf 10000343173) (lf 138552693194836) (lf 10000343173) (lf 10000343173)) (node (lf 11289920813158002606098) (lf 13288128548) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 1925283) (lf 3260743)) (node (node (lf 13892722831) (lf 1004417076045676564) (lf 13892722831) (lf 13892722831)) (node (lf 1663171) (lf 134153572876356) (lf 1663171) (lf 1663171)) (lf 13429788193594314408036) (lf 10939293760)) (node (node (lf 1319049) (lf 945863680263340100) (lf 1319049) (lf 1319049)) (lf 15101206735) (lf 2023543) (lf 1597560)) (node (node (lf 6510092321) (lf 81373255860236) (lf 6510092321) (lf 6510092321)) (lf 53332287348821) (lf 8657969249) (lf 11677319208))) (node (node (node (lf 11208351879) (lf 8265096221399022469198) (lf 11208351879) (lf 11208351879)) (node (lf 94905178124558541550665754) (lf 1098997064119549988) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 15638241477) (lf 3391835)) (node (node (lf 88520417976457) (lf 129757338239012) (lf 88520417976457) (lf 88520417976457)) (node (lf 1035941177349128326) (lf 127557845188696) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16040911055) (lf 1008913528579162128)) (node (node (lf 14698373275) (lf 1004418179181199434) (lf 14698373275) (lf 14698373275)) (lf 120410819158163) (lf 16980599019) (lf 1008926176385433690)) (node (node (lf 30239724216359) (lf 127552744914956) (lf 30239724216359) (lf 30239724216359)) (lf 16846119123) (lf 3490065) (lf 1008923970718318632))) (node (node (node (lf 9731907717) (lf 1004410478170505224) (lf 9731907717) (lf 9731907717)) (node (lf 4362575931) (lf 107763548586026) (lf 4362575931) (lf 4362575931)) (lf 15503777959) (lf 3244397)) (node (node (lf 14161240211) (lf 1099000916034355242) (lf 14161240211) (lf 14161240211)) (node (lf 15906463885) (lf 8560235113882099269700) (lf 15906463885) (lf 15906463885)) (lf 1153054011731837160) (lf 11678277678)) (node (node (lf 10537312397) (lf 1098997064119550015) (lf 10537312397) (lf 10537312397)) (lf 64327403610133) (lf 16980549821) (lf 116557896908816)) (node (node (lf 58827831894059) (lf 108861583835156) (lf 58827831894059) (lf 58827831894059)) (lf 1826911) (lf 3375401) (lf 1008923970718318646))))))
set_option maxRecDepth 524288 in
private def p18423 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a860e98af08d3716ec5bb469585362d4a344c1b516450576205815c8ce7100c5d3455f8abe2bea331c21d17150aae14d82aa8c5b0acc5b24415839a2d32157c29b055d089e150822686af100420a4229854208a2175c2b705d5076e0e681da8483074412042a985360aa2153c29b054d0b2615982c8858b0acc16242b985720d5a169c2b505a50d6615c835887b3100c1ec462b8c5a18aa30ec62d0c39183e316860e8bc318b42f041958ce606522f7c6730bdd187e33986628bbf19cc2ef45fd8c3e17f2309c61f0c251a1e34486868c131a2430446038d12180a32bc69b0cad1a4635486a68cbf1aa432f46198d521862303c6a90c0d19de35986768cbb1acc32e46538d66194a30bc6b30c2d1a0634086908cb71a0432d46498d2a19222edc6950bb5196635186588c8f1a8c32345f58d4217d2005c6a10015192e350864a8b2b1ae42ca467b8d6a165233cc6b70b2919de3588594884f19e421345f58cee109a2e6c67b084d06562fa819480171734005425f853a097a130c29d04c10f6e20183da875710141d542e9856e0ba2173c2b705cd104e2008412882310042084a13837e284a5d2c2a317490b4615d82d09723074c5c84b7f881a2dfa5a8c2a316a12e561608b9496e306f45b842598b8609625b5c51f16d52d1e1598b4685ab0ad416a4b39854a2ce211ac2a5046908ee152823a865b103c196420583aa0812104c1d50411081e0ea820685e70afc1794327881e0c9a192c40f06490cae207832a86c70b041b1427b854609ea13ac2a304e909ce151827283d7074c0f541e783a6079a105c1d504150dae160836a86cb0b041b241e583a60792170c2bd05c10eee20683ba877310341dc43b7881a0eda124c1d7049108360ea820c85bf0af416f42db857a0b6a16ec2bd05b90da61608368876710341d943b5881a0ed2593c4d7164d0f9620583e485c70af41714b8f85822e3a5c4c1d51711141e0e98506978b13642824bc381d6017c0f44bc183f228ba11bc1e503d611e411b4bbf80720b2a5bdcb7b0595180634d86008c2b1a6c30a4b35966a08fa5dec4d909fd2eee0e280ea9773054c0c24bb78a5a0b2c5dac6370d252ece0798b9895fb17a434942318b5e08c40d842e380ce11fc1714a1f818a030401342cb85660b2a509c4010b86104a508ca1306e20dfc1bd8a109427287c1bc83751425287e50f838115f90d9e160836697630a2c5cb4baf854a02f459c4bad836e0a045d5c14902d12bfe1c0837915fd05760ae80b903612ea622d849c8be318b42f84b97837e2e5a5d3c14d0aba0d541ed4ba58ac609d220bc401082d0b4602082d09747103420483d2974311d424e44d389aa134c2214b9f8cda1a6634d8698973b10040dc8412973711d424c4b99856600e40858b7b05950d9e28f836695e310345948b910a920ee2576c8c512f20ddc4a54a0f941e2bc41bb8aec95bb2afc506837715b90d9e0808366972f10042e184130ce20ab213bc2a304ed2e5607d836897272e345c8c05b03d52e3e205840d06c52e3623e84790b5d08fe0e8823e971708844e34b518ac609da57dc5c516a1199e16083668bb3199c2ec4af9857a11cc16f4af795ee2be418b8afa8cfb074c23a81e68c1719f43054279854609e25c4c4b50132082a11cc2a504712e1e4e789d7042e27825c2c2351707138426e8442858f0acc1634b818b6615ba5bfc127076d0b3601a82cc96fb065c0d08144859b114416646378cce18da2f4c6670bd12dee31c85eb8c3e17aa5bcc433086a159a594c47f16512dde1e2841296eb133c15080b3044d2dce05e80e8855716dc1554b71880216fc19b841496df0acc22882c8960b143c1bf80f3021608fc308c5e301db1a8430840e781da066c0734a5794ae115c2298b0494af295c2278a5896db28f40f68a6a96d704041b54b69805e0b240398b678baa18c212cc29b04b12d9601782c896c71acc3054b6193de07b44fb4b5f8cd617b635485ec96bb02f40754b5b948629bc0f689aa895f12bc27241e983a607a2594c1d316512d6622e849896af133c2774b55899e077c1144329881e03241944b53880206fc12c84150ce318a414fc6730ce109660df82ae83230a7c0ef84cf0452064412c4b5189a616ba5a7c40b054615942d74b4d889a076a16ac46d00aa0b525a5c5f70bab1a8c2ea4b49809e01da2f3c5630b5d174e0e681f303b5043631a85d30bce043233fc6950cfd190632086a10c5d2d1e22a803907020b325a2c37901ea04322f9c1b9032a104c2f986b30cd12d0e0868b418bf22cfe34085e6967b0d0459dc4d70a052ce626c8238966f0244058441b8812106a283c47500c607aa280c5010b36141a59ac6110d421a3a194c4e306512cce15282369663103c271832c8d07103c194467d8d661a0a31dc6a10c81173e2e7863a8c7b18f4321464f824e06c2326c5d30c9d17462e8867c8a53124421185288c7b174431e46458c8a1a543264233854a08ca597c2bb05a12cb633785dd8d121772595c1250246009a594c06703d52c9e205834105da0ca2592c6170d661a92156c29b05592c8e05080d2937b273c10f8a8c9317271c5258219145d261e10f89e28b3f167c2cb815304ed261602f8063036100a64c38985005200b44de4985930e262c0198984930f00ac0188037130d2c861108217139d2c7e10b821d145d) (ReplayFast.packedGroup 6 0x2dae1608b6a996b16040c083fc9127229417188929967017416e4cb18aca057c13c4bff8b6e15645ff4caf8802149c34d8b9f0aa5310662087a898370e3c16845e78b8a179a308c0f30a1e042c3088240891f306c247452d889214b2656c47503d532962568ca49957192c2f14ca98b4e13f2652c2630415328e104843303d1328618a833a990b050409981b098a305541f24c15810e128c17549058bd6042a44fc5370b05225601d8c429103232c4408905112a227a482cc511209220644c88cb182a220263fc5bd055a238c2a94c1585463212440c91d18fe2202456c1b718292256107821d112a30144564c8f88b200ec1644c51841e31fc47a48e38c561a7a446c5bd055d221e2158885887614f243cc04d03da314225bc4b710f1220610988f4896f0b0c46588e3110212dc650487990f22264440c8e31912232c10888f490f3238c6338ca51216238c64488cb1946113464782c90c5e18ec654888110f2084c44682ff06122214443808b094a0c5c1754ca98c7217f465288cb1946329e0f98414994b232c01d8033194232944854ca191c63224465889504263282652c8cb0076238c25bc30f05f212dc650463d8c7a0baa651c91911c60a9433e4ca191c63224485891d11ea0c3c1088898993f145c3334c9d88ba0e645974c9b97ee0b2264ccb670595322615182a5040e32241024c9788c215f429e45a587022eca25bc5a5054616b41528c97086612dc0f480170409325e15182a50426081c47a4c95896a02641064c93805a1052648c4a505d519362248c908c7f193431f4491889a124420a4c7781e631da648c50f0a59323e1528c8d88fe322e03381e8991310cc00b81e8990f01741704c858b02060c14c452d8a9a0dfc2964c8385463206080851f049131fe15182a518f1301615182a5180931f657e810a9373042c57e852c808f011c4dc4c7b88be2cba63cc091040931de0858b41082931d601b810b1682076a639c3ad08e60b82638c51101ee0ae24dcc46513710e861d08c6f808e2cba636c46505a131ae287852c98d3117c1684c67854a319602d81e498b70d1462d4347868e2c8a5ebc29d0ab619da417c1bb17ad1df6417877d105a0cd43c2477d866e0cc43be482f8f0e20bc199885298c707540e9823498c30d841dd4c5f8ab615c262ec1c9069e316e2e4841a98b3178c0854c5783420f9262ac1270289314e2cc85a709fd314603b8b4b9696076a627c04d005e01dc626cb67058d30ae2da8c2a989702e405d8026989305440a78c4780fe01f4013425f8292156c12f4c07852207e46034c4589162b7a621c45905952fb61448bec97d321545f4885898830cc43d944a18372128261fc9df043e292261eca4715c2087c4ee4987949a261c5744c3b829e061207ec0ff01fa06c261cc1530526061261bc2a302a606c25f4c33110612f5627180c90655186610888ca8c1328ec4eb821114f9157613f81f917d105360fc827f0aba05345ea82610c32188a302c4ad04110626267827f03f2088c302860916c6189c113818917b130d61048095012203a2612c1bf17a92d3642a8789066620c2596c0a1138d12860a4855d04c230940b5449f893e10a425040d598122cb406a411b8b7e06f45a641138226046c0134c33807a02c2614c4e3185130c6259820a985f15642b84c2d824e0ee2615c41316a615ba5b2c5b516c930a6064823882b305640d84c2797d605aa612c5ef0c352fb60a4855b17da05aa611c44b059130860218b36983f010c0584c1d88fe019c1704b8b81922e2a60dc5d10c61306601f8059004d305e0d180ea97a30a2c60a45ed8bda05aa4dcc3a1165d266e0df8bd0932f26e44cb81ef13353056156816b182317bc3144b4d899a02d45a6468795ae0874521466f829e05440134669899e02cc334866f16c617743438b7518220352609c5470b5d304610c84ec892312442e885f6981f18a414f8416981b0524140816a98170a3c1554c098b6a0d5a603c1490ab60982602c4ad040d300e2328b2e8c9f10343274c018b6e2ffe156857117fb1a443114bfb83f209825e4cbc909d92f6e2e08bda89bb08cc11c84dd04152fe622c82c580760b145fbc1db17eb17f431c4bf38aca0f925afc1b9066e02845b88b5f0cde06342ee80d497e307140724bef866e2f425ebc2ad17ae03525edcbdb0d1a13b25f6c57117d717c43574be9829a15741304be7833606a40a24be580b607a25f1c21314c52d965b2835697c311d40f44bdf97ae0ab25afc1b916bd2f76176832897b706dc5ecc5c105592f5e2ef862897ab170c1564b5f96e22d7c0b54bd3817a2e4a5e8c5c3055a19c41ab4bcf88ba12725e6c68709dd2ed65da85308b0b1614156468d8c561a325e5c055001618ba5e4c68b082d2f1e02c808087b7052c2ac835507b52e9e1f383628d170a7c3454b9389b22cca5c5c4e316652e1626882289423117c239849c8bc3284456e40d781ae17842774b778ab20f6a5b4c41316cb15c45a9c6910cd519e60f88a4880b3015c02c81b0832b065433c4b4d81aa13b42f0c5e10d192c8e26b832a960b11545db44278d02109a57dc4d709f92bc651e845514991ae62da84128d6f0dd44fe46b580722eda359c4d9046908c615282308be710042f94529889214a211bc1d3046d1ac61528b848d53074c5c946a783a22c12351c2b316d1)) (q (ReplayFast.packedGroup 6 0x322c03387c899e7057c13d4b6796ce01ea678c06303d5336e0608cda99df0ab4471855499cf068c6738232998700346614ced860603aa675c14302620ee2607c1bf181d33a61e78c2c99cf099c04b84dc99cb099c1054cdb812208ca612c1a901c9303e2e18c0f1849336600f80b0999f03f41b54ccd8a86155265dc0f5001501d6017807495f3017457c407580ea2d9c3164cb5817a08ca657c1970346039263bc1c30309318602e82de983703b41204c0d8a1e03cc12047c989c62392247c48f05910c7618e88e48f2b1f241488794845b08b4103489f8b46166c44f48eb8b6223aa605c03718ed302661f8ae482370cd408d46a998ce1aa25fbc37b11fd2fbe01b81da977f112c5df45e78546179a5e8c29116bd2d560de8bee8d37100434d42a185422d5243bc36d10ed2ede2328c1a9687151c630425f8512097a59ac1b718152bb60dc8c08859b0acc16641918a8606421a3c0bf068d25c60cb81a301d12486225862c91ff115416548f389ba0812478c46f08e216ba475c3c5195d23a64258783066620aa473c3f907de0da2472c47705bd236603081b0918f2b4c4d680d113b921ee25b81ed10f5230620780bf0361225e200840510dd224e26d84429117168c34148898372170c5e846958b861a52441c091041505660e2815d188e102c0ac487f83920d3c074487786e60dfc1be894b19762502430c14b037205aa3eec1b718191a5e33a862b04b1119e4b28ccb11fd08fe287823e87430b8c24184670d2e1f741d088ab0066118c2d5859d081e120c1cd82f706160c044b0897d09fa21844b443a18fba1a5c66682e30b5616742078483074222a4019839b05ee0c2c180846312be25d427e896710c30c5c274886087431a5c23283a105c61a5c1d3840d116e118c1cd88348fbb0c3434bc69711811e461d38c708d2f093c486846308962e64077869701ea03cc4984697881a102c28b836a8ca700dc5a181da88cf119c3ee890c8bef084c44b45d58ca61a5a233c5d508ce24522ebc3111241175609e88b701ea04f445b80390896118c2eb82ca890b218443283330f2111a6079850f166a1932231c5d508d200dc226846305c617dc43b848510fd21de1b68cbb006e11341bb8485111117de1b685d5197617dc1be8377028625c22fbc36d0baa32ec231894106e6050c4a145d588c62434231836d020a1034205838115da23cc1b28b8f0032174e21a81ea88d3118c23488d107022382234c46906da32ec46b446988c60ddc468446386da11a42168465171e118c470837911ad118e234836d085a2e3c2328463061a174c1bc85d488d30db416884688bab22c410f89828ba722a410f897488d30db4171840d08160c34234836d0ba622241b98ba31115174e082802906da174c46b8373174623622e9c44d090b07cc5a485d50bee174a234ccdb06c90b8e206840f121e0b8c4724467870e32ea1c8c46908d60e44478814310ee1214234846b112633641c888f108ce23a420e840d081600ac46385d30bf617a445e8ccf110522f607a83790215224e23388e908d211ac1c888f10fbb0e645d1446788d211ac3ee846706da0e041bb8cd91976220a233c7dd08d211ac20e840d081e119c66c889305c62ecc12788e691271f7420e846908d6119c66c8bb3049e24aa233c7dd0072231c20e842308cd1f76234846b072223c4242c13d116d119e5db82cb090a2fda1c8c46908d60e4466c854d1126119c45b88c7023a04e43ee81f310ed119e234846b077a119c08281ab033e23ac0a24391912611a4235841d081a102c65a8883072232ec1c78517117a23a41b580ef173132e601b810a996b224c234846b083a119c12a88c7117a00dc07a810b167e17e40ed81f310ee23ae6598b9111d5224e234846b06da32d466c8cbb1126220c1b788e8996b11a4235837106fe220c1c688b691270db4234846b090632ec441837300660c344494883881a103c47782e312a121de206840f11060b8c43b4c9383e6324a449c40d081e224a463c40d081e231a64dc0910411242601d8c9a87230e4465c48c184aa22da45cc8c116d622e247ec1af033e03aa1cfc38b19750e5e10f821111f900ce45b88cd0066087c490403380660e5c10d8908872f10242058cb48067246c1b6839f072e0c2c019890d124a245c1c68915089a15342868bb680ab0c5c02a446d88da18c2671c1630ad20ff2670c4ad04150e361c68cb8918f11ac23488c705c6234a66fc1bf0b860abc3388a12917b1034207846b08d222cc17188bc99bb10342058ccf870a333a66dc011165d23a6206840f08d611a447482e31275254e0f7841491e3103420788f105c6254a66cc40d081e23cc171895899af118c5974cd5895a1322345c68b09d911b62e8848c821b0434163405580aa11b41694cd380a2002a668c50f0a5d333e1b28b8f002210b45974ccd871e32ea659c40d081e32ca665c40b081e332604c84b505e5331e59f8635058d331601c85d7168d330e00b80b0998310342058b6a95fb07b462745db82162bf429745d7920a18e21abc1b909de0d5a051c0730146176c2eb4bcd8b8213340dd8335179a0aba5b8c5bf066e2dc4277c68b09dd2f365e6862697fb2ff42b74cbf823a051265ec40d081603bc07a80f31152227428f836a997310342058cb89977145c5c74cb981f60d9265bc8a9113a) (ReplayFast.packedGroup 6 0x26bc27289948a6f14dc33c8a2a8a6f07cc0f68a7289eb2b741bc8381156d13960f981ef13311376286852e8447190417541f194a627c41bc8a58825704ac237849d044604ac26e85a309ea305c26c8d1504f2340c237809d0b4e1114216889f0a6e117c13e829705fa2a4c27283f307ee0fb40f881c514b507c60668bb1172a35141b481c501de2f0c0f844e58256137427a846f0b5a07146b144dd893e04aa257c9b1132a084c4ce44a1935a29c41b0c1ed148d0ade56b8213150904ae1118be5060e04aa0d9c48b10a904ae186812b031302f45dd412b8446345458f82531006359c41280ab014e04ac681859b0b5a16ac2d1809d044602b468a81b3171a350401380ef07e6033460b82790f422c7c1f682fd0312044452b824b152607c615b8a6d0d462db20d9c5a3182e09e43d08b1f104a200c1f98d03095e15fc0d98d4d038a2eec5e18c4b01de04441258145056e2a4c1de81f1172e1e8a0d9cad71356290c56a81f3133d04ae6b380a7015a0fcc60b82230b5a0af423b87c91ac633ac47281b3003604ac26e8d4a825711dc3e483f7013a168c6908d1504f21e841f6812b077a28dc4cb8d4d172e0a9c60887dc848f110c1708027048e0d846924223898a35a4272418989962f6c1118d4d177602f43df8189037e1ef2111cd03182e16b427188c1036606243d2881b0fc22004250881883130a9c31486210c4617bc30b86070aba088c4308809109a06243f247bf8f7e1f143ea81890f852f6e4d58a4315aa07cc5ed4d399a72207a111c7a304452f6e3e287d517b61e5a6b4c46f1027116c24d44e5894e12e42d685a30b56166c26583f3015a029c05582ff0612305c6818d67038a2eec05d80bd17d62394401882509ca09e40138b8d022205141de8a65132e2fa45ec848b10262b1418b8acc97b3214c5ec881c9acf02fc5dd4d658782210a6b1cd03182e03ac4608cea979326b452381f315bd2ec61e9812707752a4e3eb87c50f2e2a4c3e14a7b8b46166c2c1889f0a66134a528c28114a128b640e869510a520c63eb87d307861f3a409c8130f5220c43f98805036e122c1408cee932f28b44cb47bd9036215442987bd0f6129963eb87c50faa1f2c3e985bd037e2f223dec1b709161ef252dc251028928de3e28b970fa528a65c187370e4e2ec437741f1946e07c40f98a28946f28dc0f68a64945b296c0f881f31459296e52d81ed14f535860268071805a01c25b3c62d005e2d9a095c8e5025600641b44bcb80720e0458242b7936626844c6899d135226944d3899903a22d1c01c82b701162f2a536c04f009a29b2653c24f0b05267e6b08ca70426267a6b0c5fb0c6e323c1098a7e9abf147c6a24ca788a6076a52bc45114ad2fd6017892117ea329a6aaca43043e276a6a5c5a30b36160c44f8d4a95132b84523821315112c7e58f8d549abb2924545821315c9356e53f821314792a0651f82131501356656b8a850426290a3d0c7a10f4a0a144004b1f963e2a341078a4a9aaf08545908a8c9aab29f4557821314751e86145827f0f412a4e2de8a51829222b213cc29504f1279e4f38a93042229426a9c5ad0b5603f41b2412b8b4e11dc0958c248fbb1ec43ee880a876316b42d580fd0762230469a816089bb0a5426e4d4d9036353440e49dd93ba291c1088a889a4b168c2d38d249aa317041574d4f8b8213b235bc6b71409353619888129a3f0a543cd8d1f03ae224a68fc295048a1e6a5e4c33117912f665d887b289d71704275481185da0c9a3dec5c109d61a345ec47a38fce07e4405479b974a347c5a8455d8f5e1e842ae879a8ae315c4141828f0f4515c640882810f79040608083a282d3156c0a481690ae1352e2998b829a170d741e68d0a9857149c1e28c2a9a930ccc4094d47837e105a6a2c10106d133be2a18cee9a2f0fa41b583a2904b10e421f84e490070af468b47a78f4e200c14488249a2f0afc68b8d43817e0c9a677c5bd19dd350605d80688137056c04d41c98392106a69bc45d1a1d309623b82da833306646124d1d885234da681c1991a39146628c8d029a7f1cfc39c83c30e6534f62de85c110b134ee40b881f0782205269cc3c3102d34de21584e480eb114403a4d17886e345a69ac5ad0b560236047808d036134ce02280b099d7018416f4c6198c233aa698c097036134be1de8c2d10b20f0c4224c17832e305a681cd03074534b60d1827a9a37066468d4d2b829617ca694c4b1040d349e2d1859b0622160a692c5330a41348e0de8333082d0aae0db828f0556238c6864d21886a10ec2724d1f82b6082268ec1a901d5346e0d480e89a330d340734d17887a139268ac4b11935344e2d1859b052e160a688cbd70ab60a24352856e8cf710141ed85590cbe19ea687c46f092d224e26f889286bb0f341ae4d0d8b62149c2a94d0b9a0e110a684c2510b0504ae1db83b302560b7a683c2c1057a0eca682c31101cd340e0eb82c10a3e110a680c1d503a632d21aec35d16fd33fe0aa8368894307e42504cf7877233dc1d94beb812a08225f2c34d0a0105a65f581688ca703d43294bc397ca2f0a67ec3490a010eae00f80190195048609083aa99b7336c26e4cfb80ba0c9a67cc28f172d33de094836899eb16fc20b4b4b8b7e1042038cb4b00e1267e016803b133d322e32f862282df052c6138c2e82db05b40c3816e8f93))) (q (q (ReplayFast.packedGroup 6 0xf921d9c3b5076606a42d3832a95bb071c62d4ab198220ab252eca6107e229841f98923080629721e5c3cb08061004558884a957f0c9419385a703520eea558c3cb156210041f688569573101420083ed10e12ac64918ab10a4e0f2c2008854956f101420088429567057c5f94ab18796100c200884b07d20f2c200883895271014200840307d221aa1e5c3e7144a248c1e583f308060f9c52e4a91880620aa546c40314f30f9c41b4a6d89ae1a0a532c0bf0655298620184011095297641b88510a4e213a2a3c4710a8e110a52bc5c50a0528c62748a30949f00d44f48641059107262e381c89463101c20082e7067228b6323864294530c8467549e7880e10044f34a258806101442049e9880e100c4f44a0d82fe307a4fac38100050b9e203840309460b9a4f4c08705d1279e274833893a31004203882c906b101c200883493930f841b48365137b151c61649859a523254341406780ce26f20f4c98503d126f623f82de936b15241dc499184d230c2060c4d91672030411a48e5886610ac24e48898a3a146c2d748858a8e16bc28e83ba818303041054835991e192419c4261964a0982324c6490c65144e28a85130b5d200e0da8291014205aa3e4c5590ad91efe0dd828d05591ef60dd827f055902de05b8b848c170d1426b85c90a09105e2df84168543122c2dc80b316ae182c1504417837a0cdc20b407b813a220203cc07b000201e23d3c04518f512ae25582f28f370b6c612847b0b5d1d8660e823909c630923adcc63004e287c02d82388e4f074c11d41db83760ab2083c03703b62d0408346ef83762f7c069455d88c22214264453793222c0a275c4eb0aba14da06ccbdf01b11aa621a8cea8d1710a421984c880c30b8403086828ae30174040416f836a0a44050816e8743168c2cb8502821f0e8448d410981ea31d2001c10f000604222b1c473093514ce22d843309310d5e2df835689e715c43d344ed84222a2a1dfcb2b02b105360df814c84f3158c13c422d896208b21aec02f17ed04ae2a3835c825304a45a1408f8a661a2c42a83bf108d01c6276808f09b228c4354808f09da13cc2d1859b09da160c13e8d13011e04ac26a80710b5a16ac04e803d01b6037c0708501093a10bc218845f028604c403e8d350362009c0a380ff07ee178440a883d0b7a22b43d5409b8136279a276c4c5011d0ec655883171565023e04784ed09c628c41d886a984a62c7a1d8c4ed00e2166c0a184e3011e28c42d185831a260a5435481c5017e169c07482fd13d2350c1f683b116fd1aa607086848a7307bc53a44ed80e2168c2d5859b0b4e239427685391a6e050c61686a907e61f244f98d3b0d1621545f4869489db13b40e2807107ee0b4468e830d06022dca345c533078a3592300c46f08be126a276c08f00e2239409585a709da26f468e8d0f028630b41f987c913e613ac1fb8533907220f41e1883489db02f42d1859b011e160c03885ad0b56071409881b10d52339a275c537098f0dec1be8a0c848f07dc122c6010c4908863ad876106aa1d5204dcb210136272410989d08137087c110408f8136138c26384a70686200c68f807109be02fc1fd83f3097216b426581c500fe04c403e80e91182027417f808f028e350c12387a10f7e1ef439388890ddd026e1fd83f30b4e1a2c25c807111ca30b4276809b0f4213aa04dc3f30b4e01c4472868b185a13b469f858100fe04e40e284c7094e14cc6938257060a0bec0eb824504862e0c6238c4b186a026a299c5a30a66093c3cd827503aa2e0a276c4c700e216041fb82d10b46166c2d586a90b4e23943458c2d02720fec1f98d69094e12e41fb84cb14ca2f644fa87a1136a095c1b384ed1a9a2fa466f848b10722c7457f8a24936b2f64299824f0f3628a4622873e89d7132c2d388310f7a34bc69c81bf09d626d2472c05d11c913ae5f4848b09d5289e09881b093eb2bcc53c81ef149d27ce5238adf03de29c24f4c4df190e350a4dec05b0fc9242622c8908936f0de44f4499196360ddc51346239322188c4fa499186ea0e044f946b788aa00e41c0899089eb13d435b8adc9327277c0f789cc8f3f1e7c55647bb94862b540f78a6e8f3f28ec0f78a688d17050c03844f389b21a2a095c5a30b360954684407180e21364095899309e61a2e51886859316295a276ca2d0d16206c4da85c109da06dc34287bb0f3e1a642458ccc8d1716fc3458b4a88f311e40f344eb89d635424dac9b51aa11f263e587d50fa60cc423bc7c50d2a1f4a038c12b00e226dc4c58a31017a2fc2038c9b7093e29740668a4b13622b942268071158e11dc3e4862114e901c6226804f00e1262e4c58213137929764db8a5b94a62b9252bc9e1149608445464a318b46166c52b4221843208845184a57896234a414a8ca70f35294e4d881f3149528de3e587d306621f52346c199028913ae34684ea93e31f14145879693cb06fc0dc87a4936f04ac18280e6936b1a346a7499f811632424cbc9e5149e084454849938256039a4c8cbb50591263e22a8a60913f03d41bb8b989013115c57447e588f207a23eecae90702282a248c1ef09211e8e578845708b22afa33cc679131e26441ba89928cf319e41c08377137519e64db83791369188e1bb8a5c8c4307b46b04607842627e22aecae30702281a29bcabf15720dfc4fe44e58a6e) (ReplayFast.packedGroup 6 0x1a5e34b8d468f7f0fdc3df4499837a1262450c2bf058219dc5eb855911411efe1f888da8ce316d43df86711a45236e3a183f911b523762a1870a91b71bc439c887f19f21ca23a3c4cd0e8d1d5e0a58862880b150c3884403880a100c3ab4343857a0afc1a148d585122eaa461c87f1511222e1468b9690ff21fc4458d3e85370a6c39448a18ebe2acc38f4897838a2dca445c88b07e21cc41e0873e91171ccc43fc3bd10d521c6141872890df07b44d0486d8ab216dc2b7486b857a0b044084863814222b2425c84b0436083c4e9484b9396085451a41a7834e16ba41acb350e5119063208c14886f054c13940898112334a1b0c5b51a5500764d6801d086e1bdc1b081eb14e1208e24184fe8edb12e44c5476986821d9e15e82bf0ffd1d36093876686870d0c6a1434f89b20d3a06bc5b9016a0cd4266848b01ad1d1e2458b7088030af41608401080a101c3a68747079e20423b3c2bd05820f3c1da4735857e0b0438b8ab30e690d5e24583568b7f1d9c3b485bf0ed91d9e2dc85bb0ecd204609383b4901f138c15e82bf01920cb23ffc4d706491fbe0648b308fbf2ca461447b9838230da324c64906751cde28185050e4f11cc5d4469f86621f2a334c28318bd0efe03f83be8cc706e45b2426b84d6159a253c4a7095216ba290c5970a41197e28b83688cab0bbc3414617896609da256c4ad0c2d19162cc85a70a09185e6708207012a08e230acad915a60dec55a45f5895a220a2e3c4c50b8a2ef22c9cb7b0005163e13e8d57170d16263318a4b043627822b6c3c10aa903660dd828b0142036211fc4d705b20caa0f1c205018626120e7c0ed039e143c07985f50016078c11f4551881a304a28ac435085a12721a7c0bd10fe17241a783110a0513ce28680f5137113be2db814b1159138626b83410a09137e10280951a61105e2df8417066e13ba24cc5bf082e0cdc33444978896263a173c2e715e9121e21c843109310ffe219842b092d0f960ea872687970a942e484d90b5d0d6e3378184864706bc204819f081e03a43be4321881a103c0c8431f862e0e9c41442238446323a173cb0d06ea2c2216dc65f0ca9059e15284e10b5d03de203816701ee2a420b3c3e702cd064623982da831f049c0c5c1c10289059e4e880f786b60cbc0c8846108ba140419082ed07960644191832f01ee1004429835b08c2119419085230b1e063c0c585890af20c7c173885707de0c4c4bd856d128e1ec404e86ad06fa17bc0b3419181ee0c840c8835b0af20fa429e43cb86460c8407b859b0b2e0d6c2c9840508020cbc1de82ed07de15e41ca832502d20eb443187b910de21c4155882286470f9c190c4030802212c07b85c908062134190835b0a46164c201858906460ef42a9869f0c5620640c58589055d0c8e190819106b6100c40c832308ca11841f283cb0a7620da1f2c35b0a46164c0c5858909d20ffa191c0f70b8e06441ad83f10a790c86201884e8323100c0c8884f06b60c840c883bd080620642c985890a46154c34f862b03160aba190c191144a03dc1ad85170b322dfa0c8c35b0a2e03dc2cd8597065e0bb40b4c32506421a0a07bc19102d203dc200831f87d220e20c8ca6102d30fc454680f786460c7c20284010c8a21c4201886b09be0db41ad85230b26163c0c58589032212e464b856d0a12145428b86ab0d4a1a6430b84f30f720bb4185831107ca2acc0d1880f164e0a245f6816904be21b407b837d06ee153c4ae8487149d13ce2018401080a13ca0c8c31f080a10043228871080621ac1b6835b0a46163c0c7818b065e0644232845d15f621b417683ef06261ee404e861504fa0a24407815f15660d9c2a84615984e2e020c8c4df06da0d6c322831f080a1004438840310d6148c2c7832f0a7a145428b82ed17ba0fbc1f28ab30fde1ee40d1880f164e0a244368b810d561a9430a8b630ffe06443ef464588061004202831f07da21aa321c15f0aa3159413b44fd8d5e0ab631582ac89e70fbc43544df863e225c191c3e7144a0c7e19184030802212c18f819b065e0f3c20d43ff855e0ece471855086470c7c0d683ff06b60c8c28982ed07ce0fb41b6835b065e14f4230845d09fa0d6c22e846108ca100442a885305ce251c4c088dd09162422173c35b08ba119427482e712890c8e2d3831f03520c8c1dd835b0a2e135c1b68401192e0f9c1f783ed10a6215c3d884bd0522094c49c431f89be0cbc56f83b309be190c32283ad06b6168c18f8ab318a20fb4200825309e6241a322c32f1021190e1f384df87660f3c530435988ba14f207bc403080a24f449f88a101ee0d6432289e887670ecc2018401065e212c26dc1c708350f2e1b6894712f60df41b788c3172a25ca1d9c32f15be0ecc176864287670d6c19783b30a2e169c68384db09be0f2c221464386b6119422e873705ce24f4518894485cf190c173896311aa13a441a46438c7618bc321864713ce323c46d473786b6118448f43b38b4e0ecc1db831f11150f2e20083e70e6d0d6e52e83e7080e10044168a5d124610041e58ab706b620e41f688570a4e21521e5c40508020f2c52e892315722a4c4318527112d222e0d081a911160f921e5ca5d07960cbc1d98ae30b4e168c18f8c57076d2b8e1978a5d15c606a456f4ae3865e0f2c1d98a5d076e16841908adf85da1a0a190c1a30642)) (q (ReplayFast.packedGroup 6 0x68c2d183e4853b0a44277429b8192138c1f2428987ea1bfc68081d303aa1acc010801307e602c414441938a8a064a144c1d50d0a09e6218843f09910986182868484bf276c1088a428453075430440f782be03da110c1d703aa0a545d241ff88b218820e7c475172106fe13b82730966326a0dcc459089629220cac1ef181506060208080827716dc5fe82a8824306e40db81b50ef503de0eb81d50aca09ea06cc1b7036a1b3a051c627054d02162e1869680471514090401d814207e44e74015803a005405186f1010a1cf42628022810b04ec39c83430e5e0cc4266873f02761ce41ab86f6804704ec3df8023087a0af4160834d010a169c26c8bb10412230a042ca570145005600a801d87f6028a00ac6f10276028c3df887f0046005404283d3016200742628c3c803b21fc00e806b027616fc07b880f0e521df406c86d081ef008c00a887f0162028c21e82091186212c2c08996810b04ec0518023087a0af415f82c1024e0eec2d3818101ee0d44407832d010a068c104827881ef21ac0c0813b0e7e03dc39c86d10e7a1d1c37b4181857a0b0409383bb0b42169c2cc853f0146131428180a3098a0fb41978729014606042c1827d0e7e16f409d887f172e1b7c3ab875e8303148c41181b70e7e16f409d887f0a9e1a7414f81cf0e220a2c6774085810a1c5a09dc3f301471d0c110873f0302101c2d8855910fe110421787bf0a7a028c48f8527032a098409d87c90d4a08a40df831b0cee150c2a0874d0e15065609d891f0e7e149c2d881ff0302101c0518441085e1efc29e8085057a0afc160871f05361014559875f0f92097c35288a106362c441828b14827704ec43f8441085e1efc29e80a3123e1cfc293819504c206fc0c08229063616c4203874d044215642b786a50cee150446e426192fe10644b6422990fe0aec15e82c105ce10645834195923e1cfc29385b103fe021443f82bf05821c7c2028ab30ebe15640ca413b83fe1ce4220842f0f7e14f448f873f0a4e08a43a684190275097e5838305161d0886042873483ff21fc39f80a3123e1d0c0e7866d0d32021411081ff0e09088643f873f0146247c3a181cf0cda1a640ff82c1057e2acc43f873f01461d0c0e7866b0d2208842dd870f0ab20c642b742218e7e098448f4181923e1cfc13081810e72028c042873f10fe16ec3a18221039e19ac34887c90e690886042873510fe1cfc05181cf0cd61a4433686990b760604220842f0f7e14f42ac856f0452088448f422990fe087452f42218e7e1efc43f82bd05822ec429f8d0c83ff150c686418192461d3409dc91f0146110421787bf0a7a021439f82c10e8608a42938b1681471efc398813b04be028c3df808503fe0ff209dc28901460a741978441085e1efc29e8085057a0afc1608b0b062e04ec1fe8ab30e3e1c6c3b38d43056104ee39f87430b620af41448441085e1efc29e82c116160a7418b897701460cbc04282bf0e9a1cd439786f10e660c942a084cb0cf503de3df82bd057e0b041e98abf0e5d028e156832f010a1cfc1fa80a30a4e0dd41c087250ed6054c14981c1022e236c0c28751015a0f52051c441085e1efc29e80a3020a0b0415d84f481470ab415e8441085e1efc29e82c101ee2c2c43f8b1902c60a74511817f13da021c01a813b1376034402780a281ef0fbc1fa82ad053a110421787bf0a7a1cfc1bb80f705b60d5411040f787ea0cbc15d82bd057e0c5c4ab8a1902fe06041898aef097203dc3b18319851a1ca207bc31907ae1d0c07b887f0b621f2435686a5053e19dc2028a130e510ab615683ef0e7e09841a743d58ed21b9419b876e869f110421787bf0a7a0aec1608b01055a0afc19782bd15ee0b6c1aa83f5044308843b4872e84431efc397832f057a0afc1608343157e1b5c110875885b70cbc3df82bd057e0b043a483f506861da455f875f0db6088619b8220855b110421787bf0a7a1cfc15d82c1055a098458042ad865e110421787bf0a7a021415d82bd057e0b041568af704be0ff4559871b0e3e0d0c3b482b18d9a0cdc391425f810a097a156c7bf010a1cfc15f82c10a4e1c94559876307fa0d543a6875c853b110421787bf0a7a0afc56782898e7e0986293874284bf1d34114c73306aa1cd20ffc3d50e69073e2dd8410837f21fc15f8b1108322c4a0c3c5430aa503c60388502810b03c41fa80850de105ae0c3826081e31efc398873f01e205ac39c41958ade1aac34c8d0c8327048416d867282d721c42ad8c2b037e1ca2078c9070e8502164838743010a06dc3944085810a100435787bf0e8a1c2439f85b101e21c04394816b099a064c3df86af0eaa1ca4144873f0b62052443f867508261d4c1a788630da9064e14482ac82d716c42ad829d0b2a18ac59a40f18ab60a7426885950c3a301a042c6af0e120a2439f85b10ab6052414e87bf0562203c1a187690e021b543aa81b50166133c0ca81930b2a34442f8860f0c3a14940b588d516ea08a412f8085006203c40ff81cf18b1065643f82bd057e0b042f98753067e0f9c55f83250806132c0ca46af8e7e16c4144855b0a4e15bc357862b1069248e19f872e920f0fcc48347098e7e1efc384491f8f7e1cc2483c9070e7104861aa8120920f21fc66f87288e13150c38448e38b6a0a345098b53185d236e15e82bf0582286c50e8317142d) (q (ReplayFast.packedGroup 6 0xc84487851d052e233464786390bd618bc2e7890900da1164017831705a6108411180090106283445b810b09a60e0449242978bae146414b451d865e23f228cc04f0635144618b833a82fb05f448b428581ea0db4482865084830a1428882408a13103420588b8835724dc6608926833f21dc0cf894b118a0dbc1c68978833f21dc1bd837111760e344a0417d82fa06ac0cf8cbe89df00b443c44d3873e227c48a44d188aa1692267ccc111ed13361c98ba289970e6c63644b5872a2e8a110c44d04411246663810a86130e9c153863f18e10b9e5b58950858b00e42c9410d80720432153c3a705a90a5e190890e84e71034139828987862122139c40910ad089e286850f044e235a12ec40d081624b45b5895e84531034205893316d625d2113ccc1119d08860f782c483fb07bc46640b38166217a0f0c92d125e0c5c49541d9806622a20e5c037092105f6204840d011d05ae284850d0a1e2e3c4984149802e020207bc3c51739036626084c306ad034e04b813f144d02ce199833510c9028e06180c70225008607a83770571007631a86310d021744294401b803a1bd400d81d303aa004c139401d8dea046c0e9801d04220524515401d81ee046c0fe80a3003a02cc06c80d3004103de37a811b03ae074c0a48a6680431bd408d81fb0042074c00980f7016205f44fb814983be0b9a07bc251137d036605186f503f6008400980d9052602c412989e281b3046c0e9870303be09d453b40d381e61bd408d81fb0042072c0e980130a1e090430980d3030602c2069c9c7139a07640f085cc816707ec35e86c301ee0a4c18440a38dea046c0e981d5014607e453181df0e0d028e37a80a30292046c05981bb01b2027406985df044d052608d81d5029207b45e041498236074c0ea814881b3046c0e981d501b205260fc8a6281b31bd408d81df003a07ec13e811b03aa1c4c0fc876d02d5028e051801d0dc607ec13e811b0042075400981f90d9603dc14986d90d8a02c436785590eda0a22051c1d303aa0a9a00ec01d0dea07ec08d81d303aa088414b86eb03f2298c0ef86e8803b07ec13e81630442036400e814904521b2c12e85dd0145007608d81d303aa088400e86cb03f20a9e25a8a62803b088415385df0042058c00980b10236075400e825d823602cc0108163002602c437a81d304ba2cb434481ed13990a9e0fd827d023618a426680b309960a9c38a44cd8c52186c0fd827d02361b3c365858517f5089e0fc80b30c1a18a411385870f79132e08d81f903f609f4306861b044e16345fd40d58142035225ac11b0d8e077c364449b8796051224bc45b0991019603288d8892b02844174493813212d41044487818e009a234c28b1335110e0de8c2a8883052c5bb8c8b166910fe646832900cd00060008007021510c621c8431093910f621c847508e601a4013441d88aa1ad21dfc495083a124a00ac015077d10de00a854686b700541ad442f802a1d6a20cc0150cdd104e00a8a7a882300544494159802a0562203c015188d101600a8c48880700546254113802a044a200c01517050f9600a8c1887af005426943d5802a1ac21e5c0151655009e00a802686af0054221434f8a3a0f7c1b5434386860c660fd834f04a20c621a7c1d303f609444fb434383a613941a1814313e50d0e13a811b03ae0d0c0ef834f006e07bc54e86a715cd0d3e0eb8a49147211a452643438236075c0e981d514e6299c5318a770a1e03cc326868f03f2306a18cc9ef03de2822173c1fb04fa046c0fc870306320a4c07b86e90e1a0b9c383431b88a21a8a18cc1fb0e060a5438943098d761afc14e86c085cf06dc14e821917fd0b6e2d18504834f06940d3429b885a0a6a160c28f10d90afe43d88ca847f031c11f42bb88b2125a158c1bb1aa10ab620483ca85530054112811b143d0a6e21a851884eb094c0fd425f84be2a12139ca2f14c607b4040899c841f273c10789c683f707ec1fd827283f707ec1f9827284531c540a486ec83f709d40eb81d504e62e9408d81f90e3a075c0ea8273174a046c0fc86eb03f607f4114828b0e2908a60ea8b1f03ae09cc5d2822914760bfc18784c506122a945508721154e0cc4111427583ae07541398ba504ea0a6c38a427583aa09d41428a7c84eb09d413f86ec8537075c0ea8273174a0aa453e427583aa29f20b5c55b0b6e19a40b58c0084e709d4188827284eb08a43a081d703aa0a341488275086e1bb2144c1b7180109ce0ea8b1e84bb1bac05086ca842f07b44d1411b8dfe074c0ea8cb50dfe0a6c144811b057e0d4208dc6ff0582046c68082ad042e0ccc15f86e082370aec37f811b1a021b1a08dc11b05761bca08dc2c1019a1bfc14d82730562046c0eb81d5152e09745424273857e1cea08dc6ff0582046c0eb81d303aa318c35982330b4634b439042178536074c0ea86b30e9d046e4cd829b04fa09cc38c81d505b6046c10b821d14650b6e0ea8215043628ca160c28905761bea15fc1d303aa1aca15dc6ff03a6075435982ba857b0f1435c42bb8dfe0a6c68082bb057a0ab437083330e9d0af6218843903a6126c3dd42bb8dfe340414481d30eca0ab424387ba855b0a2437f829b05760ab436e42bb85121bfc14d8337066a1d2a158cb5513360ab619886d2855309fc14586ea84eb1cac143871484e7075c0ea827304ea) (ReplayFast.packedGroup 6 0x10cc0e282b901b62fac161c30b0d090ae618680e8856b056c0ab8026854f135c68742978ba20efa142ccb11abd0a060888119055109160e280bd006507de0fb824504b109ce3ea87730fa6299434f425d88be1272120c45b0ac508f6154823a80c7018c02f803284630e04113422983e62fe2113c4591765088e1c08bf88443135c1a0868306522faa10cc097006501965268ae703e626ca000c00100c9034e00080d283fb000425341e980021ee20f0c0011909076600084de82cf00040b341b180022212046c001011906be000888883570004289419f80021e6a0bec00103d105ae0008bc6821f0004478410d8002179a07ec001186d027e00080fc811300041f2405980020162043c001046101b6000855e80a700045c64051800216ba019c001036100860db828115622eb2004c0011112333a002c00100ca0b7a000c009027222dc0008ccb05f60bf400283970bee22ba002c00105fa0bec6658052800301b407a808706ee0144207800900022be401c803305661024206840b0042259443a8959062e0014163810d0c5e20ac4148827105a1cb41d483f701120d844194021896a021c0368377081e00240008af900720b1c31785cf004225844a682a7039e23b2010c087007201b407a8377058e18bc076810d081e00240008af9013e0014129824f126a09044954005810e01b41bb8039058e18bc325863b0b9e00cc1d38317000a008204fc4b5122d01b60288925073e2452002c42508460012028c09f00a2021c22a803907020b2c317806d021e240a036c5cf081e00240008af900661034205823d16d608a44a882fb04ba01540e788ee80a3021c22a803907020b2c317863b081e00240008af9081a102c036809f00a2043c0b582fd196d05ae019832f081a102c12e899f03c20c5c173410f89a2021a028c08709a2027c043845500720e0416586330cfe00040288ccb04ba128c08784bf09ce127a002c2eb000a0b4a087c09f00da021c22a803907020b2c2b581ab021e058c0c18cbd0219043e02884b90c62191c25e840f0012000457c8033065e021c1618ccb0626097401e8b37121e0334288409f810e115444f406d843e086404e84b900660cbc04382c31192332c1894051899e23e2000c09f1236000466582fb05fa01440f780539192224410c88de80a3000417e82fb05ca043c02889831162086423340519236118c087800105fa0bec665817d00da01442a6897d11f60864455405180020bec01980870072246c61186310ba2112c1c8848d083a13a4287822880032444000891b013e07f44398033010e00e448d8c230c62191c31a86810c5e18ec2e7844b0722027c171810f08c60c5c47082d3044e0014003805300a214b45e5852f05d2043424583610671000601980870072246c61186390bd618bc2e78391013e07bc1718463062e0004169409f813e2332036c08706ea112c5df86390c6a17ac340806c813f24240434033806600240a1891680db021c1c08039020a0b0c204840b06a62d1426e83a319c500ce0ec816b074e00cc0368915013e021c161839f033e1034205849f0a2a13e41b580ef1732114422a8982813f021c1618915073e067c1c68307001216ac0d78409081a223c4628509006a143c58283c3039e1fdc41888b303be08e43f3406d83b205ac1d38967010e0e7c1c68cc112de24bc26888be806700cc183806d071a22dc043891b08960a5a036c03303b205ac1d3830712cd00ce0ec816b074e01b445b8033071a22a2036c08703b205ac1d3809f0442246c5df86350d02088c1398cc1050a23842a6806c850b087c492808703b22efc31a868102d60e9c326892f060a08a2139c087123607645df86350cb600e40b583a70442112c4bc88d70a9a2f2c35b821b0a16087c1e486630b25088648d839f021e088446b422391520e7c66088b10c9a22720ecc1d90446253c18388a4844732cc00441d983b20024659891b05c6027404f88d30443088404341d98012103c57c894f060e229418289550012103c57c821f11a505ae204840d02d6210a0e8c05b17c105ae204840d011e211c1fc83f704e61eb440b828f1335027e04382c3033e0dbc43b839f03b1021e486830b121a0c042d5859d0a062434043830d06020c8a043c90d05ee05f4180808712de25ac4ad8969089e128c0b5809f12cd05f60a1800882d7021c486830112de143418688a7001232cc4a783a706e205ac48d8c69073a22fc07a8031050a0ae20b5c90d0602021c4b7840d0a9a211a04fc301001232cc4a782b5071a330466e8389117e05ac497896918d2074448d8391084e14b2043c39f010e25040048143027223444a188bb01ea21dc01b8cb9167e17e404f80870012050c4a18139117621dc468839f128203d465c85e30c96103c57c893b0f22093c494409f9236254c087408789960022036c22717950026466817d10fa1084004806d027a0acc01681cd0642243c0278ba306da0e541c18c430c5e18e410f85eb116e021c1118975013e32ea043c38305f6244448a808719750026004889a884300240be842106162432210c421099a228a210c21f099a2522111c975168a260a004c00904450a5e44f8967073e33044b784d1125d088e183891280db2fd448d400980120bf44884009865e16ac2ce8409081e147400485050ef90026186890d10fa))))) (q (q (q (ReplayFast.packedGroup 6 0xa6e21d829a854b07741ea4245854a091207bc5bb01ed036606c801500350776680801a80a70774029447d88fa01421bcc37909e511161458862886303fc4e4441383f6104a20cc9ef13f208444df440b947a2af410f89d8880b27bc505821f137d0efe01c8490873b28fc5208a2b1486015451740d3812a034a179c31307d20bca1a6c5c909b5052600781488017002c31782ca86770e241b343218fa6266c3e241b1824e30b42d481b084b309bc12b42178fd2077c3fd41c38a8215b2071c0e301ba00ca0c9c4dd00a1062651d821714d101ee03d832082af27bc0f789f6823f145c12b411582aa06940d381530a2103f61c0837915d503c60ab8406809b10640264053896e014a06fc7c30f821f443e781930f9901d601e80df004d012e53e8aa714d22a8c02a8aa4802b096468c80f1069a00540258d1b12e203f200ac04b041e0d340c4804b002a0d3455384e7019a01d455181151476323c318864706760c5c17d8aa480eb012c00a834d09ce03345568aa7147601d408ac30b154101d664780750c6229a43238ca100cd03f60fd83c904fe070c63b80fd023e04521b0c7d9051a1f12169cd1b05a50d3e2da8b68868f16f4528433d835614f2025c015069a012c68241b1836226d41ab414d8a921202025c0150622012c1a682db002a154c4b88d1b038a01fc122848f029a155466b414d829a050c62e414d869a346c00a81c512e2154c122848f00960b6c2628143027209ec2aa83ef04a60a4c2758807102a20e441b814d0fc50c6e4f18a4d04222a3a15ac993138d012e0258259862200520e8cb6d1349012e078801500960744254851507de0a4c2b341d1802a13e427b83210a89012e00a84f901ce0ae407881d103ea097c27b84f10e6e0d1c19084e7019a0a642a28565073a01fc21880b9080612ac07781110286094c27587a31732012a0fac9d9147a084453f404b940227fc02589f883a3005427c80e70313073c5d7858481e3131400ac34d002a140205bc5991951024e5f18a2a80eb00ec23581ef077d013615a829880970c5c19d8a2d133d0056202830d002a292c0c4855f0b0e06245e9804d17c2012c5d0844503ba005424184e7019a024c20580750c5a07d431885ff0c06191c5b18627067a02dc12c87e081272f4c0e88994809b00540268a4a80ab129402a408b8532092c289405581160c5c31e8054809b06242af80151456033404984af009a0c6a00ac01503122f4c5f08019002e0034218834d0a3900560788015031203342af81ff14e903c60c484af012706242028b1f069a0e8401e843100fa03c200ac18917a619f4273840511ca10c40c48bd30b0e005404980cd0426298c2af804d03da01d2049c189095d005610980cd01b607441a78a630abe00ec5b7862f0c62173c323833b062a2be41b080551506024c00a82f28b0f06241a68d58831310144728c9b069a2ebc23a8b91031110161a680e70d0a073c5d78493080916164728beb0739160e3e280850fa515be44c891d043e232a2b5c3cd18a9158e14488568137163c04d455f9ab62af22acca3b155a07cc4d1434f91ea247410988ca850f0d3c1d1427f84fe2084143880084ff0a3413f880c839711ac0e5421594762424550420f8c12083c10d8215145d154e60285528487162451d89d7043e2aba078c2430b8a03c22aac971098a0fe413d455391ea186444c44478896111c55e4551807227ba2a7c9d5043e2a7a2a3c453101115160878ba88a8706a428382388a5f025c672452d8702331213dc27b053114a604b820a8a33116c28c4525821e2d6228ec407094f100c5dd440f8b7215520d7c1ab035e0e8a202c2b90625040e12582510205037e1e5840e814b036c06f803d080a0294253446788ce0762247c605091e301405c80328a3307f426445138aca33ca288c1fd0acd090e05380ad004e0a640ab824285e30bc4341427b849609ea16dc59705b5000600082e08a1b018c0f242ab8a860aaa285cc8903362fac219817c820f1134083450980be07aa206c017081913fe00082dc89bf1f1460787d28487090c13d440d801a103226ec5510a920d5a269c08f1879110e0de84430b1623aa267c0af00910cc63c683310f1d0f761ee8cc8899b0ddc1c089ec897f27044e28375138512d60c18b36894f0f2c01944a3895a08d2247c267091b025c670446784ce00ca0cec19d035a03aa065c0950195118e2498312885f07040c2442781421e9208ac115080510961808500884732bc63b442188fa07aa20ec1fb0b8a104c27f440f82ae00ca206c019085d102e22886490c590f2620483c90f491026146828b0f6d05e60bc817300650f963ca828b051a1e621aec25b19c10a5e1ae854d052e18c200ec54d06f600741ae43c9852220821dfc44b091d0ea609f813101190e9e09f839f826200ca1cec1c501d10e5e02b8cfa87230a8c121808d004d0e366aa8ad686e3290c4ed821b154d0c860ce81ad01d10bde2cc85a70a050b0e0798a9885730c8c15c8057061a0bdc00b832105850d865408ac68673115c5f7432388ea0972190c8e504110bde59c860104710bae3bb88050666202a123c1df0b6e091c15742e98ee60ccc3e542e78eea0ccc3f941f783be07da171cd490ef109c63c588330666215a106c27104190b4e07489710206100a15cc49f0302097423a8baf069a) (ReplayFast.packedGroup 6 0x29c05583ca80e707140398015093e0f440048071013a02ec1b68881177608a45ae8c17017e353424a850d051612c2039c30700e100be0178c4d00e50216039802f1931002608e80710012036c05f80bd035a06a40d181c5002a05141de83d1093e14342728a3709bd0026038809d0176071400a8009028604e4098807d11020e7c0468253093e03941fb83a300ea057c1a9835e801301c4053811d00e2027405d81c50ad62204042814516fa048c12983a3050e03e400440858496094c0e28015093e0ef41e880eb065e02ec04240f983aa02ac24d407187e2005424f810300e204e41b680f9049e0654038810301f2093c0fd807f026204e40e2815b01c60e2c169415b820607ec03880f90a7614d409881c5034603c40b081dd03b2083a07cc1fb00fe04c409c81430176071412b83a3053603e4124815d1906100c078864e8207005424f807100fe01f40988139028602ec1b681c5002a040c2c0829904f21a2c1258253054601345c8824501c600cc46082fb017233ac28581cb0c0a08dc29b8be8820701c403f807d026204e40a180bb038a094c07283a307ee0a8c1f4835306be013407188c107ba1a12038c11d00e1021628580850b0501c60e284070d19002613d80710af60fac00440e587ee0a6205dc3f9023a02ea042c1b3010a14e205dc01502b6127c0a1813307a20e6c0e2810304ae03940e280e701d62d740ce8045061e02ec19881d9163d03961de832f0606137c07284e5017602f40f24103802a056c24f8385028604cc1e883cd077a07140668441008a0c0c5dd81a3035a02ec05e80bf020613fc0f2840309ca209413984de8883056c0a1840787a20e261de80e7002a127c1978bf1017602f40f284e509bd056e0e2815b17ce33b4072415b82b60d0e185830d0485056e1fb834302b60a8c14c434385720d0a0adc24b071204c414c807f00fa07140ad82d301e2038a0aecc8302b90d0e1a186f4832b12dc4658901116a065448c435f86861b9c37986f908821bf211bca71148e2a6c0ca8a0682c331945c88237048a10cc294415d83ae05745b5409f81b6029c1cf815b013e05820aec1c506be0574203415b81b6023403a40f182b603c20d9c1b310a515be4d0898d09a226ca258c1890b5d0d3e55a84b115a506e60dc8a3d089a2aea148c291069d154e230833c89630df4501447d83ce11e45bc847c819708ac06540778bb2001c03b448f899a342a0eec1dd091d12162a9856e87ab068c1ea4391896216c21bac01b002a1cea03ac2a300e90cc60eb83908167121419883370165072e0e58ad283e30dd40f881f30cf116c61178bea8803100459944cd8b32133229bc5370a9a15da2d2cb290fde1692119c329191a08ca0e5ca0315b2290c56a81cb14dd15de5478a77159201545674537959a29cc54580551589121e4ce89cf01a22a12051c0a306550aee29b82bb14b2112452a42f1804e121c178450b9576282457384d1153900fe008803f0a1513fe46084fe8233051408881190b610b763b080c501920b722b9ca4d14ee07b44d94437886e30b2277ca3d134a13bc535428184720a045f345258ae615dc29245958b2a009a033c0671919173641e87cd091620ea010c5b700410a9651e8abb03e62692119c327064a031c3f240679716019c15286a9046516fe0d1819b030916e65218ad503e626aa2d8c40317e116be53489a3189e2a822d5c81d10b60a3c3d945a5991a079423c805f0659168e3b987d5066e1f4a243c0c3090d0536208814c8537093414d414d85ae0532141c7b507821eb209dc283027514de15d8457089a2c0a19ac78b10b60cd441945318fb602143e344cd8b42169c2d4819284772f54594823a850b0a14640411f9abe047c1b443758a6e2bfc5108375142912fe0be84bf099a26dc4f543338f620ccc3d4432187ca0c8206ac1bd01a9109e213899b0a6116763e287d90fa61dcc33887ca8b2f114c27744138b8a104c2814595879601a210cc0950431164e48589091195163e0088cd88b1b02bc05483ca825f04bc2c5c08d183d109e2138778851b0a3413842299356290c56a822915690b8e171881a8b0f1f443cb87c5053a1f622b6c11d0ad916163bf88390666209a2b6c45f18dd0186030819082fb1dcc050879680a7014c0be42e985d21f4a26fc9f109bd159619580c717c1155608783568a9f117c5cd423b89c6032411d45318f0a02843d843bf800e0efa295c9b1132a087c4c44073805e01ca18bc3171059107e298841f0a55152605088608a3b147441c443b97120ca2216c43b085914e640f848b1039147666f88148a270d5422043d98a6a14ec20041f18c4607c20e5c54d039505ee0a583d882ef05ec0ba80328127024c53a417182ee05c401945118d0a098c121436f86fa0dbc502416787ce0d92043c16719e2021a080c1ef14ed03e607c81008a170d942f044f38fbe2f52276cb8b17121fba01ac03b00690966259899104b2082a139c32f04e501c62d1807104f513762a78a38863b017418e44ab8a72292a254cc3d080a0dfc4c3446388c61a12252c4930d090f761ee8312892b31043d8442d885a1322236c46d157512464ef84ed1491123e2008238806b00d44e3446d94d607bc51e423798ce016c63280bd046d112e225846d05951206145849486b707ec1ad43d58456142a0c3c5bd030d)) (q (ReplayFast.packedGroup 6 0x94c3cf84e501a607bc10e860515c908be10080b304a61e7c27280d3145608743028a74816708041278c2909ca002400d823909b208bc1d3826107b213940a189f302ae11b41be81b90b3602cc18e8431048d02ce272814300121eec26d80b284c3132c272423989ca103411c82530f3e06a4272814313e6055c236837d03722e6416280ef02ca0aa401e82b4848f227c1618b9882af139409c8157141109162be8395011211741ff84c881db2f5424980ec8477135c5ea8564839308040e4423787e20fcc41f8237047508f60a5844480c3135c03087fe84770fd41f887aa846f0fc411b8b35102908de11b83f114f218a42f7814b100508de1f880090efd0896229844d15c9083665184e48403220404e848483ff0eb464f404f93c2034456b400b8566013c00541fb86fe00ac0d241f987f21eda07ec0fd141d07de047851c83bf06dc44641dd828604fc20d41d980ba02020eac1d9131a0ae40ea41d983b2117c0ea41d983b2075650481d513dd07665d08b6083ab07cc0f7898d13ee046e020811a835b0064008808080ef00dc19c8c7500ee17ea0d2c0f30a1e176a028c1ad00a106660d28198812f068c04b4119834a0462052c5a9014903e61e780f881d3172407440cb80be032a0e9c1eb086a074c214840103c900fe1b6803e839706942c5406188e601820e4c2190411071630884dc8367087c4ea416f8b662f440b787d307ce1f420d8c3b7076a11ec16f41af835e16ec2de881a835f21542e1881e83570c442df41a9808202020d3cbf9148506960d2830d0b25069609c82be833b0c1c281419982fe04620cacd3708ba145c1eb41858b5a166c2d384f10a3105862e48bc482bb220c294818480a30254028415b8012006c2c640ed864a0e4419340bd822e070417e8c388177060c18940ab8fda219c43484990f25025e0d081a508cd0226044811d0112005404b80bd02b613040af84c5061613dc278845b003606bc06c847303620a1c1b683f90792093c12980aa811313e400a8097069a02f40ad84c102be131418584f709e2116c00d85150e6e0cf40d8866701d6168405d8149017a155c00d84b9011203b409c85e081db1dfc41f88390f5606f414840898b4204540e08089085e26444ee40bb829200f46198081022a070402c40978622145406c8475002a0c2c27c872702b6057c2d084f709e205845a780ed02ba025c05d41778f121e041e1878482bb33dc07540ed918e0572075c34d011d02ee0b0825b01b211d427c836d017605dc01482fb041e07d420c839d0636099416389090c5e03b460680ea817709bc134811d04ad025e0ad815f0b4213c427b830b0a2a036423a84c5049e154c12983f9041e0a041b68097017612c20b0c0d908ea005426084f9098a056c27b84f10ace12b406083df02c20fa42a9416187d205842f0817784a2083a0b0c8070efe1f8c0fc848682bf13dc2a2415d89421dca0adcc0511ea232c108888082b3007c00782010479051606881fe826f016c097c03d0101046e02d8080823304dc004812e805f0efc017411186fa0b12081c45d072a0d642bc857503561552028c99107220142078ca3901d721bc53340e9868a2cea073c533092d038e5218bf91569038600b800f0103002404040dd89f6127a06dc28d05c502f60088019010102e654e89a103e628e2056c2d7091d029e4e3898903e6277a052c063084101fe3ee8abc80fb1664290407b84a2090a039c3af08f6146c2a5400980e602b42428015093e01ec03981310012036c052817103f5002605c807b0272050c03f807d00e607141ad8253049601fc00481c5002a03a405e80a702b102e603d8131027201fc03e8073038a038406e817706b501ee03980ad01ce01ec0398117038a1a340398423038a01cc61c813302ea05dc12280b9040a098203dc0ad00e701cc071807a813f20e43f187f503ee2052039c103022204c40398225017a091408d80f102ba038c44b8073822204e407180730012005463280eb12e204640ad827504a603c404f87a115522aac1b989fa82331f343f185cd0fea077c53940eb822204e409881c50066036c08c824f04a603ac107411981b6005403f806b01c601cc00481450392057c08c4145828a057e05384ea82bb058466d415b861a13aa0a2c7cd102a1f8c2e6883903ee1fd208cc7cd102a1f8c3d585cd107e1fd40db8246822304640fd80e301ce05140218111094d04660e280e300e6094408c414581c601cc0e281199a060512075cbeb0c2e0762071c015093e038c07580e10909040e00a849e81c70c0400a849f0206038409880e3027201cc004801502b607ec078811882b7094c12581598a1613ac2e64119848612341074103802a127c07540f988622042075c307069601cc0e28199028a04141978477063207140cc811881cb20e434a8814817f2e7c2074097812e069c259820c814f335c597868508562faa03ac43b047501ce0a18015093e029c60b81c516ba0674066850d09ca01cc0dc807509dd01ce1868072814f0c1c039407592122d9c4ca407381ce0d2c1c44071899a0eea004c3f900e201cc06d807d001207ec0e28131014e024403a816111e5029e038831100122c7a04fc13101b601f40e28159013d01ce08e807100e600240fd81c5014e051205dc7a116a20f22055c9fb14762a841138a94814f) (q (ReplayFast.packedGroup 6 0x92c1b8402d80262ad452184570022280c0058ad306fe148c44a84d1113e2e643178a9715a203bc2e781cf0a3e29bc0168ac105aa0e94162402d80120a2c0a4825f06e1009600980111406002c569837f01c5004e0098a970496011a009ca430022280c0058ad301e6004c59f85e90bf21a4c19c864d15aa0ae4186845f16b60e340448b9a802700445018a4300162b4c1bf8cb88023069c00880250026038a012c1390b71004e00581a704aa1852008c2550552002c044830b08b6002c30a8ab5148604e45cd8b5b17f1002e009836d005a002c3d3830b0719002e0098ab500160db40168011004a2b641c08a030a2a127c5ca83df02be06641c64025979e085c32f8239093d0046005810b00260db401680770022009407d81291406239463d8ab507022b640ca81028217002c009836d005a14541b183e707a501de1d68c7300321454333402d802604f4501802d00ee2b641c08ab50616059203bc14313562b54521800b192617ec0ff801103720bb2016c14313562b545218c930bf6176401685b916922b02009c013027a280a009c1431356290c1188ad9002601dc56a4013843a002c0a189ab0056004c59f810b01e62a5c07783bd04c60d9c0eb83cf0a61075e28f81d716b611d41258357049219f4101828484c70e0c005421d828626ac0158013167e08c408580f3152e2b645218143135601dc56a845b15ae08741258aa68463004c59f8143135600ac08580f3039b093c54b40138c6a17e400581431356290c0098ad9070e145c0e6846519262b5464e849f0a7a00445e782390cbd073644a8ab48027290c31a85f9028626ac01583390b722d6c19188ff1569002e56881431356004c56c8a43005a04f4501800b0bf617a445e400b827a280c521801315b2050c19c85b916b60c8c00541a786160aa2041c45b1741004e0098ad104aa280c1bb8ab504a6011e18683708027050c0098b5b04e616e2009c0131406011c071401395a2069c55a808315aa32745e788e5002610d423781028107069c55a8a43089a194c186808282cb0c341c6408393b605941298aa680172ad4568837701ea050c4d5803915b2115452181cd05e210ac22d82f915821a1c00582b704622a9c041820b04c62a5a17cc14305f22ca45ad42f9956a0ddc07142f195a2050c55a8a4306ee2fe45d08b5a85db2b5431b8ab5124226aa087c10f09390b7e3c587850ef233e43b840ff81fe33fa169c8310b050a9e1538324838b096c01b8511080a07144c342c7945629141848a3e84d309840aa8268858b345c33341f38236000a0c5c117031505be3ea87d90ee605bc3cb4077889207cc03b42c383a6000a145c03d0ae1028e051828a857f005400d834105e10aee5748213151d0ad6183840a85670c1c20241698682135c1768169075a1ffa154cad7148608741288aa685470d04536429b86661dc201dc01500360f5a01bc0370aa228f201bc03b006e27f2031c06303d50356090842708d220843bc8aed01aa19ac0c685ec8523215c3c287b1103616dc240818d08890a362c280e483ff0e1c0ff427388ba2e82122c57d048a13dc278827285172f9c19542879aa60eac1b24279807a05cc0b540d38906034a0efc5bd0766077a12fc25f194a0e32100c201075109d610083a68433080410c41038402040a0afc20102bd09ce100855284d3080423e4265840214920bcc20102f1014e100805282e308040b841938402064a000c20100010986100850c80c708040314005840200120fec20103f9078610081e0811b0804046419f8402067a0b5c20102d5091e100864e821f0804087405984020162036c20100d900ce1008032820304043bf4239840217142b0810e845f017409742178a2a0d620f7c0090b4611da0dcc3991805055e05087b2820302843d540038006034c6ae80d300060c4424840d3845e13940a189f302ae000c0f782b5042e11b40dc868500620b2c31a865b01a608441078a2b0b02040423583c708960e9427383050d160bec643839c820313940a189f30a9a094c080422f861607bc0018684842f055c272814313e60db41bf837d020231b423641ef8402139409f803d001205ac1d481731865034e53181ef145d02ce1258a38800702cc08080d3089213940a189f3000600f40ab837f0012085c23682c502c62cda10bc30d0005034e1008157149200dc059810109ca000c01e814313e60dfc00480d3026204fc10b8ae5045e12d43cf422f843a292210bc201007a17d4117826d00b20cc2001c20109ca050c4f98157016604041bf80d3056a00c40018a49042e08bc125821b0f3d08be54e835d0c21085e0018a49056a087c572400382ae0ad401884e5028627cc059810106fe153422480030956085c10f8a3918d603cc63e42178496090a001c201016604042248157056a00c4272814313e615341bc837f01a608bc125879f042e059400185e50cb20f1c10d83a506762912117cce104b6184451c81ef14cd0406526810115cd085e15a81570f3e059405984e5028604e423682bb09d60b12059c239040208bc05982530f3e13940698a49042e1814123858883b301040ec42478402139401e814313e604fc004857102d6020451f8247147a0be45db83031482204452287bb072e0c7a123c15709ca050c44f8a45071610c210bc489042d08e6100822f0166) (ReplayFast.packedGroup 6 0x1c9c003808308b6012400c82ff145e267453182a703da0082024c089028613e400380830032273c517899d14fe051453140198906038c00c80e30112050c27c8727000e020c241813508b60bfc12882a7073a15dc01081d1009226644d3805513510126125804196c21344078402192120ec43e54019826a07d418d824b04a210642688a3904222752005c1c7079e3152002c4f300150006262830505f6002400080050032051c0108b7d077a068c5368033035e0b8c16f8cdf088a1ec2002c0090002172405a832f0622008426d830b00920f3c09981c7003600140b0860b05b61914282819f03fa13541e480eb039209ec02681a303ce01a2002c8e50a2a057c00280e307c609aa019c3c90522035434a87a4803300840028019006600041e480090006156414c825304960c1412d806501722ca42dc82db0c8a09ec1ea80ed03c22d345e48c2d0a9a05dc04789af14120db40378610806717240e3834900060b6c02940198002008400487970f8a1f640be829d0fa20f9c19082e90fa62c9c66f83bd17cd001600080210012120c0678129010613dc09a80e303c20144045824b000a05f42c3400586160442000c0010042002400d800503462df40a8814f0616133c2ca8009038205540a781a1098613041fa801b07f20f4c03880ff0cbe0062002c021000a06ac13e8be7077a00242628305000e00041fa84b905f60fbc02287ff11d20b8c5ff888b020d0016004802103820c1400383f5048e00cc0f0810d02460fe404482e906160fbc14682a517920d941b74001860a0084393806705b6130c26081c10012006c02080d9000a043400084d717ce06ac1d6819304a6092c03e40678986130426283f509722df40a981550a520ef403380030f8a1f643e988e30fa1010621a847f0e4e0fd4004800700060ba40208021021a2f9c1fc83d2821b0bec53640eb93ae15640be4021860a131409e834d0112045c082824d023a09441fe86430f421564010400b83ca017c00540cf8112039a066c32b05ea0cb205ac349000d0096262841c80431f643e1879700421f12011c0cd00460f2413f81c1022e03ac08b83f5031e158a011c023104216f40ed86290bbe009434487b707ea215c1e283f9107d009641085bd031a02d44198add10ae0f1441f844503f1008e41081bb0b7a0abc31485ef00d6008c06780b510662b744cd8856804716f4011885707ea0d343db832f0901008e14483c5024e20fc0c587b70a920fa442840138012004c3c5882110ba1edc2de823c80270454004836d002634ec141828f0a261e0442385270049004e00987a50f6a1eb4293879d004617540c340138012004c1ed810d0cca207c3c4862b0b6e0a3c0ed4115879e33a42cc84da821b0f6c330865700461974352852705821fc2009c817108e06dc14785270025038e025810c81bb0804619404b81c6012c26284128097050409980e3022a037447281c9018a083c041872705fe0f240254115821a0fec28a80c5030a13dc0948115027a06ac0f040dd81ba043604480c481bb1364472810d01ba08d404180c4821b13642418243041e04d40af80830946056409e825881bb120c44180c5026a02240af826f027a095a062c01504862c7c4728c9b110613642a180a5029a09b4062822b195a00cc0e08cc2818b2c7c12188e5110602940a68c9b05ee13640868b39018a04bc06e414d963e090c47288831936136400a83a10a0609dc2cf81a318422ce423a8bcf04ad03761218b1f19362ce40cd80c5185213642a18883033a00542e480dd000e0ba41718331031202bc204410f8b8a11742ba810e8277094c121413588c215f418881350d1633544098490826b0c4412289df04a62ab410d8a48825b0f9410a412988e22ea207cc55b0275018e2168ba68033002421a851f0ba614240f3806304ae00641f0852f06ca2e4c5c580f900ed04460e880f10ae615bc2688b608217002409a812d0395041e0dd878482070cc40df40eb84f230e2060c49f0023038c12980e311ca03ac008852f018208ac0f040c181c60c0427c82b511ca03ac0608307130e094415980fb87020712008c4f9002103be15d8a4c81d713e400880e311ca14bc5f581e081c7127c27c80a5860e090a029c0a500a502de26b82be812f0684130404188720102043c197012d014e043805281230ef407540418852053201fc041007d02160488d3280ef0d443be800680b7271c5208a3d0c820b32023c2ef065900c601889c6808b215c66f8820805b14fc05b848303bd00960dd80138b6e13f44364011860e1a12005cc8d08f20caa003c025148600b456a80130022280c54b80f3000e26ac2dc8c93020e17ec2ec830d00f202844ed4007800e2b640098465152e0b440088a03148603cc009800715b2002c569836d071e2b4402281d915821e446558cb8808b290c0168ad50022280c2dc8c0a805b004c0058a11005a153c2838015011208ec00986871ab20e3455380cb008a05c459b402d80260ae44d5800715b2002c5218a6f0b2e2b5c044826501cd0096003824f15b1004e005801114060d3c55a800715b2290c11381cc800f0044501800b15a60dfc521845700262ad4012802d135608a45ad811109a22e640b18a97000e32b41258085001a005c1b880cd016100b60128013156a0044501802d0006134402d8a97025e)))) (q (q (ReplayFast.packedGroup 6 0x20842de802c807f00fc40c8355102d00fe00a806f0026213c42087af0172214200ac0e70146036406785130189002e183800b002a050c1a64015802a012403e4015801600fc09c81430082001c00a812d013a01f415c809a8083002c01e808100ae0512005c307061a027c05a8049008201c40a0800b000a012c13e83bd000e120c00a802300b20f4c0b483fc80b302d402083cd05fa0182011c0ff023a04ac67780228017016402585c9046e002c1f882ad00e60f9c045812909e9010605d84d9015e010405482fd087d02a604f80b50082001c11d80b5002a02a4024809d06460014128809b89d6026a05dc0410cfa02d2057c5c9011501061a6809f04fa005404e80a900821f143e980d50fae110c3e6818307d21e5c14e87d08083004405a8049013e0c34125825109d600540548007013a000404d88e5008230a464d84ae8137047408783e9013604d2020c57300820742054c82110ae170c016409f81c602d204dc29d01f5025e15c81f2811f105c67a8591017d022611680891a5101d60008b3c80e70004074405980020bda025c001074100161fa8011000a03ac24f83fb0b9607bc0018b290b4a012c05e84ec8097070404b826104d2068c0f440058022127c1fa800700ee0014089404585ba13b2008c0110682012c0c18001052601d40f1868480230fe41fd803f0096060c08b83f500020a4c09180590022063c2694011877a00440228007025602a408e405987ea012c14983ef07f20fec01f818302ea01641de81e1021a014c065800280b30fd408b818f011e2f2406f403f807e01240a182b9022e06b428a88e70bc20fe4241804b02ea09d403583f502461f34064809e807f012c12981c102ea01640d480fd035a050c1fa83f907de01cc01f81f680e70704025817500b204c40a1809b11ce01cc4de409b83622dfc2cc84e080e7012c0ba82750002239c039843518c228a41a080ba80cb038c03e404b87de0fe408b81c101b6012c61d811f07ea000409e8bb907f20fec000832f0602039404d8065110e0572054c12f0a4e03e2025c11703820c1c05480af02420404025807c81b70fec1fa81c10296001c0a48173015e0bf40ad814704fe036c0638329020505261fd8117038205220a5c3fb022e07041838149977209fa0a3c15b02f105161178b22827b038c280413b82b6062a07fc0ff13ca1ec205cc28f017101c612880e280130024038402d801200b209ac009053504be00482ea81b7002406d412d801209c2044c0090111008e00480228067002401940dd8012037203bc00900ed04ae0048b4c810b0024042412980120a1a091c009051904860048278823b002417140ab801202aa065c0090195006e00d84368233002419a41138012168a088c0090b1d043e0048584821b00242ce410b80120ba2083c0091985041600484b48203006c24d40ff8012048207ec00902d503ee00488e881ef002459b40b1801202c2075c00906a1009e00d802681cf00243bc40d980121e2a06ac0090ee5033e0048782818b00243c040a380121dc200dc00900350156001807d065e160a023c43305c2011a00cc4e900410056183807d002a0fec1f6830d07e6163c1fb810f00320f4c08c851506d213d402a401987f60c3408785c5060e001c1f983f7002a00040858b3d003100b6016878a80ab0ef41e6851c805b06ec1578629053e00b41f787b710ba0f9c42b80f707d220fa016c1bb055e18a430f829f10ba139c1ba801510a2031442b80450d2a1a6c1de8289065e09c441f823f07f21edc067811d09ae028c0008be700aa0a8c167802c819f000400a8149030204bc0898313005b0b940bd835316fe0e8c291802c818b0fd411e87b68173149c2a083c118fd02d6183807c815b00046294021815a20ec0048787103a216469e87f903762234314829f0bde02d43d980f710a6071c1f9885b0b560aac1de83c1108a055c01040b580121e1c0dd888d0c520a7c056883b07ea214c15e83fb10b502b600483f110a61e1c1fb885b0b6a0fa442683f90f66052c222881c814f1a142058405130e03ec10540a582ce13d200ec01d097a0a5a048c2b90879022e0008502811330a403b4083800233f203ec0010a0101c61f9807680df06d40dd87a480d3000421240678602001a032c0fd13f5018e00080a480ab04ac05684110ca9014e000868480a3000409d404d8c0e27ba024c49f0002094c0624021915a05b40c681050dde01ac62a4005800a000a00cc4eb0b09000601083f3009a0004073802107ea0024182800707e208dc18583110032050c1e7813d00c60122026c02100020fc42ae400180420d242e481dd000101260f884be80430084182800680430bec010402385ce1fda010c049098a008419780090972191402682e9000610fc5a682e30002050c09883b900a202440bb83f907d206ec01183c917fe23a2028cac31596337c18b404d865e008402484c1098a00241198a6d0442000c0d180c30fae01341fc87cd06c21f643e984430ee5013616d800904f6083c699812c8093008419780488043127c04481430001006619780190042012600485a30efa000c17d8232804300241f9868b07ea006425c816f00060c445c883f507e60f2405382a5179215641298251098e0fc40804019865e039c00c824107e60024076877c8033127c27c80890286) (ReplayFast.packedGroup 5 0x208406c80210032215c5e6833f10650056000800510ba208406c80210562189434c85c10032215c197801509d208dc0e18849022a0b6416b801303d6008a00cc7fd10ba03640108337037a1f6424582a1011e1fac1de8289024e006403586a101ae30a44194019824e062c3db8163004203641e48b5e800700040028007003600040028007003200b400f8abb12122ca4001401f80020014003802109d212f46ae80ed003d00b60008005000e008418684e9187d002e00580888013002c004402180160082015c00b1075009e00580aa804b001c00cc00b0031008e00187d8803f002c03b83f30029006e00580191491005600581188027002c24f4011801601da007c001001d0016002800f80f605fc021825101ee2c7a002c01115ca003c024807f15d22af400289b11416004c4f08b470c7217ac01780a113e9004e00289b1001e0044572804915d22af45058a4b044607b453a8507195a017c0bc81068023003c55e8a4b000a294c484400f800a292c0078a5b15ca282c4d8802b082a17ec2ec8079061a0c04027400f801601242a3845f000a26c41808b9b061a29d40278620800b00140a18ae0800b002c00780e100222af45058013009200141ff80dd014d004e1be8a4b000604dc11389e1153e086c1258aae801f004455e8a4b08b2282c5f7800f0bf50046505809705722b940a18ae100222ba42a687d68023025c15c8a4b044a31b45db836d02122b6a007c637157a282c01c8b4715d2012457284470591002e00a800b064601a2005c00b0002090c0078c29002a004c13e80110216019a008c00f004a136414083bd1852004400a801301a6008c033400f8036003c013401b8036007c013c00b000200b447282090d09006e0128013002203fc00a800b006602dc013803f005a239428a804908be28442b6834318f600ec00d802904fa092c1b68041065e0474085812b011612842b981d501e20fa42e2861106d603ec0968135068e0b1c10f8bfe8083019c00a403f80160004099814104321a12019c01300660ef402a8015072631ea019c125002e009400a802d04ba15b45f38090805b01a400a4025802a004c08d814303520ae402e807d015a000c1978c2d05a5005600a806504a201f402488e50002002c18980070026014c231840b130e101404c84f307020bcc08740158022004c1978033005a005400580ad004a01b414a820700a500561978013002900b619780130b8e005602480e30182094427583f701c9004e2e4807506920f9c041851507e20d341e783630322050c1f98217000e08dc1fa800b005a005401f80410a4e004c4274041937603444f6402d90ba)) (q (ReplayFast.packedGroup 4 0x52018c0c909c60b74066402f808a081200fc08704ce0112006c02500260c3400e8023001e007c27a8307020a00540068c7301da0042012c30d0002001400e8023001e0fd41e883cf022208dc052857f000d004e009801f8092005618380028027005400080131aba003c002804d061a157c077838108a200dc00e802300422d1c31c85fd028612bc64980b2802b003c0008005009a0c342af80ef003a14b407a83830029007600f8023003a00f4098813f011a060c058401d8046094c00f830d004a007c000800f000a2f9c09d8107151212bc077855f09d600746ae802f189e32b4049402f8046003c0e9809316c22bf426880b2803b120c161801c804b007c0008005005e0c1c012402f801e008c00f813b010a00b4009824b0a1500b6129802380c6004c0014021805612f40d2401f80020014003801f00a215a40008005187a261c22780210816008c2a68c09057214ac016801903f60944202402d8496007a011c01f000200140288987089e15a401184050952107c1258693003217a407981a5197200c2011c251003d008600f8001000a01444c38c3d06f600d422782cb0c6a1a042b48cd10496006200fc0010485006e2028381081500660d98a38800f001c25e8020802b29141098a86800f008442e800709161f62003c015000e) (q (ReplayFast.packedGroup 3 0xf44000800d0d0a00440648beb11ca302425280c70186001400385110032096c18a800f080a0db4014820d0c22302c4c3839900b50026006801d00060f4400080230d0a0f34008801f03c1001e006801d00060f44000868500220f340058045005e081c00b8095008d000e006800f002600040028685005a261c00d8301000628440768009000d004e015800d003a008c00780130002001420284bb0032050c12980290042261a009c24b00450036012801100260074011800d0192005429781e0801b0004002800d006200ac25e80250046004c00e83bd18f20a540134031804a004c00e83cd002200c464d801591ca) (ReplayFast.packedGroup 0 0x1200740a1801d0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18423 : (runProg 6 (evenMask 217) (s18423,get4 s18423 0) p18423).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h76 h82 h88 h90 h92 h100 h102 h110
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u92 (R u90 (R u76 Z1423 76) 90) 92)
  have u96 := (R u92 (R u90 (R u76 Z1432 76) 90) 92)
  have u84 := (R u92 (R u90 (R u76 Z1434 76) 90) 92)
  have u124 := (R u92 (R u90 (R u76 Z1436 76) 90) 92)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s18423 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z5653 u36 36) u96 96) u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1063,(R (R Z7087 u24 24) u88 88),Z1063,Z1063⟩,(R u63 (R u15 Z2411 15) 63),Z3510⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z5994,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1503,(R (R Z7402 u24 24) u88 88),Z1503,Z1503⟩,Z2645,Z3823⟩,⟨⟨(R u65 Z452 65),(R (R Z6350 u24 24) u88 88),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u110 (R u102 Z1961 102) 110),Z7758,(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,(R Z2908 u88 88),Z4344⟩,⟨⟨(R u110 Z716 110),Z6703,(R u110 Z716 110),(R u110 Z716 110)⟩,Z2156,(R u110 Z3223 110),(R (R Z4862 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z5716 u36 36) u96 96) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u22 Z1096 22),Z7160,(R u22 Z1096 22),(R u22 Z1096 22)⟩,(R u49 Z2514 49),Z3614⟩,⟨⟨(R u22 Z261 22),Z6063,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z7512 u24 24) u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R (R (R Z2699 u84 84) u100 100) u124 124),Z3866⟩,⟨⟨(R u15 Z531 15),(R (R Z6396 u24 24) u88 88),(R u15 Z531 15),(R u15 Z531 15)⟩,Z2016,Z2961,Z4502⟩,⟨⟨(R u79 Z747 79),(R (R Z6793 u24 24) u88 88),(R u79 Z747 79),(R u79 Z747 79)⟩,Z2182,(R u127 Z3253 127),(R (R Z5128 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5774 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1260 u26 26),(R (R (R Z7207 u24 24) u82 82) u88 88),(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u113 Z2537 113),Z3661⟩,⟨⟨(R u79 Z340 79),Z6148,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7532 u24 24) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u102 Z2782 102),Z3955⟩,⟨⟨(R u92 (R u76 Z610 76) 92),Z6548,(R u92 (R u76 Z610 76) 92),(R u92 (R u76 Z610 76) 92)⟩,(R u102 Z2059 102),(R u63 Z3024 63),(R (R Z4586 u36 36) u100 100)⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z6891,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,Z2245,(R u63 Z3273 63),(R (R (R (R Z5237 u36 36) u84 84) u91 91) u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5820,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1471,(R Z7291 u82 82),Z1471,Z1471⟩,(R u113 Z2572 113),Z3737⟩,⟨⟨Z392,(R Z6232 u82 82),Z392,Z392⟩,⟨(R Z1815 u100 100),(R (R Z7559 u24 24) u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u127 Z2850 127),Z4038⟩,⟨⟨Z669,Z6612,Z669,Z669⟩,Z2125,(R u127 Z3153 127),Z4700⟩,⟨⟨Z924,(R (R Z6957 u24 24) u88 88),Z924,Z924⟩,(R u110 Z2328 110),Z3399,(R (R (R Z5454 u36 36) u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5667 u36 36) u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1072 u86 86),(R (R Z7092 u24 24) u88 88),(R Z1072 u86 86),(R Z1072 u86 86)⟩,(R u127 (R u79 Z2437 79) 127),Z3531⟩,⟨⟨(R u1 Z207 1),Z6008,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1510,(R (R Z7406 u24 24) u88 88),Z1510,Z1510⟩,Z2662,Z3830⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R (R Z6360 u24 24) u88 88),(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨(R u102 Z1966 102),Z7782,(R u102 Z1966 102),(R u102 Z1966 102)⟩,Z2912,(R Z4444 u91 91)⟩,⟨⟨(R u15 Z728 15),(R (R Z6717 u24 24) u88 88),(R u15 Z728 15),(R u15 Z728 15)⟩,(R u110 Z2167 110),(R u63 Z3235 63),(R (R (R Z4866 u36 36) u100 100) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5762 u36 36) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1154 u24 24),(R Z7173 u82 82),(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u113 Z2525 113),Z3618⟩,⟨⟨(R u102 Z282 102),Z6080,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R (R Z1628 u24 24) u28 28),(R (R Z7516 u24 24) u88 88),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,(R u113 Z2731 113),Z3875⟩,⟨⟨(R u79 Z551 79),Z6412,(R u79 Z551 79),(R u79 Z551 79)⟩,Z2027,Z2986,(R (R (R Z4516 u36 36) u96 96) u100 100)⟩,⟨⟨(R u79 Z751 79),(R (R Z6798 u24 24) u88 88),(R u79 Z751 79),(R u79 Z751 79)⟩,Z2204,(R u127 Z3259 127),(R (R Z5149 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z5778 u36 36) u100 100),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z1287 u91 91),(R (R (R Z7212 u24 24) u82 82) u88 88),(R Z1287 u91 91),(R Z1287 u91 91)⟩,(R u49 Z2543 49),Z3691⟩,⟨⟨(R u79 Z346 79),(R Z6176 u82 82),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z7538 u24 24) u88 88),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R Z2801 u86 86),(R Z3998 u91 91)⟩,⟨⟨(R u15 Z621 15),Z6564,(R u15 Z621 15),(R u15 Z621 15)⟩,(R u102 Z2070 102),(R u127 Z3061 127),Z4632⟩,⟨⟨(R u79 Z793 79),(R Z6906 u82 82),(R u79 Z793 79),(R u79 Z793 79)⟩,(R (R Z2268 u12 12) u36 36),(R u127 Z3298 127),(R (R Z5267 u84 84) u96 96)⟩⟩,⟨⟨⟨Z139,Z5851,Z139,Z139⟩,⟨Z1482,(R (R Z7309 u24 24) u88 88),Z1482,Z1482⟩,(R u49 Z2597 49),Z3758⟩,⟨⟨(R Z403 u88 88),Z6256,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1893 u38 38),(R (R Z7566 u24 24) u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z2871,(R Z4138 u91 91)⟩,⟨⟨(R Z694 u46 46),Z6636,(R Z694 u46 46),(R Z694 u46 46)⟩,Z2134,Z3177,(R Z4716 u124 124)⟩,⟨⟨(R Z966 u84 84),Z6995,(R Z966 u84 84),(R Z966 u84 84)⟩,(R u110 (R u102 Z2379 102) 110),Z3418,(R (R (R Z5471 u36 36) u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5704,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 Z1082 22),Z7131,(R u22 Z1082 22),(R u22 Z1082 22)⟩,(R Z2475 u46 46),Z3553⟩,⟨⟨(R u65 Z226 65),(R Z6036 u82 82),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u22 Z1520 22),Z7439,(R u22 Z1520 22),(R u22 Z1520 22)⟩,(R Z2671 u36 36),Z3847⟩,⟨⟨(R u90 (R u76 Z488 76) 90),(R (R Z6372 u24 24) u88 88),(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,⟨(R u110 (R u102 Z1970 102) 110),Z7802,(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,(R u49 Z2932 49),(R Z4456 u91 91)⟩,⟨⟨(R u15 Z735 15),Z6742,(R u15 Z735 15),(R u15 Z735 15)⟩,Z2172,(R u63 Z3241 63),Z4886⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5766 u36 36) u100 100) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1174,(R Z7191 u82 82),Z1174,Z1174⟩,(R u113 Z2529 113),Z3633⟩,⟨⟨(R Z294 u86 86),Z6100,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1659,(R (R Z7522 u24 24) u88 88),Z1659,Z1659⟩,(R u113 Z2739 113),Z3880⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z6428,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,Z2038,(R Z2991 u26 26),(R (R Z4564 u36 36) u100 100)⟩,⟨⟨(R u79 Z757 79),(R (R Z6804 u24 24) u88 88),(R u79 Z757 79),(R u79 Z757 79)⟩,Z2230,(R u63 Z3265 63),(R (R Z5153 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5782 u36 36) u100 100),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u92 (R u90 Z1326 90) 92),(R Z7246 u82 82),(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,(R u49 Z2547 49),Z3706⟩,⟨⟨Z366,(R Z6196 u82 82),Z366,Z366⟩,⟨(R Z1762 u100 100),(R (R Z7546 u24 24) u88 88),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u63 Z2826 63),(R (R Z4012 u36 36) u100 100)⟩,⟨⟨(R u79 Z646 79),Z6580,(R u79 Z646 79),(R u79 Z646 79)⟩,(R Z2081 u100 100),(R Z3093 u28 28),Z4648⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6935,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u76 Z2281 76),Z3320,(R (R (R Z5272 u36 36) u84 84) u100 100)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5859,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1493,(R (R Z7315 u24 24) u88 88),Z1493,Z1493⟩,(R u113 Z2622 113),Z3762⟩,⟨⟨(R u1 Z408 1),Z6276,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u102 Z1901 102),Z7722,(R u102 Z1901 102),(R u102 Z1901 102)⟩,Z2886,(R (R Z4152 u36 36) u100 100)⟩,⟨⟨Z705,Z6656,Z705,Z705⟩,Z2139,(R Z3201 u46 46),(R (R Z4758 u36 36) u100 100)⟩,⟨⟨Z980,(R Z7043 u82 82),Z980,Z980⟩,(R u110 (R u102 Z2385 102) 110),Z3458,(R (R (R (R Z5598 u36 36) u91 91) u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5712 u36 36) u96 96) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 Z1086 22),Z7144,(R u22 Z1086 22),(R u22 Z1086 22)⟩,(R u110 Z2491 110),Z3591⟩,⟨⟨(R u65 Z239 65),(R (R Z6046 u24 24) u88 88),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z7495 u24 24) u88 88),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,(R (R Z2695 u84 84) u124 124),Z3860⟩,⟨⟨(R u90 (R u76 Z499 76) 90),(R (R Z6390 u24 24) u88 88),(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,⟨Z1980,Z7836,Z1980,Z1980⟩,(R u113 Z2947 113),Z4482⟩,⟨⟨(R u79 Z743 79),(R (R Z6765 u24 24) u88 88),(R u79 Z743 79),(R u79 Z743 79)⟩,Z2176,(R u127 Z3249 127),(R Z5072 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5770 u36 36) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1180 u88 88),(R (R (R Z7202 u24 24) u82 82) u88 88),(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u113 Z2533 113),Z3641⟩,⟨⟨(R u79 Z328 79),Z6120,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7526 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2753,Z3886⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z6527,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,(R (R Z2051 u36 36) u38 38),(R u90 Z3010 90),(R (R Z4576 u36 36) u100 100)⟩,⟨⟨(R u15 Z762 15),Z6866,(R u15 Z762 15),(R u15 Z762 15)⟩,Z2240,(R u63 Z3269 63),Z5179⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5786 u36 36) u100 100) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1366 u28 28),(R Z7256 u82 82),(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R u49 Z2551 49),Z3726⟩,⟨⟨(R Z379 u24 24),(R Z6216 u82 82),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1809,(R (R Z7551 u24 24) u88 88),Z1809,Z1809⟩,(R u127 Z2841 127),Z4030⟩,⟨⟨(R u79 Z657 79),Z6600,(R u79 Z657 79),(R u79 Z657 79)⟩,Z2109,(R u63 Z3127 63),Z4680⟩,⟨⟨(R u22 Z877 22),(R (R Z6949 u24 24) u88 88),(R u22 Z877 22),(R u22 Z877 22)⟩,(R Z2317 u46 46),Z3357,(R (R (R Z5276 u36 36) u84 84) u100 100)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z5970,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1497,Z7348,Z1497,Z1497⟩,(R u113 Z2633 113),Z3771⟩,⟨⟨(R u65 Z440 65),Z6328,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u102 Z1957 102),Z7747,(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z2897,(R Z4234 u84 84)⟩,⟨⟨(R u110 Z712 110),Z6672,(R u110 Z712 110),(R u110 Z712 110)⟩,Z2146,(R u110 Z3215 110),(R (R (R Z4849 u36 36) u96 96) u100 100)⟩,⟨⟨(R u22 Z1025 22),(R (R Z7068 u24 24) u88 88),(R u22 Z1025 22),(R u22 Z1025 22)⟩,(R u110 (R u102 Z2392 102) 110),Z3493,(R (R (R Z5614 u36 36) u91 91) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5659 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1064,(R (R Z7088 u24 24) u88 88),Z1064,Z1064⟩,(R u63 (R u15 Z2417 15) 63),Z3512⟩,⟨⟨Z194,Z5996,Z194,Z194⟩,⟨Z1504,(R (R Z7403 u24 24) u88 88),Z1504,Z1504⟩,Z2647,Z3826⟩,⟨⟨Z455,(R (R Z6352 u24 24) u88 88),Z455,Z455⟩,⟨(R u102 Z1963 102),Z7767,(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R Z2909 u88 88),(R Z4422 u91 91)⟩,⟨⟨(R u110 Z717 110),Z6712,(R u110 Z717 110),(R u110 Z717 110)⟩,(R u110 Z2163 110),Z3225,(R (R Z4863 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5739 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u22 Z1100 22) u24 24),Z7162,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,(R u49 Z2515 49),Z3615⟩,⟨⟨(R Z269 u38 38),Z6064,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z7513 u24 24) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u49 Z2706 49),Z3868⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z6399 u24 24) u88 88),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,Z2022,Z2965,Z4504⟩,⟨⟨(R u79 Z748 79),(R (R Z6795 u24 24) u88 88),(R u79 Z748 79),(R u79 Z748 79)⟩,Z2186,(R u127 Z3254 127),Z5134⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5775 u36 36) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u90 Z1267 90),(R (R (R Z7208 u24 24) u82 82) u88 88),(R u90 Z1267 90),(R u90 Z1267 90)⟩,(R u113 Z2540 113),Z3663⟩,⟨⟨(R u79 Z341 79),Z6163,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1712,(R (R Z7534 u24 24) u88 88),Z1712,Z1712⟩,(R u102 Z2791 102),Z3971⟩,⟨⟨(R u92 (R u76 Z611 76) 92),Z6552,(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,(R u102 Z2060 102),(R u63 Z3025 63),(R (R Z4588 u36 36) u100 100)⟩,⟨⟨(R u79 Z786 79),Z6895,(R u79 Z786 79),(R u79 Z786 79)⟩,Z2248,(R u63 Z3274 63),(R (R (R Z5248 u36 36) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5839,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1478,(R (R Z7293 u24 24) u88 88),Z1478,Z1478⟩,(R u113 Z2573 113),Z3739⟩,⟨⟨Z397,(R (R Z6238 u24 24) u88 88),Z397,Z397⟩,⟨Z1817,(R (R Z7560 u24 24) u88 88),Z1817,Z1817⟩,(R u127 Z2852 127),Z4046⟩,⟨⟨Z671,Z6619,Z671,Z671⟩,Z2130,(R u127 Z3154 127),Z4708⟩,⟨⟨Z937,(R (R Z6958 u24 24) u88 88),Z937,Z937⟩,(R u110 Z2331 110),Z3412,(R (R Z5466 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5668 u36 36) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1074 u86 86),(R (R Z7093 u24 24) u88 88),(R Z1074 u86 86),(R Z1074 u86 86)⟩,(R u127 (R u79 Z2443 79) 127),Z3536⟩,⟨⟨(R u1 Z213 1),Z6012,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u22 Z1514 22),(R (R Z7408 u24 24) u88 88),(R u22 Z1514 22),(R u22 Z1514 22)⟩,Z2665,Z3831⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R (R Z6362 u24 24) u88 88),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R u110 (R u102 Z1967 102) 110),Z7786,(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,(R u49 Z2917 49),(R Z4448 u91 91)⟩,⟨⟨(R u15 Z730 15),(R Z6731 u82 82),(R u15 Z730 15),(R u15 Z730 15)⟩,(R u110 Z2168 110),(R u63 Z3237 63),(R (R Z4867 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5763 u36 36) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1167,(R (R (R Z7174 u24 24) u82 82) u88 88),Z1167,Z1167⟩,(R u113 Z2526 113),Z3619⟩,⟨⟨(R u102 Z286 102),Z6084,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1629 u28 28),(R (R Z7517 u24 24) u88 88),(R Z1629 u28 28),(R Z1629 u28 28)⟩,(R u113 Z2732 113),Z3876⟩,⟨⟨(R u79 Z556 79),Z6416,(R u79 Z556 79),(R u79 Z556 79)⟩,Z2028,(R Z2988 u26 26),(R Z4550 u96 96)⟩,⟨⟨(R u79 Z753 79),(R (R Z6799 u24 24) u88 88),(R u79 Z753 79),(R u79 Z753 79)⟩,Z2212,(R u127 Z3260 127),(R (R Z5150 u36 36) u100 100)⟩⟩,⟨⟨⟨Z88,(R (R Z5779 u36 36) u100 100),Z88,Z88⟩,⟨(R u92 (R u90 Z1315 90) 92),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,(R u49 Z2544 49),Z3697⟩,⟨⟨Z349,(R (R (R Z6178 u24 24) u82 82) u88 88),Z349,Z349⟩,⟨(R Z1736 u36 36),(R (R Z7541 u24 24) u88 88),(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2806,Z4002⟩,⟨⟨(R u15 Z622 15),Z6568,(R u15 Z622 15),(R u15 Z622 15)⟩,(R u102 Z2071 102),(R (R Z3068 u91 91) u124 124),Z4634⟩,⟨⟨Z811,(R Z6912 u82 82),Z811,Z811⟩,Z2269,(R (R Z3316 u96 96) u124 124),(R (R (R Z5269 u36 36) u84 84) u100 100)⟩⟩,⟨⟨⟨Z141,Z5853,Z141,Z141⟩,⟨Z1483,(R (R Z7310 u24 24) u88 88),Z1483,Z1483⟩,(R u49 Z2598 49),Z3759⟩,⟨⟨(R Z404 u88 88),Z6260,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1894 u38 38),Z7691,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R Z2881 u24 24),Z4142⟩,⟨⟨(R Z695 u46 46),Z6648,(R Z695 u46 46),(R Z695 u46 46)⟩,Z2135,Z3195,Z4720⟩,⟨⟨(R (R Z967 u84 84) u91 91),Z7000,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,(R u110 Z2380 110),Z3420,(R (R Z5472 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5709 u36 36) u96 96) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u22 Z1083 22),Z7132,(R u22 Z1083 22),(R u22 Z1083 22)⟩,(R Z2477 u46 46),Z3561⟩,⟨⟨(R u65 Z227 65),Z6040,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1532 90),Z7442,(R u90 Z1532 90),(R u90 Z1532 90)⟩,(R Z2672 u36 36),Z3848⟩,⟨⟨(R u76 Z489 76),(R (R Z6376 u24 24) u88 88),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u102 Z1973 102),Z7811,(R u102 Z1973 102),(R u102 Z1973 102)⟩,(R u113 Z2940 113),(R Z4466 u91 91)⟩,⟨⟨(R u15 Z737 15),Z6747,(R u15 Z737 15),(R u15 Z737 15)⟩,(R u110 Z2173 110),(R u63 Z3242 63),Z4888⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5767 u36 36) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1176 u88 88),(R Z7195 u82 82),(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u113 Z2530 113),Z3635⟩,⟨⟨(R u15 Z308 15),Z6108,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7523 u24 24) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2744 113),Z3881⟩,⟨⟨(R u92 (R u76 Z601 76) 92),Z6444,(R u92 (R u76 Z601 76) 92),(R u92 (R u76 Z601 76) 92)⟩,Z2039,(R u90 Z2998 90),(R (R Z4568 u36 36) u100 100)⟩,⟨⟨Z758,(R (R Z6805 u24 24) u88 88),Z758,Z758⟩,Z2236,(R u63 Z3266 63),(R (R Z5154 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5783 u36 36) u100 100),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u92 (R u90 Z1327 90) 92),(R Z7251 u82 82),(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,(R u49 Z2548 49),Z3716⟩,⟨⟨(R Z374 u24 24),(R Z6200 u82 82),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1788 u36 36),(R (R Z7547 u24 24) u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u127 Z2834 127),Z4018⟩,⟨⟨(R u79 Z647 79),Z6584,(R u79 Z647 79),(R u79 Z647 79)⟩,Z2083,(R Z3094 u28 28),Z4660⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6941,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R (R Z2289 u100 100) u124 124),Z3324,(R (R (R Z5273 u36 36) u84 84) u100 100)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z5886 u82 82),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1494,(R (R Z7317 u24 24) u88 88),Z1494,Z1494⟩,(R u113 Z2623 113),Z3763⟩,⟨⟨(R u1 Z414 1),Z6292,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1923,Z7724,Z1923,Z1923⟩,Z2888,(R (R Z4210 u84 84) u96 96)⟩,⟨⟨(R u110 Z706 110),Z6667,(R u110 Z706 110),(R u110 Z706 110)⟩,Z2140,Z3208,(R (R (R Z4774 u36 36) u84 84) u100 100)⟩,⟨⟨Z986,(R Z7047 u82 82),Z986,Z986⟩,(R u110 (R u102 Z2388 102) 110),Z3460,(R (R (R Z5609 u36 36) u91 91) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5713 u36 36) u96 96) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u22 Z1093 22),Z7146,(R u22 Z1093 22),(R u22 Z1093 22)⟩,Z2505,Z3595⟩,⟨⟨Z244,(R (R Z6048 u24 24) u88 88),Z244,Z244⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z7496 u24 24) u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R (R Z2696 u84 84) u100 100),Z3861⟩,⟨⟨(R u76 Z500 76),(R (R Z6392 u24 24) u88 88),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1989,Z7841,Z1989,Z1989⟩,(R u113 Z2952 113),Z4484⟩,⟨⟨(R u79 Z744 79),Z6772,(R u79 Z744 79),(R u79 Z744 79)⟩,(R u110 Z2179 110),(R u127 Z3250 127),(R (R Z5092 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5771 u36 36) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1181,(R (R (R Z7204 u24 24) u82 82) u88 88),Z1181,Z1181⟩,(R u113 Z2534 113),Z3642⟩,⟨⟨(R u79 Z331 79),Z6132,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7528 u24 24) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u22 Z2766 22),Z3903⟩,⟨⟨(R u76 Z606 76),Z6536,(R u76 Z606 76),(R u76 Z606 76)⟩,(R (R Z2053 u36 36) u38 38),(R u90 Z3011 90),(R (R Z4578 u36 36) u100 100)⟩,⟨⟨(R u15 Z766 15),Z6873,(R u15 Z766 15),(R u15 Z766 15)⟩,Z2241,(R u63 Z3270 63),(R Z5188 u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5787 u36 36) u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1447,(R Z7275 u82 82),Z1447,Z1447⟩,(R u113 Z2568 113),Z3729⟩,⟨⟨Z380,(R Z6223 u82 82),Z380,Z380⟩,⟨(R Z1812 u100 100),(R (R Z7555 u24 24) u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u127 Z2846 127),Z4032⟩,⟨⟨(R u79 Z658 79),Z6604,(R u79 Z658 79),(R u79 Z658 79)⟩,Z2110,(R u63 Z3128 63),Z4684⟩,⟨⟨(R Z888 u26 26),(R (R Z6952 u24 24) u88 88),(R Z888 u26 26),(R Z888 u26 26)⟩,(R Z2318 u46 46),Z3375,(R Z5294 u84 84)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R (R Z5974 u24 24) u88 88),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1499,Z7380,Z1499,Z1499⟩,(R u113 Z2634 113),Z3774⟩,⟨⟨(R u65 Z441 65),Z6332,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u110 (R u102 Z1958 102) 110),Z7753,(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,Z2902,(R Z4238 u84 84)⟩,⟨⟨(R u110 Z713 110),Z6683,(R u110 Z713 110),(R u110 Z713 110)⟩,Z2150,(R u110 Z3219 110),(R Z4855 u96 96)⟩,⟨⟨(R u22 Z1026 22),(R (R Z7084 u24 24) u88 88),(R u22 Z1026 22),(R u22 Z1026 22)⟩,(R u110 (R u102 Z2394 102) 110),Z3495,(R (R (R (R Z5615 u36 36) u91 91) u100 100) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5664 u36 36) u100 100),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1070 u86 86),(R (R Z7089 u24 24) u88 88),(R Z1070 u86 86),(R Z1070 u86 86)⟩,(R u63 (R u15 Z2420 15) 63),Z3527⟩,⟨⟨(R u1 Z200 1),Z5998,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u22 Z1508 22),(R (R Z7404 u24 24) u88 88),(R u22 Z1508 22),(R u22 Z1508 22)⟩,Z2656,Z3828⟩,⟨⟨Z459,(R (R Z6358 u24 24) u88 88),Z459,Z459⟩,⟨(R u110 (R u102 Z1964 102) 110),Z7768,(R u110 (R u102 Z1964 102) 110),(R u110 (R u102 Z1964 102) 110)⟩,(R Z2910 u88 88),(R Z4424 u91 91)⟩,⟨⟨Z718,Z6713,Z718,Z718⟩,Z2164,(R u63 Z3232 63),(R (R Z4864 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5749 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1129,Z7164,Z1129,Z1129⟩,(R u49 Z2518 49),Z3616⟩,⟨⟨Z275,Z6068,Z275,Z275⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z7514 u24 24) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u49 Z2719 49),Z3873⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z6400 u24 24) u88 88),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,Z2024,Z2976,Z4512⟩,⟨⟨(R u79 Z749 79),(R (R Z6796 u24 24) u88 88),(R u79 Z749 79),(R u79 Z749 79)⟩,Z2189,(R u127 Z3256 127),(R (R (R Z5138 u36 36) u96 96) u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5776 u36 36) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 Z1268 90),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u90 Z1268 90),(R u90 Z1268 90)⟩,Z2541,Z3665⟩,⟨⟨(R u79 Z343 79),Z6168,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z7536 u24 24) u88 88),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R u102 Z2793 102),Z3978⟩,⟨⟨(R u76 Z613 76),Z6559,(R u76 Z613 76),(R u76 Z613 76)⟩,Z2064,(R u63 Z3037 63),Z4624⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z6900,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,Z2254,(R u127 Z3292 127),(R (R (R (R Z5258 u36 36) u84 84) u96 96) u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5847,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1480,Z7304,Z1480,Z1480⟩,(R u113 Z2575 113),Z3741⟩,⟨⟨(R Z400 u88 88),(R (R Z6240 u24 24) u88 88),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1871,(R (R Z7564 u24 24) u88 88),Z1871,Z1871⟩,Z2855,Z4048⟩,⟨⟨Z688,Z6628,Z688,Z688⟩,Z2131,(R u127 Z3166 127),Z4710⟩,⟨⟨(R (R Z964 u84 84) u91 91),Z6987,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,Z2347,Z3413,(R (R Z5468 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5671 u36 36) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1075,(R (R Z7094 u24 24) u88 88),Z1075,Z1075⟩,(R u127 (R u79 Z2446 79) 127),Z3542⟩,⟨⟨(R u65 Z221 65),Z6022,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u22 Z1515 22),(R (R Z7409 u24 24) u88 88),(R u22 Z1515 22),(R u22 Z1515 22)⟩,(R Z2668 u36 36),Z3832⟩,⟨⟨(R Z484 u26 26),(R (R Z6364 u24 24) u88 88),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u110 (R u102 Z1968 102) 110),Z7790,(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,(R u49 Z2920 49),(R Z4450 u91 91)⟩,⟨⟨(R u15 Z732 15),(R (R Z6734 u24 24) u88 88),(R u15 Z732 15),(R u15 Z732 15)⟩,(R u110 Z2169 110),(R u63 Z3238 63),Z4876⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5764 u36 36) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1168,(R Z7181 u82 82),Z1168,Z1168⟩,(R u113 Z2527 113),Z3620⟩,⟨⟨(R u102 Z288 102),Z6094,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1630 u24 24),(R (R Z7519 u24 24) u88 88),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u113 Z2733 113),Z3878⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z6420,(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,Z2029,(R Z2989 u26 26),(R (R Z4557 u36 36) u100 100)⟩,⟨⟨(R u79 Z754 79),(R (R Z6801 u24 24) u88 88),(R u79 Z754 79),(R u79 Z754 79)⟩,Z2217,(R u127 Z3261 127),(R (R Z5151 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5780 u36 36) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,(R u49 Z2545 49),Z3701⟩,⟨⟨Z353,(R (R (R Z6180 u24 24) u82 82) u88 88),Z353,Z353⟩,⟨(R Z1737 u38 38),(R (R Z7543 u24 24) u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u63 Z2814 63),Z4004⟩,⟨⟨(R u15 Z634 15),Z6572,(R u15 Z634 15),(R u15 Z634 15)⟩,(R u102 Z2072 102),Z3085,Z4636⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z6918 u24 24) u88 88),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R u76 Z2272 76),Z3317,(R (R (R Z5270 u36 36) u84 84) u100 100)⟩⟩,⟨⟨⟨Z147,Z5857,Z147,Z147⟩,⟨Z1490,(R (R Z7311 u24 24) u88 88),Z1490,Z1490⟩,(R u49 Z2610 49),Z3760⟩,⟨⟨(R Z405 u88 88),Z6264,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u102 Z1899 102),Z7696,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R Z2883 u24 24),(R Z4146 u96 96)⟩,⟨⟨(R Z696 u46 46),Z6649,(R Z696 u46 46),(R Z696 u46 46)⟩,Z2136,(R Z3198 u46 46),(R Z4724 u124 124)⟩,⟨⟨Z973,Z7026,Z973,Z973⟩,(R u110 (R u102 Z2382 102) 110),Z3452,Z5493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5710 u36 36) u96 96) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u22 Z1084 22),Z7134,(R u22 Z1084 22),(R u22 Z1084 22)⟩,(R Z2478 u46 46),Z3575⟩,⟨⟨(R u65 Z232 65),Z6042,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1533 90),(R (R Z7490 u24 24) u88 88),(R u90 Z1533 90),(R u90 Z1533 90)⟩,(R Z2673 u36 36),Z3854⟩,⟨⟨(R u90 Z491 90),(R (R Z6380 u24 24) u88 88),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1977,Z7817,Z1977,Z1977⟩,(R u113 Z2943 113),(R Z4470 u96 96)⟩,⟨⟨(R u15 Z741 15),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u15 Z741 15),(R u15 Z741 15)⟩,(R u110 Z2174 110),(R u63 Z3247 63),(R (R Z5062 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5768 u36 36) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1177 u88 88),(R Z7197 u82 82),(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u113 Z2531 113),Z3637⟩,⟨⟨(R u15 Z309 15),(R (R Z6114 u24 24) u88 88),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7524 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2745 113),Z3882⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z6500,(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,Z2040,(R u90 Z3001 90),(R (R Z4572 u36 36) u100 100)⟩,⟨⟨(R u15 Z760 15),Z6842,(R u15 Z760 15),(R u15 Z760 15)⟩,Z2237,(R u63 Z3267 63),(R (R (R Z5155 u36 36) u100 100) u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5784 u36 36) u100 100) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u92 (R u90 Z1330 90) 92),(R Z7254 u82 82),(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,(R u49 Z2549 49),Z3718⟩,⟨⟨(R Z377 u24 24),(R Z6203 u82 82),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R Z1789 u36 36),(R (R Z7549 u24 24) u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u127 Z2837 127),Z4024⟩,⟨⟨(R u79 Z648 79),Z6596,(R u79 Z648 79),(R u79 Z648 79)⟩,Z2084,(R Z3096 u28 28),Z4664⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z6946 u24 24) u88 88),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z2295,Z3352,(R (R (R Z5274 u36 36) u84 84) u100 100)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5950,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1495,(R (R Z7318 u24 24) u88 88),Z1495,Z1495⟩,(R u113 Z2624 113),Z3764⟩,⟨⟨(R u1 Z415 1),(R (R Z6294 u24 24) u88 88),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u102 Z1954 102),Z7736,(R u102 Z1954 102),(R u102 Z1954 102)⟩,Z2891,(R (R (R Z4214 u36 36) u84 84) u100 100)⟩,⟨⟨(R u110 Z707 110),Z6668,(R u110 Z707 110),(R u110 Z707 110)⟩,Z2144,(R u110 Z3209 110),(R (R (R Z4828 u36 36) u91 91) u100 100)⟩,⟨⟨(R (R Z992 u24 24) u28 28),(R Z7052 u82 82),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,(R u110 (R u102 Z2389 102) 110),Z3465,(R (R (R Z5610 u36 36) u91 91) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5714 u36 36) u96 96) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u22 Z1094 22),Z7152,(R u22 Z1094 22),(R u22 Z1094 22)⟩,(R u49 Z2509 49),Z3596⟩,⟨⟨Z247,Z6052,Z247,Z247⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z7498 u24 24) u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R (R (R Z2697 u84 84) u100 100) u124 124),Z3863⟩,⟨⟨(R u90 (R u76 Z501 76) 90),(R (R Z6394 u24 24) u88 88),(R u90 (R u76 Z501 76) 90),(R u90 (R u76 Z501 76) 90)⟩,⟨Z2009,Z7847,Z2009,Z2009⟩,(R u113 Z2955 113),Z4498⟩,⟨⟨(R u79 Z745 79),(R (R Z6779 u24 24) u88 88),(R u79 Z745 79),(R u79 Z745 79)⟩,(R u110 Z2180 110),(R u127 Z3251 127),(R (R (R Z5117 u36 36) u91 91) u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5772 u36 36) u100 100) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1235,(R (R (R Z7205 u24 24) u82 82) u88 88),Z1235,Z1235⟩,(R u113 Z2535 113),Z3644⟩,⟨⟨(R u79 Z334 79),Z6136,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7529 u24 24) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u22 Z2768 22),Z3927⟩,⟨⟨(R u92 (R u76 Z607 76) 92),Z6539,(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,(R (R Z2056 u36 36) u38 38),(R Z3012 u124 124),(R (R Z4580 u36 36) u100 100)⟩,⟨⟨(R u15 Z767 15),(R Z6884 u82 82),(R u15 Z767 15),(R u15 Z767 15)⟩,Z2242,(R u63 Z3271 63),Z5189⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5788 u36 36) u100 100) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1452,(R Z7282 u82 82),Z1452,Z1452⟩,(R u113 Z2569 113),Z3733⟩,⟨⟨Z386,(R Z6227 u82 82),Z386,Z386⟩,⟨(R Z1813 u100 100),(R (R Z7556 u24 24) u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u127 Z2847 127),Z4034⟩,⟨⟨(R u79 Z659 79),Z6607,(R u79 Z659 79),(R u79 Z659 79)⟩,Z2112,(R u63 Z3140 63),Z4692⟩,⟨⟨Z917,(R (R Z6954 u24 24) u88 88),Z917,Z917⟩,(R u110 Z2326 110),Z3395,(R (R Z5296 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z5976 u24 24) u88 88),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1500,(R (R Z7400 u24 24) u88 88),Z1500,Z1500⟩,(R u113 Z2635 113),Z3794⟩,⟨⟨(R u65 Z447 65),Z6344,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u110 (R u102 Z1959 102) 110),Z7754,(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,Z2906,(R Z4250 u84 84)⟩,⟨⟨Z714,Z6684,Z714,Z714⟩,Z2151,(R u110 Z3220 110),(R (R Z4860 u36 36) u100 100)⟩,⟨⟨(R u22 Z1027 22),(R (R Z7085 u24 24) u88 88),(R u22 Z1027 22),(R u22 Z1027 22)⟩,(R u110 Z2397 110),Z3496,(R (R (R Z5616 u36 36) u91 91) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5665 u36 36) u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1071 u86 86),(R (R Z7090 u24 24) u88 88),(R Z1071 u86 86),(R Z1071 u86 86)⟩,(R u63 (R u15 Z2421 15) 63),Z3528⟩,⟨⟨(R u1 Z201 1),Z6002,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u22 Z1509 22),(R (R Z7405 u24 24) u88 88),(R u22 Z1509 22),(R u22 Z1509 22)⟩,Z2658,Z3829⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R (R Z6359 u24 24) u88 88),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R u110 (R u102 Z1965 102) 110),Z7781,(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,(R Z2911 u88 88),(R (R Z4426 u91 91) u96 96)⟩,⟨⟨(R u15 Z726 15),(R Z6714 u82 82),(R u15 Z726 15),(R u15 Z726 15)⟩,Z2165,(R u63 Z3234 63),(R (R Z4865 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5761 u36 36) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1153 u24 24),Z7171,(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u49 Z2524 49),Z3617⟩,⟨⟨(R u102 Z277 102),Z6076,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R (R Z1627 u24 24) u28 28),(R (R Z7515 u24 24) u88 88),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,(R u113 Z2727 113),Z3874⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z6408,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,Z2025,Z2977,(R (R (R Z4514 u36 36) u96 96) u100 100)⟩,⟨⟨(R u79 Z750 79),(R (R Z6797 u24 24) u88 88),(R u79 Z750 79),(R u79 Z750 79)⟩,Z2191,(R u127 Z3257 127),(R Z5144 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5777 u36 36) u100 100) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u90 Z1271 90),(R (R (R Z7210 u24 24) u82 82) u88 88),(R u90 Z1271 90),(R u90 Z1271 90)⟩,(R u49 Z2542 49),Z3690⟩,⟨⟨(R u79 Z344 79),(R Z6172 u82 82),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z7537 u24 24) u88 88),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u102 Z2796 102),(R Z3982 u84 84)⟩,⟨⟨Z618,Z6563,Z618,Z618⟩,Z2066,(R u127 Z3056 127),Z4628⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,(R (R Z2266 u12 12) u36 36),(R u127 Z3293 127),(R (R Z5261 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5849,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1481,(R (R Z7307 u24 24) u88 88),Z1481,Z1481⟩,Z2594,Z3756⟩,⟨⟨(R Z402 u88 88),Z6244,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1892 u38 38),(R (R Z7565 u24 24) u88 88),(R Z1892 u38 38),(R Z1892 u38 38)⟩,Z2859,(R Z4122 u84 84)⟩,⟨⟨(R Z693 u46 46),Z6632,(R Z693 u46 46),(R Z693 u46 46)⟩,Z2133,Z3175,Z4712⟩,⟨⟨(R (R Z965 u84 84) u91 91),Z6990,(R (R Z965 u84 84) u91 91),(R (R Z965 u84 84) u91 91)⟩,(R u110 (R u102 Z2376 102) 110),Z3417,(R (R Z5469 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5694,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u22 Z1081 22),Z7127,(R u22 Z1081 22),(R u22 Z1081 22)⟩,(R u127 (R u79 Z2447 79) 127),Z3543⟩,⟨⟨(R u65 Z225 65),Z6032,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1516,(R (R Z7410 u24 24) u88 88),Z1516,Z1516⟩,(R Z2670 u36 36),Z3842⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R (R Z6368 u24 24) u88 88),(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨(R u102 Z1969 102),Z7796,(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u49 Z2921 49),(R Z4452 u91 91)⟩,⟨⟨(R u15 Z734 15),Z6738,(R u15 Z734 15),(R u15 Z734 15)⟩,Z2170,(R u63 Z3239 63),Z4885⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5765 u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1171,(R (R (R Z7188 u24 24) u82 82) u88 88),Z1171,Z1171⟩,(R u113 Z2528 113),Z3632⟩,⟨⟨(R u102 Z291 102),Z6096,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R Z1631 u24 24) u28 28),(R (R Z7520 u24 24) u88 88),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,(R u113 Z2738 113),Z3879⟩,⟨⟨(R u76 Z595 76),Z6424,(R u76 Z595 76),(R u76 Z595 76)⟩,Z2030,(R Z2990 u26 26),(R (R Z4560 u36 36) u100 100)⟩,⟨⟨(R u79 Z755 79),(R (R Z6803 u24 24) u88 88),(R u79 Z755 79),(R u79 Z755 79)⟩,Z2229,(R u127 Z3263 127),(R (R Z5152 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z5781 u36 36) u100 100) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u92 (R u90 Z1318 90) 92),(R Z7243 u82 82),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,(R u49 Z2546 49),Z3703⟩,⟨⟨Z360,(R Z6184 u82 82),Z360,Z360⟩,⟨(R u102 Z1755 102),(R (R Z7545 u24 24) u88 88),(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u63 Z2815 63),(R Z4006 u96 96)⟩,⟨⟨(R u79 Z645 79),Z6576,(R u79 Z645 79),(R u79 Z645 79)⟩,Z2076,Z3092,Z4638⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z6932 u24 24) u88 88),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R u76 Z2275 76),Z3318,(R (R (R Z5271 u36 36) u84 84) u100 100)⟩⟩,⟨⟨⟨Z153,(R Z5858 u124 124),Z153,Z153⟩,⟨Z1491,(R (R Z7313 u24 24) u88 88),Z1491,Z1491⟩,(R u113 Z2621 113),Z3761⟩,⟨⟨Z406,Z6272,Z406,Z406⟩,⟨(R u102 Z1900 102),Z7704,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R Z2884 u24 24),(R (R Z4150 u36 36) u100 100)⟩,⟨⟨(R Z697 u46 46),Z6652,(R Z697 u46 46),(R Z697 u46 46)⟩,Z2138,(R Z3200 u46 46),Z4728⟩,⟨⟨Z974,(R (R (R Z7039 u24 24) u82 82) u88 88),Z974,Z974⟩,(R u110 (R u102 Z2383 102) 110),Z3456,Z5495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5711 u36 36) u96 96) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u22 Z1085 22),Z7139,(R u22 Z1085 22),(R u22 Z1085 22)⟩,Z2479,Z3589⟩,⟨⟨(R u65 Z237 65),Z6044,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1545 90),(R (R Z7494 u24 24) u88 88),(R u90 Z1545 90),(R u90 Z1545 90)⟩,(R (R Z2694 u100 100) u124 124),Z3858⟩,⟨⟨(R u90 (R u76 Z497 76) 90),(R (R Z6384 u24 24) u88 88),(R u90 (R u76 Z497 76) 90),(R u90 (R u76 Z497 76) 90)⟩,⟨Z1978,Z7822,Z1978,Z1978⟩,(R u113 Z2946 113),(R (R Z4476 u36 36) u100 100)⟩,⟨⟨(R u79 Z742 79),(R Z6757 u82 82),(R u79 Z742 79),(R u79 Z742 79)⟩,(R u110 Z2175 110),(R u127 Z3248 127),(R (R (R Z5063 u36 36) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5769 u36 36) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1179 u88 88),(R Z7199 u82 82),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u113 Z2532 113),Z3639⟩,⟨⟨(R u15 Z320 15),(R (R Z6116 u24 24) u88 88),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7525 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2750,Z3885⟩,⟨⟨(R u76 Z604 76),Z6512,(R u76 Z604 76),(R u76 Z604 76)⟩,Z2050,(R u90 Z3009 90),(R (R Z4574 u36 36) u100 100)⟩,⟨⟨(R u15 Z761 15),Z6847,(R u15 Z761 15),(R u15 Z761 15)⟩,Z2238,(R u63 Z3268 63),(R (R Z5156 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5785 u36 36) u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z7255 u82 82),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,(R u49 Z2550 49),Z3719⟩,⟨⟨(R Z378 u24 24),(R Z6212 u82 82),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1808,(R (R Z7550 u24 24) u88 88),Z1808,Z1808⟩,(R u127 Z2840 127),Z4028⟩,⟨⟨(R u79 Z656 79),Z6597,(R u79 Z656 79),(R u79 Z656 79)⟩,Z2107,Z3124,Z4676⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z6948 u24 24) u88 88),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,Z2312,Z3353,(R (R (R (R Z5275 u36 36) u84 84) u100 100) u124 124)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z5968,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1496,(R (R Z7319 u24 24) u88 88),Z1496,Z1496⟩,(R u113 Z2632 113),Z3765⟩,⟨⟨(R u1 Z426 1),Z6300,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u110 (R u102 Z1955 102) 110),Z7740,(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,Z2896,(R (R (R Z4216 u36 36) u84 84) u100 100)⟩,⟨⟨Z711,Z6669,Z711,Z711⟩,Z2145,Z3214,(R (R Z4839 u36 36) u100 100)⟩,⟨⟨(R (R Z995 u24 24) u28 28),(R (R Z7054 u24 24) u88 88),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,(R u110 (R u102 Z2391 102) 110),Z3489,(R (R (R Z5613 u36 36) u91 91) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z5715 u36 36) u96 96) u100 100) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1095 22),Z7158,(R u22 Z1095 22),(R u22 Z1095 22)⟩,(R u49 Z2511 49),Z3613⟩,⟨⟨(R u22 Z255 22),Z6058,(R u22 Z255 22),(R u22 Z255 22)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z7499 u24 24) u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R (R (R Z2698 u84 84) u100 100) u124 124),Z3864⟩,⟨⟨(R u90 Z502 90),(R (R Z6395 u24 24) u88 88),(R u90 Z502 90),(R u90 Z502 90)⟩,Z2015,(R u113 Z2958 113),Z4500⟩,⟨⟨(R u79 Z746 79),Z6783,(R u79 Z746 79),(R u79 Z746 79)⟩,(R u110 Z2181 110),(R u127 Z3252 127),(R Z5123 u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5773 u36 36) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1259 u26 26),(R (R (R Z7206 u24 24) u82 82) u88 88),(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u113 Z2536 113),Z3647⟩,⟨⟨(R u79 Z335 79),Z6144,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7530 u24 24) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2774 u38 38),(R Z3931 u96 96)⟩,⟨⟨(R u92 (R u76 Z608 76) 92),Z6547,(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,(R u102 Z2058 102),Z3018,(R (R (R Z4584 u36 36) u100 100) u124 124)⟩,⟨⟨(R u15 Z768 15),(R (R Z6887 u24 24) u88 88),(R u15 Z768 15),(R u15 Z768 15)⟩,Z2243,(R u63 Z3272 63),(R (R (R Z5212 u36 36) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5819,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1470,(R Z7286 u82 82),Z1470,Z1470⟩,(R u113 Z2570 113),Z3735⟩,⟨⟨Z390,(R Z6228 u82 82),Z390,Z390⟩,⟨(R Z1814 u100 100),(R (R Z7558 u24 24) u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u127 Z2849 127),Z4036⟩,⟨⟨(R u79 Z660 79),Z6608,(R u79 Z660 79),(R u79 Z660 79)⟩,Z2116,(R u127 Z3152 127),Z4696⟩,⟨⟨Z922,(R (R Z6956 u24 24) u88 88),Z922,Z922⟩,(R u110 Z2327 110),Z3397,(R Z5299 u84 84)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z5992,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u22 Z1502 22),(R (R Z7401 u24 24) u88 88),(R u22 Z1502 22),(R u22 Z1502 22)⟩,(R u113 Z2636 113),Z3813⟩,⟨⟨(R u65 Z450 65),Z6348,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u102 Z1960 102),Z7756,(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R Z2907 u88 88),(R (R Z4330 u36 36) u100 100)⟩,⟨⟨(R u110 Z715 110),Z6685,(R u110 Z715 110),(R u110 Z715 110)⟩,Z2152,(R u110 Z3222 110),(R (R Z4861 u36 36) u100 100)⟩,⟨⟨Z1038,(R (R Z7086 u24 24) u88 88),Z1038,Z1038⟩,Z2401,Z3508,(R Z5639 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18423 ok18423)
