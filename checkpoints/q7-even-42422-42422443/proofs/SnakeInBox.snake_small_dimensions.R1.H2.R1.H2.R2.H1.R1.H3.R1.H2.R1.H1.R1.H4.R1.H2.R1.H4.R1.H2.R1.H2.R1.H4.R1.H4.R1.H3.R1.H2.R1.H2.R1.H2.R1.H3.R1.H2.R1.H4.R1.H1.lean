import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s33990 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 7748380189865518874644) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 981890282822516800) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100949364644900102929465358) (lf 6863008542915004121128) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175177957) (lf 1098983322371915796) (lf 16175177957) (lf 16175177957))) (node (node (lf 1946296333) (lf 3506545) (lf 103365099520036) (lf 1946296333)) (node (lf 131403384938639) (lf 864770297587499024) (lf 131403384938639) (lf 131403384938639)) (node (lf 9002984002601856041108) (lf 9150449847353957941294) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712114419) (lf 1098983324385181746) (lf 16712114419) (lf 16712114419))) (node (node (lf 10182981046450943836164) (lf 981891930814890000) (lf 8707908131370195288106) (lf 10182981046450943836164)) (node (lf 9076653868811560468630) (lf 9150566924451595370512) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843419) (lf 8265105220901695832128) (lf 1843419) (lf 1843419)) (node (lf 16846119099) (lf 1062926485121237000) (lf 16846119099) (lf 16846119099))) (node (node (lf 778273) (lf 963862690173468712) (lf 9002902928456405270596) (lf 778273)) (node (lf 11953940565910645915652) (lf 1080981565829988376) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6778560549) (lf 90166329114632) (lf 6778560549) (lf 6778560549)) (node (lf 17249018049) (lf 8707529812508821061644) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1089541) (lf 3522881) (lf 7453367392674450538516) (lf 1089541)) (node (lf 57727649128487) (lf 1008919577168183374) (lf 57727649128487) (lf 57727649128487)) (node (lf 7584096337) (lf 7822284270745919422504) (lf 7584096337) (lf 7584096337)) (node (lf 16040943791) (lf 1044957720103157796) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956875) (lf 3391869) (lf 972867685371740196) (lf 9731956875)) (node (lf 4362477609) (lf 7084306408210998558736) (lf 4362477609) (lf 4362477609)) (node (lf 9076798002144061571270) (lf 8855419035764380090414) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130775) (lf 1044942872669577284) (lf 16712130775) (lf 16712130775))) (node (node (lf 48929945346069) (lf 107214866432024) (lf 1062957271447273520) (lf 48929945346069)) (node (lf 103916399648939) (lf 837761893560287256) (lf 103916399648939) (lf 103916399648939)) (node (lf 16980287645) (lf 8855392031758801862734) (lf 16980287645) (lf 16980287645)) (node (lf 17249050813) (lf 1098968476816801800) (lf 17249050813) (lf 17249050813))) (node (node (lf 1564827) (lf 864786796906020910) (lf 9003074065242245660740) (lf 1564827)) (node (lf 7047012421) (lf 7084306414808068325404) (lf 7047012421) (lf 7047012421)) (node (lf 16040927463) (lf 118753631862792) (lf 16040927463) (lf 16040927463)) (node (lf 3457297) (lf 6567806579146423091212) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1006706695) (lf 3162451) (lf 9003056024455457079316) (lf 1006706695)) (node (lf 7181131819) (lf 981902379597906006) (lf 7181131819) (lf 7181131819)) (node (lf 133605361377491) (lf 9150539916047970631720) (lf 133605361377491) (lf 133605361377491)) (node (lf 111225898279994892218925104) (lf 93464864358442) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 82209907356971112272592904) (lf 92369916026920) (lf 1062940778772693030) (lf 82209907356971112272592904)) (node (lf 12550856883) (lf 9150368766067990708240) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769429) (lf 9298023804341949300790) (lf 66526963769429) (lf 66526963769429)) (node (lf 13872528070710125199448) (lf 1044946171204460618) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 12550643867) (lf 138546787147800) (lf 1062977062656868400) (lf 12550643867)) (node (lf 139100906021021) (lf 1080959575597105176) (lf 139100906021021) (lf 139100906021021)) (node (lf 12987084341976450596896) (lf 8855446078252865290324) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2105595) (lf 108856349163528) (lf 2105595) (lf 2105595))) (node (node (lf 4362346513) (lf 864791194952532022) (lf 1062968266563715152) (lf 4362346513)) (node (lf 7047094281) (lf 9150368772665060474908) (lf 7047094281) (lf 7047094281)) (node (lf 8121032745) (lf 882782499154460684) (lf 8121032745) (lf 8121032745)) (node (lf 3473693) (lf 1044912086343614476) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2751668233) (lf 3440993) (lf 9002776810074652622884) (lf 2751668233)) (node (lf 7315267621) (lf 1135026963804553306) (lf 7315267621) (lf 7315267621)) (node (lf 14564368595) (lf 8264961095818015064110) (lf 14564368595) (lf 14564368595)) (node (lf 16846332147) (lf 118760074313776) (lf 16846332147) (lf 16846332147))) (node (node (lf 10134659219) (lf 783715955024183312) (lf 1044928579018031146) (lf 10134659219)) (node (lf 1351829) (lf 7822347307946563190800) (lf 1351829) (lf 1351829)) (node (lf 136354006221012) (lf 8855392020763685584954) (lf 136354006221012) (lf 136354006221012)) (node (lf 8389615723) (lf 1098997064119607384) (lf 8389615723) (lf 8389615723))) (node (node (lf 86322065875085) (lf 1008895937198424092) (lf 1098987173346967622) (lf 86322065875085)) (node (lf 1441187619047604256) (lf 1135012667535654936) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1892515) (lf 9298239996915272777818) (lf 1892515) (lf 1892515)) (node (lf 8658067577) (lf 1044942872669356040) (lf 8658067577) (lf 8658067577))) (node (node (lf 1400995) (lf 963872585778118714) (lf 1400995) (lf 1400995)) (node (lf 15906463941) (lf 8043744272225569259548) (lf 15906463941) (lf 15906463941)) (node (lf 16040960235) (lf 860280997248581652) (lf 16040960235) (lf 16040960235)) (node (lf 3309863) (lf 8560181039900245147660) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 9002776801278559600660) (lf 1335429)) (node (lf 100617059360903) (lf 1080969474624847936) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405532684431) (lf 8855256902879259574312) (lf 131405532684431) (lf 131405532684431)) (node (lf 1957999) (lf 105014366699556) (lf 1957999) (lf 1957999))) (node (node (lf 9731940485) (lf 3309941) (lf 7305793448880598712356) (lf 9731940485)) (node (lf 1071961176664227982) (lf 1080943082922508304) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48934106587159) (lf 9150512897748741242926) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980582645) (lf 115461338161234) (lf 16980582645) (lf 16980582645))) (node (node (lf 14295474325) (lf 1080971122617221136) (lf 107764756545584) (lf 14295474325)) (node (lf 12953510057) (lf 9298167898639304491024) (lf 12953510057) (lf 12953510057)) (node (lf 14698586269) (lf 8265123235300205346880) (lf 14698586269) (lf 14698586269)) (node (lf 14020102025499227619436) (lf 882786895388639240) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 188431) (lf 1008898686447255592) (lf 945863679390908484) (lf 188431)) (node (lf 1630279) (lf 1080983764853276696) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 14965669896) (lf 15638241445) (lf 15638241445)) (node (lf 9482761497348356702400) (lf 7231862344203410636812) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1409392645) (lf 3293509) (lf 7748524305053594992660) (lf 1409392645)) (node (lf 57727112224777) (lf 1117005970372755534) (lf 57727112224777) (lf 57727112224777)) (node (lf 1728595) (lf 8855301938875533361192) (lf 1728595) (lf 1728595)) (node (lf 8855513644349823500462) (lf 860280998456541222) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745222795) (lf 3506557) (lf 8707809048879858073636) (lf 11745222795)) (node (lf 7583834161) (lf 8264898028930557345808) (lf 7583834161) (lf 7583834161)) (node (lf 9076798001593970114710) (lf 9150593962542034059310) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 1062972120760156228) (lf 16577781975) (lf 16577781975))) (node (node (lf 10330573015638421454868) (lf 113262784528408) (lf 1044943972181000240) (lf 10330573015638421454868)) (node (lf 138001260109995) (lf 981877083783626776) (lf 138001260109995) (lf 138001260109995)) (node (lf 794719) (lf 9150566958536455831630) (lf 794719) (lf 794719)) (node (lf 9445872513900345131196) (lf 1044926379994693640) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1826967) (lf 954870335063883822) (lf 972886377069412422) (lf 1826967)) (node (lf 5436399625) (lf 8264898035527627112476) (lf 5436399625) (lf 5436399625)) (node (lf 16040911047) (lf 129749620613128) (lf 16040911047) (lf 16040911047)) (node (lf 3277077) (lf 765688907835981836) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355835527) (lf 3359063) (lf 7969741127546529169444) (lf 13355835527)) (node (lf 837765199679471754) (lf 1117010366271782998) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8929188018558074372242) (lf 8855419032465845207080) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1153054011731837160) (lf 1044928579018416170) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 87970662170764) (lf 105564055560256) (lf 1098981674312433702) (lf 87970662170764)) (node (lf 133603213631667) (lf 8855256889685120040976) (lf 133603213631667) (lf 133603213631667)) (node (lf 66526426865689) (lf 8855392018564662329398) (lf 66526426865689) (lf 66526426865689)) (node (lf 16712130793) (lf 122610042732624) (lf 16712130793) (lf 16712130793))) (node (node (lf 12550627467) (lf 783715955829489692) (lf 882803388868755506) (lf 12550627467)) (node (lf 16980091037) (lf 954863182198259736) (lf 16980091037) (lf 16980091037)) (node (lf 17248821409) (lf 9298239993616737894484) (lf 17248821409) (lf 17248821409)) (node (lf 2105535) (lf 118753161773064) (lf 2105535) (lf 2105535))) (node (node (lf 12953329821) (lf 981891933365026870) (lf 9002984000946279481426) (lf 12953329821)) (node (lf 58829979639883) (lf 7600923335263932383260) (lf 58829979639883) (lf 58829979639883)) (node (lf 136905372803301) (lf 122604942393356) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408159) (lf 882808890453426188) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2885804043) (lf 3539297) (lf 891802890870849572) (lf 2885804043)) (node (lf 1433647) (lf 1117015863829921888) (lf 1433647) (lf 1433647)) (node (lf 14295916741) (lf 7084387489496965791790) (lf 14295916741) (lf 14295916741)) (node (lf 16577880243) (lf 129755190755376) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013723795) (lf 837748699420712976) (lf 1044938479052324906) (lf 12013723795)) (node (lf 16443023509) (lf 9150512881256066826256) (lf 16443023509) (lf 16443023509)) (node (lf 67626072694859) (lf 8043708263219759530048) (lf 67626072694859) (lf 67626072694859)) (node (lf 8255332411) (lf 1099005860212703327) (lf 8255332411) (lf 8255332411))) (node (node (lf 88521223348365) (lf 1116982328255512604) (lf 129754989428816) (lf 88521223348365)) (node (lf 12953559201) (lf 1008919572671741976) (lf 12953559201) (lf 12953559201)) (node (lf 1990851) (lf 105013293342740) (lf 1990851) (lf 1990851)) (node (lf 8658034801) (lf 1044943972181000200) (lf 8658034801) (lf 8658034801))) (node (node (lf 6778331173) (lf 1080966176089964602) (lf 6778331173) (lf 6778331173)) (node (lf 15906463885) (lf 9150566931048665137180) (lf 15906463885) (lf 15906463885)) (node (lf 16040943787) (lf 882786897200971796) (lf 16040943787) (lf 16040943787)) (node (lf 3457325) (lf 8560262104693537964044) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335431) (lf 3506491) (lf 972858889278455828) (lf 1335431)) (node (lf 8486285992611741450374) (lf 1135012667535654947) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1071978770998018190) (lf 7600896320263237877800) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7449960495) (lf 882795693293994020) (lf 7449960495) (lf 7449960495))) (node (node (lf 1171471) (lf 3424633) (lf 8560172045895129923620) (lf 1171471)) (node (lf 3288719377) (lf 6420169578360718196752) (lf 3288719377) (lf 3288719377)) (node (lf 135804250415315) (lf 8265096203806836424750) (lf 135804250415315) (lf 135804250415315)) (node (lf 16443547861) (lf 891820484734795844) (lf 16443547861) (lf 16443547861))) (node (node (lf 3691192343) (lf 1135014318145765392) (lf 127555966140464) (lf 3691192343)) (node (lf 2039977) (lf 783712100156669976) (lf 2039977) (lf 2039977)) (node (lf 1843413) (lf 8855446067257749012544) (lf 1843413) (lf 1843413)) (node (lf 1711436586065756268) (lf 103365099159560) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 86441664369572614215221262) (lf 1080971124227833896) (lf 1098986069003206724) (lf 86441664369572614215221262)) (node (lf 118211393151111) (lf 1117015860944044056) (lf 118211393151111) (lf 118211393151111)) (node (lf 16443547845) (lf 108864469516296) (lf 16443547845) (lf 16443547845)) (node (lf 3285391) (lf 8560027917512914272268) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630814725) (lf 3162443) (lf 972858889278717972) (lf 4630814725)) (node (lf 128104447402149) (lf 981901277938794580) (lf 128104447402149) (lf 128104447402149)) (node (lf 102158438020456222141603906) (lf 8043708250025619996712) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 70926084186161) (lf 1062954526560845862) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 13892968591) (lf 3408255) (lf 9003074047650059616292) (lf 13892968591)) (node (lf 62125695639569) (lf 6715398548333900709904) (lf 62125695639569) (lf 62125695639569)) (node (lf 66526426882133) (lf 9298276001523035996206) (lf 66526426882133) (lf 66526426882133)) (node (lf 2039929) (lf 108864469598278) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 119859854393368) (lf 127550328799280) (lf 1269787)) (node (lf 9224227824150620029082) (lf 1134999473395925016) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843423) (lf 9298167932724164952142) (lf 1843423) (lf 1843423)) (node (lf 1056863) (lf 882798990016725000) (lf 1056863) (lf 1056863))) (node (node (lf 1318945) (lf 1008901980485607470) (lf 7969939304621831503942) (lf 1318945)) (node (lf 5973352517) (lf 6715398554930970476572) (lf 5973352517) (lf 5973352517)) (node (lf 15503777959) (lf 666609717040283660) (lf 15503777959) (lf 15503777959)) (node (lf 3408153) (lf 801717702841729036) (lf 3408153) (lf 3408153)))) (node (node (node (lf 891803995751956615) (lf 3391835) (lf 6567806592340562624548) (lf 891803995751956615)) (node (lf 8633913991695749628042) (lf 1008926176385433690) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327403610195) (lf 9150593959243499175976) (lf 64327403610195) (lf 64327403610195)) (node (lf 140753663525096) (lf 12819333168) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 10738606222) (lf 89619861536784) (lf 1044926379995037734) (lf 10738606222)) (node (lf 1466533) (lf 7600923328666862616592) (lf 1466533) (lf 1466533)) (node (lf 8120901657) (lf 8855446061760190873654) (lf 8120901657) (lf 8120901657)) (node (lf 136905641238745) (lf 1044950569250971730) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1286173) (lf 878304192388087836) (lf 891820490975920196) (lf 1286173)) (node (lf 516155) (lf 1116994970222805016) (lf 516155) (lf 516155)) (node (lf 1892581) (lf 9298140915524447191126) (lf 1892581) (lf 1892581)) (node (lf 2056383) (lf 107764756545544) (lf 2056383) (lf 2056383))) (node (node (lf 15101075617) (lf 1116999922186387510) (lf 15101075617) (lf 15101075617)) (node (lf 99740291233317385788735498) (lf 8265006121918684200988) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1117024664621465828) (lf 972854491702034444) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3522847) (lf 972880883000999948) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10403029131) (lf 3342691) (lf 1044925280483147812) (lf 10403029131)) (node (lf 91276186993368266130636814) (lf 1117024662070427760) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14564368581) (lf 9150422825756193669166) (lf 14564368581) (lf 14564368581)) (node (lf 9224480056519836713138) (lf 882803389875388466) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161436819) (lf 864780748316999696) (lf 8560172049193664806954) (lf 14161436819)) (node (lf 65424633258023) (lf 8855391997673941401616) (lf 65424633258023) (lf 65424633258023)) (node (lf 12765696389844702937114) (lf 9298086860234290741312) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16980599027) (lf 765688905285599240) (lf 16980599027) (lf 16980599027))) (node (node (lf 103914386137229) (lf 783718705078321192) (lf 1062977068025610344) (lf 103914386137229)) (node (lf 565315) (lf 963886874261880856) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 115461539487826) (lf 1876069) (lf 1876069)) (node (lf 8657969217) (lf 127550328799240) (lf 8657969217) (lf 8657969217))) (node (node (lf 1026913085091496068) (lf 1135014320964337722) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1941645) (lf 6862972514117985091624) (lf 1941645) (lf 1941645)) (node (lf 9224444023324234301610) (lf 105013293219860) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3457327) (lf 6272631656766815633428) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597579) (lf 3408193) (lf 1044938477575929876) (lf 1597579)) (node (lf 26940786663461) (lf 954876383787122766) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465169) (lf 8855274917277769089064) (lf 5436465169) (lf 5436465169)) (node (lf 16175194343) (lf 972882533879054372) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301723147) (lf 3539321) (lf 7969885242734605287460) (lf 5301723147)) (node (lf 62125695688745) (lf 8264843985735028801552) (lf 62125695688745) (lf 62125695688745)) (node (lf 135804250415255) (lf 8043744282121173909550) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147447) (lf 945863686705791044) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429642887) (lf 95668450738200) (lf 107757508788272) (lf 14429642887)) (node (lf 32439015923739) (lf 1008892084880637976) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843357) (lf 9298239982621621616704) (lf 1843357) (lf 1843357)) (node (lf 16980598973) (lf 945846087204503560) (lf 16980598973) (lf 16980598973))) (node (node (lf 1564833) (lf 819750800632234030) (lf 8560262135479863541828) (lf 1564833)) (node (lf 1035945575395639430) (lf 1135043453861691416) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892455) (lf 12818448392) (lf 1892455) (lf 1892455)) (node (lf 3211529) (lf 747674507178983436) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221666949) (lf 3359055) (lf 7969939277134040809492) (lf 13221666949)) (node (lf 1400875) (lf 1080980466318344227) (lf 1400875) (lf 1400875)) (node (lf 120410953392339) (lf 9298086847040151207976) (lf 120410953392339) (lf 120410953392339)) (node (lf 111225898279995991999184944) (lf 882810541734133802) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 44531361882121) (lf 3539327) (lf 103365233475622) (lf 44531361882121)) (node (lf 32439284424723) (lf 7822203192758487072784) (lf 32439284424723) (lf 32439284424723)) (node (lf 8120901719) (lf 8043645207327418089526) (lf 8120901719) (lf 8120901719)) (node (lf 13872528070710259515496) (lf 1044943972181205062) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 3959644179) (lf 136350381572120) (lf 1098993765584617520) (lf 3959644179)) (node (lf 106115557187741) (lf 927837185984806936) (lf 106115557187741) (lf 106115557187741)) (node (lf 1843297) (lf 9150548947436481200212) (lf 1843297) (lf 1843297)) (node (lf 1007711) (lf 1062942977795899400) (lf 1007711) (lf 1007711))) (node (node (lf 6509830173) (lf 1116988376039227438) (lf 9002983994349209714758) (lf 6509830173)) (node (lf 5973254153) (lf 7822203199355556839452) (lf 5973254153) (lf 5973254153)) (node (lf 8121032805) (lf 105012756086796) (lf 8121032805) (lf 8121032805)) (node (lf 3522841) (lf 909804095509233676) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1677795333) (lf 3539291) (lf 765702101975515172) (lf 1677795333)) (node (lf 2885984269) (lf 1080983770423492698) (lf 2885984269) (lf 2885984269)) (node (lf 64327403610181) (lf 9298275998224501112872) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986896979) (lf 12818448432) (lf 7986896979) (lf 7986896979))) (node (node (lf 3422724115) (lf 756683904920084496) (lf 891806189405732906) (lf 3422724115)) (node (lf 12685041813) (lf 8265006115321614434320) (lf 12685041813) (lf 12685041813)) (node (lf 136904298930389) (lf 8855301948771138011194) (lf 136904298930389) (lf 136904298930389)) (node (lf 17249018089) (lf 1044953867785855064) (lf 17249018089) (lf 17249018089))) (node (node (lf 1279039888305635348) (lf 927848736091652124) (lf 1098986073835339844) (lf 1279039888305635348)) (node (lf 1564859) (lf 981890277923356696) (lf 1564859) (lf 1564859)) (node (lf 1876131) (lf 8855446081551400173658) (lf 1876131) (lf 1876131)) (node (lf 1958111) (lf 129754989428744) (lf 1958111) (lf 1958111))) (node (node (lf 319523) (lf 878307492936286266) (lf 319523) (lf 319523)) (node (lf 15772377291) (lf 8043708243428550230044) (lf 15772377291) (lf 15772377291)) (node (lf 1117024664621465768) (lf 1062926485121916940) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3309861) (lf 882782498147827724) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11476885643) (lf 3408241) (lf 801730898994544676) (lf 11476885643)) (node (lf 91277957943849737030778894) (lf 702640708586242064) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 119311307415701) (lf 7896071250339426730030) (lf 119311307415701) (lf 119311307415701)) (node (lf 68727597867093) (lf 972882534818578482) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 15944596496389) (lf 954852740864573456) (lf 972870983906623530) (lf 15944596496389)) (node (lf 11437512784544503480342) (lf 8855401004873196158992) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16846119115) (lf 8855392024062220468288) (lf 16846119115) (lf 16846119115)) (node (lf 16846315739) (lf 891789696731021320) (lf 16846315739) (lf 16846315739))) (node (node (lf 6936696433977169445004) (lf 878304193193394216) (lf 7748524331441874059332) (lf 6936696433977169445004)) (node (lf 1630403) (lf 1117009263874179096) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 122604941836296) (lf 7315693637) (lf 7315693637)) (node (lf 17249050849) (lf 1062977062656868360) (lf 17249050849) (lf 17249050849))) (node (node (lf 30239321546759) (lf 954870336271843392) (lf 30239321546759) (lf 30239321546759)) (node (lf 61028331806795) (lf 8264925063722461151272) (lf 61028331806795) (lf 61028331806795)) (node (lf 13429788193594314408036) (lf 972858889748545556) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162419) (lf 8707601874500905631764) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 1106053) (lf 3473719) (lf 9002758786880050085908) (lf 1106053)) (node (lf 100617059377319) (lf 981891934036115520) (lf 100617059377319) (lf 100617059377319)) (node (lf 100949364644900102929432590) (lf 7600878305864728363048) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980517101) (lf 1099000914557960212) (lf 16980517101) (lf 16980517101))) (node (node (lf 1946263557) (lf 3539313) (lf 972880884611612708) (lf 1946263557)) (node (lf 855780147877691534) (lf 954842291477086224) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1761367) (lf 9298023799943902789678) (lf 1761367) (lf 1761367)) (node (lf 16980549875) (lf 107764958855236) (lf 16980549875) (lf 16980549875))) (node (node (lf 10537312403) (lf 1008895936393117712) (lf 103366038798384) (lf 10537312403)) (node (lf 1581239) (lf 9298140877041540218896) (lf 1581239) (lf 1581239)) (node (lf 16980386011) (lf 8855401031261475225664) (lf 16980386011) (lf 16980386011)) (node (lf 9298289549712696230074) (lf 738671705165299720) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 221207) (lf 963877533915988008) (lf 909834882237677636) (lf 221207)) (node (lf 15369674949) (lf 1117010363385823256) (lf 15369674949) (lf 15369674949)) (node (lf 15906709733) (lf 122606552645640) (lf 15906709733) (lf 15906709733)) (node (lf 17248952545) (lf 6272631652368769122316) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 882786896194338836) (lf 1409359877)) (node (lf 57727112241161) (lf 1008919579315667022) (lf 57727112241161) (lf 57727112241161)) (node (lf 6510223377) (lf 7896071247040891846696) (lf 6510223377) (lf 6510223377)) (node (lf 16040911055) (lf 1062939679261450276) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956871) (lf 3416479) (lf 1044925280483409956) (lf 9731956871)) (node (lf 3288670225) (lf 7600815242275805528080) (lf 3288670225) (lf 3288670225)) (node (lf 8191327264458147414166) (lf 9150566940944269787182) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130743) (lf 1044957722250641476) (lf 16712130743) (lf 16712130743))) (node (node (lf 48929945329673) (lf 105564055535640) (lf 1098986069003108400) (lf 48929945329673)) (node (lf 103916399583387) (lf 864783491727163416) (lf 103916399583387) (lf 103916399583387)) (node (lf 2072733) (lf 8043744299713359953998) (lf 2072733) (lf 2072733)) (node (lf 16980549869) (lf 91262686642184) (lf 16980549869) (lf 16980549869))) (node (node (lf 1826971) (lf 878307492130979886) (lf 909835981749305414) (lf 1826971)) (node (lf 4765294601) (lf 7600815248872875294748) (lf 4765294601) (lf 4765294601)) (node (lf 16577798375) (lf 122610042732552) (lf 16577798375) (lf 16577798375)) (node (lf 3490065) (lf 846770197829599244) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2617319431) (lf 3227987) (lf 6272640672762163413028) (lf 2617319431)) (node (lf 32438747488267) (lf 1008923975214694486) (lf 32438747488267) (lf 32438747488267)) (node (lf 133605092909203) (lf 9298113868637915480104) (lf 133605092909203) (lf 133605092909203)) (node (lf 132507192107241) (lf 972882534281707562) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 82209907429036952849072140) (lf 95668450910254) (lf 846774597621006374) (lf 82209907429036952849072140)) (node (lf 16308953267) (lf 9297942718657935556624) (lf 16308953267) (lf 16308953267)) (node (lf 53332287332377) (lf 8265069186607118663734) (lf 53332287332377) (lf 53332287332377)) (node (lf 136905775554793) (lf 1044957722653294666) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14698127515) (lf 138551552344088) (lf 1099008059235991600) (lf 14698127515)) (node (lf 12953559197) (lf 1116988373152940056) (lf 12953559197) (lf 12953559197)) (node (lf 106390194929471083827036192) (lf 9150593983432754987092) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2105591) (lf 111055640854536) (lf 2105591) (lf 2105591))) (node (node (lf 6509830161) (lf 878307492667850806) (lf 1062977062656868432) (lf 6509830161)) (node (lf 7047159817) (lf 9297942725255005323292) (lf 7047159817) (lf 7047159817)) (node (lf 136905372803303) (lf 1004410478438940684) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490077) (lf 1062926485121531916) (lf 3490077) (lf 3490077)))) (node (node (node (lf 79790579942186610048679940) (lf 3473761) (lf 801730896981262372) (lf 79790579942186610048679940)) (node (lf 7315267597) (lf 1135026965952036954) (lf 7315267597) (lf 7315267597)) (node (lf 119311307530437) (lf 8855256906177794457646) (lf 119311307530437) (lf 119311307530437)) (node (lf 16443662547) (lf 118753631862832) (lf 16443662547) (lf 16443662547))) (node (node (lf 10403094675) (lf 878297594512916496) (lf 1062942977795948586) (lf 10403094675)) (node (lf 2007205) (lf 8043708236831480463376) (lf 2007205) (lf 2007205)) (node (lf 136354476007638) (lf 9150566947541339553850) (lf 136354476007638) (lf 136354476007638)) (node (lf 8389615707) (lf 1062977062656868447) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537361557) (lf 1008913529384468508) (lf 1062960575351193674) (lf 10537361557)) (node (lf 1441222253865320480) (lf 954876376337989656) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1990891) (lf 9150666047623862812768) (lf 1990891) (lf 1990891)) (node (lf 8658067569) (lf 1062957271447273480) (lf 8658067569) (lf 8658067569))) (node (node (lf 1466531) (lf 981886984287633466) (lf 1466531) (lf 1466531)) (node (lf 13624713357) (lf 8265105201110486532124) (lf 13624713357) (lf 13624713357)) (node (lf 16846266603) (lf 105013292957716) (lf 16846266603) (lf 16846266603)) (node (lf 3424553) (lf 972854491232206860) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 882786895388868628) (lf 1597573)) (node (lf 127005875364007) (lf 1080971125838446656) (lf 127005875364007) (lf 127005875364007)) (node (lf 1071978770998051014) (lf 9150404808059149271080) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584211023) (lf 860285396368900132) (lf 7584211023) (lf 7584211023))) (node (node (lf 10537279629) (lf 3252619) (lf 882795692287361060) (lf 10537279629)) (node (lf 8781505959233624260750) (lf 1116971880478343184) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215151126) (lf 9298086850338686091310) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712114405) (lf 118760075133016) (lf 16712114405) (lf 16712114405))) (node (node (lf 14295408773) (lf 1116982327450206224) (lf 108864268189744) (lf 14295408773)) (node (lf 16711688375) (lf 9150666003643397701648) (lf 16711688375) (lf 16711688375)) (node (lf 2072795) (lf 8855419045659984740416) (lf 2072795) (lf 2072795)) (node (lf 14020102025499227619436) (lf 747687700647411720) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 516119) (lf 1008913530189774888) (lf 972885277557784644) (lf 516119)) (node (lf 5839118407) (lf 1117012562409111576) (lf 5839118407) (lf 5839118407)) (node (lf 16443613413) (lf 105015306240008) (lf 16443613413) (lf 16443613413)) (node (lf 3162371) (lf 7305649320498383061004) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630618117) (lf 3342661) (lf 9002902902068126203924) (lf 4630618117)) (node (lf 57727649128457) (lf 1135020366734786638) (lf 57727649128457) (lf 57727649128457)) (node (lf 50033618231379) (lf 9150449844055423057960) (lf 50033618231379) (lf 50033618231379)) (node (lf 1974385) (lf 105014500917286) (lf 1974385) (lf 1974385))) (node (node (lf 13892706443) (lf 3539325) (lf 8560262117887677497380) (lf 13892706443)) (node (lf 7583703057) (lf 8855193839290336739344) (lf 7583703057) (lf 7583703057)) (node (lf 1777753) (lf 9298167915131978907694) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 1098986074036666436) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330573011789929414664) (lf 116561319460888) (lf 1062958370958917680) (lf 10330573011789929414664)) (node (lf 138001260044443) (lf 1008898681950502936) (lf 138001260044443) (lf 138001260044443)) (node (lf 778331) (lf 9298140911126400680014) (lf 778331) (lf 778331)) (node (lf 1056891) (lf 1062940778772611080) (lf 1056891) (lf 1056891))) (node (node (lf 1564815) (lf 963865988708352046) (lf 1044943972181082182) (lf 1564815)) (node (lf 7047159879) (lf 8855193845887406506012) (lf 7047159879) (lf 7047159879)) (node (lf 16040911015) (lf 134153237331976) (lf 16040911015) (lf 16040911015)) (node (lf 3293461) (lf 7969759128750899150860) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208417415) (lf 3424599) (lf 8560036937906308562980) (lf 11208417415)) (node (lf 1053944579064422562) (lf 1117010368419266646) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8929206032956583854226) (lf 9150566937645734903848) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 132507124990184) (lf 1062954526829281322) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 87970662170764) (lf 116561319460899) (lf 7748515307749944885286) (lf 87970662170764)) (node (lf 133603213598867) (lf 7084387473004291375120) (lf 133603213598867) (lf 133603213598867)) (node (lf 8120967257) (lf 8265123229802647207990) (lf 8120967257) (lf 8120967257)) (node (lf 141303956283625) (lf 127558314950736) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14698111115) (lf 878297595318222876) (lf 7748515314347014651954) (lf 14698111115)) (node (lf 1135012671898730652) (lf 1080963973643681816) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1153045214564909216) (lf 8265123247394833252438) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2056439) (lf 127550328537096) (lf 2056439) (lf 2056439))) (node (node (lf 15100813469) (lf 1008906383028650038) (lf 8707908156658962727000) (lf 15100813469)) (node (lf 12175328519692063694914) (lf 7822284264148849655836) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 132506789388457) (lf 945860934504169484) (lf 132506789388457) (lf 132506789388457)) (node (lf 3440927) (lf 891816089708183564) (lf 3440927) (lf 3440927)))) (node (node (node (lf 5033287691) (lf 3162467) (lf 90165322580004) (lf 5033287691)) (node (lf 26941189349415) (lf 1117015865977405536) (lf 26941189349415) (lf 26941189349415)) (node (lf 16443416787) (lf 7600896323561772761134) (lf 16443416787) (lf 16443416787)) (node (lf 16846315731) (lf 129749620613168) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161207443) (lf 837759150552727568) (lf 1062952877561839658) (lf 14161207443)) (node (lf 1098981675118133396) (lf 9298086833846011674640) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 50033349713947) (lf 8265069192104676802624) (lf 50033349713947) (lf 50033349713947)) (node (lf 8255266907) (lf 1099005867393450088) (lf 8255266907) (lf 8255266907))) (node (node (lf 10805813397) (lf 1116999920441557020) (lf 1062964973397704786) (lf 10805813397)) (node (lf 17248559293) (lf 1080977167783411736) (lf 17248559293) (lf 17248559293)) (node (lf 1990819) (lf 105014769737770) (lf 1990819) (lf 1990819)) (node (lf 8658034785) (lf 1062958370958917640) (lf 8658034785) (lf 8658034785))) (node (node (lf 10773348921001831055364) (lf 1080971125435793466) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1941701) (lf 9298140883638609985564) (lf 1941701) (lf 1941701)) (node (lf 16846250187) (lf 891817739512496148) (lf 16846250187) (lf 16846250187)) (node (lf 3359023) (lf 8707836057283482812428) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597575) (lf 3522875) (lf 1062930883168043028) (lf 1597575)) (node (lf 8486322021408760414342) (lf 1135012670153392192) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8781650092016033906830) (lf 7822257249148155150376) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449927759) (lf 1004410480049553444) (lf 7449927759) (lf 7449927759))) (node (node (lf 3154255887) (lf 3449251) (lf 8707745998485074772004) (lf 3154255887)) (node (lf 7583703087) (lf 7084252365015470014480) (lf 7583703087) (lf 7583703087)) (node (lf 119311441748119) (lf 8855392014166615818286) (lf 119311441748119) (lf 119311441748119)) (node (lf 9298276040563618513108) (lf 1004411581708681284) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5838675991) (lf 107212852920344) (lf 129754989428784) (lf 5838675991)) (node (lf 16711688361) (lf 864776894657298456) (lf 16711688361) (lf 16711688361)) (node (lf 16980386005) (lf 9150593972437638709312) (lf 16980386005) (lf 16980386005)) (node (lf 1711438235534524524) (lf 882795691481792520) (lf 1711438235534524524) (lf 1711438235534524524))) (node (node (lf 1319067) (lf 1116999921246863400) (lf 7969939303522319876164) (lf 1319067)) (node (lf 1035945575865442498) (lf 1135030259721961496) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16443547813) (lf 108858027065352) (lf 16443547813) (lf 16443547813)) (node (lf 3293443) (lf 8707601870102859120652) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000375941) (lf 3244363) (lf 1044916484390387732) (lf 10000375941)) (node (lf 15637749927) (lf 981901280086278228) (lf 15637749927) (lf 15637749927)) (node (lf 102158438002440724053245970) (lf 8265069178910537269288) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129722499121) (lf 105014769352746) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7600842263877932630150) (lf 3441023) (lf 765703199339659302) (lf 7600842263877932630150)) (node (lf 62126769446929) (lf 6862972500923845558288) (lf 62126769446929) (lf 62126769446929)) (node (lf 6510288983) (lf 7084387493895012302902) (lf 6510288983) (lf 6510288983)) (node (lf 66528440393833) (lf 122608834707526) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1946378259) (lf 123156241842200) (lf 129749620490288) (lf 1946378259)) (node (lf 9224227824150619963546) (lf 819750793317302296) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827035) (lf 9150666037728258162766) (lf 1827035) (lf 1827035)) (node (lf 1056831) (lf 891806189405683720) (lf 1056831) (lf 1056831))) (node (node (lf 2214830105) (lf 1008913530592428078) (lf 9002956972751445442630) (lf 2214830105)) (node (lf 7047094341) (lf 6862972507520915324956) (lf 7047094341) (lf 7047094341)) (node (lf 1908841) (lf 860278797688422412) (lf 1908841) (lf 1908841)) (node (lf 3424537) (lf 103363488645132) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13745036271623) (lf 3440987) (lf 846770199440212004) (lf 13745036271623)) (node (lf 3288686629) (lf 1080983764853276707) (lf 3288686629) (lf 3288686629)) (node (lf 64327135158341) (lf 9298167911833444024360) (lf 64327135158341) (lf 64327135158341)) (node (lf 1990771) (lf 107764957872176) (lf 1990771) (lf 1990771))) (node (node (lf 10738606220) (lf 107212047581200) (lf 9002956955159259398182) (lf 10738606220)) (node (lf 1466517) (lf 7822284257551779889168) (lf 1466517) (lf 1466517)) (node (lf 123709622509781) (lf 9150666024534118629430) (lf 123709622509781) (lf 123709622509781)) (node (lf 16712114409) (lf 1044957723190165586) (lf 16712114409) (lf 16712114409))) (node (node (lf 18143888187405) (lf 864780749122306076) (lf 107764756643908) (lf 18143888187405)) (node (lf 516151) (lf 927847081589604376) (lf 516151) (lf 516151)) (node (lf 1925349) (lf 8855446079352376918102) (lf 1925349) (lf 1925349)) (node (lf 2023663) (lf 108864268189704) (lf 2023663) (lf 2023663))) (node (node (lf 1008911880453062800) (lf 1135007172595253302) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14698537163) (lf 8855301932278463594524) (lf 14698537163) (lf 14698537163)) (node (lf 9150666052579048063144) (lf 1044912086343999500) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3178789) (lf 1044938477039058956) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11476770955) (lf 3178861) (lf 1062939679261065252) (lf 11476770955)) (node (lf 91277957943850287122169894) (lf 1135039058432458864) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16443449557) (lf 9297996778346138517550) (lf 16443449557) (lf 16443449557)) (node (lf 2007157) (lf 891817741525762098) (lf 2007157) (lf 2007157))) (node (node (lf 7748434236364146507923) (lf 878307490117713936) (lf 8707746001783609655338) (lf 7748434236364146507923)) (node (lf 65424633258007) (lf 9150539902853831098384) (lf 65424633258007) (lf 65424633258007)) (node (lf 14698569931) (lf 7896161332227578953792) (lf 14698569931) (lf 14698569931)) (node (lf 16980599019) (lf 76969035268104) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537312397) (lf 819747502097350696) (lf 1099005865044639848) (lf 10537312397)) (node (lf 614467) (lf 981901273039798296) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 118760074371160) (lf 7852597349) (lf 7852597349)) (node (lf 8657838145) (lf 129749620490248) (lf 8657838145) (lf 8657838145))) (node (node (lf 1368103) (lf 927847087293972544) (lf 1368103) (lf 1368103)) (node (lf 129755929673868) (lf 7084333443002902364200) (lf 129755929673868) (lf 129755929673868)) (node (lf 1941613) (lf 945860935041040404) (lf 1941613) (lf 1941613)) (node (lf 3506479) (lf 738671705970737172) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1335443) (lf 3440961) (lf 1062952876085444628) (lf 1335443)) (node (lf 22542605918217) (lf 963883583041880142) (lf 22542605918217) (lf 22542605918217)) (node (lf 62128917192783) (lf 9150422822457658785832) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194319) (lf 972867685841567780) (lf 16175194319) (lf 16175194319))) (node (node (lf 3154239495) (lf 3187075) (lf 8560181053094384680996) (lf 3154239495)) (node (lf 35737416622097) (lf 6420223621556246741008) (lf 35737416622097) (lf 35737416622097)) (node (lf 135804116164807) (lf 8265105211006091182126) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986667575) (lf 945863680263340100) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429905047) (lf 107214061027352) (lf 945863679390810160) (lf 14429905047)) (node (lf 67623924949035) (lf 1116978477548142616) (lf 67623924949035) (lf 67623924949035)) (node (lf 16980385949) (lf 9298276011418640646208) (lf 16980385949) (lf 16980385949)) (node (lf 141304224719085) (lf 972867685371379720) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1826977) (lf 878301994572759086) (lf 8707836088069808390212) (lf 1826977)) (node (lf 8486466157489704943750) (lf 6420223628153316507676) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449944167) (lf 14965932040) (lf 7449944167) (lf 7449944167)) (node (lf 3375377) (lf 846767998806310924) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221798021) (lf 3457359) (lf 8707836061681529323540) (lf 13221798021)) (node (lf 3959808043) (lf 1080980471888609364) (lf 3959808043) (lf 3959808043)) (node (lf 133605092925651) (lf 8043735271623384268840) (lf 133605092925651) (lf 133605092925651)) (node (lf 111225344864161882050265136) (lf 882798991828877354) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 44533509398541) (lf 89619861889040) (lf 91264834207782) (lf 44533509398541)) (node (lf 63225878470707) (lf 7895990169053459496976) (lf 63225878470707) (lf 63225878470707)) (node (lf 5973401625) (lf 8265006136212335362102) (lf 5973401625) (lf 5973401625)) (node (lf 13872528070710259515480) (lf 1044957722384859206) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 3959644171) (lf 136352529055768) (lf 1044953867785797680) (lf 3959644171)) (node (lf 139101174472891) (lf 954858784151683096) (lf 139101174472891) (lf 139101174472891)) (node (lf 12987084341976450662480) (lf 8265123246295321624660) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 974943) (lf 97859890708488) (lf 974943) (lf 974943))) (node (node (lf 2214797329) (lf 1116999921649516590) (lf 8707908146763358076998) (lf 2214797329)) (node (lf 7046995977) (lf 8043564128240474112028) (lf 7046995977) (lf 7046995977)) (node (lf 8121098345) (lf 860285394758287372) (lf 8121098345) (lf 8121098345)) (node (lf 3375389) (lf 76971183046668) (lf 3375389) (lf 3375389)))) (node (node (node (lf 22541666230281) (lf 3318163) (lf 7969759141945038684196) (lf 22541666230281)) (node (lf 7315218469) (lf 1117012562409111587) (lf 7315218469) (lf 7315218469)) (node (lf 48933972254741) (lf 7084369475098456277038) (lf 48933972254741) (lf 48933972254741)) (node (lf 8255332403) (lf 6375997488) (lf 8255332403) (lf 8255332403))) (node (node (lf 5570207763) (lf 756694357259911184) (lf 909820588183650346) (lf 5570207763)) (node (lf 1548453) (lf 8855301925681393827856) (lf 1548453) (lf 1548453)) (node (lf 1117015867454570708) (lf 9150449853951027707962) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 16712016089) (lf 1044957723592818776) (lf 16712016089) (lf 16712016089))) (node (node (lf 1279039888305635340) (lf 954870333855924252) (lf 108864268271686) (lf 1279039888305635340)) (node (lf 1564855) (lf 1008911876090232856) (lf 1564855) (lf 1564855)) (node (lf 1925351) (lf 9150593986731289870426) (lf 1925351) (lf 1925351)) (node (lf 1958079) (lf 891820483057057800) (lf 1958079) (lf 1958079))) (node (node (lf 417827) (lf 927843788759089210) (lf 417827) (lf 417827)) (node (lf 129207314800843) (lf 8265069172313467502620) (lf 129207314800843) (lf 129207314800843)) (node (lf 1117024664621449384) (lf 1098983321835044876) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3326245) (lf 7969876222341210996748) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13624369291) (lf 3441009) (lf 8707664933691781955620) (lf 13624369291)) (node (lf 96218744414351) (lf 756683904919994384) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443416773) (lf 8043645202929371578414) (lf 16443416773) (lf 16443416773)) (node (lf 13724918087124272316500) (lf 972875382422962226) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 46731190542357) (lf 954870333050617872) (lf 1044928579018293290) (lf 46731190542357)) (node (lf 12282388647) (lf 9150548910053085855760) (lf 12282388647) (lf 12282388647)) (node (lf 16846119067) (lf 9150539929242110165056) (lf 16846119067) (lf 16846119067)) (node (lf 16846315707) (lf 76971182751752) (lf 16846315707) (lf 16846315707))) (node (node (lf 270363) (lf 864783498371137576) (lf 7969885260326791331908) (lf 270363)) (node (lf 1663171) (lf 1135023662652096536) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 105013292728328) (lf 7315693605) (lf 7315693605)) (node (lf 17249050817) (lf 6051198665889813790732) (lf 17249050817) (lf 17249050817))) (node (node (lf 56628540153895) (lf 963875884313002048) (lf 56628540153895) (lf 56628540153895)) (node (lf 61028197556295) (lf 8855220874082240544808) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104396091627) (lf 1044940126843371540) (lf 139104396091627) (lf 139104396091627)) (node (lf 3309875) (lf 9002749779680795328532) (lf 3309875) (lf 3309875)))))) (node (node (node (node (node (lf 1138821) (lf 3506487) (lf 7969759133148945661972) (lf 1138821)) (node (lf 96218610196615) (lf 1008911880586788928) (lf 96218610196615) (lf 96218610196615)) (node (lf 131405532717255) (lf 7822239234749645635624) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980484325) (lf 860278799299035172) (lf 16980484325) (lf 16980484325))) (node (node (lf 9731940491) (lf 3178869) (lf 1044938478649671716) (lf 9731940491)) (node (lf 1071961176664260774) (lf 981863889643962384) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48934106587207) (lf 7822347324439237607470) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443662549) (lf 107764756766788) (lf 16443662549) (lf 16443662549))) (node (node (lf 14295408787) (lf 1008913528579162128) (lf 882803388063301680) (lf 14295408787)) (node (lf 1499305) (lf 8855446040869469945872) (lf 1499305) (lf 1499305)) (node (lf 15101288605) (lf 9150548936441364922432) (lf 15101288605) (lf 15101288605)) (node (lf 2072701) (lf 765693303332175880) (lf 2072701) (lf 2072701))) (node (node (lf 221199) (lf 981877088682983464) (lf 7748542345840383574084) (lf 221199)) (node (lf 14295801989) (lf 1135024762163740696) (lf 14295801989) (lf 14295801989)) (node (lf 16443580645) (lf 12818186248) (lf 16443580645) (lf 16443580645)) (node (lf 17248952513) (lf 738667307924226060) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2483101701) (lf 3178821) (lf 7748515297854340235284) (lf 2483101701)) (node (lf 26940786647049) (lf 1080977171206242382) (lf 26940786647049) (lf 26940786647049)) (node (lf 7583965201) (lf 8043645199630836695080) (lf 7583965201) (lf 7583965201)) (node (lf 16040911023) (lf 1098983323445657636) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745239183) (lf 3441021) (lf 1062939679261327396) (lf 11745239183)) (node (lf 7583703081) (lf 7822176171160722800656) (lf 7583703081) (lf 7583703081)) (node (lf 9076798002144061571222) (lf 9298140893534214635566) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880279) (lf 1062957277017636932) (lf 16577880279) (lf 16577880279))) (node (node (lf 10330320810210796666888) (lf 107215269134360) (lf 108857020432432) (lf 10330320810210796666888)) (node (lf 138001394393259) (lf 927833887449874456) (lf 138001394393259) (lf 138001394393259)) (node (lf 1135030266031145116) (lf 8265105228598277226574) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 139104664527037) (lf 91264834125832) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1237135) (lf 927837191689322542) (lf 7748542346939895201862) (lf 1237135)) (node (lf 5973352519) (lf 7822176177757792567324) (lf 5973352519) (lf 5973352519)) (node (lf 15638257863) (lf 127550328922120) (lf 15638257863) (lf 15638257863)) (node (lf 3522833) (lf 7231889365801174908940) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2617368583) (lf 3277139) (lf 747687701318516772) (lf 2617368583)) (node (lf 102816082649227) (lf 1008923977362178134) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929206034056162730178) (lf 8855401018067335692328) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 141303419347177) (lf 972870984376451114) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 82209907429036952849072136) (lf 107214597963811) (lf 882808892198256678) (lf 82209907429036952849072136)) (node (lf 12550824083) (lf 6863008529720864587792) (lf 12550824083) (lf 12550824083)) (node (lf 8120901717) (lf 8855364996966898057270) (lf 8120901717) (lf 8120901717)) (node (lf 16712130805) (lf 1098989372571549770) (lf 16712130805) (lf 16712130805))) (node (node (lf 12550627475) (lf 756694358065217564) (lf 882808893003563058) (lf 12550627475)) (node (lf 16980123837) (lf 1135002771930857496) (lf 16980123837) (lf 16980123837)) (node (lf 17248821465) (lf 9298167936022699835476) (lf 17248821465) (lf 17248821465)) (node (lf 2105583) (lf 5369102344) (lf 2105583) (lf 2105583))) (node (node (lf 6510092321) (lf 927848737836482614) (lf 1099008059235991632) (lf 6510092321)) (node (lf 12101532535098593296392) (lf 7084369465202851627036) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 132506789404841) (lf 1004411577950584844) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522845) (lf 1098955282677366796) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1138699) (lf 3490145) (lf 103365099257892) (lf 1138699)) (node (lf 7315169293) (lf 1080987066810892384) (lf 7315169293) (lf 7315169293)) (node (lf 134704738771155) (lf 9150404811357684154414) (lf 134704738771155) (lf 134704738771155)) (node (lf 16443662515) (lf 122610042732592) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013707411) (lf 819744752043212816) (lf 882808892466692138) (lf 12013707411)) (node (lf 2007189) (lf 8265069165716397735952) (lf 2007189) (lf 2007189)) (node (lf 136354476007636) (lf 8855446063959214129210) (lf 136354476007636) (lf 136354476007636)) (node (lf 8389615675) (lf 1062977070374420584) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914386186381) (lf 1080953531236483100) (lf 118759872987216) (lf 103914386186381)) (node (lf 11806492703664705503264) (lf 963883575726948376) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1925315) (lf 9298240000213807661152) (lf 1925315) (lf 1925315)) (node (lf 8658067553) (lf 108857020432392) (lf 8658067553) (lf 8658067553))) (node (node (lf 1351717) (lf 1008908582051905594) (lf 1351717) (lf 1351717)) (node (lf 1941707) (lf 8265123215508996046876) (lf 1941707) (lf 1941707)) (node (lf 15906726091) (lf 860285395295158292) (lf 15906726091) (lf 15906726091)) (node (lf 3375405) (lf 1044912086343876620) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1138823) (lf 3440955) (lf 81369229557780) (lf 1138823)) (node (lf 6715398561535624495238) (lf 1116998271643877440) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 999912930287337614) (lf 9297978760649094119464) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7584210991) (lf 105015978262564) (lf 7584210991) (lf 7584210991))) (node (node (lf 10537246853) (lf 3375481) (lf 7748515306650433257508) (lf 10537246853)) (node (lf 3288719401) (lf 1134986279256260624) (lf 3288719401) (lf 3288719401)) (node (lf 103367511432038939215052822) (lf 7896161322331974303790) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712114389) (lf 127558315638888) (lf 16712114389) (lf 16712114389))) (node (node (lf 954848892909928580) (lf 1116999919636250640) (lf 12617121840) (lf 954848892909928580)) (node (lf 1581225) (lf 9298239956233342550032) (lf 1581225) (lf 1581225)) (node (lf 1794205) (lf 9150566950839874437184) (lf 1794205) (lf 1794205)) (node (lf 1711438235534573684) (lf 765702099425329160) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 778263) (lf 1080956277062172707) (lf 1044942872669454404) (lf 778263)) (node (lf 6912860231) (lf 1135026961187029016) (lf 6912860231) (lf 6912860231)) (node (lf 15906676933) (lf 107758515421192) (lf 15906676933) (lf 15906676933)) (node (lf 3227907) (lf 738667310071709708) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483200005) (lf 3424585) (lf 7748542319452104507412) (lf 2483200005)) (node (lf 10920940892388331929608) (lf 1135020368882270286) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 63228026216531) (lf 9298023796645367906344) (lf 63228026216531) (lf 63228026216531)) (node (lf 62129722695761) (lf 105015978278950) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11745222791) (lf 3359103) (lf 8707836070477622345764) (lf 11745222791)) (node (lf 35737416572945) (lf 9150341744470226436112) (lf 35737416572945) (lf 35737416572945)) (node (lf 53332287348821) (lf 9150666020136072118318) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577650871) (lf 1098986069003329604) (lf 16577650871) (lf 16577650871))) (node (node (lf 10330573015638421454856) (lf 117658683621400) (lf 115454224498736) (lf 10330573015638421454856)) (node (lf 7010609527555859234970) (lf 1080956277062172696) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778327) (lf 8855446074954330406990) (lf 778327) (lf 778327)) (node (lf 1056887) (lf 93461709930504) (lf 1056887) (lf 1056887))) (node (node (lf 1826959) (lf 981880387217866798) (lf 1062958370958999622) (lf 1826959)) (node (lf 5973270537) (lf 9150341751067296202780) (lf 5973270537) (lf 5973270537)) (node (lf 16577781959) (lf 134148203995144) (lf 16577781959) (lf 16577781959)) (node (lf 3326229) (lf 8560054939110678544396) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355901063) (lf 3539287) (lf 8707610890496253411364) (lf 13355901063)) (node (lf 1053937981793255562) (lf 1135024766928781398) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8929206034056095482002) (lf 9298140890235679752232) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 140753663541484) (lf 1098983323848310826) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9731948684) (lf 119857706909763) (lf 9002893904764476096550) (lf 9731948684)) (node (lf 8929061901273685835922) (lf 7600896307069098344464) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510288921) (lf 8855419040162426601526) (lf 6510288921) (lf 6510288921)) (node (lf 141303956283609) (lf 972892981051457618) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14698373275) (lf 878301993364799516) (lf 8707746006181656166450) (lf 14698373275)) (node (lf 1564735) (lf 864793387331960856) (lf 1564735) (lf 1564735)) (node (lf 876647) (lf 8855419057754612645974) (lf 876647) (lf 876647)) (node (lf 2056431) (lf 129749620228104) (lf 2056431) (lf 2056431))) (node (node (lf 12953329809) (lf 1008913531129298998) (lf 9003056061838852423768) (lf 12953329809)) (node (lf 12175256455500754599946) (lf 7896071240443822080028) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 136904835899561) (lf 945832893937762316) (lf 136904835899561) (lf 136904835899561)) (node (lf 3473695) (lf 909830488217698316) (lf 3473695) (lf 3473695)))) (node (node (node (lf 5033517067) (lf 3260771) (lf 945846087204601892) (lf 5033517067)) (node (lf 26941189316623) (lf 1135030262339436640) (lf 26941189316623) (lf 26941189316623)) (node (lf 14295916693) (lf 7822257252446690033710) (lf 14295916693) (lf 14295916693)) (node (lf 16846315699) (lf 134153237332016) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013756563) (lf 837748700024881168) (lf 7305793452179133595690) (lf 12013756563)) (node (lf 1499191) (lf 8043735258429244735504) (lf 1499191) (lf 1499191)) (node (lf 12765696389844703002698) (lf 8855365002464456196160) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 8255266875) (lf 1099008059235991647) (lf 8255266875) (lf 8255266875))) (node (node (lf 103914654638221) (lf 1134996726765027356) (lf 1098993770416734290) (lf 103914654638221)) (node (lf 1153027620231151776) (lf 1117005965339246616) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1597603) (lf 105015306608690) (lf 1597603) (lf 1597603)) (node (lf 8658034753) (lf 111056043720712) (lf 8658034753) (lf 8658034753))) (node (node (lf 11342749829) (lf 1116994973108994106) (lf 11342749829) (lf 11342749829)) (node (lf 1613965) (lf 8855446047466539712540) (lf 1613965) (lf 1613965)) (node (lf 16846250155) (lf 891794096455729172) (lf 16846250155) (lf 16846250155)) (node (lf 3408175) (lf 8707908114877520871436) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204363) (lf 3350935) (lf 1098959680723877908) (lf 1204363)) (node (lf 8486322024707295297670) (lf 1135012667535679552) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6510223439) (lf 8043618178033072422952) (lf 6510223439) (lf 6510223439)) (node (lf 7449731119) (lf 891817740586237988) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301739535) (lf 3473785) (lf 9002893903664964468772) (lf 5301739535)) (node (lf 35737416622121) (lf 7600761199080276983824) (lf 35737416622121) (lf 35737416622121)) (node (lf 135804250415303) (lf 9150539919346505515054) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 909834883244310596) (lf 2023543) (lf 2023543))) (node (node (lf 5838921751) (lf 92369915805720) (lf 891820483057057840) (lf 5838921751)) (node (lf 136352328237224) (lf 954848888546885656) (lf 136352328237224) (lf 136352328237224)) (node (lf 15101239453) (lf 9298167925027583557696) (lf 15101239453) (lf 15101239453)) (node (lf 16980599029) (lf 891802890870751240) (lf 16980599029) (lf 16980599029))) (node (node (lf 1319063) (lf 1134999476013858856) (lf 8707809066472044118084) (lf 1319063)) (node (lf 963883583311200390) (lf 1117024657037197336) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15369543845) (lf 122608834625544) (lf 15369543845) (lf 15369543845)) (node (lf 3318163) (lf 9002749775282748817420) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074117765) (lf 3293515) (lf 1062930883168305172) (lf 11074117765)) (node (lf 15637749925) (lf 1008922875703066708) (lf 15637749925) (lf 15637749925)) (node (lf 102158438020455122562727954) (lf 8855364989270316662824) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 62129454063665) (lf 860285396771553322) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1187857) (lf 3473791) (lf 846770199574429734) (lf 1187857)) (node (lf 91882494649641645491159056) (lf 7084333429808762830864) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 66526963769431) (lf 7822257256844736544822) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528306077785) (lf 972886377539240006) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3959660571) (lf 123158389325848) (lf 134148203872304) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 837765192095219736) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827031) (lf 8043744303011894837332) (lf 1827031) (lf 1827031)) (node (lf 1007735) (lf 93463857414152) (lf 1007735) (lf 1007735))) (node (node (lf 2214830097) (lf 1080959579020197934) (lf 8560262136579375169606) (lf 2214830097)) (node (lf 5436383241) (lf 7084333436405832597532) (lf 5436383241) (lf 5436383241)) (node (lf 8121032807) (lf 860280996711710732) (lf 8121032807) (lf 8121032807)) (node (lf 3473689) (lf 882782497342357516) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1677795335) (lf 3473755) (lf 7231889378995314442276) (lf 1677795335)) (node (lf 3288686605) (lf 1080983768276009050) (lf 3288686605) (lf 3288686605)) (node (lf 46734814781461) (lf 9150666016837537234984) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852679251) (lf 107758515421232) (lf 7852679251) (lf 7852679251))) (node (node (lf 1204243) (lf 734172510832263184) (lf 103365501911082) (lf 1204243)) (node (lf 2007219) (lf 7896071233846752313360) (lf 2007219) (lf 2007219)) (node (lf 136903762043093) (lf 7822284280641524072506) (lf 136903762043093) (lf 136903762043093)) (node (lf 16712114393) (lf 1098993770618060882) (lf 16712114393) (lf 16712114393))) (node (node (lf 10477894764999764770828) (lf 878307490923020316) (lf 1044942878306795588) (lf 10477894764999764770828)) (node (lf 516143) (lf 954868679756480536) (lf 516143) (lf 516143)) (node (lf 1990885) (lf 9150593984532266614870) (lf 1990885) (lf 1990885)) (node (lf 2023647) (lf 12617121800) (lf 2023647) (lf 2023647))) (node (node (lf 1335331) (lf 1135014320695902262) (lf 1335331) (lf 1335331)) (node (lf 15772278987) (lf 9150449837458353291292) (lf 15772278987) (lf 15772278987)) (node (lf 1080992019110461608) (lf 1044957718492545036) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3195173) (lf 1062952875548573708) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13624254603) (lf 3285391) (lf 1098968476816900132) (lf 13624254603)) (node (lf 91277957943850287122169870) (lf 1135039060579942512) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14564368533) (lf 7600923345159537033262) (lf 14564368533) (lf 14564368533)) (node (lf 68727597867123) (lf 105015306485810) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1220629) (lf 927831143100301328) (lf 8560181056392919564330) (lf 1220629)) (node (lf 11437512784544503578662) (lf 8043744265628499492880) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16846119123) (lf 8043735284817523802176) (lf 16846119123) (lf 16846119123)) (node (lf 16980599003) (lf 103363488350216) (lf 16980599003) (lf 16980599003))) (node (node (lf 12684861589) (lf 878301994170105896) (lf 1099008064067895404) (lf 12684861589)) (node (lf 680003) (lf 1008922871206674456) (lf 680003) (lf 680003)) (node (lf 7047258149) (lf 127558314950719) (lf 7047258149) (lf 7047258149)) (node (lf 17249050873) (lf 1044953867785797640) (lf 17249050873) (lf 17249050873))) (node (node (lf 30239724216359) (lf 927848738507571264) (lf 30239724216359) (lf 30239724216359)) (node (lf 1695823) (lf 7600842277067709333544) (lf 1695823) (lf 1695823)) (node (lf 8389501035) (lf 945837291984273428) (lf 8389501035) (lf 8389501035)) (node (lf 3522863) (lf 7231862348601457147924) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1597587) (lf 3473729) (lf 1098981673104474132) (lf 1597587)) (node (lf 57727112241189) (lf 981897979403911246) (lf 57727112241189) (lf 57727112241189)) (node (lf 53331750412305) (lf 9297996775047603634216) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194287) (lf 1044940127917113380) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301723143) (lf 3219847) (lf 8707755005684329529380) (lf 5301723143)) (node (lf 62126769446959) (lf 6715371526736136437776) (lf 62126769446959) (lf 62126769446959)) (node (lf 118211661586583) (lf 9150548926545760272430) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130803) (lf 972885278027612228) (lf 16712130803) (lf 16712130803))) (node (node (lf 963870385950048390) (lf 107214597963800) (lf 972885277557686320) (lf 963870385950048390)) (node (lf 11585104751532957909018) (lf 1134992876326060056) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2072789) (lf 8043735292514105196622) (lf 2072789) (lf 2072789)) (node (lf 17249050869) (lf 1044925280483049480) (lf 17249050869) (lf 17249050869))) (node (node (lf 1269911) (lf 837765199141748782) (lf 9002983993249698086980) (lf 1269911)) (node (lf 5436399685) (lf 6715371533333206204444) (lf 5436399685) (lf 5436399685)) (node (lf 7047274535) (lf 115461539381256) (lf 7047274535) (lf 7047274535)) (node (lf 3408145) (lf 8707610877302113878028) (lf 3408145) (lf 3408145)))) (node (node (node (lf 882795696851353733) (lf 3490127) (lf 9002983966861419020308) (lf 882795696851353733)) (node (lf 7181033515) (lf 1117009268907638868) (lf 7181033515) (lf 7181033515)) (node (lf 118211795902611) (lf 8265096200508301541416) (lf 118211795902611) (lf 118211795902611)) (node (lf 111225898279995991998988336) (lf 891817740988891178) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 44533509398537) (lf 107212852977692) (lf 972868784883105830) (lf 44533509398537)) (node (lf 11289920813158002606098) (lf 8264925050528321617936) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 66526426882073) (lf 8855301946572114755638) (lf 66526426882073) (lf 66526426882073)) (node (lf 13872496543863466164312) (lf 1062972120894373958) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6107127819) (lf 138546786885656) (lf 1062968266563715120) (lf 6107127819)) (node (lf 12685107357) (lf 963865983540641816) (lf 12685107357) (lf 12685107357)) (node (lf 12986944728738332016672) (lf 8855419056655101018196) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 909407) (lf 12616859656) (lf 909407) (lf 909407))) (node (node (lf 4362346521) (lf 1135002774548742190) (lf 1098993765584617552) (lf 4362346521)) (node (lf 7047159889) (lf 8264925057125391384604) (lf 7047159889) (lf 7047159889)) (node (lf 66528037642281) (lf 105015978065932) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391773) (lf 945832893065068556) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1677860873) (lf 3375457) (lf 8560054952304818077732) (lf 1677860873)) (node (lf 7315218445) (lf 1117012562409111619) (lf 7315218445) (lf 7315218445)) (node (lf 64327403610133) (lf 7600878309163263246382) (lf 64327403610133) (lf 64327403610133)) (node (lf 7718199347) (lf 14965932080) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570256915) (lf 756683906732064784) (lf 93463857463338) (lf 5570256915)) (node (lf 1548437) (lf 9150449830861283524624) (lf 1548437) (lf 1548437)) (node (lf 123159866687700) (lf 9298023806540972556346) (lf 123159866687700) (lf 123159866687700)) (node (lf 9445854497302812360920) (lf 1062968272133914712) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1279038238836817932) (lf 963877533110681628) (lf 1044943977818423366) (lf 1279038238836817932)) (node (lf 1564847) (lf 1080969471201902616) (lf 1564847) (lf 1564847)) (node (lf 1990887) (lf 9298167939321234718810) (lf 1990887) (lf 1990887)) (node (lf 9445859000902036996286) (lf 107757508788232) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1351843) (lf 927848738104918074) (lf 1351843) (lf 1351843)) (node (lf 8634058124478159274122) (lf 8265096193911231774748) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742795) (lf 1098955282677751820) (lf 7315742795) (lf 7315742795)) (node (lf 3162407) (lf 8560172032700990390284) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13624500363) (lf 3457393) (lf 882808892064038948) (lf 13624500363)) (node (lf 131403384971431) (lf 783705503086870544) (lf 131403384971431) (lf 131403384971431)) (node (lf 14295802005) (lf 8265006131814288850990) (lf 14295802005) (lf 14295802005)) (node (lf 13724936101522781798484) (lf 1044932977064927282) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 46730922074117) (lf 963877532305375248) (lf 1062942977796210730) (lf 46730922074117)) (node (lf 12282290327) (lf 8265123208911926280208) (lf 12282290327) (lf 12282290327)) (node (lf 9224371956382669815962) (lf 9298113881832055013440) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250203) (lf 972854491231649800) (lf 16846250203) (lf 16846250203))) (node (node (lf 270359) (lf 878307491728326696) (lf 8560181070686570725444) (lf 270359)) (node (lf 1728707) (lf 981902372551442456) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 81370235961352) (lf 7852564549) (lf 7852564549)) (node (lf 17249018097) (lf 666609713886167052) (lf 17249018097) (lf 17249018097))) (node (node (lf 30239724199943) (lf 963875879145463872) (lf 30239724199943) (lf 30239724199943)) (node (lf 61028197556239) (lf 9150368779262130241576) (lf 61028197556239) (lf 61028197556239)) (node (lf 16175177963) (lf 1044916484390510612) (lf 16175177963) (lf 16175177963)) (node (lf 3326259) (lf 846767999343181844) (lf 3326259) (lf 3326259)))))) (node (node (node (node (node (lf 1204357) (lf 3522871) (lf 8707628896098669903892) (lf 1204357)) (node (lf 127005338443943) (lf 1008913531800387648) (lf 127005338443943) (lf 127005338443943)) (node (lf 113813078204559) (lf 8264961092519480180776) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135039063399416036) (lf 860280998322323492) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10537246859) (lf 3277173) (lf 1062952877159186468) (lf 10537246859)) (node (lf 1071961176664260750) (lf 1008885487810838544) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426915254355) (lf 8265069182209072152622) (lf 65426915254355) (lf 65426915254355)) (node (lf 139104933028069) (lf 122608701374532) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10537312389) (lf 1080953530431176720) (lf 97861903990832) (lf 10537312389)) (node (lf 2039991) (lf 9150593946049359642640) (lf 2039991) (lf 2039991)) (node (lf 1794261) (lf 9298122889031309770816) (lf 1794261) (lf 1794261)) (node (lf 68727732084845) (lf 81367081844744) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 778267) (lf 981891932425502760) (lf 9002920942854914785348) (lf 778267)) (node (lf 1026937276495052932) (lf 1008926169741606936) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638241477) (lf 6375735304) (lf 15638241477) (lf 15638241477)) (node (lf 17248821441) (lf 846766899294666764) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630585349) (lf 3260741) (lf 7969876226739257507860) (lf 4630585349)) (node (lf 57727649128485) (lf 1080977173353726030) (lf 57727649128485) (lf 57727649128485)) (node (lf 62128917192721) (lf 8265006128515753967656) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040714415) (lf 1098968476817285156) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892722831) (lf 3473789) (lf 1098968476817162276) (lf 13892722831)) (node (lf 4362477585) (lf 7895963147455695224848) (lf 4362477585) (lf 4362477585)) (node (lf 9076798002144061472918) (lf 8855446057362144362542) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880247) (lf 1062957271447494724) (lf 16577880247) (lf 16577880247))) (node (node (lf 84628054144109948558278664) (lf 113260637044760) (lf 972886377069330480) (lf 84628054144109948558278664)) (node (lf 138001394393243) (lf 954855485616750616) (lf 138001394393243) (lf 138001394393243)) (node (lf 1826911) (lf 8265123242996786741326) (lf 1826911) (lf 1826911)) (node (lf 16980484285) (lf 972868784883023880) (lf 16980484285) (lf 16980484285))) (node (node (lf 1564823) (lf 954858789453594670) (lf 9002920943954426413126) (lf 1564823)) (node (lf 7047094343) (lf 7895963154052764991516) (lf 7047094343) (lf 7047094343)) (node (lf 15638257831) (lf 127558314950664) (lf 15638257831) (lf 15638257831)) (node (lf 3178773) (lf 7305676342096147333132) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208351879) (lf 3293523) (lf 747687703466000420) (lf 11208351879)) (node (lf 129205167055019) (lf 1080981571400237142) (lf 129205167055019) (lf 129205167055019)) (node (lf 8043744303020015894674) (lf 8265123222106065813544) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153054011731837160) (lf 1044940128319766570) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 82209907429036952849055752) (lf 102265520676922) (lf 1062952877293404198) (lf 82209907429036952849055752)) (node (lf 16308986035) (lf 7084369458605781860368) (lf 16308986035) (lf 16308986035)) (node (lf 5973385241) (lf 8265096208204882935862) (lf 5973385241) (lf 5973385241)) (node (lf 136905775456473) (lf 115461539381328) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14698111123) (lf 878294296783290396) (lf 1044938479589195826) (lf 14698111123)) (node (lf 139101174472861) (lf 864791188308672536) (lf 139101174472861) (lf 139101174472861)) (node (lf 15101272225) (lf 9150666041026793046100) (lf 15101272225) (lf 15101272225)) (node (lf 2105567) (lf 115454224236552) (lf 2105567) (lf 2105567))) (node (node (lf 10805813393) (lf 954870335600754742) (lf 8560262143176444936274) (lf 10805813393)) (node (lf 1663051) (lf 7084387479601361141788) (lf 1663051) (lf 1663051)) (node (lf 136904835915945) (lf 76972189941772) (lf 136904835915945) (lf 136904835915945)) (node (lf 3359007) (lf 8707664920497642422284) (lf 3359007) (lf 3359007)))) (node (node (node (lf 5033271307) (lf 3514795) (lf 882795691481890852) (lf 5033271307)) (node (lf 1351139265060618252) (lf 1080987068958376032) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 119311307530389) (lf 9297978763947629002798) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577880275) (lf 127556167467056) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161191059) (lf 878301992559493136) (lf 103365502173226) (lf 14161191059)) (node (lf 12684927125) (lf 8855364976076177129488) (lf 12684927125) (lf 12684927125)) (node (lf 1794139) (lf 7822347334334842257472) (lf 1794139) (lf 1794139)) (node (lf 8255332443) (lf 1099005865245966440) (lf 8255332443) (lf 8255332443))) (node (node (lf 12684861595) (lf 1080971123422527516) (lf 127555966140496) (lf 12684861595)) (node (lf 11806492703664705503264) (lf 981897974504865816) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1925283) (lf 105012756471820) (lf 1925283) (lf 1925283)) (node (lf 8658067521) (lf 972886377069330440) (lf 8658067521) (lf 8658067521))) (node (node (lf 2751766533) (lf 1008913531397734458) (lf 2751766533) (lf 2751766533)) (node (lf 1663117) (lf 8855419025868775440412) (lf 1663117) (lf 1663117)) (node (lf 15906726059) (lf 882810540257738772) (lf 15906726059) (lf 15906726059)) (node (lf 3391789) (lf 1062926485121794060) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204359) (lf 3473723) (lf 945837291111579668) (lf 1204359)) (node (lf 8486322024707362447522) (lf 1116999922857476160) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1071978770998050958) (lf 7084387486198430908456) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7449960527) (lf 882810541331480612) (lf 7449960527) (lf 7449960527))) (node (node (lf 702640716170477700) (lf 3408249) (lf 7969876235535350530084) (lf 702640716170477700)) (node (lf 4362477615) (lf 6198808649475800924176) (lf 4362477615) (lf 4362477615)) (node (lf 119311441748167) (lf 8043735274921919152174) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980549861) (lf 129755191410796) (lf 16980549861) (lf 16980549861))) (node (node (lf 1677910023) (lf 1134996725959720976) (lf 118759872987184) (lf 1677910023)) (node (lf 2040001) (lf 756690501989793816) (lf 2040001) (lf 2040001)) (node (lf 16980336797) (lf 9298140903429819285568) (lf 16980336797) (lf 16980336797)) (node (lf 1711438235534573676) (lf 90163174998024) (lf 1711438235534573676) (lf 1711438235534573676))) (node (node (lf 778255) (lf 1080956277062393896) (lf 1062957271447371844) (lf 778255)) (node (lf 127008023109831) (lf 1080987063388209176) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906676901) (lf 122608700391432) (lf 15906676901) (lf 15906676901)) (node (lf 3260675) (lf 7969732107153134878732) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630683653) (lf 3457353) (lf 945837291111841812) (lf 4630683653)) (node (lf 11342766245) (lf 963886881576763476) (lf 11342766245) (lf 11342766245)) (node (lf 50033618214931) (lf 7822347321140702724136) (lf 50033618214931) (lf 50033618214931)) (node (lf 62129722695729) (lf 1044957720237375526) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13892706439) (lf 3383707) (lf 8707908128071660404772) (lf 13892706439)) (node (lf 62126769446953) (lf 9297915697060171284496) (lf 62126769446953) (lf 62126769446953)) (node (lf 5973401685) (lf 9298239972726016966702) (lf 5973401685) (lf 5973401685)) (node (lf 9150697582724241866934) (lf 1099000917779185732) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10330573015638421438472) (lf 117660831105048) (lf 118753162035248) (lf 10330573015638421438472)) (node (lf 9224227824150620029098) (lf 1116985074618007576) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778319) (lf 9150593980134220103758) (lf 778319) (lf 778319)) (node (lf 1056879) (lf 103365501861896) (lf 1056879) (lf 1056879))) (node (node (lf 8191210140627507527822) (lf 1008901984982138926) (lf 1098987168514834502) (lf 8191210140627507527822)) (node (lf 7047012361) (lf 9297915703657241051164) (lf 7047012361) (lf 7047012361)) (node (lf 16577781927) (lf 860268902083624972) (lf 16577781927) (lf 16577781927)) (node (lf 3375385) (lf 8707628891700623392780) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13356032135) (lf 3359067) (lf 765702099828031524) (lf 13356032135)) (node (lf 1053944578863022218) (lf 1008926174237950042) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1744981) (lf 8855446054063609479208) (lf 1744981) (lf 1744981)) (node (lf 140753663541480) (lf 105015306240048) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 87970662170764) (lf 138549404860483) (lf 972868784883367974) (lf 87970662170764)) (node (lf 1548467) (lf 8264979093723850162192) (lf 1548467) (lf 1548467)) (node (lf 66526963769369) (lf 9150566945342316298294) (lf 66526963769369) (lf 66526963769369)) (node (lf 17249018101) (lf 972892974609006674) (lf 17249018101) (lf 17249018101))) (node (node (lf 8043618171440365453450) (lf 837759151358033948) (lf 1062947375842721842) (lf 8043618171440365453450)) (node (lf 532543) (lf 954865381221548056) (lf 532543) (lf 532543)) (node (lf 106994141370981130044981282) (lf 9150566962934502342742) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056415) (lf 134148203610120) (lf 2056415) (lf 2056415))) (node (node (lf 15100813457) (lf 1080971125167358006) (lf 9003074085033454960744) (lf 15100813457)) (node (lf 12175328513094792527882) (lf 8043645193033766928412) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 136905372803241) (lf 972882532268441612) (lf 136905372803241) (lf 136905372803241)) (node (lf 3490079) (lf 103363488907276) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9597722763) (lf 3309923) (lf 972867685371478052) (lf 9597722763)) (node (lf 61026049777679) (lf 1135030264486920288) (lf 61026049777679) (lf 61026049777679)) (node (lf 117112149942421) (lf 8264979110216524578862) (lf 117112149942421) (lf 117112149942421)) (node (lf 16309182643) (lf 882810542271004722) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161240211) (lf 878304191582781456) (lf 882798990822244394) (lf 14161240211)) (node (lf 30239992635415) (lf 8265096187314162008080) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765696389844703002650) (lf 9150512907644345892928) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 8255135803) (lf 738667307118723080) (lf 8255135803) (lf 8255135803))) (node (node (lf 12684894365) (lf 1135014318951071772) (lf 1062968271932588120) (lf 12684894365)) (node (lf 1597507) (lf 1135020364117164056) (lf 1597507) (lf 1597507)) (node (lf 8929278100447367282850) (lf 107764958093380) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8657969249) (lf 118753162035208) (lf 8657969249) (lf 8657969249))) (node (node (lf 15369314469) (lf 1135009371618508858) (lf 15369314469) (lf 15369314469)) (node (lf 15906414733) (lf 6715398561528040243240) (lf 15906414733) (lf 15906414733)) (node (lf 15772246187) (lf 909832138022010900) (lf 15772246187) (lf 15772246187)) (node (lf 3440943) (lf 9003074034455920082956) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1335435) (lf 3375425) (lf 882808890990297108) (lf 1335435)) (node (lf 1384489) (lf 1135014321366990912) (lf 1384489) (lf 1384489)) (node (lf 7583965263) (lf 8264979106917989695528) (lf 7583965263) (lf 7583965263)) (node (lf 16175194347) (lf 1004411579561197604) (lf 16175194347) (lf 16175194347))) (node (node (lf 3154239499) (lf 3506553) (lf 891802891542118436) (lf 3154239499)) (node (lf 26941189333009) (lf 8043483056850111528976) (lf 26941189333009) (lf 26941189333009)) (node (lf 119311441649815) (lf 9298113871936450363438) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147479) (lf 122608700489796) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429642899) (lf 107213658325016) (lf 909834881834975280) (lf 14429642899)) (node (lf 1531963) (lf 981870486713761816) (lf 1531963) (lf 1531963)) (node (lf 2072801) (lf 9150666030031676768320) (lf 2072801) (lf 2072801)) (node (lf 139105067180221) (lf 90165322481672) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1319055) (lf 1135014319756378152) (lf 9002956971651933814852) (lf 1319055)) (node (lf 1035941177349128326) (lf 1135039055815114776) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9003074085041038983332) (lf 111057050353672) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3326211) (lf 6272640659568023879692) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221601413) (lf 3342667) (lf 1098959680724140052) (lf 13221601413)) (node (lf 127554691580068) (lf 1008922877850550356) (lf 127554691580068) (lf 127554691580068)) (node (lf 102158438020456222074355730) (lf 9150512894450206359592) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 111225898279995991999184976) (lf 105015978311722) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 26939175837705) (lf 3506559) (lf 801731996492890150) (lf 26939175837705)) (node (lf 1466419) (lf 7600842263873569800208) (lf 1466419) (lf 1466419)) (node (lf 53332287348761) (lf 7822284278442500816950) (lf 53332287348761) (lf 53332287348761)) (node (lf 113643749955258445950943320) (lf 1004421477447696454) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 6107144219) (lf 131954482479128) (lf 1062964968028782640) (lf 6107144219)) (node (lf 12953559227) (lf 864786790262095896) (lf 12953559227) (lf 12953559227)) (node (lf 1827023) (lf 8265105231896812109908) (lf 1827023) (lf 1827023)) (node (lf 1007727) (lf 1044928579017981960) (lf 1007727) (lf 1007727))) (node (node (lf 4362346525) (lf 1080971124630487086) (lf 8707836089169320017990) (lf 4362346525)) (node (lf 7047159877) (lf 7600842270470639566876) (lf 7047159877) (lf 7047159877)) (node (lf 66528037642341) (lf 765688908842614796) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490073) (lf 891789696731316236) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13745036271621) (lf 3490139) (lf 7305676355290286866468) (lf 13745036271621)) (node (lf 7315267627) (lf 1080983764853276739) (lf 7315267627) (lf 7315267627)) (node (lf 64327135158293) (lf 9298239969427482083368) (lf 64327135158293) (lf 64327135158293)) (node (lf 7852679219) (lf 111057050353712) (lf 7852679219) (lf 7852679219))) (node (node (lf 1812111379) (lf 878287698908119056) (lf 882798990016774186) (lf 1812111379)) (node (lf 12685041829) (lf 8043645186436697161744) (lf 12685041829) (lf 12685041829)) (node (lf 136904298930391) (lf 8265006138411358617658) (lf 136904298930391) (lf 136904298930391)) (node (lf 141303956185305) (lf 1099000918718709842) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10477894764999764770828) (lf 927831143905607708) (lf 1062957276816310340) (lf 10477894764999764770828)) (node (lf 1581247) (lf 963875879145439256) (lf 1581247) (lf 1581247)) (node (lf 1876163) (lf 9298167937122211463254) (lf 1876163) (lf 1876163)) (node (lf 2023615) (lf 127555966140424) (lf 2023615) (lf 2023615))) (node (node (lf 303139) (lf 864793393975787578) (lf 303139) (lf 303139)) (node (lf 13893197963) (lf 9298023790048298139676) (lf 13893197963) (lf 13893197963)) (node (lf 1117020816129425576) (lf 1062926485121654796) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3260709) (lf 7305793435686459179020) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11476787339) (lf 3375473) (lf 7231925407792333471780) (lf 11476787339)) (node (lf 91277957943850287122137102) (lf 1135043458626453624) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134704738771141) (lf 7822284274044454305838) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727597867109) (lf 945860937054306354) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 15944596496403) (lf 927848735286345744) (lf 8707755008982864412714) (lf 15944596496403)) (node (lf 11437512784544503578646) (lf 8265105194513416765456) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14698569883) (lf 8265096213702441074752) (lf 14698569883) (lf 14698569883)) (node (lf 16980598971) (lf 882782497342062600) (lf 16980598971) (lf 16980598971))) (node (node (lf 12684861581) (lf 837761900606865448) (lf 891820483728162884) (lf 12684861581)) (node (lf 1614019) (lf 1080980466318344216) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 76972189384712) (lf 7852630117) (lf 7852630117)) (node (lf 17249050865) (lf 1062968266563715080) (lf 17249050865) (lf 17249050865))) (node (node (lf 56628003282983) (lf 954868685058244672) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535523139655) (lf 7822203205952626606120) (lf 44535523139655) (lf 44535523139655)) (node (lf 8389533805) (lf 972882532805312532) (lf 8389533805) (lf 8389533805)) (node (lf 3244337) (lf 738671708118220820) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 7158066364012550996100) (lf 3506497) (lf 7305793440084505690132) (lf 7158066364012550996100)) (node (lf 26940786663433) (lf 981897981551394894) (lf 26940786663433) (lf 26940786663433)) (node (lf 62127843434513) (lf 7600923341861002149928) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040943823) (lf 1044925280483532836) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301985295) (lf 3375485) (lf 945846087204864036) (lf 5301985295)) (node (lf 62125695688721) (lf 6862945479326081286160) (lf 62125695688721) (lf 62125695688721)) (node (lf 135804116164759) (lf 8265123225404600696878) (lf 135804116164759) (lf 135804116164759)) (node (lf 16712130791) (lf 1004421477313478724) (lf 16712130791) (lf 16712130791))) (node (node (lf 13745439023113) (lf 102265520603160) (lf 1044942872669356080) (lf 13745439023113)) (node (lf 11585104751532957843482) (lf 783718697226534936) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1745053) (lf 8265096221399022469198) (lf 1745053) (lf 1745053)) (node (lf 141304224653501) (lf 1062939679260966920) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1269903) (lf 878304193596047406) (lf 8707908145663846449220) (lf 1269903)) (node (lf 5973270597) (lf 6862945485923151052828) (lf 5973270597) (lf 5973270597)) (node (lf 6912794663) (lf 115455096930312) (lf 6912794663) (lf 6912794663)) (node (lf 3440913) (lf 765688905688498188) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1105927) (lf 3539279) (lf 8707908119275567382548) (lf 1105927)) (node (lf 3959775243) (lf 1135023667417153620) (lf 3959775243) (lf 3959775243)) (node (lf 133605361361107) (lf 8855392010868080934952) (lf 133605361361107) (lf 133605361361107)) (node (lf 111225898279995991730552880) (lf 105014769614890) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 82208726765350394861289480) (lf 89620667195420) (lf 1044926379994775590) (lf 82208726765350394861289480)) (node (lf 11289920815357025861650) (lf 8855220860888101011472) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 6510288981) (lf 9150449851752004452406) (lf 6510288981) (lf 6510288981)) (node (lf 13872528070710259417176) (lf 972888576562495562) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 6107389979) (lf 138549404860440) (lf 1098997064119550000) (lf 6107389979)) (node (lf 16980091067) (lf 1008901980485435416) (lf 16980091067) (lf 16980091067)) (node (lf 12987084341976450662432) (lf 9150566961834990714964) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 115457138689183988937637950) (lf 107756703318024) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6509830169) (lf 1135014320159031342) (lf 1044953867785797712) (lf 6509830169)) (node (lf 5973352457) (lf 8855220867485170778140) (lf 5973352457) (lf 5973352457)) (node (lf 7584161833) (lf 882810539720867852) (lf 7584161833) (lf 7584161833)) (node (lf 3440925) (lf 972854491231944716) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2751602697) (lf 3408225) (lf 8707628904894762926116) (lf 2751602697)) (node (lf 3288637453) (lf 1117012567442522202) (lf 3288637453) (lf 3288637453)) (node (lf 64327135043605) (lf 7822239238048180518958) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896691) (lf 115461539381296) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570453523) (lf 878294295977984016) (lf 972870983906361386) (lf 5570453523)) (node (lf 2007229) (lf 9298023783451228373008) (lf 2007229) (lf 2007229)) (node (lf 1117015867454570708) (lf 8265069188806141919290) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 2056315) (lf 1062968266563772504) (lf 2056315) (lf 2056315))) (node (node (lf 1279039888305586188) (lf 981874339434151964) (lf 1062958376327938118) (lf 1279039888305586188)) (node (lf 1581121) (lf 1116998268757737496) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 9150666044325327929434) (lf 1892547) (lf 1892547)) (node (lf 2105473) (lf 972885277557686280) (lf 2105473) (lf 2105473))) (node (node (lf 1368227) (lf 954870335869190202) (lf 1368227) (lf 1368227)) (node (lf 1663173) (lf 8855392004271011168284) (lf 1663173) (lf 1663173)) (node (lf 7181262891) (lf 860277698713649172) (lf 7181262891) (lf 7181262891)) (node (lf 3227943) (lf 8707745985290935238668) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1155085) (lf 3482023) (lf 891816091318796324) (lf 1155085)) (node (lf 131403384971407) (lf 819734300642705424) (lf 131403384971407) (lf 131403384971407)) (node (lf 16443416725) (lf 8855301942174068244526) (lf 16443416725) (lf 16443416725)) (node (lf 139104933028083) (lf 1044957721042681906) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10182981044251920580612) (lf 981874338628845584) (lf 8707836073776157229098) (lf 10182981044251920580612)) (node (lf 16577388711) (lf 8855419019271705673744) (lf 16577388711) (lf 16577388711)) (node (lf 15101288661) (lf 8043744292016778559552) (lf 15101288661) (lf 15101288661)) (node (lf 16846250171) (lf 1044912086343319560) (lf 16846250171) (lf 16846250171))) (node (node (lf 270351) (lf 927848736896958504) (lf 8707755023276515573828) (lf 270351)) (node (lf 1613893) (lf 1008923970718318616) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 105014366601224) (lf 7852564517) (lf 7852564517)) (node (lf 17249018081) (lf 7231790286609372577804) (lf 17249018081) (lf 17249018081))) (node (node (lf 56628540203047) (lf 963877535526600768) (lf 56628540203047) (lf 56628540203047)) (node (lf 100948774286038799349235726) (lf 9297942731852075089960) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104396091621) (lf 1044957719029415956) (lf 139104396091621) (lf 139104396091621)) (node (lf 3359031) (lf 7231871355800711905300) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p33990 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13ba245c52d09151236296848c87ff14bc1ff44038a5e100a1e6c37307990f2e1b983ca886b0dd421a453f8a5214fa29dc5290a7514f6294853ca073071481c52ad84624ab2950c35925414a5e0f09296a51b0d64946525b8b0e496a92fc1c324bd0d9e3b98366a49b19bc926522586e24892907c35d241d47e62c391f8906b162441a428586ba0a12145c35d0515104e29b841284930784124424d83c20932125c1e104950f761bd83dc881b14dc206440b8a6e102a208c53708210c061ad8300888b0df4222433586b20cd2197c359065d0cb61ac832c8427077c109420f83be083a10ac1df0429093e0f0824e889b0df4226444786fa111a106c1df04190e661bc8398895314d425444a78a6a129a252c5350949479e1ac91e6859b078c166425183c209421cdc37907350e5e1bc839687270de41c9439586f20e52225c37d0895128629a84a0894714d425152c38c3647a227ec53309f94ace1bc92b2a527163c923528786fa4a4a8ebc1e1250d15b62b691d6a4d30724934521f8a6a487a325c1df0c954b0630e864ea57f03440238210a57b04a495dc8610f67224c3d952b98476413a143c20d042616ac14347c98f9206423f1c8930fc5200644988009fff18743244eaf9ffe3aba95bc1c906d94ad63d5888885031d7414081aea567013c2d8839aa32702b4054801ea197002c2ab81f0a07314a43b9853ea04f0a8c1528adaa0034004228845d08b24092800d00108ae114c8135001a072117c8c9444986fa11227ffcfff2002117c8654fff88ae114c7ff52b186ba029490752af8aa207c2956c1dd0b4e492c0018212a55706dc09a8158a553160c2eb52a78ed613048b681b9254b21a40ac87c590461f1294cc1c525314a8e09f86ef085613ba950c6f7065d4a7e123832e8a8714a42a1529d8b4e175a258c4c9098212c45bf529b8c32185c2b7527790c222464498890a2db14a40dc853ea1a7169c2e950cd8b2a49da801c0d31049112633784489daf0df41bb84809d5f400c86984552199380e7018ed708aa3aba80ed01d22da11548ac5139a246405422a9138889303c422452998a521dcc29f923706c94a5e1bd85ef0add475e2af801304250cc61ac8330a3a7475c8e9842b1aa94a5629a853109bd4a4e299853508894a462d785ab0eb90af60ed82bca51f0df40738448a51b1bdc198528b86fa1122944c3790b4a0e5a8c0d181230e0fdc8c8484583be169c10747eb908a1faa13bc09304ed0cce1ac8332a50f17bc03e824e85130d7414452859f663e8c12b8fd4a5070a14940c6250c4215ba93fcbe901022c0293ecb1b01022a2a93dc7630e1949e62bc83809053216c41447ab90b61eaa3d6c8150f5949de01d81f0a4eb156c2ae8702a3d716c48f552738b06169c3785271898214fa207c531014e103a937c78703a20db2936c60d06aa0a7c0498274a4d722844518878a4d30d1c933c77b06d949963b28366a4c718342fb863ca4c31d9c1b1525f8a521dbc2138540a4bb07341b6525b8b12160c8495259a0ce18cc84552578de21dd43ae5255839e48fa2a5c7870a951b6636486d90eb91fe6091845d01fd034e44d87f8819b034c0cb80cca4a70a641578ab48a9714c40e8854aa4a3029c065524fa49e15fc2bd91a0a49f424c2bb9094a49b03c422642f786a60bda925c58903e10d9e1a78366a4930de402480b10735491e01a81f0a48b205c921c8af0fd51ef642f86f391461ef2378c6f30de215ba920c1cd247f0294068523da0d642ec10d8f4483e307740f8421183be08428f5c1df23d548ee0c280c2a47304dc27852058a6e02c49025237903e2196433886486cf07141b352358066038400f523386b21bfc30b875ca46314cc1ac87010eb948be05281cd0191227622f80d902011f562ba81ea8f331f5444e8798a45b1874326522b909222bc3d752298e4e0d2a0b0c08f02c205a40d75227864606ba912c57d005e117c1c052238c8a190c3ae522188ae036c080521f8d5a046c252521d8372064429f87c7115e217290dc1010f531f5c365c8750f511b0e36186cb0eb948660898697242f04b490ac6bf24271edc4338896a423186c326520f8c3a0a22906c35302221a6417c86bf24171ffc457888ca4134824130825f1e01482677782631e3d481e039808e8d8f14c42a546518d8e1b5c3ae464b8b4e08cc17e804b0425038e32587450ca1038607180e1035d4816313840ea4070d7414352018a6e189c20951ff8a6e103a8fec73f0c7e22b4422c8af10ed20c644d88308f231e4442251fb9066222c42148739062226c43948358b0a161c84a428386ba0a0a3cac795106947e623c8386a3ef47dc7c485871f211f7644d87dc870f0ddc1c351f78b1216547ee51f5818e47ce43187a190fe1e828f8c1170232007a1b6c35706d947be049829b018947b632685830c9d47ae0278212a3d314cc1e9840ea3cf0ce40e4836ca3cb2024457889e86cb0d3c1b251e3810202fa8f0cfaf1f3e09948714faf84c2097c1298faea3bf3e14839825d209d4776856906f04c63e3a7cad0b120ea098c7ca51db84ca09847e251d984c6095487551d7898613042568b828593077c2ae82c9042947563a4874102820cc24dbc9b7141623cc14f89a2936f47544db829b1211475614e82b311c5474e8e984c10962352a8e9cd5b095a353a8e8c1c506c5) (ReplayFast.packedGroup 6 0x1e843cb88630242150a969c62725a54f7e14193dd834a0c029edc05d02594f662f6824ea7af060c18f53d58dc61c3a99cd33902bd4f4e9dd8158a7a320ec43153cd837e4f329e7c11b094d4f3626193cb8a7e4b4438653c9870a00f2995c76526554f1e8c98288a5a702c4144526d847649b4969831ea78b1a6c17b53c3a40a475c97153978c161e6c3d1883911024e5a979d2f302a94f063b181b50bee020494f53bfa3c61efa9ded33502b54eee3e18810a5a7202c3f647c78f661f1a91cc5f70556109c3b2925f25a6218c39b9238a77300cc90353b7a66a1c329dac033011d4ece09b84eea76316c40278398a5c702c497153af87ca19329c6c35927194eb63d080bea7574b4429f53a9833e03429d3c7b310360d929d2c5ef23fd4aee0dc84c301f64aec8b653a3826e4b7a980c1c526014e8607d8156a73f0d940ad939d8f86207a9cdc09501852126424885d0a8549763c2925c828b05140d75399822204b29cbc403075618fa933c1cd24cd4e563d087cca72716fc02f9282a723150c95dd2bb025d4e16306809310ba218c92187a110fa49b49c280c2a71f1a943ae44018c2a10029c6c6fb066219a6334875ca71707249c4c78506d94e1e30a8274a70b097431e53838e8a0a229c0c81f26ff21942a147958f2a1f3a9bec0930c1a4a7a9bdc76706c94de6049829b01854dde3b28540a6eb1d341995373826a1b9418f53718bce092a9b7c591070d3ea612f8fa8a6db1d9c9b4536b8f0a193a9b4c3650e1e4d9e4438818905f20bc43153658eee4c1a9b1c23b063d4d8602e80c4a6bf070c02e84cd26bb150c95d812ca5a71dbc969925ea6b702049ac533b8ee24cea310c2830512188412740c780ba133406391f30a854d6615580930476030c9369357a4861e6a978c36325e204b29aac09f08054d4e38084fca6a303ec094530b8372109c155808124be4c2c43181850f42030a9a7c38b269b1a6c08a848ca697109c1599300a693025420183af0c7d4d1e7c68fa904a63eea9a2c29b01264d0e1b2931101850b2e37d82caa683028c06842cb828a0b2c19a533f812a030299ec60d053a4cee98a88830c794ce63df87b302514cde1ee83f2a66b1f144555333839e4cc605380d0a65f09947d4532d827e1bbc18f532ba5a6150291dd23b02b54ca62d38210a64f044c09653258b4a102a991d2f3024d4c863058400a63f067c065531d8dc613c2985c1b926154c6e04581c724a14c661e99204a5db1b94459860d047621dc921880925da09d298bc0fb02b119063a984a68c771904397863aa62b06dc989c77106c94c463d1881ea61f0294901530d8ee60d92985d25f26131ef40ad53078c064842982c13702b54c0e05292e4a6031dcc1b292ffa46e150297ec5850bad4bee09a815a90471dcc41152f98f86056a97bc60b0716100a97ac72b06c9220e4108882a5e71bcc3d852f18f6e207a977c38b07894bb60c2831ea5d704dc371842b09dd4ba62a092e790ca2202972c61d24054b8e3139202a5c3161c2d285d6a5bf4b740ad5283818a4a0c31f52dd8f421f0296dc791104d4b6637184eea4d749ac38752d7910e22b296ac53f25a71c3c968c88710bd4b3e8f980c4a59b088c83852cb90521f3a964c86d10b94b1e3c987cea58b160c2e951f5884e47d492f52a3832221c294fc0c30c7a4a0e3d288828a9f21d42a752798c36191a3eac6e30fa949ce04a80c4a4e3419c2be9074a4c71d9429f526188a6402a929d207011e02a4141523990fa18f290ec61d050948664098868a3df221c38951e38f6604b28e9c07f0199474638685770e1d0a061ae828082c300cc0b050278a524872143c1df050d12c625891d291730d7494148b7897a48623fcc0230ff122d63b5927091671d8c93148af836a478a451c2a1204d228629592a2913b0d7494f427786aa09da44dc2b124a5224e0ef927291170d3c930487f86e249e2433c7850c991f56295923883af075c3ea485b805e227213ac35504e90f461b983d090af07048f745418a52150217cc35305f108060ec820084e30d5413843cf86e60f3a17ac35305e909e61aa827884e70d5413941eb83ae07aa15fc1db057d208e1a791d086c70d3c1b14361869e0d821c0c371070110ce1ba843288630dd4218443786ea10da278c52b09e11006297840089db14ac27647cb90461f2a410c8231041204e4118812900f208c40347f590461fd23dcc8230f711e9641187a48323219c0c847c390ce1f0a41ec8671079205643388568f47219c3d147b790ce1eda000c81500011f6e40a87da8ffb20543fe479390b61e4a423c85b108d21f643f887c907721fc41d482f90fe20ba3f8c87f0fe11fa643f87e89097224c425482d912620b2443c8a31141214645188509017228c40547e791461f9a436c8af10d91e5e4578796909f22bc4274849915e212241cc8af1071202645788088fff22bc3ff487590ea221a419c88b10651fde44587f690d7226c435478b91361e2a420c89b10811cfe45a873e916322e439f48ad91621cfa438c8b70e7d21be459873e90db22b439f454f90da153a435c86b0a9d1f46438854e8f9f21bc2a741918f9e06423e6c7cd03211f2e3e881908f8f1f2c0c847978f8e0642000c79700011e4e3c980008f1f1e3c000478d8f1a00023c5c78b00010c761a8831c863f0d4418f44ef8a56)) (q (ReplayFast.packedGroup 6 0xafc3fe87d09af71db41b2406983ae383c7058d7b06b20d5c16e82df1bbe389406c802f0cae372c44487ab02020544034834a9b9715f4017835906ae19f4382834b02a204043658827070101a671286570afa00bc382867d1c522222022c1d900d201140004d7b85ba0b7c6ef845f1c49359e073810c89e3154c2b1869283af075c16882cf1c19075e0eb85810afe38720ebc1d705a613c46bd8d6705aa376a6b3c4f105a6075c6bd8daf28ca372c6b3803100d635fc6cec2191b7135ee6bf8d7b1b3a37ec72f82191ccd397e018947a9bf70b547734d9d9b3a1ac401894651afe37ec22f92251056209c3ed887503d619ec10c86551cbd37ee01894651afe37ec1c0882b0fb60b540f582191cd937ee22d84551d9a1b4476a4d9da8ca367422a845f05aa3b526d9c0311b6536766ce82d51cda094ca308e4c9b3b0d6c1ab83150062519410b92af1b3a0ed47634d7b806251946fd8df305aa38042298d7b2912085c6d9548986b60d5c18a547da5b610ca6bdc6db1bee0ee46bd547b83d61f64a36c82924494abe0f587d31082036c03586550a5a10ca035c06b03d53a6636d83149be306ac0cc80d089e30b4c0eb94651afe35bc74c8de7005a387403581eb069b0864729406b8caa115c06d83751afe07641a687d30fb21f5c42087ab10ea10cc21a922101fe19ec33e84bd0d2e044c371813703661d8435f88b7112e010c40a81910f1601ac2784db39c7e07aa0ebc2d31b66075c1d98df083af36cc0188d7f043a075ca3292af07663b1a957c7d9105211541c04e3f9c521f6271ec35906ba179ca3e4e1d85aa3aaa6d9c2cf1d0535fe6d994691c3a51b471f8e3d1c7e35fc12992af1c3a0ecc7294e3f9b6651a46bf8e3f04a6396271ec3a71c794fc6130825b1c654abe1bf8d7f1b6651ec95793f0a8f736cca348d7f04be096471953f19b6651a46bf8db504b65222957c3ef07c651eca444e1da91636cc7338d7f04a63872723c28f27e13876a348e469c2b0a441538c7e9aff38546bf822f1b6535fea458e1d1b6651b46bf4e15a91636cca3692af1c3a35fe70a83af1afd4abe9578db2a91336cca3494891ca639a471983ef04b236e2a44cdb328d2097c12994891b6a0fbc725548f8cc64a2aa46c58508ee0e1aa45cdb306b60d7411988449d630e8c1da8eb0a913094ca348e38a90f1b442e852af86b60d74106800306b60d74957820ea8d30d641ad835d049651a412454858226503ca41d21302515206159829f18ed51fe2c587230d2551f60398250a8f71d441ac875b06b60d74a3d855b0be208540068248a8f70d641ae826104b6092c719547986b20d742f7807d04a151de01281d6a6ff4dfc4025475899e352a35ac5730d6951ce2bf81eaa8e312f42678af695f72bec54584b7160d51be297809f03211ad632b86b4a8db0d6c1ae946b8b62013c10a54698ab6003410a4e2d8e4e05dc1a54e2990520e0235ac6b508ba19ea702c1510e0a0d2a6d9ce2d1c0a38a47168e0528c251746d954678cc61a4aa32c35906b638ae078866f059938a671482531c5547e601c91f8a8c7183413987f5116151861ac835d28b1517e01d8595070d38b616d8e2ca8bb0d641ae9370a8b7161c1c3545980e609223d4c02d01fe1ea40f5528f891e4a3aa2bc48f0b4a0e62a2ac65d01be10ca718c8750fad36ce71882651b65514e01c8386a8a3195c33d542f897a50baa27c3510dca21b2a26c7ff102d512e3b881c105664d0aa24c821116151162ae83972889511e0f081df0509511622184a88cdb1df42e786488cd319b433454438dca1c3aa20c1cf287f1e0c363543d8be61932a1dc19d09f9100604f84008f331e640f553cb8eca4f2a9c8c1bf00ba108c9c854398142028c00f5311a6220d92a1bc1350dca0c729cdc1c3083a4e6aa1ac1c30846150aa19c2890c421d148f3543184764dcaa17c1130d2e122aa16c801101950ae8438f59044a444aa14c80b1159509e045922ea84b507c403c80710d148d603981e124694fe621093f8a84706e409b9309a61214fa8e1c5f72385176e0dc85daa8430444268812ca83f044434c82f8a83b5074132826320e150767e082611f213fb6857914104be3fb2a0dd41b172212e45bf541b897613446aa5411899a132c25f8b78a7671b8c9d951dd899a50427f5d1dd1fd609941308fbe9fd744f412f8feaa83317dc3895417823612a2a0ac6e32655504e0df812ca823132c2598b82a81f1a5c35d40ef82224d72075c0ef01d606ba5c2cb99096a2e129aec76b037e133c9ae540d868a499aa05c785245950262e580e2a80f1b8c93d540586b205040d7540382820cca574cae9083210946994ae99616105c574539980ba4e62a00c4c325314ffe2fb93d4a74b093430f93a4a7fb105c69753fb811603329fcc4151a654c360e2881726194fde31380b108214fd612c8e08a7e741947d9825921a94f1608a93c4a65b08ec99653ef863e4fbc1b253f184761bbc09f930d063e4fbe4058818a7db01cc9f5c5e7049949169228274a7d3093403b8073019d1fa6689841519dd1f9611d82670fca1fa4921881d04ea1cbc1b253bb854602047c2526d8dde49b22edc1350dde0c7c9dd815a8bb317642a885daa47706d43d187c324754f9e04a81b5083a4f969bb91f301854f8e056820905114e569ca80c2a7c3070c29480c50f36) (q (ReplayFast.packedGroup 6 0xaf404e43cf8e8e1d5476d86dd1b4e375401f81ad0a6214d40cd8ecb019602e457d42bd857a369a1b8c7910f1d0af601f847108fa3b6c0918dfe83b31e3441983ce808b3bac022844f03b10116022802f006237fc1708e20808b3bac2be8381104e21d402286550cf63bac0228371057910d693b86be86e314c429a803f0d6219542be8381104a210406d8433097a38fa15ec72f1bfd011621a8eeb0afa0e044138875104a034c415803f1aea14d429385331da60df49268e7f008a37fc2368e04808b195c3d6857d06e2216c06c867d0cf606cc09b8de3057e0af4277811110a6216440088130f96507c0229372886b3bac2be8381086a3b4c77585350a660df49268e7f0cae209c43a882b0f5a15f401f85310b321c143e684611db619ec25e94748f9b14d4299837d249a39fc2988e050a4a37fc0a8885a8b333bac29a853306fa493473f86570cf910d6775857d070220944208655086a036c6ff8e2505a639fa258c0430f15076622f845303b237fa243c6d5252910b6a298dfe807f00fc76d842d089e11d4238846108e637fc7518ed31dd6036c242c02f0fbe4892217c00d011d10b601f8edb013b14c429a84dc807f00fc2168e01013a2d9401f842f0dc610b433985311aea1d640d685350a4e14dc24284871d764acc2158b7516c61d94386889f10da18541448b3a885f14c42998b87095a2dca216c03f09561d1c3aa8e670dba37fc25881d99c0a3b4a01fc4ab16ca14d429b848906ee11f423d846907da0fac1ef8dff1dd639347698dd51dca3b0c2168375085e121401480670bba15dc75d92b307260e547178599007e0764963442d8a6a14cc21686571da6493473f472f85ba3a32244cea308ff0ee46d3409d9c9e3b945b287590e8e14c429b809d08fe3b2c32384890e5e2da45b584ad0c663a3494c834516a51cbe2988415082e2e3a244c5310a6e2dd45b1841b16ed11fe7278b971d95027623f8dff1c9e3b945b28d750a62149c2998537089e147428f8b8d127a25045b78b93163a04dc0dc8b8508f611ac2398ea31da63b6c017887f01b612142448825013a1e5c3e6885d10762e5c201872f0a812e5e2988b930a6e2dbc3ac87470836191c5cb409d813202743c54b858a3a11fc6ff87470eaa3bac5c28e4b0db92e162988b930a6a2e147258eda88ff1d1c29885350eaa397c28e847508fe2e4c76d86dd1709397e7278b650a6638147698e5f171a10ac5bd4e5f9c0a3b4c25886891cd912c65b285310a6a14cc26f8edb0962397a736c74f0e8e0b743944e679dd62d943a385310eaa3b6c36e845d1cbf2de425a8b749c97113c23884611d463b4c017857d01b619547254e4d8a6214cc5c38b650e8e1d5476d86dd1c99393e72787271d19393e76583f1035a14c40cd853716de2e4c20e80cf1519393625a8b8a9c9703fc95a867c9c7f138c76d47df8fbe20aa71ec09f270d38de26e8eda9c6b2e042a04e2d813e18549224e019c023b4a70ec76f084e497c5c0d2e70c7d2d963ac87470c9e14dc29a8b650a622dfc5c0841b1d95382e9b3870c9c0b14d42998df69c03198c9434df781ce111a6f9c7650e2537be34b81130eda0d9440d87b3109622440968deb891a0ebc35f4de78e0205341994de58ece1b8c9b44de38cb61b9415f4ddb8a5219e445a92770d7536fe19f928c9b7b064c98f4afba8e22bea6ddc6db0bad36be12c8f389b57211c3fd4d9d867e093a6c5c59f057d32d627288310efa1d720a1c14309f920c627286a109b90f3e03385dd079d1fde17d82128fbf1eb407f454d886619ec24186b109c1139e3478728869b1ab4a0b41fb8fee1f7a0ebc7d9105200c42c0838080d701a4035834d03ae1604018844f1c7e38720ebc06900d6113c0eb854d1b7636bc273865701b235fc6ce81fa8a9b01a42a6835906ae38b22a6c54d28c238dc725454da8c24fc21a6c06b089e01a40eb8e6f1bce3a0c06c8d7f05be3aac32b834d03f501ae6de806b0a99167e06987d28a9b01a46df94611c7205dc1ac835706961c9c12d8ea483f700b42bf8cb503d501ae6de806903ae01ac6d7854d0b0200c46bf8e3f1b3a07aa0fcc1d903f207ec963454d88be139e16f8dda80d701ac2738de508be0b7c74044e780d6362c273845f01b2362c2c0803106e235fc0ec854d03d61f4c16f8dab00861e2c03683e71d8915366bf821905be39b2273cd7f05be380427382191bc5139e22c8df708a637cc2c080311afe07ac70287d30a9a16642cf88311bd6123c1c9839907ea003c22384e709e637bc03683d09c0b160401883711afe076432b81eb0fa621ac2ef83e71bdd37860db939e9b1751846f0845f05be3932035d46100d63784a308e3501b216040188d7f05be393432b8cb503d608647194cb586b20d5c3ec87d70f5621d40808e050cf901ae65a8d7f05be382c6c5821b1bca3a046b6858100620d741dc83a31cf239cc727826b17ee0c4403584e1091e39da65ace3d196a0b7c1298e6c996b03642c0803106e235fc0ec835906ba195c71f81eb196a07e40fd81f518da08fc12092c69c7b094c6f14cb586b20d6c1ae8cb50476317a71bc2531cd1389606f865d086936f60348dbd1c4a518471b4e259c4a096c7474e29a8de21c2712ce3d1c6e094c7284e1d9afe07ac10c8e509c170ecc73a4dfb8db617426efc821113101a60348e0c9b97) (ReplayFast.packedGroup 6 0x2d7465e8c7f0386108c02e92b30c4e3dcc3da8ced04c61e8499f53cf85420a3463f5249989e4f3c6145173a4922aac1469173157d492614882a317f645ce31383971cd940ce8b988a315550e6e313875b0eb20e6c924800d293918be819862ea963133c5b74e738c4e39ca913c6270eb61d6424b8e77001a02b4913503f8a3a1392819c6350c6640fa317d0350c5e40ca6dec1c7011636f2a57c69902224a8aa56c64b035d52ae0de84cd082a4f3aa54c76b037e133c2a1442f800610baa53c0cd07c61032a52c0610b823c72a51c165011d51162a9855128895286a27888ca93f1d6c3ac862725120034056949d809a489e3109227050539ce73b8393001a02b4739862106460a0aa4dc2fd0425525ea4b949b1e260e7c78a549b875a0ee48445379a4b64de478f5499838a4f3a857c4d307254276857909d1e3d525e78d908f07464262a4acf1724b2524e1d19096a923424c9c8d3911e3d5136a0f944d06c520be4178542a83b073c2a9855124aa507231bc7690c6d522e0118f12a28f073c36350c9a192451c8575489864601e4310548584260a0aa3dc323049d432631790c8a8db06f4a36547790420d8aa3ac073050551c60cb816d240e0a0aa37c38b091951b626793ce9b7b36f4a32c1a501915116920941d81a250660538628a82f0ebc1dd917ea7e340e491bd23710454f3e3b9938110454d7e37792c8a6730b6c3fd498d83664ce23fdc98d0ff64d7a21ac4cb086a150a3fdc7fb0b0a164c8424dbd8aa615443ad8dbd0192399c0528628a79b11cc272539f8daa13929ccc6990d7d451e31990a282f30b4c0bc47fb8ff642142c3914720f94b2e9659224a2e70a9c1518c28a28f3c4480cc3b521011fee2c485950aa60b8413182571fa645cc8aa901921d238941688317228e195c06c87faa72f050419842bd857a1afa31bc6990c6e1afc448887aa7230ed48525387814a0a0a9afc98d26bd4e16431887d0c6d4de61dc90ac8ff70afca3687faa6bf45c42c49086a2b30aa41498c80a28b31541548c2aa19318d485250c584fa18a280bc0a5131f071c068498da6be26340f7898e9ffb0fb483e498da6be4de44c6898f931e0fb49b3498f876641f24c6c74d0e8a164c39482e10b2a154c1318257270a26341108f9b05a23ff24c6c25704c6165431a898f131a315c2fa901721870ecc7e4501785c2164c2ca85530ae20b447fe859d076645648729017228a389432b80d9062e372a7fecffd218a432485a90c3244a389432b80d9104a0c5c06982bea70b16549a5937d876643929bcd379210d4dee8eb83f2a6f316541d99156a6d3189c73b509d875e42729b3cf8704c6421a9a5c5530aa24d2a9afd0810b2a454c1dd8f54a69709f4108800d0499139e3a6874509cd4d268b4825721cd393e1558aa08cbb1094727437586ea19729a2c4bd29091f9614787e4a687105c9cb533d853e4df298fc2ab2709031e0dd80c6a62b07049a14ebb899a3aea6f7c4b91bdd376e3b08ddaa5ef13349c84feda83a3fb2963c76328314ad63b293cca56706ec9cc52af8ee24cf294ac1c126894a3e211935e9dcb0a447724e7f8b4239fa424c4b510914a1e01681eaa4ef00ac1c0524d86aa51ba922c1c126f1486e20b92f6a3eb070c9a548b58a5222d2459c2931165119e233928ea35706dc9bd517d83724dda44ec6ff11393bae186834a9dcf094c8734ee5851a236a76dc14106693b56004800b25353b4e35693ce9d9b16842d1875c9bb713046ed4ecb8d320bda763c07300de480a762c54127a2100a761cec3084610646934ec395fa10545714ebb80c2504a755c7530e9a19c494d4ea38abe155c2e84e8d9d1a0ed41d4917a9d1b3d9c1ce8f5e9d03003c08b94449cf339e47408419084a34b2740ce7915ca105c5824e7f8bc2160c2b74e798846108420a8ae69cef16a41cb4e738eb61d4c29a8119094e39be02481ae9cdb39dc7368e73075e39ba736ce771cda3d741d38f609cef39e47398e771cdd39e67368f5a9cef39cc1e091769cdf39bc8c64e73876a39ca73ac59d040139ce1dd83a3235539be1e083a922f939b67368f7107423d92736c3b3073a3da2733c537014e06ba497c1bd025124b6496892f0add375625a8dd49493292425b8a689cbf07140de8b909aab14a42968d549c9f182c04a881f103a1e8c41e887d26920312726c61f0add392e3a691fe9c7f17dc3b1863c9c6f0aa498a4e31812a107c30584029c5f19943494e2580e6093a710c7750db938160e780ce9c0304dc6f14dff837205626f1c1b902b537563b5940e9b4f21a4410836690931dac0df8849285d35d64208432972f0ac40624b85805a486c0f54b6f8ed6508a5b2cd211a8210745784b1d82f21ca42924afb872a25060018386927b05c49da485b88ae19ea415cc4f082a30d23efce3103d51f3629a853707251eb611494768f1f01cc126478d835a066c068472f838647d232ec0df0cba372a2ccce9f077a3a5a244c0df057d11fe23f803e85d30ba41738728890f179c127447f87760ecc6cd447d8f7222c2216c5310a6a138a04ec58d070d01162f38606807f011401f809d1db614c429a868d09c50f3e35b82bd912221ba04ec489057a00fe022809d1d461644216803f079e3b6c0918da6879f121c022409d8a6214d423f8e36808b027402283ed1d4502760228ea3079e)))) (q (q (ReplayFast.packedGroup 6 0x5f68f980c0819f0a1c6c580cf02f9538e19b824aa9c31ffc17c40cf839a033aa22c1b7111505f66c5863102fa5112a6ec8511031511631893cf04c2362c14386310c4e029412f94451c0a20ac7f3544584be0aa43138c1f082e3f9a6c5cd8b050e4d2e0e69444a2ff44042c390f29b170a1ca0e8d8aa29f04dc9de93d4a06b40d47bb8f6b073e3d8a81ad03522fe0eb48cd503587460ee48db4f2b80fe022c28b8ba10a0214446168c2518421d8c9ea88a90f86057407d8b229b1718c412982611b1608641128f3926963caa6c5c631279e5374a708d8b165a313c9e78627186a52ac6144d8b8c4e094c13082a9054a526c5d085530ae22c8c7b990fd004a38941908317229e0b7416f9035238a07ac07b86571b1553869e7862704a60984875934b218e0864a70882b22d153868b4949b8552526aa6ec08b050d4efe36d85d8a46f10548be415d82ba05ec0af4f9da77e056a6ebd23722f90a1e31882871bae05f610c82611f5e097c9a58f9c825f1b0444b87b7025704bc0be812aa4b7060c0ac4fc786864ada6ebd4db29ba228c31387fb0c120c3c1818337068a0b3c6eb8c351756315c62a8c091832094c297876126e60d4c34c94289baf182492d826104a63ebc12f82ab298a37646eb934b1f8e2abc54f8a9d0ed23e74178937328531b94a1454df826a1b94a5754dda9b60d0c3fd54db84c2097c7ea4287850e18c2a42d17d25a24b1a143c8a30ff615443a6874506060a1c00180050426521416f82d506da064c0cb83310c4152163fd830311460a1c01b830f03ca17642cb525b854a0aac54742878aa61544143834324b6023c00680a929090a1e3ad874506da4adc0cb9207011e0a0c0068286a9b315449b485530aa218a4a6bc397015a0a0a9b4d4b3009e4da29c8c4e52722138aa6ac2a905562b4aa69c2a905562b72a66c76d25e1531655682ab18a9528e15582a51549385670a82a905560a4c55a549b983e106c61354199a222f4c5b78d0aa28b012c1094b71897213145b84f93a28a0a841528d169f070aa415285f718590ad67c18f9283f739d40fd82b4819f154c2a8922f2832033a978c1bd25e1525618884e4a8e30e0c2cb533980e2528a92dce250672481a913cb0b054e345a819d09304c63e22727cb2d187e130c62748a3a44e0aac14982a515351fee81988a30552393a3dad0a504c63e32318d3390f6a526c31885870aa603343c794c5293e496c1da825720a918c6a4d87fb267218c43da54499a2e32f468892598d323fde3b584348e0f10f400f4631a4b208cc9c380a50c4e17342c38553283a033492080d11c4a06c40ca8321067e0b7418286310e0e20d641a8ff7077e0ec47894ff7a1160ee478b48359e3642841da908e8e0f50742c385850ae2182425584e509c6113c241925b28e2123c7fb883528fa34b46888d6519a2358c297834f11161d9c3838699289151f620a93f119d93fde853908b1e2e41e47fb909f004e0e0406c865728f951c63a9939188c212a2318c5b30552496c31986310bee411c83c8cc11a3634541788434a4b74e4492d53cfa79e0aa414982a517e549662ec86db0aa6033492c878f298a5334a4f5259a83a189c052924101a206c492c9471292a534c1508d11099a2d72a69cc4f099a2cb2a4ad04929295346a4e8b951a8e130c6b154cf875e3e2aa66c3bf2159532e0278305042952de0a68334a9371ed499c949b0ff54f3e9e78c29051e2feaa59c04f04213c2e78582211e39526e06682df07da165aa4ac82b249151c62a9941d292a20ac150937999da105468850978096526a3dad3390ff61ed484b439b8c4e52cc1cd51f78e9a1d643a287530c960a02824cf1b043e41223dad4cb0f6a52dc119830d0b0e16cc2a88e150c4e4de4a4b826325120e6c001947124123fac1dc91f6a96f161ca6587b50aa240cc91383690bb2525c18591eb0735425e3fd9339212e0c3499c87fb212e08dca658e150c4e52da84bc7b5299640cc1b490330a96489c3138e79212d42b6856825720b5532e3da9259a19249643199378a4b342848648f17214a0ee42c39258a9931db41828ac929822a22a63cddf06c5529634c92152565417e18794a516153e4e82f82551f2552d6852949f04c638947c65475815251d2574cc3f05462bc23dac7b5296a2ba2a62cf1f2973095c78648358b0a20d41da8f2095d31ed41868ae89f07098c12b8f82a92b4294a4f826304fa1e3c7c64ae98f6a0da4a4a92270c4e425ca5c8aab061e2ba4a52d4a5151152e615184191869425e2a88f172146527c1d7934b0736425aa26c76d037a5132a4fd0a504ae41623dad4951c2a40cca5c858720663854a5c82330db616cc31384ab060a1ed42a3949f29262ba4a5d8adb15922a24a61c76d29831a64a5fc1bd297b52f41b154939e2e524c84554bd9bbe1afaa5dc2a7083233b2a5cc627046e52de102827d1cee427684e825720ba41641e08f0ca92b525486494b58db60c342ec5495a192161c152829305560aa45508ab50466189c5688417214a098ca4a8f8d293e52ce944800328e15276a4e8b8f09822ddaa4ec4cf09923502a44c6991bb54cfe0cf94890505489e9138aab051a2afa913c29105462fea739c04d092e0e6270ace1515b60a3c55f439b9ce6489c1cd47b58f6a2c1456d8a8929560a3c5738627157d1ed615382911a22) (ReplayFast.packedGroup 6 0xa9c1488bf29d8b033c30e830f23e63b141468a7d158201842e080cf0c3a0c3c56093ab1522186c55b85530c0254345619511082a038c55e858924de144490482dd15721e3c07d8efaaa234eac548935d157a49bc7b982db04c23c5a9aec761036645f49ae843510be060c39a86f32656098c6f14ec5a3e629ec067861b1546187454d830f155a4eac54785530c121804a86934b2a262aa420a8ec501de5442a89d3ab151e49bc28882db05ba0b7c19b8aa504963fee07d86791ff53b163b0809f09a206cc8be88611d8a22441d793992a230c0c54e51f3819e4eac30d861d05220a8c58f8bf5173606ec02e8419012a0204060879f0f422244431861d061e2ff49d58b9b0c0254349a5917d0ec22fe428880e317ee16cc8f950efa1f60eec877550f82360c02a86c34509cd542e30080cea7570d0c9c5534b97fe0a445574fd983661d8426793ab1be518c69a58c4e819f3f6406786312a0e4904186950996820a34596550795120a8c1868b2caa0b0c34a805503854a0a4c58f5501854a0aac53d54ff8842132c31b5475a8ea1882a7ecc5705462c32a62c1110f662244a62812ca9b306fc3b584cf0a86218444882a3159203bca62c22b273150ce02d80eea6970a8c582520d85562a8a8b9c2a529893c163b58c549df73c0c1298f04819f18c418686311df649bc0e8934b1fb2033c2c785830e8a182445186270d8e1814255830f066e11f482fcc5505462c2a23ec30320be0a8c61a8c5718123064297876106a64acc34c86e508f9417e1818aab15922c3482f85c10ec208649064efb8c620c349a58fd90c62033c2c6858f0b06154445186271cf2526c55591731cda422c02e8003001a02b4a6c936904be50cc9038efaa9f709547c44fd98c62033c2f987450c1253ec9a588a30c4e53f47ec81d10d8e12ac15282ab15462a7420b8637061e2ab231bc5bb0c6d3f669a594fb1146189c31880cf0b1a163c2c185511cf239b484594d926d20e5c13f8003001a50cc903825f1df63f941dd8fd8a9fb0c0c318534ba69618c2a24c421289153ee1868630a9f32d741538a88a9eb13442638d46a9e713342688d62a8e31ecca0ec8610a7d48ae089848d245604b2669c41b037e4e1208bc11708951e661f88e0487371e641cd4631a8e21feca0e8630891b1344089848c8c6353cc669863128e20a846278627186a52ac59654f3a8e21feca0e8cd328e230a4318862719da033c68884150b06163ca4dd4f50456089c78b4dbd82223b2a497c0fb125d334e15494710ff650741529471184e18c4313949b183e1fec06785830b1615443a286090ea653cc6de86dd174212ac0dc8cd329920e241c9886110ba13543d9883918422c8c20180fb031204a2a7bc1b925f553d685182251ee1334e66980cea9e751c43fd86310c4e033c2f986091b7a0a947c9949b184e2e842dd84cb03724e12a76cac9054e32f297fc77325fe208aa75c76b26fd2d2e5a58cbc891b0e2c34b848c99a716342c18e6c9697334c5a5946d19a15386443888ea6ff06fc9bf54c98ede150a979c111025140260d992f302513fee80482531ff5153e2a7867ca89316eca2454a7a9c21eba9bfd41f099e4dfaa38c0cf0b061634318858f046e08143138e771cd946ee2dd84d1299118c69e786311c2945fe1dd83af2111422e78b908b0776428a3ccc293055251c4a758c7c8c63154c2a88629019e163c2c194a68b9b0c340d8c1b107370a4c1548b3683632d741478b40819f033c18681b080c71e6403141b1819e18c40f2839b237653b48bf82370b9a189c0d8941d16ba2dac5c78b9529e3132ca4cc415293106c6a76839b0c62033c8dd917f03ca08dc2e685b304c202941548609283a03445ad8b5f03621084a24c4cb270945fe130825322fd46ee067830d29da18c4067839b04c2094c8dd81e5289245fc11b54498b9a16cca0e80a501a206c4a248d111ac613443b683631036224435f947d8d320c146685449814a03440d88627099a51f4a4c8305289153b61cd863104a60984a76517f84fa45faa76c55322fe53a63c780cca377033c18880cf061a53b415482930c620984067839b29e20aa4149863104a609841cd80cf03ca46eca7454f1a9e21344a0e8d12a9e353a431394f10b661824182941d1a2618dc65d54f1a83a53be20b8ceaa9db033c1888631019e53b4186826129d651c4129826103ca46eaa76c63104c216cca75c1bf0c1210842669384a9d3507463e547185520a4c2dd8c80a70b1dbc9c285428f8f1f1c09446918d2251c2a73c0ed035d47be8f78818a9cb1a640889216a9970f0487454a7846e1544a6580a7294e39b2a6dc4cf0ed6484e09692130d750e6e318839b0aa653943138faf1c2a538ca6d54e58c62033c1cd81e50aa6154431482611f5e097c13e82370b0e3f7c7f383b524113eb67788fa7075e3eb2a64c769241952ee01881eaa3e7131433c86c08737033c186839aa2ff3ce487e83c1076a45fa8ddc23704fa43f431a9100a33f3de48cf83a32375362e6c58f728737033c31891f304a609840f28e150c4e0e6ca5d8adb1512539411b85b30b9a489c26894c8a9cb08cc13e910107823ce28f9ce150c62094c13080cf03ca0aa4155862715a2105c1cd51ad8d7e1a641828ac6873715447b9916921fa09f411b85870736362e8c783a323590a1e0e184cb0a86)) (q (ReplayFast.packedGroup 6 0xa34560412597fa0a4455640998132033c762950b024a187407185cb281a54ea04cc0cf2a16049404c861d168a0a34a048b30985b105425f81b9254904960678c2d0bfe50240924117894e045c2504f9d80ee0932092cc2d0a2e033c092861d185a17fc2a98401099a3e742e48589207e40227cec0cf185a17fc0714c2d824a0264067861d1822172ca8580e298233044147828d1859304664182a117fd0496762940d019e18747628099024a3e74a2084ab24ba154ca8580e30b961624288828d18864eac1818337175e30341258c1d01f6044415a813518213e7606795331d8a50347ce426ba19e09ac87c4f9d824a0264067861b1f3a53841468c53082a30e2804cc6b0f1e3faa7cec0cf0c02038c2e585b3013204941468c5318b206fc3b584350d320c0c6064ebba37e462c1d091a8936313f40ce84a8824b26c428880cf1d8a26c4a2084ab0c3a04942c4864324ba02642a9940d192e4eac18183370a022f0c633824b194a03ec09b8111056a304603f90089363033c09285890b92190c76280990c3618744d88ebb0a3a304275dc0cf0c3a186c7628099024a190c2e485891362147475d4ba984c22ea275dc0cf0c3a04942e585c9013232c45ff8cab00c203bc1818c66936326c4a068c1098d743fc8564c119916105465549b189ca50344d891c104c242824d8c4cd195520360888eba825f06fc08891f281333b14067861d0aa60264a2084ab025e203414681250b66161432185c90b96162459787130cf21444593480d825e033c30e89b1025e033c30d861d167214bc7628099288212ac304925d024a16cc2e48b430ec20c0c19b8b33238a2cd2389cc110e2504be0678ec50132510430e8553101a04942d985850c8617242e585892a6e04bc146828f18d614446104c6b8ec219e428c8501174230940d980fb18bb1b8c09b8c178e1a300e99a8158825f54dc255812f0a222c92097c7610cf204bc6018c1184c254fa097cbf300c204bc07d85191769301e08986971c513016640867918ed300e3b081bd23de222a592cc7705422fda406c0cf2a66033c762809928824974255861b0c3a154c30481250b66190c2e58589101a2c92600c51119292c969d58303066e092c15a807f18020d541468c37175a302c60d852f013e2c922b8d431026a15c2600cbfd18ca2f046388061022206cc09a8f9c901b0b7c255880d051a1d8428c85110a02300c130826304ae300433c8c2f18762e9418183370a5e04dc0d98c051826056c34c944f0f75300e3b087130cf230bc61d8303066e14bc9ea8c051826546c44f480d85be12ac4064ba9a1fa094c852480d8ec2146428885011752098412b8c010cf22fdc5dc8303066e06cc62f8c6d298a20349b94c01a0c23e525d4c7610e2619e45fb8bb9191e0c0c0d993d518be531445247138ec21c4c3604b25836604d408887c9a86215c640587c88133033c30e80990ae226c6a70953a8ae3033ca708099019e18742b8881396560a3459f4571819e3b1492e80990c3618742a981250c861624409828d164a10549d58337161e15c45904813967210549d5833716222cd42b8d4b503721b94130932a824b54440674099819e54cc04c80cf0c3a0494a70840188020a34a9c440198fa0a845fc41258132033ca7080cf0c361874a9b8125051a0a3c60f828f051a06fc3b285530c02038c2c285870b12105463595150cf2217442f8c211072221c20083c707e61e3c283949f184a09849ea41258c36187430080e30b6616142c495350542018463a841518d64d7433c8bb50a3e31da04cc0cf2a663b14067925d0c3618246008099051a538407cc35518663144297876127560c0c19b8ba9180e537c60b4099a4ba186c30e85710c1232a464389b10ec214bc9d58303061a0cdc5de8c6117f231bc0d9813506a6044434c86e5289e21bc43888b10f5e20040c88813283e3b2c04c9373043e0aec15c8241024a03e40fc4c0198ba0a3476280cf29c21d94294925d0c36182430080e30b6630042668415186e0c0c19b8c031822471634c94a1273130060df8765099a150c42e880918024eac19b8bad2862306a600c1bf0eca13342a1885d1012218444880e30b664e649d58303066e2e74a188c0098d7471413090a698bb06fc3b285291d8a033c92e861b0c3a182430080e30b961334aa0841519122fd4181833718ba54c46355541819e1874762925d0c02038c2c48553066e092ca5a825304c243f2a98c3532a6154fe7ca825720c31e3c830553d967e0a3c5ad553baa760a841468b36aa772c7c1478b22aa730a3c6135537aa6e0a841468c80aa6f2ff41478c2aaa6b2fcc5fa94ab17f143fe129826121fd54ce2e495109e53089c10c8f288dc31b840ff8dcaa1a3036c5c250a388c612a2110c2212146086486855318d3254be372952da98a21baa6fc09f0366537aa95c135295d08861138221208d54a609a8111204d412e115821f044a412a7d7c2531e710ad67d782b4aa4f06fc6ed86790e6a4ad2a92cad92a470a3c55e552194fa0a3c540551f81f60572762cec5019e53862e59510a45701749154713a9c21c4aa8ed4830d75546e34c944eaa33057499a8712aa2f1e8c4085515899e1dac2a155118c02038a952d2a50a7947ce95e853c9d8b033c30e8ec51df73bec8f982a1051a2ad28f9cefb15360a3c5504efb8546) (q (ReplayFast.packedGroup 6 0x344c67b84c90132189c675861d2a7e13942dd8417237d18dea4186be8c5f0aa423e81fb013218bc28c861d2a9a34542fb851f1a26187467b84c91a2654fc27285bb239518be15482a508fa07ec04c8b4723de18bc28886270e9a1d4c6898a07184e33ac68a8769250214bc2fb8685060a32ec31b86e50dc6335cab88d088c6f1a641a9860910da227c387462f968e029404c861d2a9a0aa423e81fb0dc218dc5ea862f19f518de04c81fb08fa0aa45a386e1014a1874aa6863717ae33f4317c0fb2a7e553c3174637813207ec23e82a505522d1c37080a50c3a55342fb8d331e5654fc31b86790b760b7c8e746378c4e182467384d1082e0c1431b8cb69e5717dc7958e049a67026430e954d0bee1874a9f85bb22e11b866898bd11a2a33dc0d984c901f619e496388a50dc222a25a3c2ab055211f40fd94d315b22b7c5498b470a2253525a3c1b301f619e496388a90f86056409b86318a022b5a23ed24108fa1874a83950508fb187423e9241061a417a23ed2410c6249bc04c861d2a7e2d1c31386090a2253d41a2833705b60c3423e4631968e07ec920863096971d845a546318c3a0c343184cc584c2097c7c04b47a4822d1a5a5c1b3099203ec33c9560968f187415582a503f6189c3048303168e49bc1868345241a2a74a5184d1082e17dc31b4b4785560a9453fc30d15511b06297944e8a4306cc9a841fb8c3a07ec29086c1172a29e61548b5e8d8314840fd861d0c4e1b045b594f116b91b0629081fb01320a941548421164624944919281060a2d1c34c85bb0ed61824a7f84350be617dc0dc8b612a8e2c4a290d24103f618742908b9505562a2a290c61d03f6541c3b586270c3a14e473c81fb0c120aaca8083090b7629fc34c94ff086a17dc0dc8a7883f7187431381fb0a4234cc5a594ab1a2d148630e81fb01320aa42908b4b141a55bca6992810c3a189c9fc876f060a32fc08880a50e9a1d4c4c78bd50d824cd468d851d19f52d2e0fd830d0a43187482f92411f2507ee30e86270a423e0c7f28b4b042e43240fd841519da331408884cf0ed653041e092f083f7187413480b50a7207ea864c30516973f947c18521099e06fc04c861d2a7e14e431392490a7220ac20a82a119d907ee5a581bf2a2a218444884cf0ed603bc9bf939900aa52840fd4f8381323f947c181bf0842545443088910552133c3b5861d2a7e14e430483050b7651249cc91bf0bee139428e8cc09f0706fc21084cf0c3a54fc29c86090b7651247c1851d09ca46fa7f2d2410a43133c0df80990c3a54fc29c86271cf2545443087b329b21fec290830529da4acca368ada8a4314e430482a9055616eca2491bf0be617dc130826304ae139456f90c91fca43ec2909577806a481aa6cc30d0c3a06fc31385391cf25454abb88610f66133c18194d915564acc60455778c4e187429c8e79037e0264a9f830d05560a9430485bb289217dc557834522cd551e3419546aaeb095c82951d9a3b24a12924c099019a491ca4d9248a90b1d343a283f10e511b062fb8111037e1dbc8be9485266a50544308673265633ec68688010e6a10fc36082f6a00f09841299006a72f0cf49cb5573a66a060c5465397858e4e5a65cc74d0ea632dc65c8cb32ae310fc1638670a54f1a0c3384a8d81f64a9a53cca8d24d229e2ab7ca0f055229c2ab6d56d120e0a9c504556d85520aac47854fda9fa282c1538908a9fb0aa415588f2a7bf4f7c50582a113214f7e15282a912f945ce0f081df03c64f7a82fd17320bd528ea7e82a505562aba574d4a315d155ae2159028a08f1364a204f259e4a089482353d1882a0e2c9e88542aad316842ea53d1a7a24d52ab3c011072d55960e1841d0a853c9e1128f26aac706dc4458ddf281d551634c87610cf2551296bc52f0dca1a6496b870caab70d0c9374deb82261a5c26881bd0eda222c978881b109622446f5525b867e496a3ffc1b30ffe0d8a92dc6170e9a0b1caad4ecb81f606f444587ff9036207c370c7b30f86496a099c69902220d543b081b30ffe1e5c436941f1d9604cc370556182221a64a8e555f832a1292aaec141067a0ccaaadc333065e05241265559834a0342a0ed4c52839555e15b94deaaab10ec25255538e8a0cdc199955183260db2199c6170e9a0cc419981e3058e093400c929aaa9f073c07080331c09376e0df8ddaa08319e407d9040aa9b1784303554b8bd21e3aaa4c1b30a7e218442f87b30de6496e92d8128aa8f1d343a283490e515516a2786e5113e1c32428c8511159550ea1c81aeaa8350dc09a93d2aa7f16842e850418c5617642dd9040aa73027c90d4e4d8c463932a9ac4e5243d54ce31588a32a630c3470a5511882a5452915c4bd037648aaa4fc4d3293d542e1638330a81f1d8433c86ba81c31d6c3ac80e10219045644881150ce6503aa70c4d5293d537e3a6875308761a1433854b58b764e62a50c1bd28ee21a2a4fc43b278b12942508119072d4d761be837909411cb603f83f2822b1a6c08a874d0ea6212c400872ca66b130c0df80fb257a45b2952c04d0601426e84d83a3212147ce11290aaa3df07840ef9386a1ff47c4253472d89164f1421486c1856e19c235ec6c10e5a1af2602cc0519052c96592828d051e30825d4cba9293d433ea92829118f942b620a8c74a0c3105460f4ec58d322b1a092c1250546) (ReplayFast.packedGroup 6 0x4f2c372955d15951ace70a87610c362b442978efb0c12142456b86e3279614fc430885d112221b435991ac91c7133c0df8761051e0a4429f885f0de6221c5f88ad70a0e2b4c07d867902ba098c6f9448d9c2a237404c897911c62ad44708ac3253606f4445881b10962a3c55e85191522123455c8a9d89923b2a246ce150c362adc30c8753293e123455d49799c2a237404c82a7190626844d18761253625e463e8519176a020454e85f30a22320c6028c7701f6546254ec519176a186c63a8095037618643a980e30b66106402e84d101821e7c3ce882d0de64bbc63c949f2a3e31da4bcc8dd0c12385430d82a718ea320c3b084cf2aca217442f86f3013214bc77d8979176a5574634944f0d320c1462d497983760204a11815f18f603ec2838c7691b307ec04c88d91c2a186c46e8979153a0a9c63a89a113464a6c28b90cf0ed6133cab2885f0de6496c6348523176a0204a7b4a9d92f207ec46c88dd156a145ca928a8f899e4fc24bcc1fb11b22374148828f12f2145c56c4a7f801a0e5a4bcc099051e0a444788e1511e64a6c92d8acb12f2148c5494979826a2a3428e8ad291bb237456082a719012376148828f15b923660fd86e9024b0c3409246e98a2e196a360c30d03f6196c23e86170d820a44146951326951b0632d8519061a13440fd847d0c360c0c04c8609168e554c0d98ab306a233b43b086e50dd21a643608a9b156e5314297886e8d830a8c9598bf50d821eba374cab105462fba32dc0f9281a266c148828d14fe196c07c899b03f649a4148828d12f20c0c267876b037e14a430d870505220a3404c86090c5e554c1868aa311b2237454e8a9f047604d413cc11104f1196e07c81fb281a11f22a7c52926be45b213cc69906aa027c92687f3112e21c413c93990d761ba437681ff0ae6153a07cc99b051a182432d8a8f0c362abc92e830d01f2314a557c291051a29fa547c65b13360a341cd830d189d196e4cd8291051a0d541cd81fb01321d143048529037e1dac267865b1f8e23a4aa98a8f24ba0c0c18682cf173a2ebc4a28947173e1a64a44929b0dca21bc5d294df022a2e9a547c7451f8e25e61868a8e91d33f1c1868baa8cb7133c3b581bf13360a341aa839b03f602643a286090cb607341b68303061a0b7c16783370c5e23a430d8979132e265461c8c0d18864a6c755809f022210fc5fc8c4c92f31dac146853f10ba217c404888728622fc4609897712f2305494d88ed887e3aaa474c76b0a520d5462b8c0918321a64a1494308cb711f404c95530c360a4414686090606196c1868aae8cb7133c3b581bf0a520d5429f886110ba20044488809286223a44768ac5159a1a646de809f10da1aec32d867702652fe609b902697e31dac5b78bb384c64f524cdc1fb133649a4a06830d168e2fe4317851d17352ace5f882a315652e6e55c82a317ed267e7f882571ff1266e1cd81fb01321824681899b133e4eacaa98303061a2ec45e18bbd17362ecc1a986990ec214a40df84cf2a5d2ffe0459464933f1d140e6836d06862efa4cdc7451a0607341b6839b03f602643048c630c360c0caa9830d05be0b3c4cd89af136632ac6438c6118de4a6c75587610a5e0d4c34c8b4b0dca10a4648886f29be212ca178c9a933706cc3b584cf0c5e266c6338bff298a21848b6499b899e1dac0d986090a7e218442e884b109e34cc4cd8f2b12e253144cc499b8ed614a44cf951b13353cae94d8eab29be10a421f942f27663262699cbf7298a317a631c1b3194e1dac267853f06060c344308c63298a2fea681c39b03f61d146818d3327560c345a34d339f8e2efa681c303013218240d9847d0c36554c6818abd1956321c6308c6f0ec21b94297809506a654aa681c30d099e1dac0d98d03153650745584d0385462fd45f78bf1012a0d4ca944bf9957a0a8c5fc4ced97fe0a8c5614b4795220a8c5cd4b05994e324c317c76b2ae50e6e1cd851703f618bc14982a9160a2ed4291839a960b0aa414981fb0c5e32043b48c7d2ae631dc28e839a8c5f0e6c0fd940d2a650e6e0fd8293054a0e6c5fe830d22b10e6e317829303f60aa41cd8c830a2214642808c77180a2ed463d81b301f6501c09b8c028dc317a4125462f873649bc0fd85110a320b7c16e830d05260a945fb8bff20822e6a1cdc1fb05260aa43178c830bee0e6a317c293054a18bc1868bf88c5f0c340df8293054a18245ff85f7289111f618688a283f718740fd847d0c5e1b845ae8b8f054e495454446e18c5e11f40fd861d0c4e02641548b5f16b654fc28b8b53082e16ecaa691c316c118be37085170dc218bc23e81fb0c3a344428e861d1ac63504a79876d0ffe148c5f647ff81f61ffa573cd11054e2c12370c6e124aa2b9a57cc51917552b9e37080990c3a18bc23e86250c4e1d4c91387fb29fa55b49408b47054e06f45738b0d1116206c425889109a2123457c949f15e2503c34c830529d92d1e3a9861d08fa18bc91380992ada53f494086e10c4a189c6768adb168e527c9158d02968f1b8428c861d0c5e11f467c8d190ff6489c5e98305169632f2370c62f08fa07ec30e80991ac635946888761054206f46278363103622443708801109618745328a672502189c6968d63091a354c1828cd10d320444aab82f68dc33504a4e947d281d18be31785170c5e147415481fb08fa))))) (q (q (q (ReplayFast.packedGroup 6 0x23b45e742c38d2e1a645e68bc50586537a13cc1330a22196a099c0f9087e0a341aa81250266196c28c8279061a2eba13cd25d0c36182413c44b781c616cc38942798ec20cdc1868303174a2e7c5d18b9d0cf24b5a099c0f9087e0a3c092813317ae14640e38cfd0992186c67886090ea63454272876b037e4f4420a8d072a2a217441c935507122ffc253413381f210fc147828d024a07ec04c8133039e185c9f4944106aa146425587610c361d343048bcb17922e844a989550cf214bc94d8305178a1a6435d888d10da513c3718bc704f22f3a0afc4cf099233da099c12501f210fc147813327f61492099c50d1796549c5e840f981f2144409280f9288212ac0e781fb0c2e4fa421f813324ba0b740af828d066e0c3418182db1886307460680fb047604447f8825f1319057e92e82df03660a343b0815f066e0c3416d8ffb182504ce09280f9288212ac0d9861b087e0a3c1aa81fb026630446788cfd0a5e027c07d83051982044409487af0f2e04dc2808d0e84f30b1ca5b4133887e0a3c0fd81b3024a03e43b0815f039e185c9f4828d0a0204cc13c812501f2073c0fd861727d2054421f828f01323b54349929b03ba006c4fb810d1ff509e63b081b3140627e407d867918b904ce5498cd5169604ca0afd431026a1234408826325f104ce6078305196503e604c81fb087e0a3c07c861b02be04cc6758a05140e100494d809f0a5e34540d9835504f2335ca18813510220c140c88111197509e6297876103660d543048507058e3424a6f81370dc6301c6804133813207ec21f828f0c3604cc50b8a13182233c494d809f14222854267876b0a52113c0d983550c1212dc66e823b026a0c1413c8cc0896f141c1638d0f29be2fe40898d068267133c3b5852903660a3c14680990e9a238c29f886110ba217c4438bf1096e09b4099929a84db07840f18a01296e275a099c44f0d0a04cc65c83050a0e3092099c653112220043048699273236f4a0f81150d7615cc0ed82b704da04cca6f89fc896f141c501415f824a03e40d9843f051e07ec04c815f1a2a28145038cf70ec219e494d80fb18ba34245a5934519763404220953482bf06cc30b828f01321d343b584cf02be27dc4fc8cfd2536238c66a853f10be221c5f882c719ea0534a74833482bf133c3b581b301f645b442f86f323a6057a21fc43f03f60e6c25b8bbf195a1464653854f0a4632ba2a7d5270a3e324a25bc54f087e0e6c0fd84b70a3a32ba2a7c43f073607ec25b8caf0a2e0e6c0fd843f160a32b225bc54f087e0e6c0fd84b70a22324a2a7c39b03f610fc656899b194e2a3c63f44b7873607ec21f8cad0ec206cc54e80fb0cf231fc62e865b0a02328221fc7ff087e5034092443f91b204943ff81fb013232c431889bb13724a6c92e81cd0c361d343a98a9f192a300465487650d0a0b3c25b8671087e328a25bc9bb13724a6c304955306060b3c6388c6529be0d4464e84b70d36153a54fc1b3137226ec07d8a9f19521404651813702b21eec42792eb193a03340688e81011250e254fc0fb0eca130caa448d98ffe196c28b81250ffe196ca2084ab03f6144428c850111b22f0c5dc8bbb0ec219e4371870d114a2244a07869906062ec246cc1250ffe196c92e851105ba1404a2084ab05be07340fd861727d20264aa982db059e2abc46c8a9f1352269c94d4a9f81322a7c7fd8429137e26f47554aaf8366186c04c874d0c121d4caa9830d06060b6c16788d90ce20d442148a9f192e32145fb8c5f0ec21b9429786992a592a7e09a81b301f63fec0ac8ca50f761bbc42784ee91b331cc7fd8c6c8fff07ec46c87ff1902186c6448517295632a23ffc8d90c3607ec28b87ff155e2a7c29194ab176d2a7e2918bb48fff236428b81fb153e31f43b6851d09a21ffc6484a9f899e4fc428e8c770132268c4d0929b151a04d492d8c6891b3186c09281fb11b232246408a9f1782146428f8ca92822526254fccb11902186c64494ab1952510428884ab1d9632524bcc19528c9236646c81fb12f21464288850117862ed45dc8bbb0ec206f444586790dc6382a4bcc8d90c3607ec55784cf153e25e2557c12503f64fec5de4a9f91b207ec2678a9f27e2147c5da4a9f899e236430d81fb01322a7ca93949919092a7e3a689a11346301463b8bb525362a449cb8c6895231b9495a48d9824a07ec46c8a91288212ac2888501153e320c64b876d0ffd2a7e0d98761153e31dc647888b026e207c40c87c3110e2ecc0ad4a9f8ec206cc07d8679153a317463d4a93839e1d3416393a906692a460d98c7d19561db4445881b103e205c4258815153a324404c8809135e26cc94d861b190e14bc3048a9118de513ca1b8697056e537c64d4a91935e26cc94d8685058e3caa46cc61b03f6133c46c89799916526464148d9899e1dac0d9853f10be21a4443882117e2222c63d850703661dac267853f10d22084445885f0de6301463b8fd901f6098c0ae412583f6049435988d905220a341868a7a91c750c4246881104c61f0ca7b48d983f6049453e82a3163e1b0618686b3aa420a441538b36891b50c48f29442824b07ec46c848d0d820492318d3ab1781123646e848d05220a3c56f87610d662b6428c8a930366144456980fb0cf2317431846b381320a441478e1515be0d540df84cf11c62a4c3598ad30cf2) (ReplayFast.packedGroup 6 0x2ebe3a68753254d2e9ea08813316ea13145c84ba38ee218f25cfd261201d2e761d383b322292e6e973863a97070e8c7f04b71876a43c25b0d0e51e5e0ed48734b57838a1dcc6d38542969b21f431c4b478ee218e25a2c47509c92cf64fe81bd036e2c6259cc4e5087a138a59bc6e5026a2cd6601870e96671a0c9404b31a2fa48649b94b25a7f24ff46b148138956204a260c67909824f2a35ecddf0d792c8626892b2962716cc9cc4b118ec2133c29f481390262232587d48119f20a6c6494b0595a62bc414e8ab895d707142a14acd910e1c22074c0e9003d05f60be854095974b740604ac582da074a078c0f1089510d60e1876b084610d2561c39100a12b060e586c68f93190c3e44abb882a2baa099c4d102652ade78d83a921312a3e34c8a8e8913195c24449b18e9a1d4c4d84ab586f60ddc1f941798842105c5b44141828205e419840e98eb61d6407494e69567073c928482f905e0f12558c1bf29b52abe2b085670c512a7e3b683629527029c2064a8f8eda52f250ac0a300a128463b694be931b263450883c1074e3d9a508cf75075246d24fec1c5037206fc58949bb937612ec26884c71a7126ee5b88b79095e2e0a4cdce8d1ede462c1d191a8931b3dbc8df83af2351246e7b7918b077646fa476ced3111923a62c2953e91c7161ca9f48d98b520e4a446d1dd2835204e9ae90fe8fff0654aac47e996b606cc5e847c98b0654fa0fdc75b0e9a1d643a281fa80e301c403781ae8dd300dc047465b97360a4455240b380060014059462f9552105455145cd80920e5a2a7cfaf1e3d12de2f4824c891b087c8268257208510fe84e825304c2440487b83af1e710cce03c81ae8587094c87641fba52208520afd0ad18f9049613090ea822b10544fa40f983f603e408a81252a065422092c1fb01f2173408ac125022a510425580f903f6057ca9d925d05be0ccc30b861b0c124eac19b940d06060b6c28882c316722d1459d8b35166614bcaa242c3851a0b0c5938b310be619e425b42c3851a2c3c5908b310ec2123208ac1fb01f2057c4098333024a04543b5953b24ba4eac19b940d06060b0c5a28b1116762ccc0dc9488822b049407c81fb02be0ccca9d925d066e503418182cf2a764eac04c876b0586246448d929b29be045425a8b3c86672d0c1468b2e822b14a404c86090ed60b0c48c891b168a2cf459a8b3325361a5c1a886e5022a21ba161c28d161e2c844718b3082bf0c3407c81fb087e54f4092861b0a9e057c265841505864fec19942c383f6026416186030a3a139487c825723810cce30481fb01f2186c30c830d087e0ccca9e854f082a057c265861701321d4c31784e50dd24d749e281dd253611042924333aa7a153c20a815f0996138c1c9833323520e2c59e462f8ed618bc9f88b368c5f0264147892512462d84589929b11c6537c1638b4c8a9f2ce41478b52887f049406681252882144427081fb0c2e073c9f485010a320c3430d80f901321d4c04480850a9e0a3c48c891b087d153e04280892882144427085010a32073c30d8753124a248c21fd29b0a9e2a4c740814e87370fc406643338ed60a3c5a98b1316ae06e426593d082bf2d0c1478b5e81f304940fd8745073610fc14680f902be4f3c62a81cd06da23a419b940d0cb60b6c16e82df0dc2315c7fd8511187d057e0af8523024a057c07c843f051e0e6c0fd851f061a345c68c81c70e9a33e433c85191a222a4466c833d280617a49f442e983264ea20afc0f9087e0a3c186839b1a2e2f4c0af82e91a323444317851d19f10ba61478d110c5e33e4267876b036614fc42f888717e2141c685415f8a220a3c1868bd319f2057c28b8d1882bf03ec0d987610cf231742808d0a81f3057c07c861b087e0a3c0fd80992756557466d86e10476146468987e9099a147c27290f882bf03e430d843f024a07ec174815f0a3a10fc147830d01f2346c04c8a0d141e4a6c30d8cef17aa057c19985111a250cce14781b30c121d9447184cd27a2336c68282c729bd0b2e00e801b05964a6a0afc0f90c3610fc09281fb02be0ba61469537175a30dc92e940d066e06cc1818c591836302ca18813502224934408415f81f2186c21f828f03f602641868bd5141e33bc5068cfb01f64a6c0af925b19b604d461685171a25057e0fd843f051e03e41868bd519f6131c07d86170c36057c27287e90dd240c4173916482bf10fc14780f9024a0c3468d809917aa06cc30b81fb039e4fa41828cbf0222186c677809f0a5e2834507929b06aa14045498d0d19b604dc3e44133899a131c6a140f981f2148c07c851d026603e421f828f051a07ec0af8b251742145c31784008587185c125824d067e01e4199426b87763bf20afc13301f210fc14782c302be1ffc21f812503f6139430186170c360a3c3a6874501c608c4066878f04d6223446c80fb05d240ec12b900491b3339c20a8cf6911b2f2420a8bd08fff185c0fd84e50c064022389c01502191ba6850825f04a63f8c3c790f88587145c07c42799dce4202099c6e901f310fc14780f9026609e4161851f17ad18c621d84e28a9f186c3ad87590ea64a6c8f88e812a850b0e0998099087e0d5414780f904f2147c3b0861b1792254c4aa929b0a222f440df82c30a9e2174a88454f92aa254c94d86850c362f242978609289e21b45e386e3058e)) (q (ReplayFast.packedGroup 6 0x18743c2864d0bfa49bc30e87850c9a1c9c2988357061a0cdc84c850117e5428e0dd805b116d4276a56920ea13349bc30e8303066e41bc1279071850a480c0568212a0df003405490618426483a826c66b0cce1d72825c6a50eba19ac25450458152093a820d2890b4a1734027920ea077169c10950318b4e40541858212a04f198432f875ca02b08cc94e500f836a02040ad50099b5610ca083c6e30e11040e0818107232540163be922c84ef18540fa82769ff7160c2e8469f8d3e1a742b74ff186ca062440d87b31f253f660e08fd89fcb1a8426a86dc9fc306942084fd9a62203127e0c61b1f5f1e0c3274f9383764f6a7c4c76f1f112b36566888e9f13070c21385429f071a842534f3f93362634600c03728b52fee2ad85630896003c1cb4b0f98023d2489d83bb22392a6e54d8bfb15560a6c6144b05961e2c12600cc0107860edc79f4f818bca0f727b7c5ad0eb93d9e76685d097e749d47664a9b97e60acc14e8a9a97e72fcc14f8aa09e734ec4144862711b13cd60ef828a9e5707045d14f2983820d9232ec1c10ee219741b24bc38ed22f0a64dc55d0ba12c2e1538b0a9907534c68b445b88b6326c6414f1f8ac2559a25cc697097251ba785c55d0b993c262a8855b0c0d3c061cc804923fd3bfe62085bb187d3bf60da8081229d3b9e2f186069dab0abc30584170c7d3aae3b681c506ce132c9c0417f8e9a1d04326417b851e08ec3b8860d02f609d40bf818527dd05ee3f692431016205c18f817b26253a062e285cb0de1391e3bf86c69c6b173c710c77d0c9d1ea62c0845501b61ea2705c5a50ba937fe11993be9be7065c9074def8ede06e471a4dcb81b603648a54daf8b42521a524c3791491369e0e28e469ac70a4c9764c79856a31e2678c5e919e115e62f985789a731a94aaa4d338c2a4d5268dc5b1296534560ed8dca9a1b0d54a314d05884a4e4a5e7cbcf299116ae2d5936898d3190c6344c9d8952138a524c5a90add12f625e8a49127112f664e8933097a290a64ec4cf096a24b263cd1df19ba478412c8fc2983732748374a5999da34147f382592149116e641845908b640523f1c7e304ca097482a47e39f4a096c7c4422d845a1f8c40d4a47948e29642158a3a844308847c3825b1f4508861328c1a843b088410e4b9f98f22e7c89c41f18b1e07c2683c295055e324a10ed06b2262087485d40e188ea0382682cced21f933062d5820e9107220c989463d8ede4ba431e4bf599822fd2681c2c1254133c62d590c499db33b412d932e99db3e3412e905899bb477c12d91e0983709748294b47983609741328f0c9107220c5a34ba397464c4a66dc061025920ae4158417084230ca66ccef907423bfa66bc5c10b7e351a66ac1bd1bdd2e7607c8b9c9747220c5d140cf819e0332660d04b1e523c2a65fcbf718420a7461f4cb9862a0bec1754cb38afe450a108c5ab042132c68a1845f202532be938857f0b02448a655c49d09f9327686f825b2279326e89f845f2021320e891911d08ba402a5facc831e962fd47874c8399064b348224c838452086c85f4c79a272115c22f911a97eb08a410e8f228c53195433e44e7885603ec81740cf981a503431480cf0c361874aa584e70132491c5d4851708022fd414682a102bd2fd620a9061051e2fd2273c4e7019e18743148c0d2a961474044924b19060e1c64d4c039806446463c8f3e9807300c63c839d1e81300e6018f4499372f5c64483b519173d34787825b1e5932265f891209907139c28e8517019e161c2e48c6509ca304a63cc3a9076a4452067c4e7181a033a63acc651335033e2d085d50bb2033c2c38c650db6304a639cf49217a086c8374c6598ca31c61df83b11e7d31967a283b92231139e31480e30c525034606875318ca033c28b851d01120e1c07c93cf0d1238848f793df09ce13742478e6c98df449c7a483af227531961f68c5c8c53180c2f08c0d281a31a4632833f1c4a0fbc62e93cf0c4e18a47364c698b42319e2c185d498cb0fbca42868901f2317662e8c639e8a44c41dd911898bb31741d983c11e7d31767a583b5223d316e18083148c5316a49b4862898a71ffc17480d11cce1732314d3870c512ebe7a4906f045244ea273c4e7059e0b6c5d78597250130e618a82cf2a1d2cae59584cb099a2cba595cb2b09a231425b8cb711e623cdc1d98f3496e343bc1e08b70983b30747ab8f5107663d5260ecc1d07820eec8a94c1da2aa0ed48b34c0d981a033260dcef104b63bba60acf011b5e3c7a606c31107da303428e851701f22e9c609d12f18233d241da911c81d3078c0744c0d8a2e1474a4a40f18cde03c2605c02d1e11301e2bd81ea8af315e49274c05a2e20eec8ab4c03874644923dac7b504c23f9c12f87b4966741ac1328fba89cf1d343a2872909ce2cca347c68f0b2d30067a583b9223d2ffe83890e104b645025f8d0d704b6419a5f7d06904b643625ebd13321ba096c8354b9d97ae2e7488f839d22512f5e88c9125074244c259ed0d504ba444a3f4cb3d0fd12f5686a911304b641925e7c76f17012f360ee81ed003d2f2e2728bc7a146138a4fec80f0fe238f23f4c9fd0fd11af63b686bd06c92f1611d8e3c978716ec31f4bc18ea616a49e288d8977b04dc6ff4bbba6f21084a774bb793ea24945058cd3140d2ece1bc8e6c976343847e0825920e1) (q (ReplayFast.packedGroup 6 0x14a4295852f1a4e029c1ec8afc97d314a42958a4f0a5e349c52884ab0e6210348ff84950e9a3934182867119960adc9cc920b1b7903a6070852f0a5203a42838d1e81d3165416c80e10aee14a4074840b06f2455459ac507146903a6283861b0e9a1d4c2ca82d901c215dc2948a35146e3504726842508822bbc4d884fd0ce2029c1c88193029603a43edc08924a11f2638785f307e51e462208e4c8aef038429685291a6e14b429480e105cd1366296852905cf14ac2838d4a81c314040704059876a01640308e951bd23a141e582e7106e38443ed8c0681c315dc3bf84d901c20b6439c852f0a56061c0c087310a5a348c69a8b7d240a326428c851717c2354407d830f19fe4c5c59a86f30be620643c88365053a35322bbc0e11b5a1404295852d1a9e144428b8d350cf23542070c0e11b5a21cc25582d909ae44ec28b852b0a0214642fc840f0aee19e45c68beb01f618da2bbc52b030e06040c68b8b17d22c0407d805d024e1ec4379927f02ad03866d6859510e612ac16c84d72276145c29585190aee151c28085f9240a186c3e48d5f17162fa421280fb160237f405380e10066032a3e4c8731b5a14ac33c8b8d194a358488090ff189a0c3468745f98a5e14ac70f45778a5e14aca9f87c90c56186c07c8e571cd615dc2fc86790a0234a28acc2b72a81455620591ff091e0e3c0cf86f909f9452e4d8840aa27f2bb42128d3c8df31be437e856ea277135c439850121f544e630d91fea23f1ddc3ae46378e7606040c687310c6d43ee26984ab0a5643bc69f8b7321f601749998aec9d733ae41ce8ea0a203018487d50ff8e760604398829d0d7e377c98950fd889e1392756c0a70821209e294852b0a5e349c6ac842515fa029c18985d52ad2209a72ad1f91afa37d41d4848f1bd9373675094531bf90f6602e90fa85b314bc295852d0a520b641f383e507b2348c6a585450f2235342128ab315e91e46295852d0a5e484469143d98a5e14b4294850107a6349216cc3df07b20f9475382d90a5614a46e6879110e63a842ca84d70ba2169474883a91b1937361ec83df07ce0b646e684d71d5a03e472a4ead8a8a4eba6e6c52b0a52370472a80bb019a2bf2413c5a508211e467568d5887b30b641ec88730b2a209c3c8819f00f60f746e684d7073a43f420890f71d7143f62958dad05b2373426984d7076a12ac439848f21fa2dcc87d8d3ea1fb114c6cf4dcd876a373424790f9873a364a6e6c52b0a520b645c383d9104e1e4403d83dd033e06741bd84ab10e616546d68dcd082212541c790f909aa43f287cc5290a56293c0d085271a7643e422f845302c637d2413c2d906f616546d6852f0a56149c2948195032e06642a38a4f1a4e209c6e68411092a0e3c87f8d3b08be114c6fa816b21f143fe29482d90a8e14ac1da84ab10e613545c390fd9ab643ee39d8181031a1cc490b50f98a4a495c2724dcd8ea6101425447918f22209e247839d076a364a3c8c79105b20f641bd88730b2a36b4297852b0a4e14a41f3882708a63b446b88dcd21f2293c6938ee121e212a44bc8d9f01722bf287cc47506f6135c28c871321da0f7477090f10952069420890f78c3654fa878c497080e06ba413c47501ea12ac39d852b0302063439885291a76135c5b98d3f076a485409347919b5a15f41f390f108a610c43c88827244a0e040158db0a1e30ed46cf50ef8a5e14ac2948d2709a6347216cc3d910e616546d682d921dd3a261da8da489f343b477091f1021a12a407285a521e10b6627c84f306f614bc29385290a02142c1e985071442347c698845f08a619e47688d711bea34bc77086d71d123b3416c90f18ce215ba877c4f909e60f641bd88730b2a36b429785270a520f7c280850b07a6141c7508d6f1d36288468f8d3108ae3b8433c8de91d0a34bc16c86d70ce23b342b750ed8012006c0864713800a1c4a770c5a30d4a15ba1ecc3d91b5a14bc295852907aa349c26984d70a2e347470fcd290cf234aa439ce271dc221cc2ca847107da0e1c01d8e1f078209946c04ee1877a0f046d0446f807211bc1c3487390e6389e1d98ee09c470e9c748487387d621ca70fc3c11aed376601b838690e70f046d445df9b4211746be406d8a5e14ac03685df07a1165671388730b2a163471183ed1bb2097c73548738b2a161c4398e1f07da09946e94873878216546c0826507da35da2fcc5dd079621cc2fc4eed872636842478d9e9dd3003c0864e279c4e36b26eec52f0a563772218c52b0a5a19542184e279c4e3ba41da83b31b493ba67138ea11dc30f046c64e279c4e162470885831d4e098472a4ead8c663952713c3b507620e747568da10b1215542a88d811b2600c47138d9f091e0e6400784612515389e295852d08a61954713887e9d5b160c6d44e27a5b610c21e5c52f0a5617741e54ddd80ce0f326d6cddd1d5a0ed46d64ddd9b5a0f041df8ee91dc2161c876803b1c4e00dc6ee826507d63bb2876c471070d439e3b78540a1c3071497f46a386b61a8c3ae50d989a25292864c2a71e51431626893988b63013c2d8509b8b92170c2b74f31a1da43c41d78f3097e71e1430e8bf30c9d3c5678a917f213516c62d883969e2b3c7478983a11e2942fe35484a6a17b0df421e9192a15b0c949ec50458c3a483c8228284a14b156c2a985d6a13304d49e9937297e7) (ReplayFast.packedGroup 6 0x19ea032c52f0a560e148f8806507ae0f3475f418f8a5614a469d8b87098e3b3c22984571d3a514c6fc414781c214ac0c38181031a14b40a3818f1a9e391c0e781cb0a222df457a8be11a6a131c07d805d26464c5a0c7c52d0a56145c0a38d511b5a19e42888d34828f145c00d80e110e616546d6818f089e051c1bc84430bf20e3c27a8af70ba250fc30d8195039647fc25283d507ae0f7c3a58ee1159e002427c44439c8e1a84aaf418f888a038400d84a5032a1b1c3c187451c8e069425085170b2a36b42888443071e47fc2e883df031d1116070852f0a561d0c3a986c7032e11148ff85111a391116070801b0e861b1c0ca84a306f21aa435086a50a2e16546d68511088918de9ce83628bbf134431b44458a56110c51880e8828f14bc2958147032a065c0e584a71f061d4c2088d1d1a522d9c5ec80fb099218da0a3ce470d8e1d0c3a28779094e3f84221401b828e144400d440f81c221cc0ccced9077e36920c7c0e110e6063a00dc14709ea038443985951b5a149c00d91472882145c0e787450e921dfc07584430896103c2ae83df0ba2063e76c83b11d41006e0a384f501c21654297852b0a4e063c3638199088a006c5b38ae31a3a131c223c05d1b41006e30d801a888b051c07085170a3214ac89f8447171211142a4c4c71b41111e070854b0a5610945818ad7152e2a142638eca888b2bfc02e8b8880370df4826841123fe1114225838f07aa006c2b7418f828e145c27a80e110e616546d6852b0a4e1d143a4877f0a921e0c221818f01d610448ff8425088e0e3c69e85d10f2113d60708dad0a56065c72386c70f061de42888443014e063c2128d3d1abe19e46b044438a5e14ac2fc8d1c831f2bb458086791605051e1be80e10b2a36b4297852b030e06040c7852d0a52352c6938a4f028e0e441c784f5088606ac05380ab080e02c457e8c9f084a35642ef8707000e2cdc2b7844b0bfa147c1f98be500fe0a448078b870f8201749d64b378a56149c2948beb209a1df46ad47078a5214ac527852d1a960df400f843d01ce34ec148845a8bbf14a42958a4f0a5a352c1be85df0e0e0e1a2efc52b0a520e1401c8d3b0bbe01745c344438a5e14ac2948d2709ea47fc2968d4b028e126c1c78391149e0df407088730b2a36b429383d507ae15bc21d866b088634ec00f8791166e2fac6ad877d0b9e1d743518c4706ba35fc66581f5193d2fae29585290a5a352c21d8d3b0a4e19e42628d5d1ae61ddc8264b378a5214ac6ac842515fa022406647919db20f7c22c8ea089eb14ac294852d1a96051c24d8a4f0a5e349c1be80e110e616543a2861b1c9a189c6ac843b193e34ec27a953f104e34245c3829d098e398a27ac52b0a521b7476c84c51ab5051e294852b149e14bc693852d1a960df40708595028e1044726843b170e34ec26382d99d6a0ea46d041478a5214ac527852f1a4e14b46a580e10b2a069485f84a70ea61a9420580e987aa15ba070c52f0a5614b429482d901c2051c6a58d2701d2123c2058a930c362bf42128d5881d30b64070852f0a5614a40a38d27149e14b46a58a5101d221cc2ca8dad0a4e110424a838f0f2247fc0d580a715fa10946ac8af7166e13d4378911e966f14bc29585291a4e2cdc567852307d6357433c8d5b0efa4842567cacf1d36117c6fa4acf88a62b3a59bc52b0a522bf48fc8b8700ba367c2298d8c95ef113c768845308ae37323c8c529028e0384295852f1a4e186c6ac842515fa1e4498d8be48f2314ac29480e1028e14bc693861b1ab2109457e80e902a2033c27ac44f0a491106205840d0ea60694254414b833e13f20a3c4f501c20b642ca852d0a52052c0a3837d0882142c6ab8a6d0f21110629685290816123c2204147829613d407082d90b2a14a43ed914b06f2051c8ff9155033e29b437a84fc828f0b643a684fd09ea03840a587db22960e442948af7084a142c5848a6d028d2bde27a861b01c2052c294850b1ac92b3e22b8de88fb714b429484418a16355a0a5c0e9089e038426e82d908822fa42ca80e101d213d422784ab0a52452c1bc814b22aa00244f283871266016428689608297165407080e909ea0b642208be922960de424a874d02862bdc22784fd072212ac2948425159e051c00489e512c20e1c02c8932828f051c0a5819306f21f6c00f4af78c361d340c0852914ca33945f68e4d15ee2e3a567c74d030214a44818a99159e39345438af78ce203ec8ac44418b2a0b6407080e909ea113c294837d09ba123c220840b1526186c7268903084a299236bc40b1526186c57b84251aa513d6297852901c214b46928dad01d2142c69886791a5e2da43508a231442113c16c84ab10e6165429381870e622cdc247844109ea2fac2868bdb00b2337c1ac8c4d1a5a3ae436b8ecd2462175473f928106260fcc6438ceb00fe0a746f04c4da53632d202cc0fb00b12fae59b84290a5e14a4070852d1a4a03a45b4844f10e616541c380390a1a2f6c07d8e551bf92cde297852901c203a42858d3116d2113c16c84ab0b2a0604398850d17b603ec5f48cdf166e016484c83ed070e00e412e8db097d305349a94059830e06040c68731166e056402c93228aef142c6a243d98a0e1392074c0e105b212ac43985950a5e14ac294857701d2349c69d84d5170e356c8808c4707b210342478be887b3)))) (q (q (ReplayFast.packedGroup 6 0xf7c28b9467088110261e5840521f23632202c3b507523a421e5c03b032e1b1c35881ab089e006c2938409092a409c3ae871506e31a4c0e5c5910b0a0c9a07ec3651bbe1ae2074c74b0936051a036c06d0076142c28081ab0a4e006c813844f01d22e9c34984e50b2216140e58e9c81d301b41e9840b0076142c0d585270036409c39c818703021cc429486a10eba1bf41c783790a0219cc286837101f901b601d81a5089e006c3a986230c3e102425384a906fa198c03686d107960882036c7530076069420484a90036198c227850b0d261644074403b807601b487e832b00750dc6536893301be2582195c6d5003501b6280806c81bf4edc98b406d83fa00ec227801b00da037c8ff840d0c3e186c1bc832b06e20f2e2c88387001215ba1b8c01b09ae23a4193ce27064d0cae30d861f003614ac2948a4f1ab2292421285910b26162c2c28afd07e6022c347852481d3161411040df8036113c03681fd01d2037a121c5850d2507f6311838f0821037e01d806d01be090c208838f03f9090e00d861b080a23a4110ceb90766388a0fec03b00da037c00d824303fa0884193ce891d4108862c283050bad07f601d8411092a149c1ad875d0bd607f4227806d01be006c1d9854721e251fc38a8ea70d261c0c2c9832706560f9c1104243807607f403680df0486151c01d8411092a149c1d98d6f0eba17ac2d9849700da113c00d852b28fe1c543238ea70e0618b4a028b891abe2f9c6668b4b1ac1090e01d81fd089e01b406f801b06e2090c7504371807607f4227806d01be006c1da8da50487161428b869283fb113c01d806d09ca037e1bd801b0a5614a426b8a4f01be10441c783d501fb1a2c2b740df949e0dec3458e4c80db00ec00d806d0d0214ac00d86630cca194c293852d0872296c52e8b8b0796409c1ae835b06b235fca3c8d711ada35ac26c8ca3199e338c0fe80df086e03f41218370879714ac2948d5b0c36357c21283cb160110e6398818d030214ac39d801b095619cc293843909b2409c30d840511d254745c485bb07be3ae226cc2e51ad110e6255844f09ca10e42aa801b0aba1cec29585270a322c5c3418b8d2ac62d641ab830d204e0f7c2eb8b29080a170475c443981f6006c339873b0a56063439886bb112e1edc7c98519152e0f2e1f38ab280db00ec90291ff0c36006c2aa8daf086214ac29484391ab2294c52b84d71abe0f042dc85b500da194c6cb85dd0f2a0f2a036c01b0aaa36bc21883c100da36a2218c01b0cc61994329843080db006c33186650ca60ecc1f58e7101f201b221cc01b0cc6199432984310c5a0ecc31a83c11b520fac738806d80da14ac2968e951d36370406f843723f63772036c52b0a5a10e41f78e951d3638ec06f843723f601b221cd3ed1cd510c6295852d1d8239f476880df086e210c41983cb00da37747718e4927da374a01dc01b0a5614b4294803b08621d4c30f86270872194c332866300ca129420281950d8e2e1c2638ebf1d9e39ec06f8437108620cc0368ddd1c8a1e3c6e844398ea6187c227801b022e11142c8838700122922218c44f0036149c8ff841100b20e3c22280e986f616441c3800901d100ee01d91e880b3409c331865f034e129201dc3cd00360164331875326ba187c311803b0add0f3600d85910b0a0b660e58e9d077a3a820e5c3b307623b6202cc753079a019201dc74d007606741e98cab081900ee004861b0eb61d343a9844f0a52129c2528405070e14045328425120600ec27b8e66807714a4280850d12c2078c0f081930a160cd44998a6d13ca131c02c401b8036140401d40e18aba15841c7818e8077038401d819985b20e941df8d92807700ec07088730b4a066201dc5290a5e00ec2968d25003603842ca8dad072e000c0e593c50d4234bc28385290a5e347c1c384c51d9e114c74e41cb872e000c00d80e10b2a10a421c838703963bb41da8e9c831f3934205841107b6069485f856e807713640c7801b087203842ca8431070e00dc01d83eb09ea0efc6e88e1b04ca3b7a27acd771b0209946d444318396038421844d981c2111400d83d309f20384439859509ea3b642d284d889f314b429486d689eb0e941df8d9310e6165427a84d98732000c26c838689eb16946d2418f80360f4c0c74445839610c674e83b51b41063e2968529031e006c43985951b5a1f6c21884fd033e47fc30d84d91a6e19e457b8d55062255a2218c01b0a5a14a40c78a43148a21cc2ca8dad0e9a1be420585a515ee141c69b440f833a069472584fc831f006c0708065031e1d4c1e6c74d080a50ec252418f8036063c0d291e8831f0384032801b094a1d2c8f48147833e101c27e4065894612840d287530821006e0708dad0b2a006c0a3852b0a52063c43980651ab6103c070801b09020f7c1e6440f8a5614a407a85df170d0f360a3852b0a5201946ad801b01c214b46a5921f199614bc69388730e620f34252875323fe029c57e90d9170d0f360328529028e14ac2978d270b2a06948ff90f7081d019603283bf03960f7c29585290a5a051c6a5852f1a4e006c07086a1094a06942ca91ff240a1d1430d8c9f1fca35644138d09053a361a0e5c3b1077e3632032c1470a5614a400d80e10a5a352c35084a50d62113c527852f1a4e29446d68ecf0caa10c44218841106622140328e9d0afa) (ReplayFast.packedGroup 6 0x4dea110c1cb1d4a394c12b8e388397394c741945d1c72094c16d8e0e83571d6c0d591fe83331df4326418f8da24bf20c6c5350a6e03a20c3c57f0fbe18a20c0d1b908a646c20a3c7850c91038668d80b10b61037e0dc93ca80db0d74312875c80774a6c327401b8a5a1cc40c681810a5614bc39d801b0ce600ec03680df030e348c87784d716ce34a40a380e117b1051e2978187007614ac06f806d0a5a348c25584d71a522d9c24b8c31028e0c34674414780da037c296852b007614bc0c38d2309ae146c6958d290302051a0c3c50100d9051e0c7832b113103f62128d2081d316941c940df80da140400d844500da00ec39c852f0a56061c0c0873108f6347433985170a3234ac5ec80df16cd01b600d806d088a11cc0368445003603a436884e481d30c9c036c1cb01fa0e1c01b80cd007601b40e580fd070e000c1cb855d251239dc00d8e7901d20fac32340fd88f6006a036c199095614a401d852f003619cc39d8181031a1cc45b4806d1a5e139423b8405242501b6294803b0a5e01b45ed81cb0a5a349400d84d50da2347c11080fb070e00e46f683a91af9038607d84c92a3901b601d852f0a5614a42868d2680cb51dc4554059a77a1c3201dc059079a00ec03680e100ca1d243a287410036149c29483d30a1a1c7428391ff0d2603a405386c3028e03f46b284251611051e6a0842515dd03f6294806d05b2006c3398739030e060439880fd01ea305a07ec52900da0b640a380fc85b32fb42128a98828f016407d8df9077a37f207ecb8f084a2a1a074c77d0eee1a4a02cc06d01c200ec3a2874100361b341e984730816016424784de81c30384074803b0a5614a40a382d91aba1dec3bb8d0901fa356216cc14701d2063c44c882101c214ac0c0852905b22a7c68442d9807614ac29487850bee35620a3c0e9031e223c44380e10076006c33987390a561cc429482d91ab2051c3bd870b1ab90b663bb8acd1ab9063e00d86730e761cc435d83bd0d71051e29585290a5a352c07486b10076006c31584250b761e2457e871b014e3b8c0fe85850ba10386074803b0e7a14ac0c0852d0f061e1c0708cff1a9a03f42dd82a91105038601d877901d21ac4032801b01c2134c1b840fd803619cc39d81810e6218b431980fc81c300ec3bc80e90d620194070801a81d301b401d801b0a5614a43678d5a80db019401d801b0efe1de403680e1879a1444349406d8a8a00ea032c03b00da151401d806d0f061dfc03280e10a5a14ac2aa855d16fa14b42958d4d1a9e174426885bb1db1038601d806d0f061dfc00d86630aaa15743a28743094a17440d291ff07be0b62036c0650036198c01d87450e8614ac29685291a9601b425281a5170e47fc07086850a5614a42a48d3a81c314ac294805d088a2bf41f1897880db00ec00d86cd00361a1427240658036198c01d87450e820f4c02cc40b028e47fa01dc01b0e720604294803b00b201b403285550cc2198c32f80e9240a1104070840f028e12948ff84730aee186c6a08daf086216ec31a862d0b7e350c9b68c3d062633da070c01b0a5614a407040e98036019402c803b0a5614a41e980e18d0a34ea032c06d00b200ec00d852900ca03a40708473146a063c72683d322a9063e29480590076006c070847300ca162c2c292791a820f4c00d858b0b2219cc39c8187030214a4286850b07e62f742238d4481c30f34036806501d2016401d85270a522cd407040e986fa0dec1bc914a81c33934070818f0df215bc1ed91ff035603a43ae406580da016401d801b0a56149c2948a511a76293c235847b08e601941c782d9079a39342b784090e961d5c35082e71ecd102625281a5034e47fc2f5875c85cf17f4908406d80b214b4294803b05ce34da02cc51100b200ec295852d0a0234d202cc03b00360164239843680b3140403686c70a22065405a803b003614ac293913f0c36145c02c843908121a4a036c01b00da11ec239844480db00ec29584d9228e01b226cc03b086f140429584d71a7e2dcc255801b0ce61cec0c0818d0e6210dc87d44978b82440221bc3c1242501b62808aec807700ec28b8436807714b4036803b086e14ac2808d5080db10dc280801b089e01b435881cb0d2610dc01d86730e761ce429585270e6214b428c84d909ea1b1c25584f7204e186c24b8d4c89ef1cec295852d06ae558c67f41cb8396006a24bd27b114a224424b44f58a5614b40e88cff153a2df226cc52b0a5a14045f044978b761ada223c07f277a49ea21bc01b086e00ec29685291aae14ac6a586730e72061c0c087310a1a2f8c06f8b7e886f14ac294852d0076142c6a543cb829a1c04198406d807601b46aa801b0a5a14a4339873903021cc4344830f1aae340438688ab06572084445406d8a0200ec295852d1a9e2df4263832b228e111c57a403b889e006c29585270076065c0d281ab014e01b41e584970d8e135c58084250a2e357c30d902728fe10dc3494497803614ac293852914a2293c57e8d5b0d4210946ac861b204e1d7420486d10c8e162c2f1856f071e08841f0840a88131a8400d84a50896001c9b78444879714ac294806d0076029c1e58afd089e006c2128d590c36102421cc58b086f161432344098356149c00d852b0a52029c57e84251ab2186c81386b1260e1a4a1e5c6b1089e006c1e584090b22)) (q (ReplayFast.packedGroup 6 0x4b4a39ac73515511f7e347938889f713ec0a747db8c9a193c2d292a88f330b0418047958c0e31e23c8c4cb0b8220ba3bcc50b07b91d6e0dc932a80f701ec1ee473b839e391a2f0c5e10bc61d7238dc71b279d1ce6267811128251cd61538c268c4b18941b6472f832a06949c1836c8e371fec07c85de828b09ec0a284868e170abc5694707a50215bc2f392028dfb2b741508aac8df333e49f88d408daf1d0433844f389e61492366c5e10bce4c3a35cc2a10552313a347d0ad06d61d72343c77f1581112e331844a8d0b19fc343856e8d070f542f8467b9906534c585466595e230fc1568cf88cc30ac41598c208c7310f424046358bda0cc214ccd0718ee0a6467c46338c660a5c14a8ad28c6731dc1568ab88c5b0a249078629813255322f5c5e70bd5188e56c84b515a9187e44d86230c3d18960cb82888c470a5c14a8ada8c3f2afc1568c7e8bf3195c15f414182822d522f5c487049601dc14445df814a0a222eec0a72271174e0dc85408b6b179c71245958efe135c8a345938c061ddc7ff457786a61a6443845498d5a543a2a2c5c90d3d150e2ae85550ba10e4630d8391082113d674585431b9e0b6c70c84f505b638642a182651b9d150ea308e4305b638641298e6089eb3b74a2e82591c85111622284f51729149e29a938e888b11143bb8603245913e6181821289ef175c7ff446b8aba15542eb444588d62d7c22282a71515111622290171635111627a8445172913d62358a78888b48fc0ca8b9908d62d7c27a8b91088a029490182390512397c3b2893b127213e410380cd00fe149c27b8b8b229e176ca1185f316a212aca0482470ade223469c8ba68a4f375c5af44f988d62d7c1508b2e89ef10549618b6c88d711ac9208a8a88d70a8c23544f5a4aa2a2c1558b9517e60a9c5af44d9814a381424bc78307e21932222c0f9088a2e4426c8517092d136630e8b950c4e105c5b644979732125c0528445172218745ca87990bee44ca24bc4f516be125c1a180f915162c6c0da862716da025430e8b95083e182427b84d917321d8c93e929e89ef13d45af8497068a18745ca85f7173113d62228b9109ea145c5cc44f5888a2e4430e84f51729125e30e8b95088a2e4424b8b5f09b22e6427ac4f50a322c6a27ac5f70ee238dc40c88870a024f545c544d9888a145c5c84497888a49bc5c8444589b2125c5cc80f90c3a2e543138b6d08361dbc29c8609088a2d7c71f85f7110221e4432888722fa2c6c19c944316a1136624b8b9901f218745ca862716da106c3a2860909b2137e2fb863c89b306e40e28b1b256e2d7a24bc4970a462c6a24bc1b901f218745ca862716da106c3b786090c7a150443488211c6e2d7c1a285f30e9a1d1449d89390e521a0ca86928088f7202409a9373288609746f1446b861a2cba222cb910c4e2db430e8b9508364c0221bceeb06d910c61a981110f950c763b382f9826e3782138c7350639050617c82711506050458a808108622ddc155843716ea0c34593805f0e5d10de2188b770ed209c45418141162a145c2808b7b16e617dc77e44318f0a10c41388a8302822c5404086b1036a11ac5b18095086e111c0618b3b01f22fcc32784e5174e410479f8fe2886f10c40a08b1504e22a0c0da879d0f421bcc4318437088a2dd221bc2711506050458a8501086d11ae21882711506050458a8081036a11ac5f9850116762dcc9d1844688d71e1421882711506050458a8081036a2dd43b5844510c61e842238b3b263248445b985f30c063bf45bd44478522024c06144458ed61ac45d385428873088c35f443796e604dc807443184e22a0c2188b7b086e2ddc21c842316e910e621c850116e510e62a584ab02822c543b08271150602040da81371dfa056c2f987bf01c60c0c44885b327322d2221bc271084a2a0a218c271150610dc5bb8427086110de3bd8437260e2d8a21bc27115061074218c51716e90bd637d950a84e349041878b7904e208e459d823b169e10c492e8de716ee2dcc3b4860d05260bd45bd85f7061a4f5459388a70b7a2d3217ad25d16ee18341878b790ed209c411c877b1a061bdc950830d16920adc16a8b2703ea1a6439485bd05ea17cc5a68802886309c459d823b066e2d3a139cf09258909c61818271281a2dea138c27116ee09cc1499241167509ce5a4827116ee0c3459385f70ec60c3c9208b79167616f40fa860d04e61fac31c4271861a10c492e8b49164e0c3c19b924116f22d3c59d869903ea09c2218d241061a2cec1468b268283050417cc30f16f105060a0924124d22dec1a186b127560c345bb8ae9164e17dc88985bd1e124b148884141a4d22dec0a08b4f0dca0d0c3b08b3b04764eac9378303061a2ddc5ba8b49164e540c294869903ea34320a0c34327160c34593834324d22dec0e48b770bee16f41528fc724de1d045ba814105f2022c54142f9884e2e6c92f42718dca08ec138818503120c7ca1682f88667092403b8332881f0014124427184761b9413887ef0fda200440593d705f1102614f860d0ede3e242138b80880b1dbc7c48427263d0f7e0da935a825704ac0de93a6879b15842ac85d0871f156c2a985d2830306048bd43718ac215642e9432b8ab6154c2e8432783c23cd2173c35d0f0618743ae42d98e9a0cc2110c7e321e6424c12c8fde8397072c110946106b2) (q (ReplayFast.packedGroup 6 0x21222bbc1bb00b62e5a0e8c12f112e244c1878343125224dc49d860b24de24d41868917056216da0bec1d124d205f448941d1868a1dec009855f06da0c340cb906082fb04bc44b83450ef60db4186817c82970304260812f0aee0744181814a83a30c0c37341c983760ac404a860b1a0905f60dd81c903a225644a3896312ce025402d8a310ede05f42a046e78376225c4a689c513aa0724187834313a21d84186897500b61b9c9c489ce8dcf025420f860b056216f494145778aee24722dbc5bd1c3915de18184c08adb0bfc109414ba4d22532060c4c1029603020bec2b1259d03060a880190016023c09781b5112e0de41bd80810ada2fcc060817d1316288c15180951f663ee47db83f701860cdc3ce89e70de64bea0bec08102a20064005808f036a15dc04a841d02fa017c02e891682fb3bcc0be82a30eca265a2bbca3512fd03062b68bf3025e02040a880190016023c0da8897018215dc51689290eca108c02e84cd261206140be40c1944624d427c809506ee0de420c805d1dee030477c839f23c61e7a2bbc1b50aee0254040837b06fa10743b2917d02fa217c37992fb1c0201744988be9124115de1848bf30c3a2754537841d26d638d42d9925914ed15b60a880190016023c2ab85650c0e2ad20a5c151098204bc00c800b0a2e023c0a58081061a15b4533893513160aac02d8ef28adb04bc0a8814b0032002c047830d068a02049858ef5126e016c4c84281a5ba38020a5c30d0ef600642b2837b06fa15b41b6833b0e32093c140814b25c915b630e835d032e066c42c920f0eba0bfc2b644f986f20df4088811308f7273421bc34d148904be097890517e610dc28c88d6886f49bc21b8345122110de00c800b02a2023c93785570aca1c1430383370f0e074400c8565086e093c8658c78825f04bc4848785152e004c00c85650abe002c047847b208a093c972819706da13dc3938eeb09f113de16d8c7888f704bc4848785152e235c00985570abe0dec1be8be908f6217c2bb9389032e234c90786e7042616dc18584f68dcf0c2418988e7153224322dbc8d70372004c2af87f7042624441858b11121915de54b88d7112e23dc19d9237122111ee54b88d7025e24241be837b17d2240409b800b0f0a06e4379888702b2378c23d89110eca1b8c38785f304ca098c7ff833720ca08d4925412f825e0c3c486447b8a3a23ec07d88d2825f04bc47783510ede2a5c46b81b9112e23dc20d854110be221c379886510ba182c29785b711be0c24473847b0d322444438850b0dde2402097c76f152e235c0dc889711ee106c2a088650c1614bc09785b711be0c242bb88e68b6f16f41528dee825f0df41bd8be912020c5c37586e70606239c3b781b90a822184448880106de234c267812f26fe4e646de80f70b3a16dc68a4a97912e23dc297837b06fa0c0c4738353061e24343b58699152e2424305841b153e217443686df02862404371852312212a7e3b584cb0a752a5e3c291e7152d2a665f989050ed64e240cb88d3241e133c0f9942522d92a5e2b2830d0ada4112542ca8514d61dbc5384a858ed21dac533488f931629ac5338935111e291253cc4d50e21294e09b8430946310742138a2692bb25341a6895c914f1d041b6488f8b7a428a42cc0190aca1d3437b824f24051fde3bd80130abe223c140833b10b24e243fb8df28503007400980190aca157c822824f029e084c9728197035a069417f8280911f00642b286f70e2e093c9c4819725c921663bd833b2aa24a32260c8f3098218744538a0a8f8b21643e289328e231a849ae466d86f20df434c869709fb270c1a689fe8983225c4fa88f314621c44503841d0386025426085f30c06285c3b2854110be218c44387a109fa25540838a0f1c6a23cc4be82a3111e031227ec1c30eca150442f86f306f60df48078efd0eb604c450186df09f9041e286851f140627e433c81068983225c4fa88f314621c44503841d0386294c291850d0a3e285c50189f926ee1b8c43087b3105a2a142608a790cd92a165298a3111e62a1402f866d8cda25f2542c523142e1c4450388f30386143450186e30a3e27e4260c4c1141d29e652e889713ea0de41be877d1ffe16cc97789ff069a270c406892494bb13344924a5ba2fa14f450b84bf14af14744fc4a5392aa225c4fa88f314621c44503841d03860064005837b06fa023c0408a530cda283c3b5854110be1bcca7b89d917d238045014a5391e625f451ac05f05463bca388c8f30f0648b4277c517142e140450186e30a32255409b851113f200741bb800b0be60fc4040900f0f761f0c42788a909de1c44086845708a63dfa518ca0b11e6229e15588a692731bcc9d0892492674c5c49248a791e6229c02e8924914f282c47989330ede229c503493391e6282c44b89f5083e02544538a07038603143d0886326863e22453c89713ea182c20f8095114e03143cd87a31072220490d8bc313fe283c455c6a109ae4d72453c1bb1249225e3138896913727643718be91405225e1bc837b0162104a447c8f3124a016c4be4883897e131c49a4879847620ba439c61b0815210e4798291134520ce1bc837b0c12182c2098a18905f4e6c9ab8e3c904f0de41be811102261fba403c0b12401200e15b82c11b7a271a3f7c9c7069a28ba3f5c1bf1622201c6de47e3a3d6) (ReplayFast.packedGroup 6 0x3b5c4218483069a27546de8739218a16e44188657075e0eec33e91791aea2212421c53909c520ee2578837837e1dac29f88610f6604a40e8c37906fa044c08881d090631dac257837906fa1aec6ea872f8d320742388c4af27e11bae1bc837d0d2e1a644ae46e78c2a38a235bc4af08e6104a34dc4af01be4f2c0df89128b6f0e8435b44c5882612be25784b3095e16dc37544af895e14442db86e7148912be41884af095615a42ab85650abe1314388872f145d131634d84c50b6e292a418c883146d20361a78355018226ca3fbc38b1a651f2e3b8829d0c7d1f16305860d0f2f288c44b89b2895f144425d84af125516de3e285b70a221e5c49545b789561c4428887970b6d1f1625587110f8a13342688a6a8f8b12ac3888935099624ea3cbc4c709561c44262893a8e5f131c49646eb8ad2155c2b2855f0dd51cb628f851d12dd1c2628c896a8dd7133449646e7897624d234dca3d09a224aa336c21b04323cea31ec6e30ece1c32310c2a7010237822dbc4d1147916066358c1a8aef15dc7d5825f21bd15de12982591f7d13f60d1875c89df1604a5d44eb862e0afa26cc0c1135106061bb837906fa06041d091c708a64732256c15d036a2b2a1e8ca47084a23f2000c001106e0f4222cc7652611104e1bb83791335100e82482191e4d0bb61bb837d2002467481e8455239107464ea834d14990726131807f022b17cc66e41078392281c1bc811506f62a4c4fa84150182268c04f861514ba14a40838a1706aa0df40e8852312aa06e429e885d10721e5c201838b0b6e27fa0e8c107142e142c50181370a46255208ac115140e07260838517142d045647980c1022a282c0e881c313461dbc98f925e822b041c50b837706f6180c1f98107142e002c00c8523011d041e0e481070be6104c503837706f6074408a88f283a3109c20e8a0b025e27d20e4c413140e1d9406089a305da23cc04981c30a82218c3d081d100fe072208ac11507e50bb608a81d1820e17cc55a41c99086030a08ac1c901162552083c2ed0826281c3b28529039225542bb80c113460d541bc837d03a2041c507811510c221743d9886d08b227fc1a689c3124a2034188897c88b31a6c18389c2822b15dc2098a070eca074438481c912aa147c4fc811506ee0df429d845908a246220e8c1c912aa147c4fc811505da104c50387650a5215dc06089a306aa22a444f886510da14ec34a84ab095a4d744ff411583a2282c2098a07025e04520e8c62b06ee0dec0e489550826281c275808b0a3e0de454989f509b203044d1860d0eca0df44bc8a5d124a2edc0df85b327a23aec0e889fe89b30de41bd841b09b113ae06089a30c1a18ac47989b70386109c31e4413839214644aa41c98aee03044d183550392283c336876105da104c50384eb09de22b4405943089df14ac2808a0289d713ac2bb837d06f627645f48a03026e072450787610cda03044d1835505da14ac45884ef0f96188427e89fe8c430de41be85b7869a270c08889248aef0dec1be86e51135104e17681c9141e1d8433680c113460d541bd837d0a5206e452e853f10ba2194438944f11350bb606089a306f20dec3048615081627d20e4c4ef0392281c3b282ed0826280c52e8a7913fe03044d1835517f213f6089892489df03044d1837906f6024c04f88f309b32a4c4fa44138a0e0bb60e48a0703721d941bd837d13f20bb45f489d9026a104c4ff84ad0a7e217c379893288270df41bd8be913b204d41bc86a1136212a449281a501f6104c61689f485db07240a887050a49072606089a306f20dec0e48a0b115627fc28889f90a02280c17692eb11e6215441d8a932a7227d2176c137036a1f1497541c98182268c1aa837706f20dec1be812f13ea2494297809f03660724479850109de144450183f313f204dc03f80fb02ae1eec427879725d6044427e41c9924a04bc4fa8151003a002c1bc837d2882411c28084d713f2043450189ff01f60e2cab5412f86f20dec43940c185da03040e49241142e15dc26c8a0b112e27d42ab856506f20dec1a586070bee04ba2bbc2ed018207249208a1709b2282c3b189550aae15941bb837b06fa2fa450186070bee0fcc03f914f09d706cc49244d983920304176924112aa130450381b9260608e450b837706f60df426c917d1662217c4ec86f317d2280ca0a8e010be61cb226cc0c12482130450388970229130630e84d885db072406082ed0a16499c19d80190aca093c9878759014a18840e6835d003a0ddc2af8379029e06bc8fb909706262e72176c1c912aa145c50381b9098217cc44b89f501820ddc1bc837d082a29743018a0b0c164e141f8851d0b6625e41768eba8983145c52b8ab500fe281c0e489550a16280c09b81b9112e27d420a8a5b1272217a176c4dd03a320c425441c9a02e03020a5c0cf261d04be8af916307ee45a2060c4c1018204bc0a5417d811e31e2097c2ed025e225c0be81c917e64eac4ac896f12c6070c20e87650a8221843d9830d128e203448941c985da05f4097889703a213ac4ac896f12ce1d8c18681c9128d13ae0978343061e04440dd835305da225c009855f06f20dec1be926f256e2a1418687430e821d1410981430e5e0a242548091111e14a4518854110ba218c41c87970f4213ac4c8943314e113ae2bb897f1306261c4c9932109d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25645a589288863088c2b4855700821a4c009813d003a002c1bc837b06fa19e422b89f117d2298c2158a4d088228b4086852c844715a42ab80410d2604f400e837700160dec1be8223230a461c33c8457204204341a8c4af0a3229bc41b894285db1a646ed422386f20dec1be822308a60e748d242238ad2155c020869306f20dec1ce91a681bf1dac29d4019819e1932009c0130a32088a009c13d01be1d8400c8041095e256c3758013020e244c0de94c7281d004e020801d0016043400c835f0182252c020895b0ad2155c32c869300260ddc2af837d05da253410a8eaf03ea0c344a342ed803215a42ab80410cb21a4c4ad84af05da0de41be834d09c1088e1118019027a037c4b1804112b619e4372869a844704f406f87610dca0d4402084af044617e451b852927e2050c0608a190c2226a2111c50d027a037c33c822308622a4423d44318dca19e43b084af07f31c3421888a48447037c09e86790dca15a42ab80410cb21a4c1bc80d714a214ac09f8437263a088c533812f144612c41fd83f9235d12c63b086e506a212bc218886e844719e43b08222886f035c257885308632244a074143895e225c0ed812f135223ec51d8f890c1a4b2206fc659003225bc2868659003225bc06f81298a3229ba06fc65914c614ac00c896f01be04f425883510ed6050c42e886910da04a44108430825304a44df41438ed612bc21b853a81bf0dec1be86df0dde050c53140198082196409e8135003228fc06f8a6f151a250a218c823018104a630a860d145a04bc53a40df827a0d4432c8019008228fc09a84af0252037c39887690eda29d4060812f137e28b404f894303a206cc07d87c682531bbc2808a6281bf04f41a886590032010451f84b106f20dec1be80df145a225c0978501137e29d4220812914c6183435b8a4c81bf04f432c8019008228fc258813501be29d42808a63086226fc06084c10c422442218c52f026a0d441bc837d0c2a027c4588871102a2284526834d13aa250c0d9843081bf14bc09e83510cb200640208a3f096212bc30588b10f72250c0e885208033037c020892b01be17e409e87610dca04d418b8351008200642b2824f0d7e26a444b80c114325114310852f102e23ec43680a510664c0c51d46bf904e06cc09a943110221f0c926900f1432076c47d40df827a1d8437281510ad2155c02086590d260c5c257801d0aca0ddc005837d0cf21c3406f88a5113e2244404810d1c0640741a5835706be030435f85010f0e1c0c35d8b9f0d2a03e43ae46bfa86226ca35bc851114119f63b485bb21b117e609e804106f20df42fc46598a2e16e2308c61510da217420a853a8bf31a5c34c87ee8b73010425784e5082504f6257813d082514b61fb852c8b3b1d9481c92d127a904f609e859b808213922b9d03708a6408a09ec0410ad2155c28b8693027a14644b5812f1452010451e801d06ee002c1bd893b021a03ec284852d0ae6408c1fb90208ae7114c1ce90368a5b0ddc1bc902b08a6407a284c37906f60df4816902f07ee40a209ec51714ee140452f813d0e1229c42ab856506ee0dec30385f707e601fc8a781b3127510d62e0843489f310542108a268973217441c8861109612e41c5818907fd010628e804089630de41be86970e5d10160e18404886f10dc2108a7488f715a42ab85650abe0de41be86970d3224b41a6891c886f10540978a2c84df18549e8422381ae203425787c50b760f3a06bc37906fa1a5c34c847a8083010428880d70a3e258a100c377176504f63b1876114e104a6296852b1481035e02080d70a2229ba06bc0410a2224d453580d7120a04f44d981db1446027c30a812883b70de41bd8a92827b035c482876103660304a22881f102e20643e18809110e076c53393ff0279076e1bd837d260608e4066937300fe279c5f4930514a1035e27c84af01ae04a43e28a67025e288c30a89b301820174a664129825204f62838a5082531d840d984f9101a0de41be852b0dc604dc0c894af10e2273434b843681af0254049879680ab1e0c326404181ae16e402080550e22041c2838a5f095e1d940dc853f10c2224440087b306062724a0f87392732088c186898682030de41be89c5069a286a06bc5b90082141c49880558dc6015403f84af0eca06e429f885f110e0ddc1bd87c880ab12bc3b294228083010428f89128083010428f896a808306fc2dc8765095e51c42dc837906fa01041a68539095e138c2094041837e1d94257853f10c22244020873901ad01060df87650a5212bc1b788010082015406b81110d3236f49cc941f02521aec0ed80d90ae6088c2ce8043004648843d387dd01a621ac29f8e7504de2174308944e81af147c4a640558cb219d435d4041900212bc0df837706f20df40208129022225340849025074640a2020c4af037e1d94294844f06de008c29f885d10d2010406b81010f4e034c100867d027e04f413788c500aa1e2a137c6991b7a17e435d420186de0dec1be8be90a12254445e894d027612c4a0f4041909e008c22784af06f60df496c867d17d214244a886eb129a513c35f8dbd0862507c137859b01b20104111820102021eac3f0467d895e0ddc1bc837d13924e641d783bb22f116e639684af128606fc53b876b0a7e218444888010f661adc227837706f20df441d80f501ee) (ReplayFast.packedGroup 6 0xc0c4cc8193048208fc129832f069a0aec15c81f8869b078c881432f83be42e20c9c919068a0d0c4de819312910cb602d8f1085ef25c44dc81dd136a0dc42de908484e309c417b419383260bb618689708327064c1818998832705344ce89b90ec206cc0c980612841064e37281350f5e1ec440486f3110e4dcc0ad825d0e1d05360f181e1066e0cb40c988a7065d04be0a6812e857b078c0f0833f25410a1e5568aa7096a2aa2111c48f27610806198832d0bda1e3a0edc4d1296907463a987450db9050e4cd813d828604f41d8839f1ec9060600586fb0dfe426a0a1c13d1eb60e947ae413d875a0efc1dc9176825f078c0f08701066904a60db81b511e1041e30f8a9a8203046c35693911da5037e33286610e162a9206ec4272679002e257841300161b6c10040d7903a0d82060c081008308ec7cf401d968e3052009c3bb21e9002e2dc85170026035c4b780df0182041c2b4855700821a4c00e83770016250c08680fb0ae6142206bc1010252004e060813d0cf20374060813d0cf21d840808013095e0dec1be89e701ae2fa452886e307f1040602084c50a72139206fc0c1027a050c06f8679145a040453740df81be050c06085690aae010434984af06ee04bc2cd8ea303024672080c897027a12bc4df81db025e244453a85bb0811037e0a180c1020e004c09e84af06f60df451689dd14462fa406f8a1f10c221744258891109e074408086970856122c0c192d883a312bc34c940e82870de41bd837d03a211040a141d18182041c2b4855700821a4c009813d06f60df451689dd0cf22fa48de8a1f0856286c28c8436828703040838013027a010400e800b06f60df406e867913e229344a18be90a32298c08684e712dd037606081070ad2155c0208693003a0ddc005837d232246f422a85730a320432060c107002604f4020837b06fa17e44ef8a3f17d21d84519852b0dc6050c0608a19112e076c09789a911f628ec14f860d0b7647f2060c1d1020e0dec1bc80c123460e8c7b640c183a2041c09e8041147e1d841be837b0026277c5f48a330dc603740a1852b0bf2232c2b485570d260dbc1e482870cee19d415e851912b6030430586130c2a0ff451d886b044626a4260882511f60e0493b802709590306020814306fa0dec00989df17d228cc371852b027a1d842fc887110da20f440b8d331352511406042bd8082050c1be837b0026277c5f48a330a5617e409e84af07f60e8415e4287895e0de48d783fb07420f3a0e8c107027a010451f876106fa0dec00989df17d228cc37181430a5617e42b485570d260ddc1bc81d1079245dc1fd886f10020e34495918106ee0df40839189008228fc00989df119604f433b8375100645220e8c37706f6460a06ec37b020e0ddc0e8918303a2041c257813d008228fc1be837b0026277c5f48a33146e037c42e8839109e4c740c283ff0dc613b406e852b0ec217e40a1886d0c26183c430889111960dbc14386770cea1f3c42384b908650a1e09e8041147e1d842fc84af0b6d07460208a3703a2256c257813d020e28fc1be837b0026277c5f48a3301be14ac3b0885d0dc617e40a1886d0c2a26a406086130c1e217c44388cb0ad2155c349836f06f20fec1fe834d05da0a1c8158b4523710a1e09e87610082232c1b786770cea21ac412838124ee009c143901711f50d361bb837922ed0bb631e82238cee19d496541d180820df41bd801313be2fa40a8852482870d3c1aa84d8820f004c09e804106f60df400d81d10bf2277c51f8be90ec228cc3718223146e050c50c81070a49050e44b814306aa26a2083c37d06f62fa451984af06ee107420d88fb1476022c1f985f30b3a041c19c925c844701040e88a3f06f20dec1be82ed069a11044e38a1912560444111851912b5088e020837d06f6004c4ef8be914661b8c09e87610bf2006c09b81b30446105c20c89a91476130447d42ed808207441bc837b05da28640978a931476109447d42ed8082105c20c8a3b11f61384a20422386aa1b9a0e8c5690aae0104349835103a2088c176839d08aa010400e800b06f2043481542ed86a20de411185690aae010434982ec844707441a88041003a002c1bc837d08a6117c1ce810d205107461a8813d0a32088c33c845f14de250c25781bf03a24af445a42ed86fa0bb2111c35106f215a42ab80410d260df411182ed873a46ca111c50d0a320d4411185690aae0104349813d08aa0f4423d842b05d90f461bc83f7205605d48b0435187a214341e88223027a0ddc1bc837d086219e428c8a6f06a245e41fb8a2d03b604bc488842714e90d4633c845706a110c62b4855700821a4c1bb837d232e0f441bd8379230211ec215813d0a320bb6218812f145a040451182ed125110c6020843109f2288a218c37906f60df40ed844111fa10c4522447b80820de41bd837d143e14640ed812f088229444808431884e291a1e8c2230ad2155c0208693027a0ddc1bc837d07a2465c8bc867907ee28b40ed812f1222109453a43d18ad2155c020869300260ddc1bc837b06fa10c48c083d10a4a2fa44ee89e703b604bc477842713d50f461bb85690aae0104349843106f60de48c0813d0a0210dc1e8842b143e076c097847b12010f461bb837b06f2460450d81db025e0f4223dc425148d10de1bc837b06fa120c2208101145a)) (q (ReplayFast.packedGroup 6 0x19419b89e901024d8c91d88108d3718dc483851912ca06d4512812500ca0a4404084470f36490c71e823b067e27a231bc5190c6e077400b81e10012023c3018a588c6f07740ef86370d36236c23d923c8d370c341ba8519061a18dc46a812911e2243c09281dd002e0784004808f069604bc47f86e319da4db234bc0650126254c50081b5010204dc06192dd201d18de03282910a32005c004808f05ed02d60088561072e005c004808f00ca078431b80b512ee251411d80811f591a16921825d1c79007602e801c8cef358c475467580ca111c9ac87a313de2204459466d809a39ba332c081054e4c5203ec07d0bde0932330c0af003d197609b92d929ba511232ccd1b0c7b48142d846378ac215642eb461f9eee466c1da91c080a315842d385a500a2007a309ccc3151e34ba308c28f24c916a62d48f6e8017002c383460f80161a122fcc00b278d151600585448b73002c770403b801600ea2dbc00b1d011676005869e8207002c081459b8016426a2b9c00b179915be0058e4c8ad3002c73f4565801650e22afc00b2469155e00592808a77002c94d452d801622e2290c00b11251426005925689fb002c37844f9801647c200fc00b003d13b6005856e84e3206c40b8801101209c2273c4e704a63ea2273d05904aa3e32262c4c51f29136612f82611fbd131612f82611fdd12fe06c86571a2912f645f88c9063a23321fec3fd07e512e63a6864e8343068427e445983721162259c2b30cb912c63b38f28895f18343e544358d3210d213bc29704ed12b62c28dae88271a74209448b8ee62baa1c8c0af07210b9e29882e68887135c221447b9dca0192229c0732159114600d8e5a8883006c72044378036371a218c00b04d201948c9442b83664c5a137c4b304dd104e2ae94e08813182c66940c78846031a1ffc1b316210ff628683dc87f70d0c09243f985be04921e8c1dd03c22f5a17bc1dd03c20bdc86e43cf8c0631e2176d04f05da42ca1e4c13f24d90e3605391fe86fb078c0ef8111022625cc2a4898086f707d479142f38fe61fc40c882f30e7d0de64eb813512a50dde50288f1083a27ca1bac065051e0a44478437187e243aa1a9c6df0dc61b94136434d86ce3ca4481431b8ece3ca48d588d485e30c144e042ed84363cb215dc66d20c50a5614a81b726d908764a7808111d505f62b581e30ab2159c0ef85610a920c1c25e40b583ba077c5fa409183ba005c0f0800902f901960328091016a47bc1a682bb083a0dc448340b58122087403280b503be07848f79447243a236c3048907061a07740f088f1038a0aa486e906b04b62e8a05ac2ed016a087403281df03c2511c90e82830e8a065c178897b06da07742ac80170ace07840048fc7068a023c3ca42f180ca0bb4a23875322e607840ef874d0eb21d1490e835d03ba156417889c106263d9c11b42f180ca024417681e103be48741868a090ede07740ef83111246283426794a910c208dc4488b1285db438404842bb85da077c0f0921d1449024615d806505da288410e898906e22994305852f03c6077c0f091ef288e0a0c481834d0ea61d34048819f22e60cd44e589e505e20c3450242f186a6078c0ef81e105661dc40e0910721ba42ec18c831b05de0bc4951437183be078490e421d80ca077c0f0921d04390c9ea218de5064d0dbe00b85670ef20fca1a8c7672191087603282ed23de0d4410e834d120e1074512421d8ab2158410b81dd03be175410e435180ca47bc15d81dd03be299448182b1247a0d3615d806505da0d441a6890286a30aec03282ed084e107c510434fa3ea4c041a6c41b11e90cbe0f181e11db50be652782f912c100760ee81e100390cb6040831c864f23fc09788ea85db02c431383268577146403291ef03be078490e80170012145c047822183ba078463c814d8ab2159c303406583ba15640f0800905760194197814d0c060bb41d882210a3a0e1a176c065029a180c15d81dd03c229620a6c9b5029a0194210834c829b05344d0832d129226d471b881d10fa0cbc1768065057604940ee81e10a2e26bc52c8ced099612fc259871f0e4a18ec4dc89a7135616cc7f2432f80ca0cbc1a6c517135d0cbe176814d25322682196c0650692049217bcfbb04b241aa176c065057605344d081dd03c20aa415a8603136901960a689a100ca0bb415388e1263614644d28919295626ba176c2ed135a143403242ed937a05344d0876705ee0d9440c8887103e205403281250c7a14644d7929905da0cf44ce42ed937a019409f92d908a2147c4d34065829a26844de8767024a0d2c09789ad0dc60bdc17685f300ca1c3a176c2bb03ba078463c42bb85ee04940a682bb065a0bb4097834a865b002400b82bb011e25241f8814d1342145c4d7832d0de620641b38e37054226d44b88777181a1932196c2bb0a2e26bc4a4807f1c02142c4d642f7829a26840de891885db26f44d6814d13421d9c03f82bb129204dc31b815a857705344d0808b0a3223844d782a703cf108c980412583ba07840f383f117aa0aec1298124857707740f08241aaea421a0f3c1dd03c2079c0fc823f9f0e095482941f984a6097c7d141e783ba07849f941938de620641b0414d85da0c3c10b891903ba064c0a682f724ba0cb4470414d8326077c0f0814d216a086486a414d83ce07a4461814d133a) (q (ReplayFast.packedGroup 6 0x27cc4ed81b501021f942f980c5003a249a061c0c50832030a06ec0b5018a030c09280dd067a045c515841d0a3229b208bc065018a045c4f989db053612c440b8809265a28742828a210186108c06241178a32030c062841d06ee27940e08767022d037606280c3016a1064062806513e60a6c092834b025e255c51589f3065a287205ac30d024a0cdc1a180c5061e02d2062c12500ca23d406e890f018a05ec46a833711d650c411d880f0fe238f4186847a82f70fec062c17b11e2037448788f5018a241c0e481c50a32240a0e4c8f10ece045c475832f0e821d34478876706ea0d9440c8887287a0c9a0bdc8f101ba243c47a812500ca2354094834b06ea04bc18d88ff102e0c743428de481bb23d406180dd11f2144c0bd40dd818623d406e817b882a240a08bc06506ea08ec716836481bb03144838603089e156400b80090a360e1c047836e818b030c212841711e9030e032826d022e09bc14f80c502f6030a062c1c301260a7c3b7860d107e20e43d2885d10ee03147c483c30c7d030e137826d01ba0724718811700ca0a7c3b7860d0186220431f83ab080907260928065145627cc1a3833b12ae0f7c4ed40c383860194049829f024a1e8c06181c9145627cc1a3808112ad07260e18093053e1e8c062886503923e22137c0dd024a243c137834511e109be06e890f11ea045c032826d053a0d9c40b92431c7a0bcc46a8281044308ec47540dd84da045c03280dd04420a741a7422180ca23c418c88d522fa218c43e88b281bb045c0e1826d0ede01942fb80dd00fe1c14315822083930eb4718417b96ae0d9c40f881d0f4621f442b83c3095d045e08b806502f609b414f862b0ab2159c30383d0822f01940bd826d022e04940e48347067625844a783c90a06257a0e4c06502f6024c136829f0c1a07740f0826f13e63cac0e4944a84df05ec136811704de12cc4a9426f8e0a0194136829f096609da0bdc11704da18ac092806511aa240c137890f068e0d04ab6827711d605ec377850511fd09be31583192ada09ba18cc12500ca0ce433b426f80ca183447885f7174606f4468411784da09bc08b88f5120623ac09a80650526358c11d890f1c7a1fb4405831f0dde140c47f411784de09b40da8117010219d208bc26d04de0c641e7877b002215841cb8357036a0194049829f04d218ac557860d0ad602041ef844713ca276c3cd87a30a6220e4440921b178627844f685130d42135c3ae86f5022d0f3e03283df13ad0c6603280930ee21992137c26d04de0a040328093024a0204a2582bd066e284a140c1510c56049403281dd002e0784004890f0676023cab688f1022a4aba137c12f04da09bc032826d0c1a0a7c04993c084df1d8c03288ff0dc617dc93588b284db019418c8093079e09bc31b850f0c2a070c136895712a60a445ab8367103e1e8c41e86e5018909b60e1806505020a4404084470f42218c40e917d06ce284c4eb86f704d9185630a80648a1f0c641e7826f0c6e0194287861593ca2584040812f036a111c527879d026e14a6379900e8a1f005c1378009011e019418c83cf024a07740f081c30a1e253c148812f0676257c4b681152829143e0e1812500ca0a0404084470f42218c8be850f068a27ba287c125025e0cec5304281838601940408281088d0c661e78637024a240c475833706ea0c621e7c26f03ba005c0f08009011e139c00b826f0012023c31b80650c2a14a428783cf12c208ec4fe9430879f019411d80651c7a0f3c3f9461584de18dc03288d511ea240c0dc8135047638f43f987ed10ca202c9b1872b0a8114a6137863700ca14a45108961047606d40408e3d26ae111a294c0650126005c1378009011e14a430a895713e61dcc332461580ca08ec4178e3d0102490c98689528a53049403283450a1e1adc4b6450f80ca0784060895684df04941a1826e879f01943b281c310ca1e8c41e95650dca49ca137c69f0d3a18dc137890306334c0447842f3824a01941a0850f11d6369c47f426f824a0194137827705e629b4510834113ca08ec71e87ed0a1e202c9968a4e85e701940ee81e10ee64a5403f82f3079e28aa179c6e700c909de092806513e6284c1a089d7047638f43f6850f10164cb4500426f80ca078c0ef827705e6070c3b2930113e627042a4826f13f50bce03281e303be281451089cb0ece15247948a43103e20f43fb427780ca0bcc5028a210ece14bc30a92951e52205c40c9243110e38f413b8989063227940978a4f04ba4f5218cc1dd03be513c34c8a690b9e08da179c06505e62d5c1b3881f0f4620f442b86e5099a249a179c1c300ca27cc17989d7025e28049bb941510ba218c92187a11c7a09749cd42f380ca18541a98765038614a4049835503c6077c0f086bf141a0c444bd81f504ee42cc85b831905e51afe032861506a61d9429483550d3222c43fa8bc48d3f0fec1ba469d8c6e0194483869d12ca0a44092869f0686282234fd30114c91a7603289070c6e2994512869d0d3e29cc35f8a090dcf2d5c1b3881f0f4620f442b86e5875a34ca35fc12500ca0cec4f486b7810221e234fc08127cd1a76483869b8522019231bc0650a3218dc483869b052229cc4838965036a019434e8a55025e27a4372813501024d8ca8b84468d3b241c4b28065012604dc371869d14121d9c332469d824a) (ReplayFast.packedGroup 6 0x45e76483c11b4504561ce83a91b1d037606e8da3020f0e946cd40dd875a0ea476440d78a6214d436d84e2818b041c73c8e5c8187075c27740c180063ba2029c0531a3d02d61dd803e812f06f4a268a8f03e616cc11b40938eca4a3a048c5fd0c0213b2029c41d083e3502020c68b0d0213b200ecd1b1da5006e2d0858711b20e5c69c8940802f05b49034011846a4332004c0db08aa10ca000c041024a014c00d8001066e247a000c00100ca007414b81dd001201fc12c82f701723c3a004c01700ca08f40208001003a0a5c0088091012e024c00440178002019400e829703c607740ef82bb216d002602980410002019400e8297024a005c00480b5011e0cf448f40b585ba3df204bc05300820004032801d052e049400b8009123e0cf404782df1f89024e06c800100ca007414b812503ba005c0ea81df0012195c15f87fd012605dc04740939f0a3e640f481f70fa1024609288c7119e04bc19e84bc80a701040008065003a0a5c09281e303ba077c0f0805b1e5a3cec7878f23047a07a412d825903ee0fe416e8f4d1de63d3c78383e9097e0dcc7a14041800200740208065052e07740f0805304364ae2029c06503be078411d90b280830004032801d052e078411d8f2c803b006c008890f0002085c23d812500ca077400b81e1001208ec475812f067a0cdc47f88d5011e23c437181150529006e000821708f607740ef81e105d90046000821708f60044000812500ca07740ef81e1057a0d2400e894e8023000410b812502a20d1415e847b0252004409a837911d6006c3d080d68023000410b806503ba077c0f082bd08f60044475801d84760bb2008c125068a0af400887a3002e0544004808f0002085c23d806503c2030400dc0650126005c0a88009011e000410b847b03ba077c10e93bb115e086c7cc40118002085c23d8065103e004404980b506c2275a008c81f1022000410b847b00ca23c400e88ea8003049403280110036243c1a282bd069223c447588d5036e04d41ba80011022207c00ed2f526c500063e1801b024a004448783450692235415e88eb026a23c40db815b0036004448782bd11d604941a488d5026a01941a288f1036e0dd41b0881710124d8c376932d11fe014c18288e50082062413882b9012e026c11d88bb003a0fd40ea81e1010600041e990da8083006c0928011121e0d141ba834911aa0af4475813500ca08ec47881b700a60d5405a830506c2234447288170222490c0c8873d04e9006e34d806500a6049400b800901220d1415e8349011e031400d894f00823ca440b8809265a142c4af4041824a0d243b6831112d1006e029812501220d1415e8349002e002404780c501861a6c0208361103e006c09b850b13c5006e040806501260d543e187a302aa22bc922801b0322047c48f4041810204940488349002e0024047869b00ca078402040c581861a6c032809306aa078c0ef81e106f2254c4eb8081047602d46db8fa11f2e064417782f0818707040da8952812300440928091038206d4509834312d90246008869b024a02444f7812f067a0cdc530896d026e02042958a1300ca024c1aa80c3115e0d8440f87c30322055408f893e818729844b6813701024b7a048c0110d36014c0488135027e25b42868a608123019411d809303c202d4220806506aa0644048830513a502d6032823b0fe6204413a873726c50246088893e8023014c008830d06e900460298011016a241c3828065024a15642b381e10c0e17dc04890e3067a088205ac30d11e21c1409280b50186031447f812f0a1a0d2a062c1250ece0d3440c8887103e1f0c48181c5117601940f181dd03be07843718da711d60c9c94c91d10e1a0cf42fa826504ba05f446a904320a223945de81ff097d030e05a807f061a23c43b381dd03c21464280831b11fe20643718887022d02d618688f1016a240c28c850111aa0c7447f40b5861a23c400e80650eca18440e28819110e02d4485877d0b9e49e42f98326816b132c94c401180a60c340628011016a1434032812501ba030c1a98a0514020cf43b289d7027e4d8c40888650846150206ec0dd03ce293a06ec1c10ece04941b288171012379419e80dd00ca07740f0929500fe33b206ec06508464cb44f240b5802202d44a981e712c102d60928705069604bc05a8a0508461a5a05ac081025e019404987670cca108c17c4011803a005c0048519011e140428c861b0022158406e835312a628040da8081026e403c3dd884f0faa0f1c05a8a0d0ec2144402c867913ed037609287050696078c0ee81e103821d9c1b28819110e03744af8621022e04c436f8334822f045438740dd838237940ee81e102290316382812503ba15642b381e10c0e31e40bb809080af02049f2405380ae014c4ca405788f6236c0328125002e078400482bd069225dc04780c11289014e46d891503760df423d806501262304092835503ba07540f080c5128a0d0c19e897b12ee11441a8823b103e206479690dd209e06443f380b900a6015c09d813904ce1e4c3ec8c06818b236c0dd837d08f601940498355024a005c00481510102023c21b80c5066e15c44bb40c582a21c14092897b06960c740978984818706ec49140b58efe47fc20581970d8e135c1cc401d816a01940628093024a005c00480dd057a0d2404780c312ae)))) (q (q (ReplayFast.packedGroup 6 0x3f4c1f590c31f9d09461dd8fc883ef08fc2f381f903ee0fbc12892d3183a160c30382c9051202b428b92891cf20d068ad8f550746454a164c0f90da6521213cc62d0512181407c85570cfe5212128c23f0bce07e41ae812504fa09442c185a70c0e045e2e8859d022d09460fb824187de30720fbc23f0bce097c0fc81f725a609042c18250848307e40fb92d3047e179c12f82411f921634128c6071f9e145c73c424184be09047e941f7847e097c0fc835d04fa09447e9858303ee169c1cf425184be07e41288fc907c23f3c90285b1074e3f2a128c25f04830eec77a423f84a60dba0fcc1f906820de416483570f0a08fc9b382412a961e3c03985530bda047c1868250848308fc0fc8240847f0de41649389032e0d040fc8643047e01f49f591ff001a4a247888347210108fe0fc823f04f20fbc1a9907c859307e416493671e2240647fe42c983f20b241f793ed20fa09e41a9c3b51e210b261bc834103f208fc1648353019a3bea1bcc1f906820f241bc8f110b060f3c11f83ef203241f21e7c47d24ce01121e4c1f926ce0d04706908704ae414caa5878f0ab6154c2f6839f823e17421bcc3410b0607e4788837907de41f41d183b920fe420c1bec5a51bf50de60668e1486ef0634276434183f20d04842437581c638521a7c3eb20f90d0684083c11e2107e60fc82611eb2097c7ea9169076a0fb48ab41f983f203349f68253068107e61a7825f04c2094c0fc90eb1d1e3f54aa5878f0ab6154c2f6811f0bae085c7ac855306e345a41a6c3bf076a45bc8ab91f9006e0e1c80d9207291a113c231815122ea45ac2bf90d083f30d3c1b881f927da0d320fcd26f04be07e403e93eb059201dc7cd821908fa190c1a98fcf23fe0a5a1b8c34f04a63bec70a823306a60dbe0fc83419e5e0fbc1a090e486a7190c9f585e70bd601e4199434f84c2094c1a7835327da0db68b4917107823d621a9d0eb07de09e49be90e8869f097c7e9825f1f9e09847ea83b307d63f221a6c25304c20dc2164c5a7024a4fac2f38583001a01e412584ed05921bec19843499f9a3f2c1fb8fce868f0ea483f4341876a09e219dcc810526345a199c1250b8a160c322813b09d90396072801e80b304dc3718058865f184c675432da3824284130912e864f41d48ed9142863f1ed4599913286371c5c0bd43199e12174217cc5c501210bde3a187530c990bce5f7912a85e322342c042ef89aa12a43a1874b0ea61d5c32681a885db15fc94342bf849a0afc85242e3aa76133420041318c2e04c215fd3eb049a12dc2ad81990ba90af67c7825520b50aee5d48bd684b34d1c03f84e720d6096486e42b988462aea128c5d7214a05ec1ac825083030d640c080d6853f03ac00f429d8c3655a214bc62f0832108c619429598a6300a140d21107d2177213bc421091509d6266842316ad09c66f380f084df1dac0e1805f0f210526122814926ea480a005c58d001509b62c18e0a84cf012c02380ca847b1954004423b877e45a2110c61b23fe48147ce421d86ae0bfc17e81d503ff01e406541f78b06148477341e999361a4a01fc03f0cd9079e01f85a8828b00fc0a241d7807e17820eac03f0d1d072601f87de836f00fc32841af807e0cca036c03f00d906b601f904a835300fc7b341a3807e4272038c03f00e1066e01f904c831b00fc813417d807e1a8a0bdc03f1d9905de01f8cb482db00fc3344161807e157a075c03f01d504ee01f938c827300fc0b0412f807e4a4208fc03f0db1045e01f8508822b00fc3614107807e488a06ec03f2465035e01f875c819700fc0d740c5a40a4e9205ac03f0cda0e5a01fc0c5016a03740658e13027600fc09c8e17075e360a065c0c5016a360c1dd811f007d02d606e80d7019610b436d80b48197032c06e80d7022e0fac74b8107007e063408a4117822e370c09d8139007e37141d38dc8822f0994754813b027200fc1d78ebc81af032c6bc825f1b11032e0658d9b01ba032c1f680d7007e0eec74b40cb8eb21d1c29885370f1a032c3278e7881970fb40c680cb022b045474940cb831a0fb41da80ca820f0f046c740dd820e037408b803e81bb063406e4107825e041c01f83bd1b35041e0c681071b2904be1e183ad077e00fc0c68eb2819704546ca40c58196031411a847e81970b8c0bb80cb018a08d41f582e1025e0fb40b6412f807e36241e18e6481970fac0628235045e06b43ac82890e8e066c324830d01a23852062c2e302f6031409780cb05c205b616d816d08e23a1a0bdc0c507da05de16d8e86818b031423f416d8e9e1d1c298819b034614cc58e412f818a0b6c1f5847f1d0d032e06287470eaa0b8c36e80cb018a00fc2988535111a368c1dd8e9e819703143a3875505c61b741f583ed03361d640d687470a6214d429b888d0c8e032c73c8ec8818b0b6c0cd80c505a216243a3836d025d04c62fe864c825f06a43aa8315202a0c02062c6db061e04bc1f68589035a066c06483eb0eb206b43a3864d0baa03142d38288825f063409781311d6d056e36d9014827f11c4a2f413b88e214c429a86db09b504e629a85370f9a11c42a88afa826304c401f818d1b2a0ee47494131876e166206ec0dd1d6d03162988537018904be0978da307463a7a097c3ad073e363a094c5a70ba9041e1d68106823f06341d18e16822b045474b83a31b35) (ReplayFast.packedGroup 6 0x4f0c3a187410b6219c4231843b088d0476075803b067a08dc13d91d7046e04ec30e834e813b04ec30e809d04d503ae09d80e304ae0c44186823702761874075811d04063ebc0e94203840e09a4032827b001600ec101820500760b7c167813b0c3a09a4032835d0b26193c7758743070a091414f8670823b18741f0864f240a1e0c2d884e5174e2632075c03b023a095c16e823704f6081409d861d007a11fc7d782df06220c3416e826900ca0d740e982d109021c9c0758eeb048a007a168c5e709c60b44122922888ff0474188813b0c3a09ae7d784e5174e09aa101c717064a3baa08ec03b0682095c16f830d059e08dc13d82050406081c09d861d04d201941ae83ef08a6481c00380910c9e1d0c3c1867103a6032c08e849d1cd9095e09d80e3019a04ec11b861d03d90946009825704a111ee570841b15dd111e446898c88831c8406b443781e615ca216c32302ca0d2a20fc4f307e50df61be82a705522c32202c19b01e510060f38396827704ec1fdc2db00750fe635586a709d904ee186813a87eb39e43da43dfa00e267a1becadf0556346209dc31106fa08dc10181f302750d2657382a906910f3e26c903286fb4904188837c87434b8c2d8843e86fb0df411b803b01f20334102826900ca3b1c01b801f05d21ffc92a83e3240a0b7416785b101e62ce44c68ba7087a22321bec311046e0df401d8207073e08141d080cd08a60f3a1e8cf1504c209421e7c0a506ba39b41a792552762475c19f82df0f12165c29392968793154c7124263998a3dec1318ff8874f1b1436780d686fb0c34188837c873f4b8c2d8839e84d709ac12f8f1b21560eec84743a184fa189c73b839f9e2a094c009437d846e080c0f9837d027719ec0fb84d102760d348dd941f02222b6c40287b71f250df607c823703da03321bcc5eb05090dd69718e7909cd0dbe00a811c86db417412a8f90857b15dc15e434d958e0aac65e434985562b6209dc2a7055204ea1a3c3351dd50b46134806506ba093c27c82d086830c8c03c848685a30c8c06541f1854e0aa404b8ac8822f1c5c38f80d68077045c01d81f105a20db42c4924b248e001415f91d885a307c408b803b219a0db42c4924b248e000c16892d325120d1c1a6834885a316241b741f1822e00ec866929303e200141a093eb05a10d061b68117007607c400190cd06ea4b4c944834106f23d4c1ce8f5086f30ea41da915086eb163c1b7d29d060e4ab21b6c1170076433460e403b822e08d401d434d8746457c1318fca868f455c1318fc885a30d1c1b78b61076a09547e74241819e55320f7c07d07e504e61478bbe807704e41ba836d048204e40f793eb00f200ea0f7c347069a0eec1f5836e8077045c09c85e704960bd41ba81ef024a0c341688e1506621d0401d4375848203321b7cfc904aa43921a6cfd304aa43a2120c34d048204e41b6c30d06e90d3617482410272045c1b6825705a208041a694cb269109468cf94171ec60e847b540139e6209440098f3284a30e841d18f36847f0d3c736838d0b9907b61f783e9071a0b2209cc11706de0de411f825106da098c7e98125027207b42fc945f020a0a240d2819f06920b441e180f308c63f42128c379047e09421bcc3ed183909461a48c0504c609447e94371967232721a9c3531eae0dc47aa435386a645741d4916686a70dc41a9428784f60d3a11fc36f024a045c09c8289050a067c2f581ed0bf20b14198823f050d0dc61d383c11ea50a1e0928117027207b4143836f845e045a1a9c3af22b509ae7f4826b1fb50d3e8ff82c8869b3d6412b8f2e86933d641318ef4806b00d4929420180e608041244287851217e40cf8285050e17ac1628dbe868f3cbc12a8ef4850f163c02241f98b5e15b20fbc1f7055253e20fbca8105562d720b4c6890eea1ca209cc31101f1045e1a3816903ee04e40fc92d3022e39e493787fb046e3c441da83a9077e41f483f82870b0e0df21a3c117210107de0fc816903ee049405282e928ea0a243a680992a16155a09cc34701c607dc08b81f91e2242041da83a920fa41fc1f1813882d307e40fb81171e2242041da83a920fa05a483f434787e207da199d08b06663c4c1e0909086670ecc1da8f1c859316c47364287822e420a13cc279054e0a8c6138c2b096a308a13cc6fd050e0a84311404b80e6012c9da423f8e82193a11dc18d02da0baa0fbc11726ce420478883b5069d04e69029040822f07e4130811703ee04e4052823f051203e47ac86db047645ba11fc261022e097c7ea81f9047e455c8b48f5907c60ea490285b122bd04e60fb826104a6045c875825f1faa07e409c90c7043208fc8ab858722d20d347ac423f9eb20ed48b4413986ba09ec7ac942b0272455c2c383708273169c03983a30772457c8b782231ce645ac09c901b08aa030a0fbc11704c20db20b4c3e30c79012e039813902d2012c0b0413ba89a2b2208bc3f103f2045c30e823f0bce097c09281f72562411490792d31f3609140cf819704324e2416485830c8a0ccc09d84ed0b4616949188f8106922a8c1538c1e83ef07e412f8fcf1dea0ed41d48fc91f960f8431e4117847e179c0fc812503ee02941a3827906a6160c08b860684f3049413c435384820d1e0fc81f7014a08fc2f381250592160c3038117019e0a2208bc35d04fa169c08b42c984be)) (q (ReplayFast.packedGroup 6 0x3c7c820809102da0cca220c105003d10fe06683fb07da0f221e8c32d156e09848db83a91eed0f2641a8261073f187c1cf8f6307623dca1cfc3b9077e463a1b6c4891b565152199c08b27da0be43018eeb0df60cd2165c6572012122212fcb3901e508fe11f83c9073a0962034d45d00d10956654809718c1094e28f84e4847b489496d823c80d3097c129825500d1097e703825f1b690a4e165856484a301941498250851f17b41b6428789f2032a128c065051e282211fc44704a6097c7d34017802e351c664809719f1004e1438333051e0942005c23f01c6002c1cf80131df60c3c1e8436f801a0dba1e8c01301f208fc005839f26d63bea1e4c47f04a6097c7d2436d864a092a009c3fb002508be19a834a843b0f5c8ff4013860a004c1f5821c802700ec009822f06d90e8686782a72a45004e01d836d00160c14a3583ef00250e7e066808b047e038c066823f073e0c3c07c936a873f002c9f6823f0076180c17482f106730ce41a5436d85b608da19dc0e3019a0ba49f6860305e23bac19cc2cf06690bc63a084b8847f002c11f82f1019908fe451830d047d0bc61f682f08667329c5df8ca1195a52c45a042f180760b6c11f800b05e211f2133c0032672099a178c23f039a0d5c009800b0666314c129855b0f1e2dc2155c4e305e108fe0058e15047e033210ec00b046e51ac78a825f043908fe01d82db047d094619d82510996344211fc23f00164f3c11b8305001600eca35801307de10fc039833f0491004e0058f1507a2094c9f68012847f00ec16d823e855351ac736423f80164f3c182800b1c2a4f3c11b823f28d60fb41e8428785520a4c143833b18fa2dbc63d423f87de18a478483e9047d04e6143813917a50a1e154829317690946a0c833a8277153c13094b881d71c64220401785520a4c63b400b81d600ec1a28287002e002c01d87fb261e4e1c2d5825105b604ea075c0eb050f005c971921d0b62002c1288287219a4a4c009825504390a1e00b921d04a24b8c2d8813b873e0fbc09d825f04aa0db422383af1e1903ae00b828701d6094414282a5861e03e2128c01725c6002c2d8825081d7002c1438017060603aa143c01700161fec98793870c5216ac128c3a1219a0942110c3f901ad084e39a82a105462b620a3c03b01d61dec38b835d050a480c023821281d73c24314907080db0aac15182a51511005e0368017245e03ac005830f028d08761108cd907762e0a0a3c03b01f2051c82f82db1fda48242e085bb055605f602e8aaa802f01b401d8453002e0c2c19c80f927c60874969817d050d087600b806d00760c2c07c827b06d2087200bc06d00760ce400b817d806e0d0c9034017802e00ec0be80ad25a6114c143c06d06ba00ec736836b080105f600b803b00da0cdca3a4017807601b4075800b06ba09ec8f5833902fa005c01b83d0802f481c00b82868673490403642878672059471280cb0ab64512036c06d01d6038a0bed577248e0cf41e4404180820742036c06d0a46002c3fd806d096212f406687fb0076033c28b823900fe114c0be850b095e0aa41528c0f174230942ed8286895f12bc1508d0b17a6345c5ae94b11a2112f600587fb014a01b40678289019a12d68f5849c895f12bc14344b180da0cfc01d417d8eea05f2036c00b0ff6029401d806d131e0d2a036c00b0ff602940368745051200ec191835d096212ce18382fd0f12073c06544b180da1d1400587fb014a0a248f587fb019a12761f68e6c80db00ec192824701d609a4032835d093a01b41fc80d7060e03e2036c0eb0076091c192849d04d201941ae84b10b3a035c03680410dba00ec1908325048e09a4032859d0aae19c400587fb019a189c1f68e6d091e2362258c00b0629127600587fb014a0d7404c80d705120bfc24e44af965a31245d594b118a9127600587fb014a026414491eb062a12748668e6c893b09a403285510082165c00587fb09170fb406642ab94f60aac59642c98c3a09a4032835d0efa167406b42878d72309a13cc4ab11d9084e097821281d70fec01d80eb068a0cdc24380a90c5a09f48eb936b008a16341a740eb8bce002c134806506ba00ec075833f0e3e180c38b8605090e1fec120800d0bd6035c09783f9042508867eb8fdd075e3bda0a2c2ff01ad03ae01d82cf050e002c06687fb0c3a193c3a1877d028a12742f3800b019a1fec1f0822100760b7c16785b100161fec30e864f0efa1d043a18faf04d201941ae831504160bf4048867101d6129c13c898c828b002c14380cd0ff61874327877d0e8600ec16782dd007a127400587fb0c3a3ebc01d826900ca0d7416493f72786013c8f58245067a007c17e81d302890a1e245861d0c9e1df43a1803b0b6a0c840058287093b483c0d28c5a850f18741f483ef050d122e00587fb008a029404c81ed0c5911fea7d9054888f3e2c12a905682773eb4129836d299e3bba005c13b00164b9490e81a525c6187418885b108fe193c3a18783094e111a23fc13b0c3a193c00592e3027648742d892e5034a1d0c3c1939085a302ec05e8eef04a63bc214fc5e304d71bec27642578a4e1aa4276420389ca2e9c7f5411d8c3a4daa075c63102ed027619e920680170fec09d80e3007603ac19e82df06220b3c11b827b040e04ec30e826900ca16d42438005013a145408e800b0c9e) (q (ReplayFast.packedGroup 6 0xcdc82240b381f200ec048836b0026008432688a2813b0d74229827b01ae0b9c3bb8ac5085a068a048c0210016098405980130042002c852803b1df61fec13092d3243a4114820809d012104e609c82a705462c8a09cc01315020a8453d40b382724a72010c3110041023e2809336806b118ca2f4021861a00d41fd82b5011e03e40058233051202a405992d30042004c0fb867b09560cac12781650f6902ce18680350042004c33d81f707f613447f54035861a00ec04780f9001608cc142802100260cac7128035013b00dc04e4035811e03e40058233050a00ec010832b1c4a004c14480ad01664b4c94481f70cf600d4255847f02cb004c00585b300760c1419f81f106fa0d343b090d915a2105c56d40b38076004c07c808f02ca0084005803504660a2496980ad0a96004c33d81f700164a2426883d0806b08c4059803482cb023c0108013001608d411992d302ca0fd2101c24706420fe418041658026023c07c800b04660a2405681a525a608d401092891cf20c34009800b0b6619ec1a481f7099606fc23f832d1fee161c01b83870d2a2f1a059c285067a0cac712408f80260084a98408d88be1212010c021011a1e0c916408d8042502c010800b0b9e004c01d808d011e08d4119920f267e0b7427284e3034a00049e48431217a0942047c08d0042002c2e7803b046a48247f5808f02460b74131408f802611142658b5b054e2a1a046c00b0b9e00842e585c50466483c96981a50b9a023400584e509c61184177408d8016008411992d30b8a483c2e683fb0026173c07c8ec70002024401b864d0e86204c1e8406f879e0ed43da40218042002c2e780f900a9008600986c100420fec904805d0016173c0468203061a0c1403783b508e20f3a037c01307422374037946d1d89023601083fb2412002c2e780f91fd60154009808f011a132c545829116850236009808c811f134402e84cd160d02365438291167d008600585cf01f2219c01040878be213b2038c5cb0b8a1d2c2db80dd069501be00986b311ba002c2d983a1037e3fda010c0130016173c46e80f90c9a1e0c1d084cb0eee1d243a1875f02fe172c2e2821700760fec562802105761604155813b0846105427283b5075201c40cf81a5067202340378bc705864222037c06f034a067c0008049091e094400f4071800201c40b2808d010e0a1a038c07f0a0e01c42088a9516de2b8a038c0011ce6123c03882df059e023c338800309da1a0c9444021807601cca2c807d062e0c84117833d0076004c49e80f9011e008401b80b30792102c9e684e509c6123c2278483047a10fc06182ca845f00eca2c8321062e004c039842d00fa2b141d086b3037e03e406591ff016a0cf401d8013127a01fc0478037012211fc9e684e509c6124c21184150572113c2838483047a2a548a78ae2844b160c13990d30e3e1c6c1ab822482030404271401380260332112c22f04e5071e112848c802700ec0058013038e0d6418d83d901320d749878453023d0f6607c838f261e3b1c6ce4359838e490418d81c70026002c1ac8099261d0d6601d8013038e0c6c1ac800b06ba114c04c811e86b302941ae80f90e360c5498782ff08a610b425980d68637071c8f7835d0026002c01d93030c3a114c08f831b0b061b3408383f924820c5218dc1c706ba002c30e803b2606114c08f92b10c9601cc26091ef00260984044940b245a0c543bb82cf05ba4f8c216801f00164a7412f8138854b0d5c03982a485c71c5c63480d6854b552c0ea422f86364b120e3c013038e4f3c18785d90015071e1f881c7054a219a0e3c17f07b2004c005803b05c603e41ac864d059e169c95f877705d2071c11742e387b2002c00982610db65104171858086b300ec07c864d059e1d0c1ac43d98026002c01d845328c21e3caa5811f21490d6600983150ffe0c0204cc0992ad10afe3c78553057d09862c4924680270c3400980cc8353160c7fd8f090e3e1c5c0d4401799d22f24a588cee80270fc4066801700161b6c00b80130361094616782dd01e506c6271851109c10246a4b82612069005e18883fb010a024400b800b012203e42ef82070ba204e62c383c8802f002c195824d027616041df8ba880274fec066835900261b6c005401386b212ac04882510112021427c800b00760fec00981cf0a2e134c92a80d105d20d2c0d881390146029c2b282c525120cac3c783350e9612a418280e7002e03ec1ef401386b2139407c84ab01220944044808509f201fc005803b05d20f6400985df261e0814103801f0ba22ce42a98e2506420414079435986220224042800b0122094427c826b0ba2161c2c483c884d7169485f40dd86b2035c06e826a88ff362c1309492834f1d5c0d384a6842b0a7c10a810688fb17c42dc42158b721ab410a824726050246066800b0b9e03e424b80cd07e20242223c29f0a4d024606683ed012110fe83d90b106da42a2048c7ff0016173c04884e309ca00ec066808b01f219343bb8eeb0e860fec9c88317089e120c10b803b091e0b3c16f82dd047a52440618f63004a0b2e8a691a1232a51cc2cf8488847b0984165843f1e063c8411e8f18887f0ed40139079214e427c43f900309110b2e7fa9095211a41dc6e582ca8123033400585cf01f200ec21f808b0c063bac1ac864505020fbc2e282e90286) (ReplayFast.packedGroup 6 0x13049588317253a16142c38c032762120c6328c1309ca088c22781a9059e015400b83b50075071e0058f3c830307842e181c707261a840c042218bda035a10ac24906de06ba109c00b1b7239a41328e0884070eec7a641f980162cf494241f78016322a0f6d065222208a479e41dd8932127c240411b82361ab43cc41d5801a4a220e3c24b0492156c53f40138026002c0e380cc83933c3c1da9066838f443479e83b507da44220d4c00b034744340afc15f1e7905967a69133075244aa0afc3b52211051e005910c80d3517403440b380164fca038c5fb0bfe13f41104019801641947d982652225004e18880cd00264c0c05980cd00e20774009930305ae0ba4045833302fe00641a34071819a004c98180710167022c19d4071819a004c17480b307de1914321808b0c060a04186800b067201c478f8c0281670ba42e580cd002605fc044808b01663bac19c8335039a219c0f1829301a102ce28b851d016504e60058bf081672e9c272858080d3002c71993f51b71004e066801327da4ac430e81ed019a004c9f692b107de081410385b528ba078400585cb042a4ec46014055890644748919105091e0db488d401380264ac411980e28027004c066954b10cd004e071807d0472002c2d982db0466033403f954b28b2015419080690956138c2728549089e0b7c19e833f0c9a1d7c28383ed0025027e2bd8cb280f3418c836836d20e900ee79d8f4f06da3d1a00bd135220e0db4896401388a21fa42ee8217195e00ec03c8017065e02cc5e8801318fa342465d8899013e294a059c363102e490c71e8254802f4a6429f815f10ba490c71e801680f301e45c98b5b170e0c7458c4079a53210545a94069819a0b6c10b82dd05be0fb4005845b195e00ec608800b18e100ee8358db3223100867a483a9224d00663bb80188027344c9cc8cba801700ec0058013004201a403c88a30ff60894059830b18d2051a059c079002601a401d800b004208943fd878111460d742c180010bce01142ce82e280f3002c034802100f200ec1ab8313035101e603c83fb00d2002c0108013007638541ae92e30352171c11986db050a0a0c31485cd0a2e0dd41f7814280f301a400580210076517418881a880d304e403c803b02ca0b6c12c82d1007601a41b4800b05b604e403c80210c8619142c181a301661b6c3ed83eb047d02ce09c80790016008432286c701660af20d1d2e5243a02b481840b3802602cc2668abd051a2aa20b2c30d00d104ee9e281a523fd04e6010800b00d200ec1ab813906820da40d18077066e121a09cc021007601a419b937080d300ec16e802107d601a403c8021001600ec09d813925c6410416d823e8273190c2c185e702ca0c941bc8139060e4a720b2c35d0c8a160c164817b255104ee0348079001604ec0b292e3208208fa0b2c00b0b8a01a41ae80210b06004c000803b0bce13b40e3800b0026000401080690b8a160c2f384ed02860d7432186450b06410405893c3088e3ce209dc00b0b8a01a41ae80210c8619142c18013000200ec1188379267e483c90e8247048a0c840d280ad09da066c21b4069804204ec1f58079004200ec16d80688277004c77d800b0d66173c46e84d102ca0084000803b0276071e2e786430c8a071c28c851100e2149c27041c78b9e1394271851f00e2149a09dc0131df6002c09d802082cb01e4010800b0076059416d82bc82cb190c2f393eb1f3a01f400691ff25120fac0a1413b80020be204cc6db255102460b6840480f30fc4010406f834a192c144406d80f251ea010c02100260004005803b00da0244037816502760b6c15a86c9061602641ae81d5000a003400a903b0bf10596010800b0bb204ee048940b00dd04e612790450b4e41ba037c06d0042002c09c806f07f648240e480130042018402e84c7099a2a94288821280df00ec01082cf062a01b41fd8013001604ec90484ab01221fec09c85b300ba018437e8aa114221a5404e929d0b0e01ba09dc3fb004204e4036803b1fd60b741318123241102460368021007602cc09d81650042004c0058efb0076024490481c703931b6c7f541c78042004c030805d098e133432d8511155104ee036803b0276059616d82b48277002c00980211df600ec85294e28167004c05982a3051a29f2048d24b066e103a036c0210026002c01d82610122059436d82dd038e16041ef81c9061604ec091806d25ca4874056903a839300840488165002640143fd41c78076004c005835d08a6047c30e830f0ff50596048800b00420984009803b1df61b2436d82dd06160a941ef8845027616040e3812301650246048800b0042059407c81c9050a00ec1b4801306ae099c181903a83e3017455641c98016008404881650076502c1c781c882cb004c01080f91146219c04840b380262c7c1488a7a813b4f7490740918122008401d801301f23bec09c87fb0016098404e92e30276017403086fd15422a8ca78805504250276852831527c60b3c0008e25016607e404e40b3a41e15240d284e304061e0c8f6409181f2002c0108261002600ec04880b31d8e24f40b2806d03e204ec2c0812307bd07c6005838f0076072619b8e2482cb02cc0488bf301f23b1c01d836906ae002c010826100260594133903b03f207249718581208209e20b2c00b0042429401d80910166))))) (q (q (q (ReplayFast.packedGroup 6 0x1ffc174925505ba0b841bb82a2812f17b4126401786220e6c00b402b8026160c28b8318802f03341288235002e00ac04b815f87da0c9204bc0130112021409284e509c613e404b844f042e002c0af8282812f161c23185d10b4a0bba015c2350112073c91f80d105d20ec200bc30d0622033400b83ed064a145c81f401784a20b1400b84ab0ffe004c446826b00160c6c2e8401781160d2c18b82cf060a08cc11a8013079a0fb419287ff05d20224042801309ca138c12f844f08c2120c00f833b002e2eec0158b2527e2025c1d040178016005a162c2512666073c12283ed0016300a148c47107e5094612883bb019a02240428237059e0a4411b81e3040a007c16293c30b620d4a128c251077608dc148c0cd04221272128c3bb05d60c341888305014a0a4411b80cd05d21ffc103820507da02141f38089003e094419c80cf069d0eae1d79124867303341e79255202e0ba400983390f1209f406b819b0d5e0edc21e849107472e9c79f41ad87460eac0d643cf8e9a114c98743c984ca3ef21ddc2db0016443479e83c122210ede24d85ad0cce1aba10cc2191e490dde7ce8635035d0b2e2c886cf05960dda1d9ccd71dfd0ec609282a30aca08041629458874f0e9c67b4283850642020efc1df009e007a1d3cce7083633e21a3c3470951096e67880d6844f2ebc113825a87473d2c1d691288743334420b8cc2817f062405f41f989ee07e200ac015087a09521ccc1bd03822a0a1cac58b030109ce005827280af002c02b41fb900e07ea109c069042509fe2f4827e81cb078c07241a183420e4a14acdf10529083e3a9820e80eb1dd403a405396ca11ec213805284ff09fc7ce43478e860d1a057d2051a3602ba0fdc40b081a011c0fd437d885219721bacf45224a0ebc898436f8e26359c12a421d803e0d6c10e42838186454a094c2330251072e0e58283073a0ed46c8428383963ac46cc40b1a5c60a0a056cf39015a02c41ca4283850616c42a894d6843f08d42ec4219843e086478b436d8ed61aea1b5c23f09c10c9e013802f1e05058e0b180c084230c9c68d40af881a102c05782108537123c2244283a5c616c414d8f0b05050c9e182946a8453526c835913104523d120b5c32702d60dac1db83c31eb90dae0b5918d07723dc21b1c42308422aaa1adc0ab0cc10d661a384a482d70efc1d883bd1ec1058e0b5816301950d3618584e486931d0c3a58753047d0d1e3a587530eae08fa138c2711c55015e0e1805686831e3c151433d9e7a44241d1910a807f00fc06580b50156007a0ffc07703fd0cee08c833a84af004c0008256867702bc5614221a8c20884712425984d613b42dc8258866b161c94e42a58c3a0a92199cf0101d10cbe00985d8865b05ec276428b8c4e0a2a193c91b064e3dd41d98f5e864f0f041da9198851702c4145432580160a2218dc58705110c067a682f99e1e0994779410b82161102179c5871c150b8e0528f9c85af15bc20542b998a2109c55642618ac60ae20b7c3fd04c1059e0b7816701950b463a985de82f3169c2ef402b82f22dac20a8b8e805300a4017802b1ef90b2e2f685e9074d04e6320813885931f8c9fb4299853232fa161c74b0e821b72160cfeb04ce117415a42bf8d320444558426184c2107a0f7c1ef18f10af603e8c78822f01a408b80b28573155430340299f6a00a480540f185820cc43a58798803b487c078801c809751a402542b5898a0c9a155c00b05e50a9e0058bfe84df108c137424180260902149c29305f10a96a2385f8851b1dc414642a380162f52150c00b1c7d0a6e148852c829306e493140a981520522149c01300010a468f7800083b71dc40ed428d8b7e3b52144cc6518250a1e23294668503002c8874273a0ce44841328fb484cf002c7f9901304ca3df2043c0130002021a131c63318422a9414d8bf684c30fcc28383dc84b747cc7ba42598336129212bd4df0a75095627c84a483434a2405a8495001e13ec0d040878a76021a122d341251108fe12b80d680e30d6c3bb80710c9908f62018c72844f08ac1138f1a841f1d2c23e412f83e6083c6bf812e8473346c2d292a50731007600e854884630ca49b842258eca4b520d6c3c31e8106660058c5c830306343494139835a42fc2764013819a0fc400980e280eb0494307872880c70094031403b86960b0419a40138026002c06682610076172480280750302066430b861b2a9639dc46c8f1f20e60aec00181f71492104c1c383b50271060603a803b200a004c066826100160664aa5906905760ea47874075819a002c03a822503020f8c7a683b5224106660cc803a830300ec80282310bba060494480031e3e170c1c9822500ea172400980cd04c2002c0cc861714923d3420983b5070e06a20c0d289001a1df425b8180846301d4112800b045f44ac1d48f4c844b01d4005913280eb00ec80280cd0026089403a877d242208e203ac03b200a08c40668075045d08c6112803b200a033400985dd046208e6944800d00063c7c2e1839304b617243be800b0c9a0afc79686171492104c1c383b521ad08c601d9289001a4014066822f8026098415f82ba844b096c01d877d00260334130800b0c9a4014aa582f31e5a0ea415d403b80260334130803b00160aec0fb83a9076a0bcc97081a98016322201dc013214a0334005878f1c4a) (ReplayFast.packedGroup 6 0x6ae0a081ab099a33da16cc00b09bd0b4e0a082d309a249041868bf70026324c2de8769039a503464b82db05b23244937933306060cdc6428c5f18da14bc30591c485b74904a068c97002617dc64942d997ee004c64985bd08124cc464242d38d6205040098c7719f21da42dd84d105a60c1465b90c5237622540f9887d25a6177c6738609082e002c5e142d38282004c61085d900c249542728f74859733ec9208c9485771764124421185be0062037c211046d01ae035806e812301ac048418d80d60632157c06b055d0ace03582b2830301ac0c0405180d60142064c06b0191022e035808a855701ac16542a780d60e5210ac06b0429058e0358162807f01ac01f416780d6059a075c06b01d50a7e0358400816b01ac05a41e780d6079a0dbc06b036d06be03581ae822b01ac08a410780d6041a06bc06b01ad032e03580ca82f701ac3bb86f502f50a5669e8d4919f20c745ef40f581ea0742149c47726dd09ee0dd936084a30d8c5548425189d047e035811e836706cc979424980222fd2122c72308e61a3409d85850631074600882ea83974fdc03e825081fb106407e415d8c36072c43941278c361e0c9088fc1034247b40e883e508d60b5a05fc1b502ba1efc3e087b30f4202fc09341e18caa115c06d854c832f02045d540a1802201de03580130142091417180a500ee0caa050c24505c6154c2ad80a5014209240f0800b014e06940cb819f052a37642e680370336159423c846301e60c841a94245857607dc12283c1054d09160fb82bb014e065c12283a9055509b61da81a88427017455241d9a8a61554233406786e6019c0ec406b802201ac1f6821280ff1a641b6406b85b20b74035807f0022084a035c01100d502f6247948e81733f0c05c9132816f02dc05e8fe68497004c596423f80164442008c01105b6071a008c01100163174601827b051108ee62e814784da300a00bcdf1002d004600882db0782051a008c2db00160044888421f8db6087a077d4a910c22244267876b29d61a6421c80ee844b11942724015800e00520b0c2ef02c107fe3c1921082df023c0b741a7a1da0dba09cc1a70271045e08b8c7883a306843ed41cb8b4a0cca0d6c3d3071906ae255873a8343193c014864c833706b4637406f8496093c03781fe815b1254056417788ea1c4a04cc5a5005202620bac78f03dd05b67a580b9226103762d38099813204ea060c4d71f05024630d817680d30744710402987e204ec1f585cf0b8a160c0098001005211d403487570ea22d1427082d305ca072c247867109da17940d58519018101a614985cf027600a423a84e100d2190c3228563027600a423a82350b8a160c00980010d4a037404887130659024609d85cf005214645a240698ac61c9c014813b02ea173c32186450b8a160c00980011dd60a7c11f81b0805308d41f5803d05260f9432186450026000401491ff0356067c0d2809106b500a611a802900d2190c14986450a32144430185fd046a04ec2e785c50b06004c000823b061a0d2c14f836a805308d403480130276191432185c50b9e08d41498029001a17f42c180010336138c27286a5064a147c06e81a102a70c340e94029842e0f941f585f309ca4a24255844f08e6141c23083471d86002c1098029195e05b41a490672016445c88a8fb52246446c6e583f7030e13a45c2808102a60894572434981860e748344347889e002c1a0d1190677030c83543398dc60892196c24f01650c9627c834686371c4c9da42ef85ba0b660058e50858b11dc600427f8f064b0203bc07704fe025c08f4259815a4fda128c40b04fe1032116c65510b5075e03081bd0ee216fc1168250827704ec0eb85c50c860f941f58333028504ee0eb82590c8a190c2c1801300020a4c2fe819b0d4a04ec15942c387523d22159c3490941075e1f581d702850abe322858300260004083817b0a8a175a13bc3a5077e3d0212cc00b04b213d20ebc01303ae0d5c1ae84f51df609666c283bf1cb1075e2d285830bae1b2436986450c86004c000811f03ae09dc335813b82760f84192413b8b4a0ccc09d825884c70c3c13142a98b4a0a0e2c2948684f7162411a85a51b7506362c286d108e6090c38e8715031a0cb213bc59b058506062c280d70b6e060212dd2d32081086610c923c8317133413b41838566109410140938eca024c97b81890306062c9f04251855e0d92126c11309763e4a120c1130976336a101c1bb00ba13443b68ff11fb10806100876f1e090806627876918a107a616e8018828b16140f441058b9e26ea025c27b009503061cb839309a60302064c979019202940d740a399624482045c2ff04b501469698627028900ae66a8c44802f0c4400b80a3040203341f485830116021416e8241071a0144060802b019a4a2427283a280a3049406680330ffe004c082856500a23fea100c0a3002e0334174823305c20b741698201040508163a186d684070334009832b0681080605285df05b251d2051c0cd002e028c17083ef07d2022c11b820101820c14154823724aa081c9029495072e0e8a100c2e107de02140198237020a077c73640e584064482051c0cd05d2028c042801705ba0b4c1708125046e002c1518201040a042c62e82e90546080400583e3240a13945d385b118dd028e00b8033010a073c06880a301ca)) (q (ReplayFast.packedGroup 6 0xfe0028029002600fc004c0091fd500fe02a807b007e003494480ab227100fe2e780870b9e2e9c03d85c50052001402a8091094a1d0c9088397001e000c2e580130002083c28381090026054c0098001007e053c19193b9003102460ce8195034a44e405a407b800a024408c8013034a065403d80550b9600a42e2800101724f14107816103d102e62378c748123173c00284a3010f11b45d3407b90e6015602a83e318c90156069802900aa096c15e4055800a172c2e785c50026000402a92970bde0acc21d8ba680ab00a463c400580160012012c025181500160028c0300f614742e28029000a01ec04882350b96173c05c84e30a3e015203cd11b018641b202ac01308c205fc73980910c3648443c28391090611cc23a844f0956085c00081d30196101c0d1834b062e021c03c80c300a9021e19082c7010d032e8ff80cb07ce0f5401e84ed043a03b410240b98052001403d823500264a24820851f085e07ba048c1ff215d01ee00285cf0052171400981ad0f0607fc2a381270342185c280851900f6024421792888123173c0028171035901ee1f9807b016a300a002c091000a172c1f68471027e0e1c0019289005203e42e78187017204ce83482651f6d02e61d48b32800b47e42e7802907da00140e281d70172118c27284e10266123c0b241d788e2139405b81331e9907168098471030f04cc2724005a3f20dfc2e7802908e208d427285170266450c002907281730c3401482170026002c7a6913708e204fc011845715062b4c0c39072816f02dc05c41ad8b9e13920c3c2ed0fae21d43e988410afe036c32a8187086637ac1164091805207fc0bf84710121060616e910c82e3300c099c783024d041623a831a81f3002c18040d38b9e172c80a400982e24ee42c040058b9e1614a3382430ca6197c009800101f206043c180090052034c0029137223630041e440d38b9e3c1c1df84e5202100160148235042e00b400287d3180e44846008210800b173c00980010486197c07c81810f060014a4a8288800b16142e794670486194c32f8013000203e40c08783001200a411a80051e9a0efc272913c800b16141c380051802034c06d82430ca613c47178c7904ca093c2758fb08013173c0148235042e44b48069133005a301c3e9884100124464600831e80131ea40048133090606b207cc5cf005208d407c810505be07140d141c9839241aa0e2c2c50031041630d85cf01f2090c32f858528ce17149e28bc1020a449c161912e83871b44256832b0a8606320c1c183272906460c1819082e30a040b88fea835b137489740bd88ca02f208ac5690b0a3fec08a84ec83571c8c122813b0c8a190c36882a6822b178c08a419b842e030a0c4c029055d060e005845081bf0a6406f826900e90196032818304c60c44032412d80ba06ec43088630f661e84096818904f5060e0c18c77061e01920c1c07515722cec0dd83611036207c3d9881503060934646806509ae1a1c28b85011772110c64b8c8f08524eca0c1c07515722cec13a8c908283346c124412781f20682032cc95167601d455c8065190a025420c8127001609ec3cf87b316420c0c62f4127992a01d455c8065190a106459d8c77015b002c1014065992a02b464a80651922049c649819b030605045fb419b80ea2ae43b5943510d22084582836718ed050664a8c9100ea2ae41378389086a317c2e0805f03861dac59d84e5116e3b4c64641278c360194648807515723254093878503422fdc21a8c5f26d648441a6813a824f325463b80751572108c0058eaa80cb05046498065024d050603a8ab9028231dc0c18bf700be0ac431585d9192a16ec7a54183992a01d455c830918be19f459d414180ea2ae464a8183167502b62688b3a80eb066c05680750356004c61f8b27187a06f40058141262506ae056819b00ea2c9c0de8013187e2fdc00581ab103e205428b8c43035a14645d241ad8bee06b46179205078e1f542808c3a835b182c20b933a8357222c71b8c430a362e92050c0a101a101d600980ad001606ac03a8b7702373504266929880eb02b40d58075038a06f45ba4075835602b4005807516ea10849804075802602b40cd800b2626207443e881f10ca206c44887b3035601840eb818b051a09040f98c911a3e34dc052839b00ea081c6a24075851607f490291d70bde046c37b833f035a01d46a142078b7e17dc7bc85d90db64fdc179839e8357004c056800b24aa2cec64981bd26264ccc40e8c8510fa0a320cdc0650356005c00580130336081c2ef88e9002208da103c233040e49549cf4207961e16446ec80cc83371b4c36a819b161e02c4a2f8237040e09f415541db96ee350426686f8835b2dd40ed8cc683570c4464a81ab060a317a0d5c01319262cec26885bb298602b20a0c81f10ca062a056c2d305960c3c63b81ab015a004c67c800b0a2e33f42fb825919ce182c20b82a110f6212c0a0859519e505060098cf9082e05049a785bf035909662ca825882830e2c0098cf9028218ec43d882d10960f149a78061035b32dc1828c20815b0b4c1658141061e31dc0d5801319f233dc0df800b015a339c1d3860b179e16fc1888c20815b002c67b81ab035a1dd431381ab002633e47568421225e4f0c05686f701ad06b667b8627002633e467e85f7028206fc19c81ad19e9) (q (ReplayFast.packedGroup 6 0x31c0258cb8818f01dc063400f8546006403b8e250f1e187403d801302fe193419891d5033e4ee490785a7001e074203bc2a300ee02e2063c01905461e3c1f6800b04b60cf2022c58b0e460fc40638f09008a0534130811500222ec2063c1ab07d6317205fc5a5019502f62d180ca8057004c125802b185102bea6e87d4812b020497d40938026092c6148bab153a315a018c10302090096018802480cb01d4032405787a602ba014c02918a2015c005802918a2054404980bf18a9024e0148c510a2e31643b185f70a2231042808c4b026e4f5445487c308562cba02bc519175900a6014809318b22eb404a8c5500262ab4064805722fa0614294885e812b024c62c8029175a108405e40938016024c62a809518560d9c40f886503162cba04ad40d00522eb45568081001614e40498201018e2cba049c013155a00a45d68081001606e49b28c37012a10749cd879d0f421bcc431850b1896174c09b853d0e66060c0ab8121165d00a601480d51856002c29c809305724c02049c0d51856002c29c809316562d5a06ac0c901aa00a60148c5481ab035406c8bfd284e48e455640d9916622044328b2f037e439a064c0c90127004c2108c5480532cbc005809301b2002c0098aad0376108c266802881b3314405fc511017d024e00981f1155a14646288423012603562918c588193108c55640bf817e140462540bf817e145c62c40bf98822eb459780fb00262ab40648c2b0a9612ac04081f1017d032609b80c90a223102068c17d165903268d5939d085502f60dc85f705b21cdc3ad40a181420332039c0730dd1023673c800680ef17a42f6811e80ab0b9400b404980220e6c0e6805500920e6c0e68019066e0322024c1cd009231e402ac07701a10126186800b002603341f7823a8073346c6608410806b004405940278016001a007c5850121001e0079131000e44bc1e18f44801f003c7a28035226a1b4c2c88007225e0eb40134035800e0a240c0900d002241ac003912f006a085c17687d90f563d143fc910d01b2044201ac035220e0b3c8864035802241ac2bf8181201a001c897845d01b200d436587ab0fae222417694510d6a1ac489883ed0b0e086418f813b21a500d60c0900d000e44bc3fc8f44804f0424892400f8512001e0078007004e47e4601402786ea003e013800708c2076462e846108ce157473994570092058a003c0350022001c013800f004e11846008038806b4034008906b000e085c88c8c6309de1f6441480ed000e008e00282df024a070a007c23704460dd2003c0270046113c003800f180200d401cc3eb063d003e0138023089e001c60185a5091e515c1c9800f25161554335846b053a06da003c023007240341ba8055000e44d422f911907d6049a003c027017a001c1498c628073023401c8c5c811b009c0738023089e04341ba848f0a1a37da02ac027006a3172011c02303024032011c02700aa1b6c01185a5091e0e4c27185d9019607fa011c0111e8a008c02a86db004e300c2318c01066a033410c821280ab3d148988011075602348838027091e44c483580550aea21d4631846309c21ac436a945122690236013848f0892118c63140239e8a008c013808d0d9603fc06c910701aa44c463183af08c60a6c89240d581b6009c7a28023011a1b2c00880ff01b2441c33781e301aa04640968b270cde078c10c85a705f60b3c27682cd108a091c138412d804e118c60141198b4a123c70584ed089a03a41ed815c81b73d14011808d0d9603fc06c9107004e036c24784610891036e7a29125075e44c42c38c02811b004402ac7d7004e3d148358055226a1194331812d0b221eb489886d1291a17643498007009a05ec2254055a0d61f5c01382ed0452086436d83350446300a013c01101b6009c89a8477089e0154114811880ab036c013913508ee0152013c0db004e0044835808d08f2403417682170452086436d8334811b19cc06d8475011a4032013c0db08e21f6441480db089e3d1488c80270afa0e0206dd12d01b644d4008906b0afe060480681390fa61f5c420887503c104e60c0900d002241ac06d913505da085c11482190db60cd404641318b06056a096cc6300ab0154601412787da0c7a08cd11900220cea088c2cf220d036e16f910c811b44b489a80112232023488c84550681023606d8f4500c20232084c5a5012103b6912913481a7319c1888ffa8197160c048402f80620c9a016c02f005a522a05cc55b0aa6024205ac179012102ae007928a8123175c00285d0810f161c47193250ba101ee36d807b0276401203dc61d1c4101562d2804d850600140c7403f8d321ce408881f5294d00a6096853c803739dc9448648802b004c000853b0c364a24026801a8013038c002c235002a00a40f48009002a001401485cf006600fc288851905ee069c4dd403f802a002c01f4009802a0b8400440158016173c03d8087002a2e9c4dd80050f061b1c0ca85170b9617140148013000207fc09881a109da0d6409c8e77003600340b74015846a173c03d8005010e171401482330a222234009800105ee005402a803d054a07ba02ac511111a0bdc1c28469002600049e2825507ae0152043c07b07da319203dc23500f6001401483ed1fd501ee002828880ab128404884a4807f00fc2e7888d0013001401480130011) (ReplayFast.packedGroup 6 0x14605282e90ffe00ec0248073062a03340789474807701240398315019a01ec009807d0f120d2c3ff82e901060f3c028803b01160b443cc4083819a0fb40338081028239b2040c073065d01f60248073062a019c067807d05fe03aa03fc013071e4ca4712814a80fb004c15d40738016033403980cd00ce0c1c25a824880e71b6c1f6828880cf01ec03980cd0022021400280a707ce0fb406281f700ce06a203dc1cf000a028203ace250bd20882039c027002620aa035c0b900d501be002921080cf0ed4013406584da07da030c22b03d9017e002864c80b74b4c0464059800a038a004c0050011014e01c8236809b004411e404b8a22516a022c587202900fe2c380908073007c00b4035800a07e200fc0350da6161404885a5003e050a01ac5850da600d416f80110122168405c800500320a8c3c780b500e500d616f804b0da6148c28f8144805b0b540794023805a3fd200fc0230da2013405c801f00021684235818c803f0b7c09282e505aa004c15486d10b0a013409485a3019a1ffc1748089010a285400f837101e6145c143402996ee017c01a80450052018467c8af100b6016401c8d4900a6351c01f8bdf1a8201ec33982be80bf011401a802900c233e42a58045005200d4578805b00a6351c02c80391a921d8401f8bdf036a12ac03e4059808a00a401a8cc916ee01841818cf88073014c0228029006a2ddc0308cf9068a0c0c6648039006a0114014806119f2351c077926f1a81014e029830f19f1014e01a8045005201845bb40458622002c033403f96ee00d40228cf900c200a41888035008a33e401f8af1015a351a022c5231a92014c3b0804480a72ddc01a8af1061e0c0c6a3830d19920ecc86c4045861e351a01fc03515e214640374039807e0c4c01c403f807e351a01cc029006a2bc401c854b01fa4efc1858045049100e6014803515e22ddc02d805f00a60c2c66482c900ca00e41bd403f806a2bc4358803f0176019c03a403f806a2bc401f851700dd00fe5bb8d47006a2bc46a480592ab60c346a0805300520c0c164805b199200fc03240599a8e1d8401a8af116ee06ec5ef80590ce601ec2a5830d060612ac0148cc900b601f61d994e480f72ddc6a3803515e23504a68809307fe33844308303066e1ecc66487eb03660adc07a40599a8e1d8401a8af116ee06ec02c8d4129a20ffc4308303112201fc66440598a02016469e4067861a019c67c4075806a2bc42ec83b302d9019e01a8af10382351c6bd881b0f662ddc030802916420c146644035809200d428081da806b002c67c8b7700f600d428b811a806b34f45ef813719f201d40058b77037a0d5451c8d49052a222c01a8083103e205c6f287c3248609740ac8e3d01ee019c087809b032101ee0058cf916ee146408d406195e20ab4030851917be01f45788081055a05441af851700f50206156806080fb0204578407b8a020a52037c4231a81018613a8d4080bf0c3c06f402b9a36300a002c00b00560fac02f800518b900ae008800b000e00ac1cd806100f639e2015c061073639e41f0920500be0c14015823700de07ea03dc1990057004402f831107360004119858301a600ac05e953f25a63c241f4807d022d01861f585171e12034c0cc405f87d6002c0cc81470132300a02ec5870211011e023806100be2a0a023caa500ba2c9a022c2c90073083402380388057150c05f82d68053002c014802b01a23cf2014c02900f600ac555809506860cdc5d581971832011409a8c4f1c9e116204ac00b005200ac5558b2d00f630fc614940106a2313c40f87c315f20204a8f402980562aac59681bb00f630fc62b8523175603ec04a8c2900520cfc60c800b032e04d40c981548053002c62b8029012e1bdc0b483eb0475025e04a8c29165a01ec61f8c570a462eac07d802b155606ec60c8193255500a604a8c57165a00ac03d8c3f1852148c5d5802909921db407d800b01a204aa04ac30f0052315c2918bab00f630fc0228c4f165a00ac3b580d12575024e0da81490f7a025203dc0270a2200ac128407780163d22022c511187e145c5968c57061e00a45a58303181100ae0158049185100ae0058093175601ec61f835f00ee011401483150056144c27f84d318ae31241be921e812701ec28f8c3e80f701ec627851900f6313c022802906be145c049407b8496130c9f8404580160114622859500ef092c62784cd189e1dcc1b38b57103e10544328c35263645b45d540458496044c022884d00ee12ec9a68307181101de1c4807710361ecc12581bd09760e2c9938c3507522d5c627877f1566451c1f686db1cd901de12581bd06ca0d9c3b38c4f0a2e315a022c24b037a20843dc836506ce1d9c6278c570a26146c61f8bab098e24ba01ac0af235500c624780ab28ad003e008800f00ee1b6c0258031001616cc02280bd020e00d404b823102ee074201ac6db017e002c01a83ef1805012e02586db0a32094a025c011001d00c60088031001f04ec007403180f618740028011017202cc0258031050a037400740b38c3a00143c2940b01ba1892025c07b017218740028011003202cc0c480dd017a0de4194809d1d3100c60058013000216cc7128077008a04ec0c4804b0652483c01881d080ef0044007404b826204ea007c0050026006415180770f1e01eca05800f05aa)))) (q (q (ReplayFast.packedGroup 5 0x418a800f00220034001801b0012001401a801901f20b7c19b82cf05ba0da48eb801505823fac023888d0706095c035936a802b0034001801b000a0a44272400f801e1e140008011001a006c0048005006a006413980f905be0cdc16e8369056a099c22f8047002a1874035811c802b0a3c10a81af0dc2077406b400f8012003418a800180020c0c00680030012009c02c8041001e0b3c61c809d111a138c11c800b00410006008800d0006006c00482fb05fa016405c800f0b4e011400f82dd007a005468d85ab0b62013c9d880e10162015c00081670092149431c806d04bd00560068059008a00340018101028500363be801500b600340048003003a00ec013401d802a1d3430e80670491005600680610012000c013803b0c3a1d3400586db0022019c026801d002a09da00ec01b000a07ba006c77d00dd000e3c1806f0006016405c87830036001402f800b0c3200fc04781d51805000e00186db00b1000e00e8783001a000c0158027001a000c01283a9001600749449126801b144400e8027005e0034074804b1d1900be0b5936f00d100ae178829f1319009603b801d8956009c3c183bd077e0e9400e802b05e2016c7b481e7004900ae0058027095600340748276801b1e0c36381950a02144400d80050182110c9448bfb00060034025808e803b1e0c25586c7032a144400d80051376007405c826b007e04f40ea808e803b140400485110a9609fc00e831480370fb4038800900b2057c36d800500560c540058785068601bc028801b180500ae02c815f0db60024039802b07ce1964080402b8012010401782e7001600aa039c04100b2057c36d8303001230e40d84071801e0162033c0090efa0c1c09740618efa017a00ac5870029016e00286488083001417b402f800a05fa012c6170081008e01780250045004e009805a80ab004c04640478026011a029c01307310006000821c80a3004c2174049800201c2020c001008100ee00982968073004c903402d80262bca00bc01315a500060008013a7f6005c02a8012802f122c06680110026014c17487ff010a022401c80171cda077c0168013002e00e40b586d500f60892009c04900e6004418a806700f61ffc009808104920bfc68d8e6d04f22f2c113401385d200ec092804900e6004418a807b00a20bec10480131b7e0f2c0548061003e32e4085852480c300ec0248073062a014417d8013113a049410582e905ea13b41e58dbf000a004403d86910a49004e0248073062a0144104803b0022019c066801300fe0182009c04900e60c5402882ff00760044066807b000a004c3c48075054501860e38061047d) (ReplayFast.packedGroup 3 0x172006c007000a0a24032800d0db6004c05c81748003000410f40138002004a012c0010051007600080868037000417940198002150a00ac001277d003e00080548013004400591f900120722006c0011bfd0026002800903ca07a2001c0031e9900260b9803305c20b7401c82a28007000c0079121001a44f48fc8008801f0ed4003400380023d340019121001e450400f8011014641cc1dc913d03364efa007c0e500070044839800f2282000c7a6400fa0263d340078123227a001c36d805d045d003e000801f013e161c7a6812907da430405b80430436018a006c3bf000d00268a080038782001a000c009001a)) (q (ReplayFast.packedGroup 2 0x5c061807900a61af40f0900a8043134c0d8401d80ba0074238945a803b00dc09983a905f1006e003800f8512003c02e8289000e003c188801a801f09dc010400d801e003462e400f800e001400783ed00273fb41e080f8801f0034003800f000a004c0fb8c79077e0f8c2c086db0039004e0e5801b0622) (q (ReplayFast.packedGroup 1 0x32001c0050006007c2d98007003612ac00480010db6005400c8217003a300c2bc81c9004607ac3e987d7108221d40108031173e0094212830d005a) (ReplayFast.packedGroup 0 0x16001c0008c5d000a0fb400880128003001c00780030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33990 : (runProg 6 (evenMask 217) (s33990,get4 s33990 0) p33990).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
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
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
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
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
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
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h30 h36 h68 h76 h88 h90 h92 h100 h102 h104 h110
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33990 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3575,Z7062,(R u1 Z18 1)⟩,⟨Z940,Z4534,Z940,Z940⟩,⟨Z2001,Z5235,Z2001,Z2001⟩,⟨(R u102 Z2791 102),Z6166,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u22 Z261 22),Z3831,(R (R Z7241 u30 30) u104 104),(R u22 Z261 22)⟩,⟨Z1174,(R Z4740 u76 76),Z1174,Z1174⟩,⟨Z2186,Z5462,Z2186,Z2186⟩,⟨(R u90 Z2995 90),Z6446,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R Z484 u26 26),Z4032,Z7486,(R Z484 u26 26)⟩,⟨Z1393,Z4896,Z1393,Z1393⟩,⟨(R u110 (R u102 Z2376 102) 110),Z5739,(R u110 (R u102 Z2376 102) 110),(R u110 (R u102 Z2376 102) 110)⟩,⟨(R u127 Z3166 127),(R Z6729 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4230,Z7740,(R u15 Z730 15)⟩,⟨(R Z1737 u38 38),(R Z5044 u76 76),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2551 49),(R Z5963 u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3297 127),Z6899,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z35,Z3619,Z7129,Z35⟩,⟨Z977,Z4634,Z977,Z977⟩,⟨(R u36 Z2047 36),Z5261,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u127 Z2847 127),Z6224,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3874,(R Z7273 u104 104),(R u79 Z328 79)⟩,⟨(R u22 Z1193 22),Z4773,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2236,Z5500,Z2236,Z2236⟩,⟨(R u127 Z3050 127),Z6559,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z569,(R Z4076 u76 76),(R Z7529 u88 88),Z569⟩,⟨Z1478,(R Z4925 u76 76),Z1478,Z1478⟩,⟨(R u110 Z2393 110),Z5820,(R u110 Z2393 110),(R u110 Z2393 110)⟩,⟨(R u110 Z3219 110),(R Z6763 u68 68),(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R u79 Z749 79),Z4326,Z7768,(R u79 Z749 79)⟩,⟨(R u36 Z1821 36),Z5062,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2621 113),(R Z6011 u68 68),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3395,Z6933,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3697,Z7171,(R u1 Z89 1)⟩,⟨(R u22 Z1032 22),Z4676,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2121,Z5296,Z2121,Z2121⟩,⟨Z2885,(R Z6323 u104 104),Z2885,Z2885⟩⟩,⟨⟨Z375,Z3907,(R Z7318 u88 88),Z375⟩,⟨(R u90 Z1262 90),Z4811,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2254,Z5607,Z2254,Z2254⟩,⟨(R Z3097 u28 28),Z6619,(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4119 u76 76),(R Z7564 u88 88),(R u79 Z647 79)⟩,⟨Z1536,(R Z4963 u76 76),Z1536,Z1536⟩,⟨(R Z2478 u46 46),Z5847,(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨(R u127 Z3248 127),(R (R Z6797 u68 68) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4426,(R Z7825 u104 104),(R u15 Z766 15)⟩,⟨(R u36 Z1837 36),Z5100,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u36 Z2667 36),Z6063,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3455,(R Z6956 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3760,Z7201,(R u36 Z161 36)⟩,⟨(R u22 Z1089 22),Z4706,(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨(R u110 Z2163 110),Z5439,(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R u113 Z2943 113),(R Z6382 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3990,(R Z7408 u88 88),(R u65 Z434 65)⟩,⟨(R u92 (R u90 Z1328 90) 92),Z4876,(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨(R (R Z2292 u76 76) u100 100),Z5690,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u63 Z3126 63),Z6687,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z702,Z4174,(R Z7704 u30 30),Z702⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z5011 u76 76),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u113 Z2533 113),Z5867,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3265 63),(R Z6845 u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4490,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1956 102),Z5178,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2727 113),Z6110,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3505,Z7006,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,Z7081,(R u65 Z22 65)⟩,⟨Z960,Z4542,Z960,Z960⟩,⟨Z2022,Z5244,Z2022,Z2022⟩,⟨Z2806,(R Z6178 u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u102 Z286 102),Z3848,Z7248,(R u102 Z286 102)⟩,⟨(R Z1180 u88 88),(R Z4748 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2193,Z5486,Z2193,Z2193⟩,⟨(R u90 Z3004 90),(R Z6511 u30 30),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u90 Z504 90),Z4040,(R (R Z7512 u30 30) u88 88),(R u90 Z504 90)⟩,⟨(R u92 Z1425 92),Z4900,(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R u110 Z2381 110),Z5743,(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨(R Z3198 u46 46),(R Z6738 u68 68),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u15 Z735 15),Z4238,(R Z7748 u104 104),(R u15 Z735 15)⟩,⟨Z1765,(R Z5048 u76 76),Z1765,Z1765⟩,⟨(R u113 Z2571 113),(R (R Z5976 u68 68) u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3316,Z6907,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3639,Z7139,(R u1 Z40 1)⟩,⟨Z986,Z4644,Z986,Z986⟩,⟨Z2083,Z5265,Z2083,Z2083⟩,⟨Z2855,Z6234,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z340 79),Z3878,Z7281,(R u79 Z340 79)⟩,⟨(R u22 Z1197 22),Z4780,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2241,Z5504,Z2241,Z2241⟩,⟨(R u127 Z3061 127),Z6564,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z588 u28 28),(R Z4092 u76 76),(R Z7536 u88 88),(R Z588 u28 28)⟩,⟨Z1491,(R Z4932 u76 76),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5830,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3225,(R Z6776 u68 68),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z753 79),Z4344,(R Z7777 u104 104),(R u79 Z753 79)⟩,⟨(R u36 Z1825 36),Z5069,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2632 113),(R Z6023 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3417,(R Z6939 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3716,Z7183,(R u65 Z127 65)⟩,⟨(R Z1070 u86 86),Z4686,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2133,Z5304,Z2133,Z2133⟩,⟨(R Z2907 u88 88),Z6339,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3931,(R Z7352 u30 30),(R (R Z400 u68 68) u88 88)⟩,⟨Z1274,Z4835,Z1274,Z1274⟩,⟨Z2258,Z5635,Z2258,Z2258⟩,⟨(R u92 Z3106 92),(R Z6636 u104 104),(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u79 Z658 79),Z4130,(R Z7590 u104 104),(R u79 Z658 79)⟩,⟨(R u90 Z1545 90),(R Z4984 u76 76),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u110 Z2496 110),Z5851,(R u110 Z2496 110),(R u110 Z2496 110)⟩,⟨(R u127 Z3252 127),(R (R Z6801 u68 68) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4452,Z7836,(R u79 Z787 79)⟩,⟨Z1885,Z5140,Z1885,Z1885⟩,⟨Z2684,(R Z6076 u104 104),Z2684,Z2684⟩,⟨Z3462,(R Z6982 u30 30),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3764,(R Z7206 u88 88),(R u1 Z206 1)⟩,⟨Z1129,Z4714,Z1129,Z1129⟩,⟨(R u110 Z2167 110),Z5443,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R u113 Z2953 113),(R Z6394 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4001,(R Z7441 u30 30),(R u65 Z446 65)⟩,⟨(R u90 Z1334 90),Z4881,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2312,Z5727,Z2312,Z2312⟩,⟨(R u63 Z3137 63),Z6707,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z708,Z4182,(R (R Z7716 u30 30) u104 104),Z708⟩,⟨(R u92 Z1644 92),(R Z5032 u76 76),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u113 Z2537 113),Z5883,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3269 63),(R Z6853 u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u22 Z877 22),Z4502,(R u22 Z877 22),(R u22 Z877 22)⟩,⟨(R u102 Z1960 102),Z5185,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2739 113),Z6131,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3531,Z7028,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3595,(R Z7090 u88 88),(R u65 Z26 65)⟩,⟨Z966,Z4549,Z966,Z966⟩,⟨(R Z2028 u104 104),Z5250,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z2821 63),Z6195,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z300,Z3860,Z7254,Z300⟩,⟨(R u22 Z1185 22),Z4753,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2218,Z5490,Z2218,Z2218⟩,⟨(R u90 Z3011 90),Z6535,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u15 Z518 15),Z4048,(R (R Z7519 u30 30) u88 88),(R u15 Z518 15)⟩,⟨(R u92 (R u90 Z1435 90) 92),(R Z4906 u76 76),(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R u110 (R u102 Z2385 102) 110),Z5747,(R u110 (R u102 Z2385 102) 110),(R u110 (R u102 Z2385 102) 110)⟩,⟨(R (R Z3202 u30 30) u46 46),(R (R Z6753 u30 30) u68 68),(R (R Z3202 u30 30) u46 46),(R (R Z3202 u30 30) u46 46)⟩⟩,⟨⟨(R u15 Z741 15),Z4244,(R Z7753 u104 104),(R u15 Z741 15)⟩,⟨Z1809,(R Z5052 u76 76),Z1809,Z1809⟩,⟨(R u113 Z2575 113),(R Z5994 u68 68),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3324,Z6914,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3661,(R Z7153 u104 104),(R u1 Z45 1)⟩,⟨Z1000,Z4654,Z1000,Z1000⟩,⟨Z2104,Z5287,Z2104,Z2104⟩,⟨Z2874,Z6286,Z2874,Z2874⟩⟩,⟨⟨(R u79 Z346 79),Z3882,Z7292,(R u79 Z346 79)⟩,⟨Z1201,Z4800,Z1201,Z1201⟩,⟨Z2245,Z5508,Z2245,Z2245⟩,⟨Z3071,(R Z6574 u104 104),Z3071,Z3071⟩⟩,⟨⟨Z618,(R Z4104 u76 76),(R (R Z7549 u88 88) u104 104),Z618⟩,⟨Z1496,(R Z4936 u76 76),Z1496,Z1496⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5834,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3235 63),(R Z6783 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z758,Z4355,Z7782,Z758⟩,⟨(R u36 Z1829 36),Z5089,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u113 Z2636 113),Z6031,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3433,(R Z6946 u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3735,Z7189,(R Z139 u68 68)⟩,⟨Z1075,Z4696,Z1075,Z1075⟩,⟨Z2139,Z5308,Z2139,Z2139⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z6358 u30 30) u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),(R Z3974 u76 76),(R Z7380 u104 104),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨(R u92 (R u90 Z1316 90) 92),Z4851,(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨(R u36 Z2262 36),Z5647,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3111,Z6663,Z3111,Z3111⟩⟩,⟨⟨Z671,Z4144,(R Z7688 u30 30),Z671⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5000 u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2525 113),Z5856,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3256 127),(R (R Z6829 u30 30) u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4464,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1897,Z5144,Z1897,Z1897⟩,⟨(R Z2694 u100 100),Z6083,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3467,(R Z6987 u30 30),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3774,(R Z7212 u88 88),(R u65 Z225 65)⟩,⟨Z1150,Z4724,Z1150,Z1150⟩,⟨(R u110 Z2173 110),Z5452,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨Z2961,Z6411,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z452 65),Z4006,Z7450,(R u65 Z452 65)⟩,⟨Z1356,Z4886,Z1356,Z1356⟩,⟨(R Z2319 u46 46),Z5731,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u127 Z3151 127),(R Z6716 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z714,Z4194,(R Z7730 u30 30),Z714⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5036 u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2541,Z5931,Z2541,Z2541⟩,⟨(R u63 Z3273 63),(R (R Z6866 u68 68) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z913 u86 86),Z4512,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u110 (R u102 Z1970 102) 110),Z5210,(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,⟨Z2750,(R Z6142 u104 104),Z2750,Z2750⟩,⟨Z3540,Z7038,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3615,(R Z7125 u30 30),(R u65 Z30 65)⟩,⟨Z971,Z4624,Z971,Z971⟩,⟨(R u36 Z2037 36),Z5255,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u127 Z2837 127),Z6214,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3864,Z7260,(R u15 Z315 15)⟩,⟨Z1189,Z4764,Z1189,Z1189⟩,⟨Z2225,Z5494,Z2225,Z2225⟩,⟨(R u63 Z3025 63),Z6546,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4062 u76 76),(R (R Z7524 u88 88) u104 104),(R u79 Z556 79)⟩,⟨Z1464,(R Z4917 u76 76),Z1464,Z1464⟩,⟨(R u110 (R u102 Z2389 102) 110),Z5751,(R u110 (R u102 Z2389 102) 110),(R u110 (R u102 Z2389 102) 110)⟩,⟨(R u110 Z3213 110),(R Z6758 u68 68),(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R u79 Z745 79),Z4318,Z7760,(R u79 Z745 79)⟩,⟨(R Z1815 u100 100),(R Z5056 u76 76),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2594,(R (R Z6002 u68 68) u104 104),Z2594,Z2594⟩,⟨Z3352,(R Z6918 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3680,Z7158,(R u65 Z70 65)⟩,⟨Z1023,Z4661,Z1023,Z1023⟩,⟨Z2110,Z5291,Z2110,Z2110⟩,⟨Z2881,Z6310,Z2881,Z2881⟩⟩,⟨⟨Z366,Z3886,(R (R Z7309 u30 30) u88 88),Z366⟩,⟨Z1247,Z4806,Z1247,Z1247⟩,⟨(R u36 Z2250 36),Z5603,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R Z3093 u28 28),Z6591,(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4114 u76 76),(R Z7556 u88 88),(R u15 Z630 15)⟩,⟨Z1529,(R Z4958 u76 76),Z1529,Z1529⟩,⟨Z2454,Z5841,Z2454,Z2454⟩,⟨(R u63 Z3239 63),(R Z6791 u68 68),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4362,Z7790,(R u15 Z762 15)⟩,⟨(R u36 Z1833 36),Z5095,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u36 Z2661 36),(R Z6046 u88 88),(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3439,(R Z6951 u88 88),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3741,(R Z7195 u104 104),(R u36 Z156 36)⟩,⟨(R u22 Z1082 22),Z4700,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2150,Z5312,Z2150,Z2150⟩,⟨(R u49 Z2926 49),(R (R Z6374 u88 88) u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3981,(R Z7402 u88 88),(R u1 Z414 1)⟩,⟨(R u90 Z1320 90),Z4855,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2280,Z5660,Z2280,Z2280⟩,⟨(R u92 Z3115 92),Z6679,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R (R Z694 u30 30) u46 46),Z4160,(R Z7696 u30 30),(R (R Z694 u30 30) u46 46)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5007 u76 76),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2529 113),Z5863,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3260 127),(R (R Z6837 u30 30) u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4472,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1905 102),Z5167,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2698 u100 100),Z6095,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3495,(R Z6994 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3827,(R Z7220 u104 104),(R u65 Z237 65)⟩,⟨Z1155,(R Z4733 u76 76),Z1155,Z1155⟩,⟨Z2177,Z5458,Z2177,Z2177⟩,⟨Z2977,Z6430,Z2977,Z2977⟩⟩,⟨⟨Z470,Z4022,(R Z7469 u104 104),Z470⟩,⟨(R Z1366 u28 28),Z4891,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u110 Z2329 110),Z5735,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u127 Z3162 127),(R Z6722 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z718,Z4208,Z7735,Z718⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5040 u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2547 49),(R Z5956 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3293 127),(R Z6881 u68 68),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z925,Z4528,Z925,Z925⟩,⟨Z1980,Z5218,Z1980,Z1980⟩,⟨(R Z2774 u38 38),Z6151,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3553,Z7051,Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3577,Z7067,(R u65 Z19 65)⟩,⟨Z948,Z4536,Z948,Z948⟩,⟨Z2002,Z5239,Z2002,Z2002⟩,⟨(R u102 Z2793 102),Z6168,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u22 Z264 22),Z3832,(R Z7243 u30 30),(R u22 Z264 22)⟩,⟨(R Z1176 u88 88),(R Z4744 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2189,Z5463,Z2189,Z2189⟩,⟨(R u90 Z2998 90),(R Z6494 u30 30),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u90 Z491 90),Z4034,(R (R Z7490 u30 30) u88 88),(R u90 Z491 90)⟩,⟨(R u92 (R u90 Z1421 90) 92),Z4897,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R u110 Z2377 110),Z5740,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨Z3175,(R Z6731 u68 68),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z731 15),Z4232,(R Z7741 u104 104),(R u15 Z731 15)⟩,⟨(R u102 Z1755 102),(R Z5045 u76 76),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2568 113),(R Z5964 u68 68),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3298 127),Z6902,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,(R Z7130 u104 104),(R u1 Z37 1)⟩,⟨Z980,Z4636,Z980,Z980⟩,⟨(R u36 Z2048 36),Z5262,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u127 Z2849 127),Z6227,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3875,(R Z7275 u104 104),(R u79 Z331 79)⟩,⟨(R u22 Z1194 22),Z4776,(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2237,Z5501,Z2237,Z2237⟩,⟨(R u127 Z3051 127),Z6560,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z580,(R Z4078 u76 76),(R Z7530 u88 88),Z580⟩,⟨Z1481,(R Z4926 u76 76),Z1481,Z1481⟩,⟨(R u110 (R u102 Z2394 102) 110),Z5823,(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,⟨(R u110 Z3220 110),(R (R Z6765 u68 68) u88 88),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R u79 Z750 79),Z4328,(R Z7769 u104 104),(R u79 Z750 79)⟩,⟨(R u36 Z1822 36),Z5065,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2622 113),(R Z6012 u68 68),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3397,(R Z6935 u30 30),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3701,Z7173,(R u1 Z91 1)⟩,⟨Z1037,Z4678,Z1037,Z1037⟩,⟨Z2125,Z5297,Z2125,Z2125⟩,⟨Z2886,Z6330,Z2886,Z2886⟩⟩,⟨⟨Z377,Z3915,(R Z7321 u30 30),Z377⟩,⟨(R u90 Z1265 90),Z4812,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2255,Z5628,Z2255,Z2255⟩,⟨Z3099,Z6620,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z648 79),(R Z4120 u76 76),(R Z7566 u88 88),(R u79 Z648 79)⟩,⟨(R u90 Z1538 90),(R Z4964 u76 76),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2479,Z5848,Z2479,Z2479⟩,⟨(R u127 Z3249 127),(R (R Z6798 u68 68) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4428,(R Z7830 u104 104),(R u15 Z767 15)⟩,⟨(R u36 Z1838 36),Z5101,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2678,Z6064,Z2678,Z2678⟩,⟨Z3456,(R Z6957 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z162,Z3761,(R Z7202 u88 88),Z162⟩,⟨(R u22 Z1092 22),Z4708,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2164,Z5440,Z2164,Z2164⟩,⟨(R u113 Z2946 113),(R Z6383 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3992,(R Z7409 u88 88),(R u65 Z437 65)⟩,⟨(R u92 (R u90 Z1329 90) 92),Z4878,(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨(R (R Z2293 u76 76) u100 100),Z5700,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u63 Z3127 63),Z6703,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u110 Z704 110),Z4176,(R Z7710 u30 30),(R u110 Z704 110)⟩,⟨(R (R Z1629 u28 28) u30 30),(R Z5029 u76 76),(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R u113 Z2534 113),Z5869,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3266 63),(R Z6846 u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4494,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1957 102),Z5179,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2731 113),(R Z6114 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3510,(R Z7017 u104 104),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,(R Z7085 u88 88),(R u65 Z23 65)⟩,⟨Z961,Z4544,Z961,Z961⟩,⟨(R Z2024 u104 104),Z5245,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2814 63),Z6182,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u102 Z288 102),Z3854,(R Z7250 u104 104),(R u102 Z288 102)⟩,⟨Z1181,(R Z4749 u76 76),Z1181,Z1181⟩,⟨Z2212,Z5487,Z2212,Z2212⟩,⟨(R u90 Z3006 90),(R Z6514 u30 30),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u90 Z505 90),Z4042,(R (R Z7513 u30 30) u88 88),(R u90 Z505 90)⟩,⟨(R u92 Z1427 92),Z4901,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u110 (R u102 Z2382 102) 110),Z5744,(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,⟨(R Z3199 u30 30),(R Z6748 u68 68),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 Z736 15),Z4240,(R Z7749 u104 104),(R u15 Z736 15)⟩,⟨(R u36 Z1770 36),(R Z5049 u76 76),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2572 113),(R Z5978 u68 68),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3317,Z6908,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,Z7144,(R u1 Z42 1)⟩,⟨Z989,Z4646,Z989,Z989⟩,⟨Z2084,Z5266,Z2084,Z2084⟩,⟨Z2859,(R Z6238 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z341 79),Z3879,Z7284,(R u79 Z341 79)⟩,⟨(R u22 Z1198 22),Z4781,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2242,Z5505,Z2242,Z2242⟩,⟨(R u127 Z3062 127),Z6566,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z589 u28 28),(R Z4096 u76 76),(R Z7537 u88 88),(R Z589 u28 28)⟩,⟨Z1493,(R Z4933 u76 76),Z1493,Z1493⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5831,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3232 63),(R Z6777 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4346,(R Z7779 u104 104),(R u79 Z754 79)⟩,⟨(R u36 Z1826 36),Z5070,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2633 113),(R Z6026 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3418,Z6941,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3719,Z7185,(R u65 Z128 65)⟩,⟨(R Z1071 u86 86),Z4688,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2134,Z5305,Z2134,Z2134⟩,⟨(R (R Z2908 u88 88) u104 104),Z6342,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3946,Z7356,(R (R Z401 u68 68) u104 104)⟩,⟨Z1280,Z4838,Z1280,Z1280⟩,⟨(R u36 Z2259 36),Z5643,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3108,(R Z6644 u104 104),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z659 79),Z4132,Z7591,(R u79 Z659 79)⟩,⟨(R Z1550 u86 86),(R Z4988 u76 76),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R Z2505 u104 104),Z5853,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3253 127),(R (R Z6803 u68 68) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4454,Z7846,(R u79 Z788 79)⟩,⟨(R Z1892 u38 38),Z5141,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2686,Z6078,Z2686,Z2686⟩,⟨Z3463,(R Z6983 u30 30),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3765,(R (R Z7208 u88 88) u104 104),(R u1 Z207 1)⟩,⟨Z1130,Z4716,Z1130,Z1130⟩,⟨(R u110 Z2168 110),Z5446,(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨(R u113 Z2955 113),(R Z6395 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4002,(R Z7442 u30 30),(R u65 Z447 65)⟩,⟨(R u90 Z1339 90),Z4882,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2313,Z5728,Z2313,Z2313⟩,⟨(R u63 Z3138 63),Z6708,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u110 Z710 110),Z4184,(R Z7721 u30 30),(R u110 Z710 110)⟩,⟨(R u92 Z1645 92),(R Z5033 u76 76),(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u113 Z2538 113),Z5895,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3270 63),(R Z6854 u68 68),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z888 u26 26),Z4504,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u110 (R u102 Z1967 102) 110),Z5186,(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,⟨(R u113 Z2743 113),Z6134,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3536,Z7029,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3596,(R Z7093 u88 88),(R u65 Z27 65)⟩,⟨Z967,Z4550,Z967,Z967⟩,⟨Z2029,Z5251,Z2029,Z2029⟩,⟨(R u63 Z2823 63),Z6196,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3861,Z7255,(R u15 Z308 15)⟩,⟨(R u22 Z1186 22),Z4757,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2219,Z5491,Z2219,Z2219⟩,⟨Z3012,Z6536,Z3012,Z3012⟩⟩,⟨⟨(R u15 Z519 15),(R Z4052 u76 76),(R (R Z7520 u30 30) u88 88),(R u15 Z519 15)⟩,⟨(R u92 Z1438 92),(R Z4910 u76 76),(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R u110 Z2386 110),Z5748,(R u110 Z2386 110),(R u110 Z2386 110)⟩,⟨(R (R Z3203 u30 30) u46 46),(R Z6754 u68 68),(R (R Z3203 u30 30) u46 46),(R (R Z3203 u30 30) u46 46)⟩⟩,⟨⟨(R u79 Z742 79),Z4248,Z7754,(R u79 Z742 79)⟩,⟨(R Z1812 u100 100),(R Z5053 u76 76),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2576 113),(R Z5995 u68 68),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3325,Z6915,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3665,(R Z7155 u104 104),(R u65 Z66 65)⟩,⟨(R u92 Z1005 92),Z4656,(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2107,Z5288,Z2107,Z2107⟩,⟨Z2875,(R Z6294 u88 88),Z2875,Z2875⟩⟩,⟨⟨Z349,Z3883,(R Z7293 u88 88),Z349⟩,⟨Z1202,Z4801,Z1202,Z1202⟩,⟨(R u36 Z2247 36),Z5587,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3073,(R Z6576 u104 104),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z619 15),(R Z4106 u76 76),(R (R Z7550 u88 88) u104 104),(R u15 Z619 15)⟩,⟨Z1497,(R Z4953 u76 76),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5835,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3236 63),(R Z6784 u68 68),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4356,Z7786,(R u15 Z759 15)⟩,⟨(R u36 Z1830 36),Z5090,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2647,Z6038,Z2647,Z2647⟩,⟨Z3434,(R (R Z6948 u30 30) u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z146,Z3737,(R Z7191 u30 30),Z146⟩,⟨(R u22 Z1077 22),Z4697,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2144,Z5309,Z2144,Z2144⟩,⟨Z2912,(R Z6362 u88 88),Z2912,Z2912⟩⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),(R Z3976 u76 76),Z7387,(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨(R u92 (R u90 Z1317 90) 92),Z4852,(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨Z2269,Z5650,Z2269,Z2269⟩,⟨(R u92 Z3112 92),Z6664,(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨Z682,Z4146,(R (R Z7690 u30 30) u104 104),Z682⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5004 u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2526 113),Z5857,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3257 127),(R (R Z6830 u30 30) u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z810 u76 76),Z4466,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u102 Z1899 102),Z5145,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2695,Z6091,Z2695,Z2695⟩,⟨Z3488,(R Z6989 u30 30),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3810,(R Z7213 u88 88),(R u65 Z226 65)⟩,⟨Z1151,Z4726,Z1151,Z1151⟩,⟨(R u110 Z2174 110),Z5453,(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨Z2965,Z6414,Z2965,Z2965⟩⟩,⟨⟨Z455,Z4008,Z7451,Z455⟩,⟨Z1357,Z4887,Z1357,Z1357⟩,⟨(R u110 Z2326 110),Z5732,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u127 Z3152 127),(R (R Z6717 u68 68) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u110 Z715 110),Z4202,(R Z7731 u30 30),(R u110 Z715 110)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5037 u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2543 49),Z5935,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3274 63),(R (R Z6867 u68 68) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z917,Z4522,Z917,Z917⟩,⟨(R (R u102 Z1973 102) u104 104),Z5211,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2753,Z6146,Z2753,Z2753⟩,⟨Z3542,(R Z7039 u88 88),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3616,(R Z7126 u30 30),(R u65 Z31 65)⟩,⟨Z973,Z4628,Z973,Z973⟩,⟨Z2038,Z5256,Z2038,Z2038⟩,⟨(R u127 Z2840 127),Z6215,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z317 15),Z3866,Z7262,(R u15 Z317 15)⟩,⟨Z1190,Z4769,Z1190,Z1190⟩,⟨Z2229,Z5495,Z2229,Z2229⟩,⟨(R u63 Z3037 63),Z6547,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4064 u76 76),(R Z7525 u88 88),(R u79 Z557 79)⟩,⟨Z1465,(R Z4919 u76 76),Z1465,Z1465⟩,⟨(R u110 Z2390 110),Z5752,(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨Z3214,(R Z6759 u68 68),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z746 79),Z4320,Z7761,(R u79 Z746 79)⟩,⟨Z1817,Z5058,Z1817,Z1817⟩,⟨(R u49 Z2595 49),(R (R Z6004 u68 68) u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3392,(R Z6921 u30 30),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3684,Z7165,(R u65 Z71 65)⟩,⟨(R u22 Z1025 22),Z4664,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2112,Z5293,Z2112,Z2112⟩,⟨Z2882,Z6311,Z2882,Z2882⟩⟩,⟨⟨Z369,Z3895,(R (R Z7313 u88 88) u104 104),Z369⟩,⟨Z1248,Z4807,Z1248,Z1248⟩,⟨(R u36 Z2251 36),Z5604,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R Z3094 u28 28),Z6592,(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4116 u76 76),(R Z7558 u88 88),(R u15 Z632 15)⟩,⟨Z1530,(R Z4959 u76 76),Z1530,Z1530⟩,⟨(R Z2475 u46 46),Z5843,(R Z2475 u46 46),(R Z2475 u46 46)⟩,⟨(R u63 Z3242 63),(R (R Z6793 u68 68) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z763 15),Z4364,Z7794,(R u15 Z763 15)⟩,⟨(R u36 Z1834 36),Z5097,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u36 Z2664 36),Z6050,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3451,(R (R Z6952 u88 88) u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z158,Z3756,Z7197,Z158⟩,⟨(R u22 Z1083 22),Z4701,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2151,Z5432,Z2151,Z2151⟩,⟨(R u49 Z2930 49),(R (R Z6375 u88 88) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3982,(R Z7403 u88 88),(R u1 Z415 1)⟩,⟨(R u92 (R u90 Z1325 90) 92),Z4856,(R u92 (R u90 Z1325 90) 92),(R u92 (R u90 Z1325 90) 92)⟩,⟨(R Z2289 u100 100),Z5661,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u92 Z3117 92),Z6680,(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨(R (R Z695 u30 30) u46 46),Z4164,(R (R Z7698 u30 30) u104 104),(R (R Z695 u30 30) u46 46)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5008 u76 76),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2530 113),Z5864,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3261 127),(R Z6839 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4482,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1911,Z5168,Z1911,Z1911⟩,⟨(R Z2699 u100 100),Z6098,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3496,Z6996,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3828,Z7225,(R u65 Z238 65)⟩,⟨Z1167,(R Z4734 u76 76),Z1167,Z1167⟩,⟨(R u110 Z2179 110),Z5459,(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨(R Z2989 u26 26),Z6431,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z472,Z4024,(R Z7471 u104 104),Z472⟩,⟨(R u92 Z1369 92),Z4892,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u110 Z2331 110),Z5736,(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨(R u127 Z3163 127),(R (R Z6724 u68 68) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4210,Z7736,(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5041 u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2548 49),(R Z5958 u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3294 127),Z6884,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z926,Z4530,Z926,Z926⟩,⟨Z1989,Z5219,Z1989,Z1989⟩,⟨Z2781,Z6158,Z2781,Z2781⟩,⟨Z3560,Z7052,Z3560,Z3560⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3578,Z7077,(R u65 Z20 65)⟩,⟨Z949,Z4538,Z949,Z949⟩,⟨Z2015,Z5240,Z2015,Z2015⟩,⟨(R u102 Z2796 102),Z6170,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u102 Z277 102),Z3842,(R Z7245 u30 30),(R u102 Z277 102)⟩,⟨(R Z1177 u88 88),(R Z4746 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2191,Z5481,Z2191,Z2191⟩,⟨(R u90 Z3001 90),(R Z6495 u30 30),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u90 Z495 90),Z4036,(R Z7491 u88 88),(R u90 Z495 90)⟩,⟨(R u92 (R u90 Z1422 90) 92),Z4898,(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R u110 Z2378 110),Z5741,(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨Z3177,(R Z6733 u68 68),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z732 15),Z4234,Z7742,(R u15 Z732 15)⟩,⟨(R u102 Z1756 102),(R Z5046 u76 76),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2569 113),(R (R Z5974 u68 68) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3299 127),(R Z6903 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3632,Z7131,(R u1 Z38 1)⟩,⟨Z982,Z4638,Z982,Z982⟩,⟨(R u36 Z2049 36),Z5263,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u127 Z2850 127),Z6230,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3876,(R Z7276 u104 104),(R u79 Z334 79)⟩,⟨(R u22 Z1195 22),Z4777,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2238,Z5502,Z2238,Z2238⟩,⟨(R u127 Z3056 127),Z6562,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z586 u28 28),(R Z4080 u76 76),(R (R Z7532 u88 88) u104 104),(R Z586 u28 28)⟩,⟨Z1482,(R Z4929 u76 76),Z1482,Z1482⟩,⟨(R u110 Z2397 110),Z5824,(R u110 Z2397 110),(R u110 Z2397 110)⟩,⟨Z3221,(R (R Z6772 u68 68) u104 104),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z751 79),Z4338,Z7770,(R u79 Z751 79)⟩,⟨(R u36 Z1823 36),Z5066,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2623 113),(R Z6019 u68 68),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3399,Z6936,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3703,(R Z7174 u88 88),(R u1 Z100 1)⟩,⟨Z1063,Z4680,Z1063,Z1063⟩,⟨Z2130,Z5300,Z2130,Z2130⟩,⟨Z2896,Z6331,Z2896,Z2896⟩⟩,⟨⟨Z378,Z3922,(R Z7343 u30 30),Z378⟩,⟨(R u90 Z1267 90),Z4826,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u36 Z2256 36),Z5629,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u92 Z3101 92),Z6626,(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R u79 Z656 79),Z4122,(R Z7578 u30 30),(R u79 Z656 79)⟩,⟨(R u90 Z1539 90),(R Z4965 u76 76),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u110 Z2492 110),Z5849,(R u110 Z2492 110),(R u110 Z2492 110)⟩,⟨(R u127 Z3250 127),(R (R (R Z6799 u68 68) u88 88) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4440,(R Z7832 u104 104),(R u15 Z768 15)⟩,⟨(R u36 Z1843 36),Z5116,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨Z2680,Z6068,Z2680,Z2680⟩,⟨Z3458,(R Z6958 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z194,Z3762,(R (R Z7204 u30 30) u88 88),Z194⟩,⟨(R u22 Z1095 22),Z4710,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2165,Z5441,Z2165,Z2165⟩,⟨(R u113 Z2947 113),(R Z6384 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3998,(R Z7434 u30 30),(R u65 Z440 65)⟩,⟨(R u92 (R u90 Z1330 90) 92),Z4879,(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R (R Z2294 u76 76) u100 100),Z5702,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u63 Z3128 63),Z6704,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z705,Z4178,(R (R Z7713 u30 30) u104 104),Z705⟩,⟨(R Z1630 u30 30),(R Z5030 u76 76),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u113 Z2535 113),Z5870,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3267 63),(R (R Z6849 u68 68) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z864,Z4498,Z864,Z864⟩,⟨(R u110 (R u102 Z1958 102) 110),Z5183,(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,⟨(R u113 Z2732 113),Z6118,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3527,(R Z7019 u104 104),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3593,(R (R Z7088 u88 88) u104 104),(R u65 Z24 65)⟩,⟨Z964,Z4546,Z964,Z964⟩,⟨(R Z2025 u104 104),Z5246,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z2815 63),(R Z6190 u30 30),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u102 Z291 102),Z3858,Z7251,(R u102 Z291 102)⟩,⟨(R u22 Z1183 22),(R Z4750 u76 76),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2214,Z5488,Z2214,Z2214⟩,⟨(R u90 Z3007 90),(R Z6524 u30 30),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R Z507 u76 76),Z4044,(R (R (R Z7515 u30 30) u88 88) u104 104),(R Z507 u76 76)⟩,⟨(R u92 (R u90 Z1431 90) 92),Z4902,(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R u110 (R u102 Z2383 102) 110),Z5745,(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,⟨(R (R Z3200 u30 30) u46 46),(R Z6749 u68 68),(R (R Z3200 u30 30) u46 46),(R (R Z3200 u30 30) u46 46)⟩⟩,⟨⟨(R u15 Z737 15),Z4241,(R Z7751 u104 104),(R u15 Z737 15)⟩,⟨(R u36 Z1771 36),(R Z5050 u76 76),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2573 113),(R Z5991 u68 68),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3321,(R Z6910 u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3654,Z7146,(R u1 Z43 1)⟩,⟨(R Z995 u28 28),Z4648,(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z2095,Z5267,Z2095,Z2095⟩,⟨Z2871,(R Z6250 u30 30),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z343 79),Z3880,Z7285,(R u79 Z343 79)⟩,⟨Z1199,Z4782,Z1199,Z1199⟩,⟨Z2243,Z5506,Z2243,Z2243⟩,⟨(R u127 Z3063 127),Z6567,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z590 u28 28),(R Z4098 u76 76),(R (R Z7546 u88 88) u104 104),(R Z590 u28 28)⟩,⟨Z1494,(R Z4934 u76 76),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5832,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3233 63),(R (R Z6779 u68 68) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4350,(R Z7780 u104 104),(R u79 Z755 79)⟩,⟨(R u36 Z1827 36),Z5071,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2634 113),(R Z6027 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3420,Z6943,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3724,Z7186,(R u65 Z129 65)⟩,⟨(R Z1072 u86 86),Z4692,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2135,Z5306,Z2135,Z2135⟩,⟨(R (R Z2909 u88 88) u104 104),Z6346,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z3955,Z7361,(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1287,Z4841,Z1287,Z1287⟩,⟨(R u36 Z2260 36),Z5644,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3109,Z6654,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z660 79),Z4140,Z7595,(R u79 Z660 79)⟩,⟨Z1553,(R Z4991 u76 76),Z1553,Z1553⟩,⟨(R u49 Z2514 49),Z5854,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3254 127),(R (R Z6804 u68 68) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4456,Z7847,(R u79 Z792 79)⟩,⟨(R Z1893 u38 38),Z5142,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2688,Z6079,Z2688,Z2688⟩,⟨Z3464,(R Z6984 u30 30),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3771,(R Z7209 u88 88),(R u1 Z213 1)⟩,⟨Z1135,Z4718,Z1135,Z1135⟩,⟨(R u110 Z2169 110),Z5447,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u113 Z2956 113),(R Z6398 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4003,Z7444,(R u65 Z449 65)⟩,⟨Z1341,Z4884,Z1341,Z1341⟩,⟨(R Z2316 u46 46),Z5729,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u63 Z3139 63),Z6711,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z711,Z4186,(R Z7722 u30 30),Z711⟩,⟨(R Z1656 u88 88),(R Z5034 u76 76),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2539 113),Z5903,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3271 63),(R (R Z6856 u68 68) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u90 Z904 90),Z4506,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u110 (R u102 Z1968 102) 110),Z5187,(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨(R u113 Z2744 113),Z6135,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3538,Z7034,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3613,(R Z7094 u88 88),(R u65 Z28 65)⟩,⟨Z969,Z4551,Z969,Z969⟩,⟨(R u36 Z2035 36),Z5253,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u63 Z2826 63),Z6198,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3862,Z7256,(R u15 Z309 15)⟩,⟨Z1187,Z4760,Z1187,Z1187⟩,⟨Z2223,Z5492,Z2223,Z2223⟩,⟨Z3018,Z6539,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z531 15),(R Z4054 u76 76),(R Z7522 u88 88),(R u15 Z531 15)⟩,⟨(R u92 (R Z1445 u76 76) 92),(R Z4914 u76 76),(R u92 (R Z1445 u76 76) 92),(R u92 (R Z1445 u76 76) 92)⟩,⟨(R u110 Z2387 110),Z5749,(R u110 Z2387 110),(R u110 Z2387 110)⟩,⟨(R u110 Z3209 110),(R Z6755 u68 68),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R u79 Z743 79),Z4250,Z7757,(R u79 Z743 79)⟩,⟨(R Z1813 u100 100),(R Z5054 u76 76),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2577 113),(R Z5996 u68 68),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3326,Z6916,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3668,(R Z7156 u104 104),(R u65 Z67 65)⟩,⟨(R u92 Z1011 92),Z4658,(R u92 Z1011 92),(R u92 Z1011 92)⟩,⟨Z2108,Z5289,Z2108,Z2108⟩,⟨Z2878,Z6298,Z2878,Z2878⟩⟩,⟨⟨Z353,Z3884,(R Z7296 u30 30),Z353⟩,⟨Z1207,Z4802,Z1207,Z1207⟩,⟨Z2248,Z5591,Z2248,Z2248⟩,⟨Z3085,Z6583,Z3085,Z3085⟩⟩,⟨⟨(R u15 Z621 15),(R Z4108 u76 76),(R (R Z7551 u88 88) u104 104),(R u15 Z621 15)⟩,⟨Z1499,(R Z4954 u76 76),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5838,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3237 63),(R (R Z6786 u68 68) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4358,Z7788,(R u15 Z760 15)⟩,⟨(R u36 Z1831 36),Z5091,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u36 Z2655 36),Z6042,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3436,(R Z6949 u88 88),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3738,Z7192,(R u36 Z150 36)⟩,⟨(R u22 Z1079 22),Z4698,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2145,Z5310,Z2145,Z2145⟩,⟨(R u49 Z2920 49),(R Z6363 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z406,Z3978,(R (R Z7400 u30 30) u88 88),Z406⟩,⟨(R u92 (R u90 Z1318 90) 92),Z4853,(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨Z2271,Z5656,Z2271,Z2271⟩,⟨(R u92 Z3113 92),Z6670,(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨(R Z692 u30 30),Z4148,(R Z7694 u30 30),(R Z692 u30 30)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5005 u76 76),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2527 113),Z5858,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3258 127),(R (R (R Z6832 u30 30) u68 68) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z811,Z4468,Z811,Z811⟩,⟨(R u102 Z1900 102),Z5146,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2696 u100 100),Z6092,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3489,(R Z6990 u30 30),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3823,(R Z7214 u88 88),(R u65 Z227 65)⟩,⟨Z1153,Z4728,Z1153,Z1153⟩,⟨(R u110 Z2175 110),Z5456,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨Z2966,(R Z6422 u104 104),Z2966,Z2966⟩⟩,⟨⟨Z459,Z4018,Z7458,Z459⟩,⟨(R Z1363 u28 28),Z4889,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u110 Z2327 110),Z5733,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u127 Z3153 127),(R (R Z6720 u30 30) u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u110 Z716 110),Z4204,(R Z7732 u30 30),(R u110 Z716 110)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5038 u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2545 49),Z5942,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3291 127),(R Z6875 u68 68),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z922,Z4524,Z922,Z922⟩,⟨Z1977,Z5214,Z1977,Z1977⟩,⟨(R u22 Z2762 22),Z6147,(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3543,Z7043,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3617,(R Z7127 u30 30),(R u65 Z32 65)⟩,⟨Z974,Z4630,Z974,Z974⟩,⟨Z2039,Z5257,Z2039,Z2039⟩,⟨(R u127 Z2841 127),Z6222,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3868,Z7263,(R u15 Z318 15)⟩,⟨Z1191,Z4771,Z1191,Z1191⟩,⟨Z2230,Z5497,Z2230,Z2230⟩,⟨(R u127 Z3045 127),Z6551,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4072 u76 76),(R Z7526 u88 88),(R Z562 u76 76)⟩,⟨(R Z1470 u30 30),(R Z4920 u76 76),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u110 (R u102 Z2391 102) 110),Z5818,(R u110 (R u102 Z2391 102) 110),(R u110 (R u102 Z2391 102) 110)⟩,⟨(R u110 Z3215 110),(R Z6761 u68 68),(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R u79 Z747 79),Z4322,Z7762,(R u79 Z747 79)⟩,⟨(R u36 Z1819 36),Z5060,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2598 49),(R Z6006 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3393,Z6930,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3686,Z7166,(R Z87 u68 68)⟩,⟨(R u22 Z1027 22),Z4668,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z2113,Z5294,Z2113,Z2113⟩,⟨Z2883,Z6314,Z2883,Z2883⟩⟩,⟨⟨Z372,Z3902,(R Z7315 u88 88),Z372⟩,⟨(R Z1259 u26 26),Z4809,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2252,Z5605,Z2252,Z2252⟩,⟨(R Z3095 u28 28),Z6596,(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4117 u76 76),(R Z7559 u88 88),(R u15 Z633 15)⟩,⟨(R u90 Z1532 90),(R Z4960 u76 76),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R Z2476 u46 46),Z5844,(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨(R u63 Z3244 63),(R (R (R Z6795 u30 30) u68 68) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z764 15),Z4366,(R Z7822 u104 104),(R u15 Z764 15)⟩,⟨(R u36 Z1835 36),Z5098,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2665,(R Z6058 u30 30),Z2665,Z2665⟩,⟨Z3452,(R Z6953 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3758,Z7199,(R u36 Z159 36)⟩,⟨(R u22 Z1086 22),Z4703,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2152,Z5435,Z2152,Z2152⟩,⟨(R u49 Z2932 49),(R (R Z6376 u88 88) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z424 1),Z3983,(R (R Z7404 u88 88) u104 104),(R u1 Z424 1)⟩,⟨(R u92 (R u90 Z1326 90) 92),Z4857,(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨(R (R Z2290 u76 76) u100 100),Z5662,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3118,Z6682,Z3118,Z3118⟩⟩,⟨⟨(R (R Z696 u30 30) u46 46),Z4168,(R Z7702 u30 30),(R (R Z696 u30 30) u46 46)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5009 u76 76),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2531 113),Z5865,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3263 127),(R (R Z6841 u68 68) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4484,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1923,Z5174,Z1923,Z1923⟩,⟨(R u49 Z2706 49),Z6099,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3498,Z6998,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3829,(R Z7238 u30 30),(R u65 Z239 65)⟩,⟨Z1168,(R Z4736 u76 76),Z1168,Z1168⟩,⟨(R u110 Z2180 110),Z5460,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R Z2990 u26 26),Z6439,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z474,Z4028,(R Z7472 u104 104),Z474⟩,⟨(R u92 Z1375 92),Z4894,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2347,Z5737,Z2347,Z2347⟩,⟨(R u127 Z3164 127),(R Z6726 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4212,Z7738,(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5042 u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2549 49),(R Z5959 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3295 127),(R Z6887 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z934,Z4531,Z934,Z934⟩,⟨Z1993,Z5220,Z1993,Z1993⟩,⟨(R u102 Z2782 102),Z6159,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3561,(R Z7057 u30 30),Z3561,Z3561⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3579,Z7080,(R u65 Z21 65)⟩,⟨Z950,Z4540,Z950,Z950⟩,⟨Z2016,Z5243,Z2016,Z2016⟩,⟨(R Z2801 u86 86),Z6174,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u102 Z282 102),Z3847,(R Z7246 u30 30),(R u102 Z282 102)⟩,⟨(R Z1179 u88 88),(R Z4747 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2192,Z5484,Z2192,Z2192⟩,⟨Z3002,(R Z6496 u30 30),Z3002,Z3002⟩⟩,⟨⟨(R u90 Z502 90),Z4038,(R (R Z7494 u88 88) u104 104),(R u90 Z502 90)⟩,⟨(R u92 (R u90 Z1424 90) 92),Z4899,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R u110 (R u102 Z2379 102) 110),Z5742,(R u110 (R u102 Z2379 102) 110),(R u110 (R u102 Z2379 102) 110)⟩,⟨Z3182,(R (R Z6734 u68 68) u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z734 15),Z4236,Z7747,(R u15 Z734 15)⟩,⟨(R Z1762 u100 100),(R Z5047 u76 76),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2570 113),(R (R Z5975 u68 68) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3300 127),(R Z6906 u30 30),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3637,Z7132,(R u1 Z39 1)⟩,⟨Z983,Z4640,Z983,Z983⟩,⟨Z2050,Z5264,Z2050,Z2050⟩,⟨(R u127 Z2852 127),Z6231,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3877,(R Z7277 u104 104),(R u79 Z335 79)⟩,⟨(R u22 Z1196 22),Z4778,(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2240,Z5503,Z2240,Z2240⟩,⟨(R u127 Z3057 127),Z6563,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z587,(R Z4090 u76 76),(R Z7534 u88 88),Z587⟩,⟨Z1483,(R Z4930 u76 76),Z1483,Z1483⟩,⟨Z2401,Z5828,Z2401,Z2401⟩,⟨(R u110 Z3223 110),(R Z6774 u68 68),(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R u79 Z752 79),Z4342,Z7775,(R u79 Z752 79)⟩,⟨(R u36 Z1824 36),Z5067,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2624 113),(R Z6020 u68 68),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3412,Z6937,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3704,(R Z7181 u104 104),(R u65 Z126 65)⟩,⟨Z1064,Z4684,Z1064,Z1064⟩,⟨Z2131,Z5303,Z2131,Z2131⟩,⟨(R Z2906 u104 104),Z6338,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z379,Z3927,(R Z7351 u30 30),Z379⟩,⟨(R u90 Z1268 90),Z4827,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u36 Z2257 36),Z5634,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3105,(R Z6630 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u79 Z657 79),Z4124,(R Z7585 u30 30),(R u79 Z657 79)⟩,⟨Z1542,(R Z4980 u76 76),Z1542,Z1542⟩,⟨(R u110 Z2493 110),Z5850,(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨(R u127 Z3251 127),(R (R Z6800 u68 68) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4444,Z7834,(R u79 Z786 79)⟩,⟨Z1871,Z5127,Z1871,Z1871⟩,⟨Z2682,(R Z6075 u104 104),Z2682,Z2682⟩,⟨Z3460,Z6969,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3763,(R Z7205 u88 88),(R u1 Z201 1)⟩,⟨(R (R u22 Z1100 22) u30 30),Z4712,(R (R u22 Z1100 22) u30 30),(R (R u22 Z1100 22) u30 30)⟩,⟨Z2166,Z5442,Z2166,Z2166⟩,⟨(R u113 Z2952 113),(R Z6390 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4000,(R (R Z7437 u30 30) u104 104),(R u65 Z441 65)⟩,⟨(R u90 Z1331 90),Z4880,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2295,Z5725,Z2295,Z2295⟩,⟨(R u63 Z3136 63),Z6706,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u110 Z707 110),Z4180,(R (R Z7715 u30 30) u104 104),(R u110 Z707 110)⟩,⟨(R Z1631 u28 28),(R Z5031 u76 76),(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R u113 Z2536 113),Z5879,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3268 63),(R Z6851 u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u22 Z876 22),Z4500,(R u22 Z876 22),(R u22 Z876 22)⟩,⟨(R u110 (R u102 Z1959 102) 110),Z5184,(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨(R u113 Z2733 113),Z6130,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3528,(R Z7020 u104 104),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3594,(R Z7089 u88 88),(R u65 Z25 65)⟩,⟨Z965,Z4548,Z965,Z965⟩,⟨(R Z2027 u104 104),Z5247,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z2820 63),Z6194,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z294 u86 86),Z3859,Z7252,(R Z294 u86 86)⟩,⟨(R u22 Z1184 22),Z4751,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2217,Z5489,Z2217,Z2217⟩,⟨(R u90 Z3009 90),(R Z6526 u30 30),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u15 Z517 15),Z4046,(R (R Z7517 u30 30) u88 88),(R u15 Z517 15)⟩,⟨(R u92 (R u90 Z1433 90) 92),(R Z4904 u76 76),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R u110 Z2384 110),Z5746,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R (R Z3201 u30 30) u46 46),(R (R Z6750 u68 68) u88 88),(R (R Z3201 u30 30) u46 46),(R (R Z3201 u30 30) u46 46)⟩⟩,⟨⟨(R u15 Z739 15),Z4243,(R Z7752 u104 104),(R u15 Z739 15)⟩,⟨Z1808,(R Z5051 u76 76),Z1808,Z1808⟩,⟨(R u113 Z2574 113),(R Z5992 u68 68),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3323,Z6912,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3656,(R Z7152 u104 104),(R u1 Z44 1)⟩,⟨(R u92 Z998 92),Z4652,(R u92 Z998 92),(R u92 Z998 92)⟩,⟨Z2096,Z5285,Z2096,Z2096⟩,⟨Z2872,Z6284,Z2872,Z2872⟩⟩,⟨⟨(R u79 Z344 79),Z3881,Z7290,(R u79 Z344 79)⟩,⟨Z1200,Z4783,Z1200,Z1200⟩,⟨(R u36 Z2244 36),Z5507,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3068,Z6568,Z3068,Z3068⟩⟩,⟨⟨(R Z591 u28 28),(R Z4100 u76 76),(R (R Z7547 u88 88) u104 104),(R Z591 u28 28)⟩,⟨Z1495,(R Z4935 u76 76),Z1495,Z1495⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5833,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3234 63),(R (R Z6782 u30 30) u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4354,(R Z7781 u104 104),(R u79 Z757 79)⟩,⟨(R u36 Z1828 36),Z5072,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2635 113),Z6030,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3432,Z6944,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3733,(R Z7188 u88 88),(R u65 Z130 65)⟩,⟨(R Z1074 u86 86),Z4694,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2136,Z5307,Z2136,Z2136⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6350 u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3971,(R Z7378 u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u92 (R u90 Z1315 90) 92),Z4845,(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨Z2261,Z5645,Z2261,Z2261⟩,⟨(R u92 Z3110 92),Z6655,(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨Z669,Z4142,(R Z7616 u104 104),Z669⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z4995 u76 76),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2524 49),Z5855,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3255 127),(R (R Z6805 u68 68) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4460,Z7852,(R u79 Z793 79)⟩,⟨(R Z1894 u38 38),Z5143,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2691,Z6082,Z2691,Z2691⟩,⟨Z3465,(R (R Z6985 u30 30) u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3773,(R Z7210 u88 88),(R u65 Z221 65)⟩,⟨Z1148,Z4720,Z1148,Z1148⟩,⟨Z2171,Z5450,Z2171,Z2171⟩,⟨(R u113 Z2958 113),Z6410,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4004,(R Z7446 u104 104),(R u65 Z450 65)⟩,⟨Z1355,Z4885,Z1355,Z1355⟩,⟨(R Z2318 u46 46),Z5730,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3140 63),(R Z6714 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u110 Z713 110),Z4188,(R Z7725 u30 30),(R u110 Z713 110)⟩,⟨Z1659,(R Z5035 u76 76),Z1659,Z1659⟩,⟨(R u113 Z2540 113),Z5915,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3272 63),(R (R Z6864 u68 68) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u90 Z905 90),Z4510,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u102 Z1969 102),Z5209,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2745 113),Z6138,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3539,Z7036,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3614,(R Z7118 u30 30),(R u65 Z29 65)⟩,⟨Z970,Z4552,Z970,Z970⟩,⟨(R u36 Z2036 36),Z5254,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u127 Z2834 127),Z6200,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z314 15),Z3863,(R Z7258 u104 104),(R u15 Z314 15)⟩,⟨Z1188,Z4763,Z1188,Z1188⟩,⟨Z2224,Z5493,Z2224,Z2224⟩,⟨(R u63 Z3024 63),(R Z6544 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4056 u76 76),(R Z7523 u88 88),(R u79 Z551 79)⟩,⟨Z1447,(R Z4916 u76 76),Z1447,Z1447⟩,⟨(R u110 (R u102 Z2388 102) 110),Z5750,(R u110 (R u102 Z2388 102) 110),(R u110 (R u102 Z2388 102) 110)⟩,⟨Z3212,(R (R Z6757 u68 68) u104 104),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z744 79),Z4252,Z7758,(R u79 Z744 79)⟩,⟨(R Z1814 u100 100),(R Z5055 u76 76),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2593,(R Z5999 u68 68),Z2593,Z2593⟩,⟨Z3327,Z6917,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3670,(R Z7157 u104 104),(R u65 Z68 65)⟩,⟨(R (R Z1019 u68 68) u88 88),Z4660,(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨Z2109,Z5290,Z2109,Z2109⟩,⟨Z2880,(R Z6306 u30 30),Z2880,Z2880⟩⟩,⟨⟨Z365,Z3885,(R Z7307 u88 88),Z365⟩,⟨Z1235,Z4805,Z1235,Z1235⟩,⟨Z2249,Z5601,Z2249,Z2249⟩,⟨Z3092,Z6584,Z3092,Z3092⟩⟩,⟨⟨(R u15 Z622 15),(R Z4112 u76 76),(R Z7555 u88 88),(R u15 Z622 15)⟩,⟨(R u90 Z1527 90),(R Z4955 u76 76),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5839,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3238 63),(R Z6790 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4360,Z7789,(R u15 Z761 15)⟩,⟨(R u36 Z1832 36),Z5094,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2658,Z6043,Z2658,Z2658⟩,⟨Z3437,(R Z6950 u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z152,Z3739,Z7193,Z152⟩,⟨(R u22 Z1080 22),Z4699,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2146,Z5311,Z2146,Z2146⟩,⟨(R u49 Z2921 49),(R Z6371 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3980,(R Z7401 u88 88),(R u1 Z411 1)⟩,⟨(R u90 Z1319 90),Z4854,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2274,Z5659,Z2274,Z2274⟩,⟨Z3114,Z6672,Z3114,Z3114⟩⟩,⟨⟨(R Z693 u46 46),Z4158,(R Z7695 u30 30),(R Z693 u46 46)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5006 u76 76),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2528 113),Z5859,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3259 127),(R (R Z6836 u30 30) u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4470,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1901 102),Z5147,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2697 u100 100),Z6093,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3493,Z6992,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3826,Z7217,(R u65 Z232 65)⟩,⟨Z1154,Z4732,Z1154,Z1154⟩,⟨Z2176,Z5457,Z2176,Z2176⟩,⟨Z2976,Z6426,Z2976,Z2976⟩⟩,⟨⟨Z460,Z4020,Z7459,Z460⟩,⟨(R Z1364 u28 28),Z4890,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u110 Z2328 110),Z5734,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u127 Z3154 127),(R Z6721 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u110 Z717 110),Z4206,(R Z7734 u104 104),(R u110 Z717 110)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5039 u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2546 49),(R Z5955 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3292 127),(R Z6876 u68 68),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z924,Z4526,Z924,Z924⟩,⟨Z1978,Z5215,Z1978,Z1978⟩,⟨(R u22 Z2768 22),Z6150,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3547,(R Z7046 u104 104),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3618,Z7128,(R u65 Z34 65)⟩,⟨Z976,Z4632,Z976,Z976⟩,⟨Z2040,Z5260,Z2040,Z2040⟩,⟨(R u127 Z2846 127),Z6223,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3873,(R Z7272 u104 104),(R u15 Z320 15)⟩,⟨Z1192,Z4772,Z1192,Z1192⟩,⟨Z2231,Z5499,Z2231,Z2231⟩,⟨(R u127 Z3049 127),Z6552,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z567,(R Z4074 u76 76),(R Z7528 u88 88),Z567⟩,⟨(R Z1471 u30 30),(R Z4922 u76 76),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u110 (R u102 Z2392 102) 110),Z5819,(R u110 (R u102 Z2392 102) 110),(R u110 (R u102 Z2392 102) 110)⟩,⟨Z3218,(R Z6762 u68 68),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z748 79),Z4324,Z7766,(R u79 Z748 79)⟩,⟨(R u36 Z1820 36),Z5061,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u49 Z2610 49),(R Z6007 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3394,(R Z6932 u88 88),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z88,Z3688,Z7170,Z88⟩,⟨(R u22 Z1031 22),Z4672,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z2115,Z5295,Z2115,Z2115⟩,⟨Z2884,(R Z6322 u104 104),Z2884,Z2884⟩⟩,⟨⟨Z374,Z3903,(R Z7317 u88 88),Z374⟩,⟨(R Z1260 u26 26),Z4810,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u36 Z2253 36),Z5606,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R Z3096 u28 28),Z6611,(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4118 u76 76),(R Z7560 u88 88),(R u15 Z634 15)⟩,⟨(R u90 Z1533 90),(R Z4962 u76 76),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2477 u46 46),Z5845,(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨(R u63 Z3247 63),(R (R Z6796 u68 68) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z765 15),Z4368,(R Z7824 u104 104),(R u15 Z765 15)⟩,⟨(R u36 Z1836 36),Z5099,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u36 Z2666 36),Z6062,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3454,(R Z6954 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3759,Z7200,(R u36 Z160 36)⟩,⟨(R u22 Z1088 22),Z4704,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2156,Z5436,Z2156,Z2156⟩,⟨(R u113 Z2940 113),(R Z6378 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3984,(R Z7406 u88 88),(R u1 Z426 1)⟩,⟨(R u92 (R u90 Z1327 90) 92),Z4858,(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨(R Z2291 u76 76),Z5683,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3124,Z6683,Z3124,Z3124⟩⟩,⟨⟨(R (R Z697 u30 30) u46 46),Z4170,(R Z7703 u30 30),(R (R Z697 u30 30) u46 46)⟩,⟨Z1606,(R Z5010 u76 76),Z1606,Z1606⟩,⟨(R u113 Z2532 113),Z5866,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3264,(R Z6843 u68 68),Z3264,Z3264⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4488,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u110 (R u102 Z1955 102) 110),Z5175,(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨(R u49 Z2719 49),Z6102,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3501,Z6999,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z247,Z3830,(R Z7239 u30 30),Z247⟩,⟨Z1171,(R Z4738 u76 76),Z1171,Z1171⟩,⟨(R u110 Z2181 110),Z5461,(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨Z2992,Z6440,Z2992,Z2992⟩⟩,⟨⟨(R Z483 u26 26),Z4030,Z7481,(R Z483 u26 26)⟩,⟨(R u92 Z1376 92),Z4895,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u110 Z2375 110),Z5738,(R u110 Z2375 110),(R u110 Z2375 110)⟩,⟨(R u127 Z3165 127),(R Z6728 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4224,Z7739,(R u15 Z728 15)⟩,⟨Z1712,(R Z5043 u76 76),Z1712,Z1712⟩,⟨(R u49 Z2550 49),(R Z5962 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3296 127),Z6891,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z935,Z4532,Z935,Z935⟩,⟨Z1999,Z5221,Z1999,Z1999⟩,⟨Z2790,Z6160,Z2790,Z2790⟩,⟨Z3572,Z7058,Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33990 ok33990)
