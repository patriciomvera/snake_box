import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s28220 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178861) (lf 57349) (lf 57349)) (node (lf 7046766629) (lf 7084333443002902364200) (lf 7046766629) (lf 7046766629)) (node (lf 63228026200147) (lf 860280997248581652) (lf 63228026200147) (lf 63228026200147)) (node (lf 7718199347) (lf 76969572335628) (lf 7718199347) (lf 7718199347))) (node (node (lf 9597722763) (lf 107213658636328) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664260774) (lf 7822239236948668891180) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9003002017000365523092) (lf 1004411579695415334) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1121531563521933528) (lf 8560280123490093989908) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1286293) (lf 981891933633462330) (lf 1286293) (lf 1286293)) (node (lf 67623924949035) (lf 864791191529979958) (lf 67623924949035) (lf 67623924949035)) (node (lf 14832803997) (lf 1004418178241675324) (lf 14832803997) (lf 14832803997)) (node (lf 8658067521) (lf 1099005860212703268) (lf 8658067521) (lf 8658067521))) (node (node (lf 990895282651824268) (lf 7822194192156302082076) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1597507) (lf 1135043453861691504) (lf 1597507) (lf 1597507)) (node (lf 16040911047) (lf 120959097733212) (lf 16040911047) (lf 16040911047)) (node (lf 3178809) (lf 1044956066809086008) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1597575) (lf 3424633) (lf 1597575) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 837761897184313384) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8929206034056095482002) (lf 1004421474092253204) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724918087124272316500) (lf 7969840193544191967244) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1155211) (lf 878304193461829676) (lf 1155211) (lf 1155211)) (node (lf 11289920815357227327522) (lf 864785692898099244) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 9076798002144061472918) (lf 882810541734133802) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846119099) (lf 93465736462372) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642887) (lf 119859854393422) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026797) (lf 102262098214970) (lf 35738222026797) (lf 35738222026797)) (node (lf 876645) (lf 107764958199876) (lf 876645) (lf 876645)) (node (lf 3260675) (lf 9002983976757023670310) (lf 3260675) (lf 3260675))) (node (node (lf 1826959) (lf 819740901605031964) (lf 1826959) (lf 1826959)) (node (lf 6912860231) (lf 1004410478170505224) (lf 6912860231) (lf 6912860231)) (node (lf 136904835915945) (lf 846751500763168776) (lf 136904835915945) (lf 136904835915945)) (node (lf 3227973) (lf 891820485607211076) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10000343173) (lf 3441023) (lf 10000343173) (lf 10000343173)) (node (lf 4094009387) (lf 1134999473396236328) (lf 4094009387) (lf 4094009387)) (node (lf 48933972254741) (lf 14965735460) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147507) (lf 1044912086612508684) (lf 8121147507) (lf 8121147507))) (node (node (lf 11745222791) (lf 1135014320024813612) (lf 11745222791) (lf 11745222791)) (node (lf 16443220117) (lf 9298122878036193493036) (lf 16443220117) (lf 16443220117)) (node (lf 136354006221012) (lf 882810542271004722) (lf 136354006221012) (lf 136354006221012)) (node (lf 139105067245757) (lf 990895278289027108) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6107389979) (lf 117660831318102) (lf 6107389979) (lf 6107389979)) (node (lf 16980091067) (lf 9298276011418640646208) (lf 16980091067) (lf 16980091067)) (node (lf 1925315) (lf 1004418179181199434) (lf 1925315) (lf 1925315)) (node (lf 3293461) (lf 9003001993354556440618) (lf 3293461) (lf 3293461))) (node (node (lf 10773348923200854310916) (lf 954848889352650780) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7047159877) (lf 860268902083624972) (lf 7047159877) (lf 7047159877)) (node (lf 16040943787) (lf 7969795155348894924808) (lf 16040943787) (lf 16040943787)) (node (lf 3490127) (lf 8560235114981610897478) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13355901063) (lf 981891931620196380) (lf 13355901063) (lf 13355901063)) (node (lf 59926403915789) (lf 1116985074618597416) (lf 59926403915789) (lf 59926403915789)) (node (lf 117112149942421) (lf 127550328922148) (lf 117112149942421) (lf 117112149942421)) (node (lf 66528306077753) (lf 1098959680723943444) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12013756563) (lf 1116988376039227438) (lf 12013756563) (lf 12013756563)) (node (lf 1107989974220161174) (lf 9150449847353957941294) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332555817045) (lf 122608700391480) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105567) (lf 972888576092618788) (lf 2105567) (lf 2105567))) (node (node (lf 85835946946058649289785356) (lf 6346436651858344083484) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516155) (lf 1135023662652325972) (lf 516155) (lf 516155)) (node (lf 6778560549) (lf 1044957723190165586) (lf 6778560549) (lf 6778560549)) (node (lf 3195179) (lf 107759387836472) (lf 3195179) (lf 3195179))) (node (node (lf 8486285992611741450374) (lf 1134992876326748188) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1810635) (lf 1004413776973873164) (lf 1810635) (lf 1810635)) (node (lf 7449731119) (lf 891787500258377736) (lf 7449731119) (lf 7449731119)) (node (lf 3318163) (lf 8560280153176907939914) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548869) (lf 3285391) (lf 548869) (lf 548869)) (node (lf 3825541129) (lf 9150368779262130241576) (lf 3825541129) (lf 3825541129)) (node (lf 102158438020456222141603906) (lf 105013293023252) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880275) (lf 972854491231846412) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476787339) (lf 981891932425502760) (lf 11476787339) (lf 11476787339)) (node (lf 4362461229) (lf 9150404810258172526636) (lf 4362461229) (lf 4362461229)) (node (lf 65426781003799) (lf 1004418176765280294) (lf 65426781003799) (lf 65426781003799)) (node (lf 8389615731) (lf 846767993437601828) (lf 8389615731) (lf 8389615731))) (node (node (lf 1745045) (lf 1135014320964337722) (lf 1745045) (lf 1745045)) (node (lf 103916399648939) (lf 954863183003811894) (lf 103916399648939) (lf 103916399648939)) (node (lf 794719) (lf 1044957721713770556) (lf 794719) (lf 794719)) (node (lf 8657969249) (lf 990883183661088806) (lf 8657969249) (lf 8657969249))) (node (node (lf 221207) (lf 774704905331245084) (lf 221207) (lf 221207)) (node (lf 680003) (lf 860264503768612872) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 127556167499880) (lf 15503777959) (lf 15503777959)) (node (lf 3326265) (lf 882808888305942588) (lf 3326265) (lf 3326265)))) (node (node (node (lf 7158066364012550996100) (lf 3539321) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102815948431499) (lf 7822284270745919422504) (lf 102815948431499) (lf 102815948431499)) (node (lf 64327403610195) (lf 1044957719029415956) (lf 64327403610195) (lf 64327403610195)) (node (lf 16712114419) (lf 8560172032700990390284) (lf 16712114419) (lf 16712114419))) (node (node (lf 11611119757) (lf 94568939372588) (lf 11611119757) (lf 11611119757)) (node (lf 12282388627) (lf 94564443078700) (lf 12282388627) (lf 12282388627)) (node (lf 5973401685) (lf 1004418177033715754) (lf 5973401685) (lf 5973401685)) (node (lf 68727732084829) (lf 108856349229092) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 14563860617) (lf 138551552344142) (lf 14563860617) (lf 14563860617)) (node (lf 68723570860077) (lf 9150566947541339553850) (lf 68723570860077) (lf 68723570860077)) (node (lf 942187) (lf 909835989198389318) (lf 942187) (lf 942187)) (node (lf 3326211) (lf 9002812842170206535722) (lf 3326211) (lf 3326211))) (node (node (lf 6510092321) (lf 837755300114546716) (lf 6510092321) (lf 6510092321)) (node (lf 56630687948871) (lf 1004413776705437704) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108541542568) (lf 1044909887320260616) (lf 128108541542568) (lf 128108541542568)) (node (lf 3375433) (lf 8560235113882099269700) (lf 3375433) (lf 3375433)))) (node (node (node (lf 13221666949) (lf 107215269134371) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 954855487496159272) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327672045589) (lf 108864469516324) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130791) (lf 81371108507668) (lf 16712130791) (lf 16712130791))) (node (node (lf 1155209) (lf 878304193596047406) (lf 1155209) (lf 1155209)) (node (lf 16376021140) (lf 94565516967980) (lf 16376021140) (lf 16376021140)) (node (lf 104576584825608357357961242) (lf 1004418177570586674) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609606975676) (lf 891820483057057828) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14698127515) (lf 119859854442586) (lf 14698127515) (lf 14698127515)) (node (lf 12953559213) (lf 138546787516494) (lf 12953559213) (lf 12953559213)) (node (lf 1597603) (lf 1004423676739420234) (lf 1597603) (lf 1597603)) (node (lf 3490077) (lf 7969876243231931924530) (lf 3490077) (lf 3490077))) (node (node (lf 88858040197222780681601030) (lf 8043744272225569259548) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1477237858288320580) (lf 860278797688422412) (lf 1477237858288320580) (lf 1477237858288320580)) (node (lf 68727060930667) (lf 990866690986672136) (lf 68727060930667) (lf 68727060930667)) (node (lf 3293523) (lf 972886378411655238) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1188972292462395396) (lf 1135014318951071772) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 12617883818) (lf 6862972516317008347180) (lf 12617883818) (lf 12617883818)) (node (lf 121510599237781) (lf 134153237332004) (lf 121510599237781) (lf 121510599237781)) (node (lf 113643749955258445950812216) (lf 7969876226739257507860) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1220629) (lf 878304194132918326) (lf 1220629) (lf 1220629)) (node (lf 66524816023607) (lf 9150539919346505515054) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398294557) (lf 118760074313784) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056415) (lf 990907372917112868) (lf 2056415) (lf 2056415))) (node (node (lf 85837127663780156267462668) (lf 7084306414808068325404) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564859) (lf 9298140915524447191126) (lf 1564859) (lf 1564859)) (node (lf 134155989721284) (lf 1098993770618060882) (lf 134155989721284) (lf 134155989721284)) (node (lf 3359023) (lf 990900775847247928) (lf 3359023) (lf 3359023))) (node (node (lf 2751782949) (lf 6862963506918730334248) (lf 2751782949) (lf 2751782949)) (node (lf 14832722061) (lf 1004421473555382284) (lf 14832722061) (lf 14832722061)) (node (lf 62129856946281) (lf 9002956938666584981512) (lf 62129856946281) (lf 62129856946281)) (node (lf 3473761) (lf 8560262143176444936274) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 286731) (lf 3506545) (lf 286731) (lf 286731)) (node (lf 128104447402121) (lf 7822239234749645635624) (lf 128104447402121) (lf 128104447402121)) (node (lf 133605092925651) (lf 1004410478975811604) (lf 133605092925651) (lf 133605092925651)) (node (lf 16309182643) (lf 747674511205515276) (lf 16309182643) (lf 16309182643))) (node (node (lf 7453250302387237781643) (lf 107213658914856) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583834159) (lf 7896044227642150830124) (lf 7583834159) (lf 7583834159)) (node (lf 103367511432038939215052822) (lf 1004423674323501094) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8255332443) (lf 91266713174052) (lf 8255332443) (lf 8255332443))) (node (node (lf 5838921751) (lf 981891934036115520) (lf 5838921751) (lf 5838921751)) (node (lf 138001260109995) (lf 9150566945342316298294) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827035) (lf 909834889686761540) (lf 1827035) (lf 1827035)) (node (lf 17249050817) (lf 7748515307749944885286) (lf 17249050817) (lf 17249050817))) (node (node (lf 1269911) (lf 7084333436405832597532) (lf 1269911) (lf 1269911)) (node (lf 1728707) (lf 105012487553032) (lf 1728707) (lf 1728707)) (node (lf 8121032807) (lf 134155384815724) (lf 8121032807) (lf 8121032807)) (node (lf 3522875) (lf 7969903270327254335548) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630585349) (lf 3391869) (lf 4630585349) (lf 4630585349)) (node (lf 129205167022219) (lf 9150449844055423057960) (lf 129205167022219) (lf 129205167022219)) (node (lf 51132995624981) (lf 1099000914557960212) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980582645) (lf 891789699281633292) (lf 16980582645) (lf 16980582645))) (node (node (lf 1171471) (lf 981891932693938220) (lf 1171471) (lf 1171471)) (node (lf 16308920467) (lf 7896161321232462676012) (lf 16308920467) (lf 16308920467)) (node (lf 6510288981) (lf 1004423674591936554) (lf 6510288981) (lf 6510288981)) (node (lf 68727329366077) (lf 127550328602660) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14496743572) (lf 116561319559252) (lf 14496743572) (lf 14496743572)) (node (lf 68723839311901) (lf 954868681635692608) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990885) (lf 1004421477447696454) (lf 1990885) (lf 1990885)) (node (lf 3178765) (lf 7969876238833885413418) (lf 3178765) (lf 3178765))) (node (node (lf 417827) (lf 9150449837458353291292) (lf 417827) (lf 417827)) (node (lf 126457193447558) (lf 1004421473286946824) (lf 126457193447558) (lf 126457193447558)) (node (lf 1925227) (lf 7969741112153366380552) (lf 1925227) (lf 1925227)) (node (lf 3162443) (lf 972885278900027460) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4765048839) (lf 878296495806578716) (lf 4765048839) (lf 4765048839)) (node (lf 4094009381) (lf 963862686750916648) (lf 4094009381) (lf 4094009381)) (node (lf 121510599237843) (lf 115461539381284) (lf 121510599237843) (lf 121510599237843)) (node (lf 16577880247) (lf 9002758786880050085908) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570207763) (lf 954858789453594670) (lf 5570207763) (lf 5570207763)) (node (lf 65424767508531) (lf 1135001672419770412) (lf 65424767508531) (lf 65424767508531)) (node (lf 120410684874907) (lf 1004423675128807474) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609204125884) (lf 1044942872669356068) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 14698111115) (lf 1135026965952036954) (lf 14698111115) (lf 14698111115)) (node (lf 139101174472861) (lf 9150548947436481200212) (lf 139101174472861) (lf 139101174472861)) (node (lf 7852597349) (lf 122609103372362) (lf 7852597349) (lf 7852597349)) (node (lf 3195173) (lf 990895278289027128) (lf 3195173) (lf 3195173))) (node (node (lf 100617059377319) (lf 9298122869240100470812) (lf 100617059377319) (lf 100617059377319)) (node (lf 58829979639883) (lf 860285394758287372) (lf 58829979639883) (lf 58829979639883)) (node (lf 13429788193594314407980) (lf 7969840191345168711688) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3408215) (lf 9003002008747719229510) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1122437) (lf 783718705078321192) (lf 1122437) (lf 1122437)) (node (lf 12617883788) (lf 7895990184446622285868) (lf 12617883788) (lf 12617883788)) (node (lf 134705007206597) (lf 1004400584578973734) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775554777) (lf 7969885233938512265236) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1243039678521843730) (lf 981891933365026870) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 11511308769138242404392) (lf 1135002771931267118) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 68725987057693) (lf 12818677816) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023615) (lf 990910671452045348) (lf 2023615) (lf 2023615))) (node (node (lf 103914386137229) (lf 756690505747988508) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362575929) (lf 9298276023513268551766) (lf 4362575929) (lf 4362575929)) (node (lf 7047274567) (lf 1044953873624399960) (lf 7047274567) (lf 7047274567)) (node (lf 3195187) (lf 972888576092618808) (lf 3195187) (lf 3195187))) (node (node (lf 3825541159) (lf 7895981175048344272936) (lf 3825541159) (lf 3825541159)) (node (lf 14832672909) (lf 105012756578316) (lf 14832672909) (lf 14832672909)) (node (lf 8657969261) (lf 8560280116893024223240) (lf 8657969261) (lf 8657969261)) (node (lf 3162467) (lf 8560280160873489334360) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1204357) (lf 3309941) (lf 1204357) (lf 1204357)) (node (lf 127554691580040) (lf 9297978760649094119464) (lf 127554691580040) (lf 127554691580040)) (node (lf 8929206034056162730178) (lf 1004413777510744084) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68727597867093) (lf 972854491232010252) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9887652997285959254020) (lf 1135014319756378152) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 7583834153) (lf 864785691690139692) (lf 7583834153) (lf 7583834153)) (node (lf 119311441649815) (lf 1098983323579875366) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980599003) (lf 882798990016725028) (lf 16980599003) (lf 16980599003))) (node (node (lf 1761431) (lf 1116999922857476160) (lf 1761431) (lf 1761431)) (node (lf 9224227824150620029082) (lf 1135007169977909302) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 106390194929471084095537184) (lf 990899682979577924) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3187075) (lf 891803992932794406) (lf 3187075) (lf 3187075))) (node (node (lf 1237135) (lf 9150368772665060474908) (lf 1237135) (lf 1237135)) (node (lf 15369674949) (lf 1004400582565707784) (lf 15369674949) (lf 15369674949)) (node (lf 66528037642281) (lf 7969660047360073564168) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506497) (lf 972880880853516348) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483200005) (lf 3539325) (lf 2483200005) (lf 2483200005)) (node (lf 8633913990596238000266) (lf 981877083783938088) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 51133264076869) (lf 122606955348004) (lf 51133264076869) (lf 51133264076869)) (node (lf 16980549861) (lf 8560262104693537964044) (lf 16980549861) (lf 16980549861))) (node (node (lf 1171595) (lf 107213927350316) (lf 1171595) (lf 1171595)) (node (lf 8929061901273685835922) (lf 9298113870836938735660) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 136903762043093) (lf 122606955888682) (lf 136903762043093) (lf 136903762043093)) (node (lf 114852675792889672658419772) (lf 891816085010481188) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1946378259) (lf 1135023667417153620) (lf 1946378259) (lf 1946378259)) (node (lf 12953559227) (lf 105560633245760) (lf 12953559227) (lf 12953559227)) (node (lf 1990887) (lf 108864469827654) (lf 1990887) (lf 1990887)) (node (lf 3293453) (lf 891806191956049962) (lf 3293453) (lf 3293453))) (node (node (lf 10773096719422698307588) (lf 1116978477548552220) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 4765294601) (lf 1044957718224109576) (lf 4765294601) (lf 4765294601)) (node (lf 7449960523) (lf 7969759126551875895304) (lf 7449960523) (lf 7449960523)) (node (lf 3342667) (lf 1044942872938086468) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13355786375) (lf 878304192388087836) (lf 13355786375) (lf 13355786375)) (node (lf 7315365933) (lf 9298140890235679752232) (lf 7315365933) (lf 7315365933)) (node (lf 121510330785989) (lf 120959097602084) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528440393785) (lf 945837291111645204) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12013707411) (lf 95668451147822) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730988573316399126) (lf 9297996778346138517550) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8191345281055680184474) (lf 122607492759602) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 115457138689183988937637950) (lf 972886377069330468) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 33537050976269) (lf 138551552344160) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100905906333) (lf 9298140914424935563348) (lf 139100905906333) (lf 139100905906333)) (node (lf 7315693637) (lf 1004421478253002834) (lf 7315693637) (lf 7315693637)) (node (lf 3326245) (lf 945863679390810168) (lf 3326245) (lf 3326245))) (node (node (lf 100617059360903) (lf 85769423945756) (lf 100617059360903) (lf 100617059360903)) (node (lf 99740291233317385788735498) (lf 1004410478438940684) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211023) (lf 8117450172732132589576) (lf 7584211023) (lf 7584211023)) (node (lf 3539287) (lf 7969939306820854759498) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1006739467) (lf 878304193193394216) (lf 1006739467) (lf 1006739467)) (node (lf 96218744414351) (lf 9297942734051098345516) (lf 96218744414351) (lf 96218744414351)) (node (lf 9003002018649834406084) (lf 1004406082137194534) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303956185305) (lf 8117513229723985657876) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10537312403) (lf 878307492936286266) (lf 10537312403) (lf 10537312403)) (node (lf 33539064487979) (lf 9150422830154240180278) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980353243) (lf 882810542942093372) (lf 16980353243) (lf 16980353243)) (node (lf 2105473) (lf 1044956066809085988) (lf 2105473) (lf 2105473))) (node (node (lf 846763051944411276) (lf 6420241642551826022428) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 96718788228421268288241696) (lf 9298276025712291807322) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040927463) (lf 1098997069152944216) (lf 16040927463) (lf 16040927463)) (node (lf 3326259) (lf 990910671452045368) (lf 3326259) (lf 3326259))) (node (node (lf 57728185999399) (lf 9150359772062875484200) (lf 57728185999399) (lf 57728185999399)) (node (lf 12322920488879339945998) (lf 105013292859412) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7852679251) (lf 666609714423037964) (lf 7852679251) (lf 7852679251)) (lf 3342691))))) (node (node (node (node (node (lf 90117) (lf 3244397) (lf 90117) (lf 90117)) (node (lf 31338833158153) (lf 7822203205952626606120) (lf 31338833158153) (lf 31338833158153)) (node (lf 63227623530515) (lf 1004396185324437524) (lf 63227623530515) (lf 63227623530515)) (node (lf 16846332147) (lf 846753699786424332) (lf 16846332147) (lf 16846332147))) (node (node (lf 10403029131) (lf 954870334661230632) (lf 10403029131) (lf 10403029131)) (node (lf 1071961176664260750) (lf 7896026213243641315372) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9003002018649834291348) (lf 909832139229970470) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1153058410315186392) (lf 9003001981259928535060) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14295474325) (lf 107214866743354) (lf 14295474325) (lf 14295474325)) (node (lf 94902964506261946789871642) (lf 9150449851752004452406) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16980353181) (lf 972882535489667132) (lf 16980353181) (lf 16980353181)) (node (lf 8658034801) (lf 134148204101668) (lf 8658034801) (lf 8658034801))) (node (node (lf 270363) (lf 7895981168451274506268) (lf 270363) (lf 270363)) (node (lf 565315) (lf 105014501302310) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 122610311331932) (lf 16040911015) (lf 16040911015)) (node (lf 3211577) (lf 120953527566392) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1204363) (lf 3449251) (lf 1204363) (lf 1204363)) (node (lf 90068884532266470469812234) (lf 9150422822457658785832) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1744981) (lf 990896931314827284) (lf 1744981) (lf 1744981)) (node (lf 13724936101522781798484) (lf 846753703007846412) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 11610988683) (lf 864785697394393132) (lf 11610988683) (lf 11610988683)) (node (lf 11289920813158002606098) (lf 864785693971841068) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9076798001593970114710) (lf 1004410480452206634) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298289549712696230074) (lf 1098971775351734308) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429905047) (lf 13087014990) (lf 14429905047) (lf 14429905047)) (node (lf 35738222026781) (lf 8043744288718243676218) (lf 35738222026781) (lf 35738222026781)) (node (lf 942181) (lf 122608700719172) (lf 942181) (lf 942181)) (node (lf 3285391) (lf 8560280133385698639910) (lf 3285391) (lf 3285391))) (node (node (lf 999903581216882830) (lf 9150404801462079504412) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 5302181895) (lf 891817738707189768) (lf 5302181895) (lf 5302181895)) (node (lf 136904835899561) (lf 882780298319003656) (lf 136904835899561) (lf 136904835899561)) (node (lf 3260741) (lf 7969903274725300846660) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221568645) (lf 3506559) (lf 13221568645) (lf 13221568645)) (node (lf 3020251149) (lf 7896161319033439420456) (lf 3020251149) (lf 3020251149)) (node (lf 64327403610133) (lf 105015977410596) (lf 64327403610133) (lf 64327403610133)) (node (lf 8121147479) (lf 891794094777729044) (lf 8121147479) (lf 8121147479))) (node (node (lf 9597722761) (lf 819750800632234030) (lf 9597722761) (lf 9597722761)) (node (lf 12617924756) (lf 981879284283686956) (lf 12617924756) (lf 12617924756)) (node (lf 1794139) (lf 1004410480989077554) (lf 1794139) (lf 1794139)) (node (lf 141304224719037) (lf 1044938474622779428) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10537361555) (lf 1117010366271782998) (lf 10537361555) (lf 10537361555)) (node (lf 103916399599773) (lf 1135026961187029070) (lf 103916399599773) (lf 103916399599773)) (node (lf 1925283) (lf 972888583004946506) (lf 1925283) (lf 1925283)) (node (lf 3326229) (lf 1044928579286925354) (lf 3326229) (lf 3326229))) (node (node (lf 1368103) (lf 954848890426392604) (lf 1368103) (lf 1368103)) (node (lf 5973254153) (lf 1004384090159480844) (lf 5973254153) (lf 5973254153)) (node (lf 16846250187) (lf 891787497708126216) (lf 16846250187) (lf 16846250187)) (node (lf 3162451) (lf 9002956972751445442630) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13356032135) (lf 107212853477404) (lf 13356032135) (lf 13356032135)) (node (lf 59927477723149) (lf 1134999473396514856) (lf 59927477723149) (lf 59927477723149)) (node (lf 134704470319253) (lf 127558314950692) (lf 134704470319253) (lf 134704470319253)) (node (lf 66528305946681) (lf 846758101054357524) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14161240211) (lf 1116999921649516590) (lf 14161240211) (lf 14161240211)) (node (lf 1107989974220062870) (lf 9298023799943902789678) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 68725987057755) (lf 122608834625592) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105535) (lf 1044946171204288548) (lf 2105535) (lf 2105535))) (node (node (lf 85837127537679366701088780) (lf 6420223628153316507676) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516151) (lf 981902372954128470) (lf 516151) (lf 516151)) (node (lf 16443580645) (lf 115461539594322) (lf 16443580645) (lf 16443580645)) (node (lf 3244331) (lf 1098986069003108408) (lf 3244331) (lf 3244331))) (node (node (lf 8486322021408760414342) (lf 9298275991627431346204) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1663117) (lf 945860934504169484) (lf 1663117) (lf 1663117)) (node (lf 16040943791) (lf 7969903241739952013320) (lf 16040943791) (lf 16040943791)) (node (lf 3375457) (lf 9003002010946742485066) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 90119) (lf 3408241) (lf 90119) (lf 90119)) (node (lf 7046897705) (lf 9297942731852075089960) (lf 7046897705) (lf 7046897705)) (node (lf 102158438002440724053245970) (lf 122605479067668) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880243) (lf 1044912086343516172) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476885643) (lf 92369916264488) (lf 11476885643) (lf 11476885643)) (node (lf 7583686701) (lf 9297978762848117375020) (lf 7583686701) (lf 7583686701)) (node (lf 103367511432038939215151174) (lf 972882534013272102) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389615723) (lf 972868784883023908) (lf 8389615723) (lf 8389615723))) (node (node (lf 14295474325) (lf 107215269249088) (lf 14295474325) (lf 14295474325)) (node (lf 103916399583387) (lf 9150539923744552026166) (lf 103916399583387) (lf 103916399583387)) (node (lf 778331) (lf 1098983325056270396) (lf 778331) (lf 778331)) (node (lf 8657969217) (lf 1044926379994841126) (lf 8657969217) (lf 8657969217))) (node (node (lf 221199) (lf 9150359765465805717532) (lf 221199) (lf 221199)) (node (lf 1614019) (lf 1004379691844468744) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 127558314983528) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359035) (lf 9002893916859104002108) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 129204227498123) (lf 7896071247040891846696) (lf 129204227498123) (lf 129204227498123)) (node (lf 48933972369429) (lf 105013293449236) (lf 48933972369429) (lf 48933972369429)) (node (lf 16443662549) (lf 882782500026875916) (lf 16443662549) (lf 16443662549))) (node (node (lf 1286285) (lf 107213927071788) (lf 1286285) (lf 1286285)) (node (lf 16308953267) (lf 94565516820524) (lf 16308953267) (lf 16308953267)) (node (lf 6510288983) (lf 972882534281707562) (lf 6510288983) (lf 6510288983)) (node (lf 68727732019261) (lf 115454224302116) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14563844233) (lf 963886874261880899) (lf 14563844233) (lf 14563844233)) (node (lf 68723570860061) (lf 102262098362426) (lf 68723570860061) (lf 68723570860061)) (node (lf 106994141370981130044981282) (lf 1004413780866187334) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3350935) (lf 972870983906426922) (lf 3350935) (lf 3350935))) (node (node (lf 303139) (lf 7822284264148849655836) (lf 303139) (lf 303139)) (node (lf 47834057990151) (lf 945860934235734024) (lf 47834057990151) (lf 47834057990151)) (node (lf 1117020816129425576) (lf 74774038741000) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3424585) (lf 9002956971651933814852) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1105927) (lf 119859854393379) (lf 1105927) (lf 1105927)) (node (lf 59926403964965) (lf 9150539916047970631720) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327135043605) (lf 122608834625572) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130775) (lf 7231871355800711905300) (lf 16712130775) (lf 16712130775))) (node (node (lf 9530605704) (lf 864786796906020910) (lf 9530605704) (lf 9530605704)) (node (lf 16376103060) (lf 1116987273641721900) (lf 16376103060) (lf 16376103060)) (node (lf 104576584825608357357895706) (lf 972882534818578482) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872513900345000124) (lf 945863679390810148) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12550627475) (lf 119859854573658) (lf 12550627475) (lf 12550627475)) (node (lf 12953559197) (lf 8043744303011894837332) (lf 12953559197) (lf 12953559197)) (node (lf 8929278100447367282850) (lf 1044946177043005514) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522845) (lf 7969885250431186681906) (lf 3522845) (lf 3522845))) (node (node (lf 88859811120685952419553314) (lf 963856088607408156) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1477229060987322376) (lf 1004393985764278284) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 68727060930605) (lf 1044909887320424456) (lf 68727060930605) (lf 68727060930605)) (node (lf 3375445) (lf 9002983994349209714758) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1122439) (lf 774711505823563816) (lf 1122439) (lf 1122439)) (node (lf 11611226252) (lf 7084333445201925619756) (lf 11611226252) (lf 11611226252)) (node (lf 134704738771141) (lf 134155384815652) (lf 134704738771141) (lf 134704738771141)) (node (lf 113643491687329514818043960) (lf 8117450179329202356244) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 46731190509587) (lf 878307492667850806) (lf 46731190509587) (lf 46731190509587)) (node (lf 66524279136297) (lf 9298113871936450363438) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718605853) (lf 122610042732600) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056383) (lf 1044950569250865188) (lf 2056383) (lf 2056383))) (node (node (lf 85837127663781805736230924) (lf 756690504540028956) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564855) (lf 1135024762163822678) (lf 1564855) (lf 1564855)) (node (lf 1892455) (lf 1099000918718709842) (lf 1892455) (lf 1892455)) (node (lf 3211569) (lf 1044943972181000248) (lf 3211569) (lf 3211569))) (node (node (lf 31338833174565) (lf 7084324435803647606824) (lf 31338833174565) (lf 31338833174565)) (node (lf 1810629) (lf 1004423672578670604) (lf 1810629) (lf 1810629)) (node (lf 7584211053) (lf 8117540244724680163336) (lf 7584211053) (lf 7584211053)) (node (lf 3490145) (lf 9002984000946279481426) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 286739) (lf 3178869) (lf 286739) (lf 286739)) (node (lf 11342758024) (lf 7896026211044618059816) (lf 11342758024) (lf 11342758024)) (node (lf 120410819158163) (lf 891817739512496148) (lf 120410819158163) (lf 120410819158163)) (node (lf 9224480056519836713138) (lf 765688906225369100) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1155085) (lf 1116999921246863400) (lf 1155085) (lf 1155085)) (node (lf 4362444841) (lf 8043618180232095678508) (lf 4362444841) (lf 4362444841)) (node (lf 119311441748167) (lf 1044940128051331110) (lf 119311441748167) (lf 119311441748167)) (node (lf 8255135803) (lf 1098969576328445988) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237139) (lf 107215269396544) (lf 1237139) (lf 1237139)) (node (lf 138001260044443) (lf 100063075106870) (lf 138001260044443) (lf 138001260044443)) (node (lf 1827031) (lf 1004413780731969604) (lf 1827031) (lf 1827031)) (node (lf 17249018049) (lf 7969876236634862157862) (lf 17249018049) (lf 17249018049))) (node (node (lf 1269903) (lf 7822203199355556839452) (lf 1269903) (lf 1269903)) (node (lf 1613893) (lf 122604673597448) (lf 1613893) (lf 1613893)) (node (lf 66528037642341) (lf 630578717038575624) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277117) (lf 945859283089244220) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1409392645) (lf 3416479) (lf 1409392645) (lf 1409392645)) (node (lf 6862972516324592599178) (lf 9298023796645367906344) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 64327135158341) (lf 105014500835364) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712114405) (lf 7969939272735994298380) (lf 16712114405) (lf 16712114405))) (node (node (lf 5301723147) (lf 94568939520044) (lf 5301723147) (lf 5301723147)) (node (lf 102816619585683) (lf 954857685445673004) (lf 102816619585683) (lf 102816619585683)) (node (lf 66526963769429) (lf 1044940128319766570) (lf 66526963769429) (lf 66526963769429)) (node (lf 68727329235005) (lf 7248216100) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14496743560) (lf 116561319690324) (lf 14496743560) (lf 14496743560)) (node (lf 68723570745373) (lf 9150539929242110165056) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876163) (lf 1004423676470984774) (lf 1876163) (lf 1876163)) (node (lf 3195149) (lf 8560172049193664806954) (lf 3195149) (lf 3195149))) (node (node (lf 1368227) (lf 9298023790048298139676) (lf 1368227) (lf 1368227)) (node (lf 1035945575395639430) (lf 990896930509520904) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8255283307) (lf 8560036922513145774088) (lf 8255283307) (lf 8255283307)) (node (lf 3244363) (lf 9002983993249698086980) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9597689991) (lf 783715955829489692) (lf 9597689991) (lf 9597689991)) (node (lf 3020201997) (lf 9150548923247225389096) (lf 3020201997) (lf 3020201997)) (node (lf 119311307530437) (lf 122609640030244) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577781943) (lf 846758097833099284) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570453523) (lf 954870335063883822) (lf 5570453523) (lf 5570453523)) (node (lf 93694038668630720082395158) (lf 9298276000423524368428) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 138003407855771) (lf 1044940128856637490) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056887) (lf 107759387836452) (lf 1056887) (lf 1056887))) (node (node (lf 14698373275) (lf 13087146080) (lf 14698373275) (lf 14698373275)) (node (lf 12684992669) (lf 9298122900026426048596) (lf 12684992669) (lf 12684992669)) (node (lf 7047258181) (lf 1098989372571549770) (lf 7047258181) (lf 7047258181)) (node (lf 3227941) (lf 1044938474622779448) (lf 3227941) (lf 3227941))) (node (node (lf 96218610196615) (lf 981870487116922908) (lf 96218610196615) (lf 96218610196615)) (node (lf 58829979607051) (lf 105012756152332) (lf 58829979607051) (lf 58829979607051)) (node (lf 13429788191944845590572) (lf 846751503984590856) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3424599) (lf 1044943972449714246) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11342520453) (lf 878297596123529256) (lf 11342520453) (lf 11342520453)) (node (lf 1433647) (lf 783720899605282860) (lf 1433647) (lf 1433647)) (node (lf 121510330671253) (lf 105014500982822) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905775456473) (lf 8560181044298291658772) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1243039678052057092) (lf 107214598307894) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1405189058262908968) (lf 1116988373153480750) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 68725718556701) (lf 14966161464) (lf 68725718556701) (lf 68725718556701)) (node (lf 1958111) (lf 1044953867785797668) (lf 1958111) (lf 1958111))) (node (node (lf 121506572181645) (lf 756690506821730332) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362575905) (lf 1117012562409160794) (lf 4362575905) (lf 4362575905)) (node (lf 7047274535) (lf 1044957723592818776) (lf 7047274535) (lf 7047274535)) (node (lf 3227955) (lf 972892974139195448) (lf 3227955) (lf 3227955))) (node (node (lf 2751782921) (lf 8043555127638289121320) (lf 2751782921) (lf 2751782921)) (node (lf 120959836651660) (lf 122604942622732) (lf 120959836651660) (lf 120959836651660)) (node (lf 13577380161132323242088) (lf 990866692060708872) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3195235) (lf 990910672525819992) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1138823) (lf 3342709) (lf 1138823) (lf 1138823)) (node (lf 15570641032) (lf 7084387486198430908456) (lf 15570641032) (lf 15570641032)) (node (lf 8043744303020015894674) (lf 945860935041040404) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 66528306045013) (lf 990868890009927692) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1206988891270258692) (lf 783720904101576748) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1369129474180087848) (lf 7822284272944942678060) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 9076798002144061571270) (lf 1099000915765919782) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980598971) (lf 891806189405683748) (lf 16980598971) (lf 16980598971))) (node (node (lf 12282159251) (lf 1135014321366990912) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150619963546) (lf 7822284280641524072506) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12987084341976450695200) (lf 1004423676336767044) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3195139) (lf 7969939287029645459494) (lf 3195139) (lf 3195139))) (node (node (lf 1564823) (lf 9297942725255005323292) (lf 1564823) (lf 1564823)) (node (lf 1026937276495052932) (lf 105012487716872) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7584161833) (lf 747672307484622856) (lf 7584161833) (lf 7584161833)) (node (lf 3522881) (lf 990895279363031100) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630683653) (lf 3359103) (lf 4630683653) (lf 4630683653)) (node (lf 8633913991695749628042) (lf 92365419823144) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327672078421) (lf 105015306240036) (lf 64327672078421) (lf 64327672078421)) (node (lf 16980549845) (lf 972854492574449676) (lf 16980549845) (lf 16980549845))) (node (node (lf 1171591) (lf 1116987273641295907) (lf 1171591) (lf 1171591)) (node (lf 12685041813) (lf 963864884700430380) (lf 12685041813) (lf 12685041813)) (node (lf 14564384981) (lf 1099000916034355242) (lf 14564384981) (lf 14564384981)) (node (lf 114852675792889672658288700) (lf 909830483788398628) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1946378251) (lf 981902379597906006) (lf 1946378251) (lf 1946378251)) (node (lf 139101174472891) (lf 1116998268757999680) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892547) (lf 122608834936902) (lf 1892547) (lf 1892547)) (node (lf 3326221) (lf 7969939289228668715050) (lf 3326221) (lf 3326221))) (node (node (lf 10773348923201055662114) (lf 1134992876326469660) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 7047159879) (lf 122604674187272) (lf 7047159879) (lf 7047159879)) (node (lf 8255266891) (lf 765686710691774472) (lf 8255266891) (lf 8255266891)) (node (lf 3359055) (lf 9003056050843736145988) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11208351879) (lf 878307490923020316) (lf 11208351879) (lf 11208351879)) (node (lf 7315234829) (lf 92366493712424) (lf 7315234829) (lf 7315234829)) (node (lf 134705007206611) (lf 122610311200804) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528440295481) (lf 972858889278521364) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14161191059) (lf 107214061436974) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 7822284274044454305838) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029609626) (lf 1099000916571226162) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105595) (lf 1044943972181000228) (lf 2105595) (lf 2105595))) (node (node (lf 51129237020685) (lf 136352529055856) (lf 51129237020685) (lf 51129237020685)) (node (lf 9298023808194401632412) (lf 116555749523540) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7315693605) (lf 990907379560972370) (lf 7315693605) (lf 7315693605)) (node (lf 3162407) (lf 972885277557686328) (lf 3162407) (lf 3162407))) (node (node (lf 127005875364007) (lf 1116978477548699676) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698504331) (lf 891817738975625228) (lf 14698504331) (lf 14698504331)) (node (lf 7584210991) (lf 882780301003620360) (lf 7584210991) (lf 7584210991)) (node (lf 3359067) (lf 9002956974950468698186) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2885787659) (lf 864783498371137576) (lf 2885787659) (lf 2885787659)) (node (lf 131403384971431) (lf 6863008545114027376684) (lf 131403384971431) (lf 131403384971431)) (node (lf 8117540287063797563540) (lf 882810541465698342) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9445854497302812360920) (lf 9002956945263654748180) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1220755) (lf 107214866595898) (lf 1220755) (lf 1220755)) (node (lf 67624059232307) (lf 9297996782744185028662) (lf 67624059232307) (lf 67624059232307)) (node (lf 14832853149) (lf 1004410481660166204) (lf 14832853149) (lf 14832853149)) (node (lf 8658067577) (lf 120953527566372) (lf 8658067577) (lf 8658067577))) (node (node (lf 990878240020267148) (lf 6715389547731715719196) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953567420) (lf 136347495825504) (lf 12953567420) (lf 12953567420)) (node (lf 16577798375) (lf 1099000919121363032) (lf 16577798375) (lf 16577798375)) (node (lf 3359031) (lf 1044953867785797688) (lf 3359031) (lf 3359031))) (node (node (lf 57727112241161) (lf 9297933724652820332584) (lf 57727112241161) (lf 57727112241161)) (node (lf 12322920488879339913230) (lf 122605478903828) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7852679219) (lf 7231790286609372577804) (lf 7852679219) (lf 7852679219)) (lf 3457383))))) (node (node (node (node (node (lf 155653) (lf 3309933) (lf 155653) (lf 155653)) (node (lf 57728185999397) (lf 783718700582027304) (lf 57728185999397) (lf 57728185999397)) (node (lf 63228026216531) (lf 860285395295158292) (lf 63228026216531) (lf 63228026216531)) (node (lf 16443662547) (lf 882782497342259212) (lf 16443662547) (lf 16443662547))) (node (node (lf 11476770955) (lf 963862690173468712) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664227982) (lf 819749696624312364) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1761367) (lf 1004413778718703654) (lf 1761367) (lf 1761367)) (node (lf 1153058410180968664) (lf 9003056024455457079316) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 1220741) (lf 107214866874426) (lf 1220741) (lf 1220741)) (node (lf 94905178124558541550665754) (lf 9298023804341949300790) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135028616763703452) (lf 1004421476776607804) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658034785) (lf 7969759143044550311974) (lf 8658034785) (lf 8658034785))) (node (node (lf 270359) (lf 8043555121041219354652) (lf 270359) (lf 270359)) (node (lf 581699) (lf 122610042732607) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 1098999268176199772) (lf 16577781959) (lf 16577781959)) (node (lf 3277113) (lf 127550597431352) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1597579) (lf 3473785) (lf 1597579) (lf 1597579)) (node (lf 102816082665643) (lf 9297996775047603634216) (lf 102816082665643) (lf 102816082665643)) (node (lf 51133264076883) (lf 1004423673115541524) (lf 51133264076883) (lf 51133264076883)) (node (lf 13724936103172250566740) (lf 7305793435686459179020) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10537246853) (lf 864785690951942188) (lf 10537246853) (lf 10537246853)) (node (lf 11289920815357025861650) (lf 9150449846254446313516) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1777753) (lf 891817740988891178) (lf 1777753) (lf 1777753)) (node (lf 2072701) (lf 103358120001572) (lf 2072701) (lf 2072701))) (node (node (lf 10134659209) (lf 13087146062) (lf 10134659209) (lf 10134659209)) (node (lf 68723839311931) (lf 963872582355566650) (lf 68723839311931) (lf 68723839311931)) (node (lf 876647) (lf 1098986074036666436) (lf 876647) (lf 876647)) (node (lf 3293443) (lf 7231925411090868355114) (lf 3293443) (lf 3293443))) (node (node (lf 4362346525) (lf 9297978754052024352796) (lf 4362346525) (lf 4362346525)) (node (lf 6912925767) (lf 1004411577682149384) (lf 6912925767) (lf 6912925767)) (node (lf 136355080093924) (lf 891787497707962376) (lf 136355080093924) (lf 136355080093924)) (node (lf 3293509) (lf 7969939303522319876164) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10000375941) (lf 3539327) (lf 10000375941) (lf 10000375941)) (node (lf 7315234859) (lf 8043735271623384268840) (lf 7315234859) (lf 7315234859)) (node (lf 64327672045637) (lf 107764957872164) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147447) (lf 972858889278357524) (lf 8121147447) (lf 8121147447))) (node (node (lf 1171597) (lf 878301994572759086) (lf 1171597) (lf 1171597)) (node (lf 16376103090) (lf 9150566939844758159404) (lf 16376103090) (lf 16376103090)) (node (lf 51133398278219) (lf 1004411580500721714) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104664395965) (lf 103361341259812) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10537361547) (lf 1117010368419266646) (lf 10537361547) (lf 10537361547)) (node (lf 139100906021037) (lf 136347495694414) (lf 139100906021037) (lf 139100906021037)) (node (lf 1990851) (lf 1004421477716131914) (lf 1990851) (lf 1990851)) (node (lf 3375389) (lf 972875381952938034) (lf 3375389) (lf 3375389))) (node (node (lf 30239724216359) (lf 9150539909450900865052) (lf 30239724216359) (lf 30239724216359)) (node (lf 7046995977) (lf 105012755988492) (lf 7046995977) (lf 7046995977)) (node (lf 16846250155) (lf 945830694041878536) (lf 16846250155) (lf 16846250155)) (node (lf 3227987) (lf 8117540278809540624454) (lf 3227987) (lf 3227987)))) (node (node (node (lf 7305658333200028598407) (lf 107212853608476) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103915460059277) (lf 9298275998224501112872) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510599237829) (lf 12818677796) (lf 121510599237829) (lf 121510599237829)) (node (lf 66527500640313) (lf 9002857866071852417044) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14161436819) (lf 1135002774548742190) (lf 14161436819) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 954858784957300782) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555816989) (lf 115461539381304) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056439) (lf 1098989367538040868) (lf 2056439) (lf 2056439))) (node (node (lf 85837127663781805736280084) (lf 6715371533333206204444) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516143) (lf 981902374027870294) (lf 516143) (lf 516143)) (node (lf 15638241477) (lf 122609640243282) (lf 15638241477) (lf 15638241477)) (node (lf 3309867) (lf 945864778902454328) (lf 3309867) (lf 3309867))) (node (node (lf 8486322024707295297670) (lf 6420241649148895789096) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14832722117) (lf 1004418175020449804) (lf 14832722117) (lf 14832722117)) (node (lf 16040911023) (lf 7969939270536971042824) (lf 16040911023) (lf 16040911023)) (node (lf 3408225) (lf 1098989367538319434) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 155655) (lf 3457393) (lf 155655) (lf 155655)) (node (lf 7046766601) (lf 6863008542915004121128) (lf 7046766601) (lf 7046766601)) (node (lf 102158438020455122562727954) (lf 1004406080929234964) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315731) (lf 76973061996556) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624369291) (lf 107213658783784) (lf 13624369291) (lf 13624369291)) (node (lf 4362461225) (lf 7084387488397454164012) (lf 4362461225) (lf 4362461225)) (node (lf 103366625961301253300994070) (lf 1004421475300212774) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8389615707) (lf 990883183660941348) (lf 8389615707) (lf 8389615707))) (node (node (lf 1237015) (lf 954870336271843392) (lf 1237015) (lf 1237015)) (node (lf 138001394393259) (lf 9298113876334496874550) (lf 138001394393259) (lf 138001394393259)) (node (lf 778327) (lf 891820491177246788) (lf 778327) (lf 778327)) (node (lf 8657838145) (lf 7969840207837843128358) (lf 8657838145) (lf 8657838145))) (node (node (lf 188431) (lf 9297933718055750565916) (lf 188431) (lf 188431)) (node (lf 1630403) (lf 860268901815189512) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 1099005865245966440) (lf 1908841) (lf 1908841)) (node (lf 3391803) (lf 7969885255928744820796) (lf 3391803) (lf 3391803)))) (node (node (node (lf 872488965) (lf 3219847) (lf 872488965) (lf 872488965)) (node (lf 102816082649227) (lf 864783493874843688) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132995625029) (lf 122605479493652) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104933028069) (lf 7969885229540465754124) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1417357) (lf 954870334929666092) (lf 1417357) (lf 1417357)) (node (lf 12550824083) (lf 1116987273641574444) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769431) (lf 1004421475568648234) (lf 66526963769431) (lf 66526963769431)) (node (lf 70926889558109) (lf 118753161838628) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10067542152) (lf 963886881576763476) (lf 10067542152) (lf 10067542152)) (node (lf 35738221912093) (lf 1116994970223116346) (lf 35738221912093) (lf 35738221912093)) (node (lf 1892581) (lf 1004418178912763974) (lf 1892581) (lf 1892581)) (node (lf 3211529) (lf 93465736577066) (lf 3211529) (lf 3211529))) (node (node (lf 319523) (lf 8043645193033766928412) (lf 319523) (lf 319523)) (node (lf 126458200121538) (lf 1004418174752014344) (lf 126458200121538) (lf 126458200121538)) (node (lf 136355080093864) (lf 1098953083654012936) (lf 136355080093864) (lf 136355080093864)) (node (lf 3457353) (lf 8117540277710028996676) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2617319431) (lf 138551552344099) (lf 2617319431) (lf 2617319431)) (node (lf 59927477723179) (lf 9298113868637915480104) (lf 59927477723179) (lf 59927477723179)) (node (lf 102762974726248130400632852) (lf 111063492804644) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130743) (lf 7748380189865518874644) (lf 16712130743) (lf 16712130743))) (node (node (lf 1204243) (lf 878307492130979886) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 1135001672419639340) (lf 1499191) (lf 1499191)) (node (lf 121510733439179) (lf 1004421476105519154) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609606779068) (lf 972885277557686308) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14698111123) (lf 1117012562409111587) (lf 14698111123) (lf 14698111123)) (node (lf 16980123837) (lf 963886874932985940) (lf 16980123837) (lf 16980123837)) (node (lf 1876069) (lf 1044957722653294666) (lf 1876069) (lf 1876069)) (node (lf 3359007) (lf 9003001997752602951730) (lf 3359007) (lf 3359007))) (node (node (lf 88859811084653856798556166) (lf 963856089681149980) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1477237858288320520) (lf 860280996711710732) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 110016824881924623630630956) (lf 74774038904840) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3424597) (lf 8560280150977884684358) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11342520455) (lf 774711499381112872) (lf 11342520455) (lf 11342520455)) (node (lf 103365704237196) (lf 783720898397323308) (lf 103365704237196) (lf 103365704237196)) (node (lf 119311307415701) (lf 860280998456541222) (lf 119311307415701) (lf 119311307415701)) (node (lf 113643749955258445145505848) (lf 8560172037099036901396) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1243008891726479364) (lf 107214598160438) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 66524816023593) (lf 95665028595758) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725987057749) (lf 120959097602104) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023663) (lf 115455969345572) (lf 2023663) (lf 2023663))) (node (node (lf 121506572230805) (lf 7822176177757792567324) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564847) (lf 1117010363386036310) (lf 1564847) (lf 1564847)) (node (lf 7449944167) (lf 990910678095855704) (lf 7449944167) (lf 7449944167)) (node (lf 3326257) (lf 108858899480632) (lf 3326257) (lf 3326257))) (node (node (lf 22542605918217) (lf 774711500119310376) (lf 22542605918217) (lf 22542605918217)) (node (lf 1613965) (lf 1044940126306500620) (lf 1613965) (lf 1613965)) (node (lf 7584211049) (lf 8560262102494514708488) (lf 7584211049) (lf 7584211049)) (node (lf 3514795) (lf 9003002015344788996178) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3228021) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15570641062) (lf 819747497601056808) (lf 15570641062) (lf 15570641062)) (node (lf 120410953375891) (lf 1004411578487455764) (lf 120410953375891) (lf 120410953375891)) (node (lf 2007157) (lf 765688909715030028) (lf 2007157) (lf 2007157))) (node (node (lf 1206988890263601156) (lf 1134999473395925027) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 7583670313) (lf 837764095133827116) (lf 7583670313) (lf 7583670313)) (node (lf 135804250415315) (lf 1044957720237375526) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980599027) (lf 93462246801444) (lf 16980599027) (lf 16980599027))) (node (node (lf 1237127) (lf 105564055928896) (lf 1237127) (lf 1237127)) (node (lf 7010609527555859234970) (lf 1116992771199860790) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12987084341976450695256) (lf 1004418178778546244) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 141304157634752) (lf 882796793678037030) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 1564827) (lf 783712103512260636) (lf 1564827) (lf 1564827)) (node (lf 5704818693) (lf 860278797419986952) (lf 5704818693) (lf 5704818693)) (node (lf 8121032805) (lf 7969624018563054534664) (lf 8121032805) (lf 8121032805)) (node (lf 3350935) (lf 9002956967253887303740) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3441021) (lf 2483134469) (lf 2483134469)) (node (lf 8633913991695816810658) (lf 954855485617061928) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 46734814781461) (lf 122606686879780) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712114389) (lf 9002956940865608237068) (lf 16712114389) (lf 16712114389))) (node (node (lf 5301723143) (lf 107213927219244) (lf 5301723143) (lf 5301723143)) (node (lf 133603213631667) (lf 954857686519414828) (lf 133603213631667) (lf 133603213631667)) (node (lf 8120901717) (lf 1044957720505810986) (lf 8120901717) (lf 8120901717)) (node (lf 68726792364093) (lf 134148203675684) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14496727176) (lf 1117009263874179107) (lf 14496727176) (lf 14496727176)) (node (lf 11658630518499585654812) (lf 9298113881832055013440) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 1876131) (lf 1044943978019749958) (lf 1876131) (lf 1876131)) (node (lf 3244301) (lf 882798992701292586) (lf 3244301) (lf 3244301))) (node (node (lf 1400995) (lf 981870486714171420) (lf 1400995) (lf 1400995)) (node (lf 5973270597) (lf 1004423672310235144) (lf 5973270597) (lf 5973270597)) (node (lf 7315742795) (lf 747672312182259720) (lf 7315742795) (lf 7315742795)) (node (lf 3260747) (lf 8560280149878373056580) (lf 3260747) (lf 3260747)))) (node (node (node (lf 10134560903) (lf 878297595318222876) (lf 10134560903) (lf 10134560903)) (node (lf 7315234853) (lf 9298122875837170237480) (lf 7315234853) (lf 7315234853)) (node (lf 134704738771155) (lf 118760074313764) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577650871) (lf 882786895388934164) (lf 16577650871) (lf 16577650871))) (node (node (lf 10134659219) (lf 963877534318641198) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 7822239238048180518958) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003407790235) (lf 1044957721042681906) (lf 138003407790235) (lf 138003407790235)) (node (lf 1007735) (lf 1098986069003108388) (lf 1007735) (lf 1007735))) (node (node (lf 8043618171440365453450) (lf 136350381572192) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16980091053) (lf 981901273442500692) (lf 16980091053) (lf 16980091053)) (node (lf 7047258149) (lf 1099000918181838922) (lf 7047258149) (lf 7047258149)) (node (lf 3260709) (lf 103361341259832) (lf 3260709) (lf 3260709))) (node (node (lf 127005338443943) (lf 9150566931048665137180) (lf 127005338443943) (lf 127005338443943)) (node (lf 12175328513094792527882) (lf 122604942196748) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13429788193594314358828) (lf 7748515291257270468616) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3473751) (lf 9003056051943247773766) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1384585) (lf 819747502097350696) (lf 1384585) (lf 1384585)) (node (lf 3154468903) (lf 783720900679024684) (lf 3154468903) (lf 3154468903)) (node (lf 134705007206549) (lf 122606687027238) (lf 134705007206549) (lf 134705007206549)) (node (lf 141303956283609) (lf 7969903248337021779988) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10182981046450943836164) (lf 107214598438966) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1405189058732695592) (lf 1135002771931398190) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 14832853205) (lf 134153237332024) (lf 14832853205) (lf 14832853205)) (node (lf 1958079) (lf 118754504278052) (lf 1958079) (lf 1958079))) (node (node (lf 121508719730837) (lf 9150341751067296202780) (lf 121508719730837) (lf 121508719730837)) (node (lf 4362543137) (lf 1135026961187078234) (lf 4362543137) (lf 4362543137)) (node (lf 6912794663) (lf 118760074477656) (lf 6912794663) (lf 6912794663)) (node (lf 3277107) (lf 1044950569250865208) (lf 3277107) (lf 3277107))) (node (node (lf 7046766631) (lf 774711501327269928) (lf 7046766631) (lf 7046766631)) (node (lf 61028197556295) (lf 1098983321835044876) (lf 61028197556295) (lf 61028197556295)) (node (lf 1990771) (lf 9003001974662858768392) (lf 1990771) (lf 1990771)) (node (lf 3260771) (lf 1044956067077619804) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 7822257249148155150376) (lf 1400875) (lf 1400875)) (node (lf 8929188018558074372242) (lf 1004418175557320724) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 112434676557187077582389332) (lf 1044912086343680012) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10537246859) (lf 878297596391964716) (lf 10537246859) (lf 10537246859)) (node (lf 1466419) (lf 7896071249239915102252) (lf 1466419) (lf 1466419)) (node (lf 8191327264458147414166) (lf 860285396771553322) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846315707) (lf 972870983906312228) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429642899) (lf 116561319460942) (lf 14429642899) (lf 14429642899)) (node (lf 9224227823600260169882) (lf 9298023806540972556346) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12987084341976450662432) (lf 1044942878508122180) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3219847) (lf 9002956955159259398182) (lf 3219847) (lf 3219847))) (node (node (lf 1826967) (lf 6863008536317934354460) (lf 1826967) (lf 1826967)) (node (lf 1630279) (lf 122604673761288) (lf 1630279) (lf 1630279)) (node (lf 8121032745) (lf 765686706262540296) (lf 8121032745) (lf 8121032745)) (node (lf 3547567) (lf 1044938474891575356) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3383707) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 92366493564968) (lf 1417261) (lf 1417261)) (node (lf 51133264076821) (lf 122607492284452) (lf 51133264076821) (lf 51133264076821)) (node (lf 9298276040563618513108) (lf 9002983962463372509196) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1433743) (lf 1116987276527599660) (lf 1433743) (lf 1433743)) (node (lf 16443220147) (lf 963864885774172204) (lf 16443220147) (lf 16443220147)) (node (lf 16711885015) (lf 105015306289202) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672121417788) (lf 945859281344233508) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3959660571) (lf 117658683703382) (lf 3959660571) (lf 3959660571)) (node (lf 12685107373) (lf 1116998268758130752) (lf 12685107373) (lf 12685107373)) (node (lf 1892515) (lf 1098987173548294214) (lf 1892515) (lf 1892515)) (node (lf 3178773) (lf 8560262121186212380714) (lf 3178773) (lf 3178773))) (node (node (lf 88255274378863047984037892) (lf 7896161312436369653788) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5973270537) (lf 1098983321566609416) (lf 5973270537) (lf 5973270537)) (node (lf 7181262891) (lf 7231925392399170682888) (lf 7181262891) (lf 7181262891)) (node (lf 3440975) (lf 1098986069003436100) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13355835527) (lf 954870333855924252) (lf 13355835527) (lf 13355835527)) (node (lf 33538124849165) (lf 1116985074618466344) (lf 33538124849165) (lf 33538124849165)) (node (lf 121510330785941) (lf 127550328660004) (lf 121510330785941) (lf 121510330785941)) (node (lf 70926621122617) (lf 990873288056438804) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 12013723795) (lf 95668451278894) (lf 12013723795) (lf 12013723795)) (node (lf 855784546461073558) (lf 864786792409727022) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9224371956382669815962) (lf 105015977410616) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105591) (lf 108858899480612) (lf 2105591) (lf 2105591))) (node (node (lf 51131384569877) (lf 138551552344176) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564735) (lf 1117009263874277460) (lf 1564735) (lf 1564735)) (node (lf 7852564549) (lf 1004423677276291154) (lf 7852564549) (lf 7852564549)) (node (lf 3211559) (lf 990899676335603768) (lf 3211559) (lf 3211559))) (node (node (lf 6715398561535624495238) (lf 1134992876326617116) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1053962173196812426) (lf 1004411577950584844) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449927759) (lf 9002893888271801679880) (lf 7449927759) (lf 7449927759)) (node (lf 3391835) (lf 8117540281008563880010) (lf 3391835) (lf 3391835)))) (node (node (node (lf 5033271307) (lf 878307491728326696) (lf 5033271307) (lf 5033271307)) (node (lf 131403384938639) (lf 7084369473998944649260) (lf 131403384938639) (lf 131403384938639)) (node (lf 9003002018649834406036) (lf 1004410480183771174) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1153058410315284712) (lf 8117540251321749930004) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14295408787) (lf 954870335869190202) (lf 14295408787) (lf 14295408787)) (node (lf 67624059232299) (lf 7822284278442500816950) (lf 67624059232299) (lf 67624059232299)) (node (lf 139103053766813) (lf 1004411581171810364) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067569) (lf 1098999263142838308) (lf 8658067569) (lf 8658067569))) (node (node (lf 990895282651873428) (lf 7084324429206577840156) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 140750441922748) (lf 138546787516512) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638257863) (lf 1044956072647655516) (lf 15638257863) (lf 15638257863)) (node (lf 3424567) (lf 118754504278072) (lf 3424567) (lf 3424567))) (node (node (lf 3825541157) (lf 6715398561528040243240) (lf 3825541157) (lf 3825541157)) (node (lf 1728595) (lf 860278798225293332) (lf 1728595) (lf 1728595)) (node (lf 7986896979) (lf 7969660049559096819724) (lf 7986896979) (lf 7986896979)) (lf 3178857))))) (node (node (node (node (node (lf 286725) (lf 3342701) (lf 286725) (lf 286725)) (node (lf 57727112224777) (lf 783718701655769128) (lf 57727112224777) (lf 57727112224777)) (node (lf 50033618214931) (lf 1004400583371014164) (lf 50033618214931) (lf 50033618214931)) (node (lf 16443662515) (lf 891789696731217932) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624254603) (lf 963877533915988008) (lf 13624254603) (lf 13624254603)) (node (lf 3154485289) (lf 819749697698054188) (lf 3154485289) (lf 3154485289)) (node (lf 48934106587207) (lf 945860936248999974) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056315) (lf 91263223513124) (lf 2056315) (lf 2056315))) (node (node (lf 14295408773) (lf 1116999922454822970) (lf 14295408773) (lf 14295408773)) (node (lf 94905178124558541550600218) (lf 8043735279319965663286) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1826911) (lf 1044940129527726140) (lf 1826911) (lf 1826911)) (node (lf 8658034753) (lf 972868784883171366) (lf 8658034753) (lf 8658034753))) (node (node (lf 270351) (lf 774704904257503260) (lf 270351) (lf 270351)) (node (lf 614467) (lf 127556167467103) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 1099000919389798492) (lf 16577781927) (lf 16577781927)) (node (lf 3309881) (lf 7969876248729490063420) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1597587) (lf 3506553) (lf 1597587) (lf 1597587)) (node (lf 96218878664843) (lf 864783492666884136) (lf 96218878664843) (lf 96218878664843)) (node (lf 48933972369477) (lf 1044940126843371540) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905641320661) (lf 7969876222341210996748) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1155205) (lf 878307491996762156) (lf 1155205) (lf 1155205)) (node (lf 12550856883) (lf 9298023798844391161900) (lf 12550856883) (lf 12550856883)) (node (lf 53332287348821) (lf 945860936517435434) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727732084845) (lf 107756703383588) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14563860629) (lf 136352529055822) (lf 14563860629) (lf 14563860629)) (node (lf 33539064438813) (lf 981886980865081402) (lf 33539064438813) (lf 33539064438813)) (node (lf 942183) (lf 1099000917779185732) (lf 942183) (lf 942183)) (node (lf 3318163) (lf 7748434245155675324458) (lf 3318163) (lf 3318163))) (node (node (lf 6509830173) (lf 7084387479601361141788) (lf 6509830173) (lf 6509830173)) (node (lf 5839052807) (lf 909832137216704520) (lf 5839052807) (lf 5839052807)) (node (lf 1117020816129425576) (lf 972852292208590856) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3342661) (lf 8117513256112264724548) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221601413) (lf 107214866432035) (lf 13221601413) (lf 13221601413)) (node (lf 33538124898341) (lf 954855486422417448) (lf 33538124898341) (lf 33538124898341)) (node (lf 51132995510293) (lf 122608700391460) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986667575) (lf 1044916484390027284) (lf 7986667575) (lf 7986667575))) (node (node (lf 1171593) (lf 837765199141748782) (lf 1171593) (lf 1171593)) (node (lf 134153036513428) (lf 9298140892434703007788) (lf 134153036513428) (lf 134153036513428)) (node (lf 67626072694859) (lf 945860937054306354) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153060609606975708) (lf 1098981670956531748) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12550643867) (lf 1135024766928781398) (lf 12550643867) (lf 12550643867)) (node (lf 139100906021021) (lf 138546787385422) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990819) (lf 990902981514461258) (lf 1990819) (lf 1990819)) (node (lf 3391773) (lf 990889780730855474) (lf 3391773) (lf 3391773))) (node (node (lf 56628540203047) (lf 9298113862040845713436) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047159817) (lf 122604942032908) (lf 7047159817) (lf 7047159817)) (node (lf 15772246187) (lf 972852292208754696) (lf 15772246187) (lf 15772246187)) (node (lf 3277139) (lf 8560262136579375169606) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1122313) (lf 1116999920441557020) (lf 1122313) (lf 1122313)) (node (lf 103365704237196) (lf 6715398563727063498796) (lf 103365704237196) (lf 103365704237196)) (node (lf 134705007239381) (lf 14966161444) (lf 134705007239381) (lf 134705007239381)) (node (lf 113643749955258445950943320) (lf 7748515297854340235284) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 7748434236364146507923) (lf 1135014320159031342) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558569) (lf 954858786031042606) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725718605909) (lf 122609640030264) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056431) (lf 972892974139195428) (lf 2056431) (lf 2056431))) (node (node (lf 85837127663781805736280076) (lf 6862945485923151052828) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1581247) (lf 9150566962934502342742) (lf 1581247) (lf 1581247)) (node (lf 16443547845) (lf 1098993765584617535) (lf 16443547845) (lf 16443547845)) (node (lf 3326251) (lf 972886377069330488) (lf 3326251) (lf 3326251))) (node (node (lf 1384489) (lf 6715389554328785485864) (lf 1384489) (lf 1384489)) (node (lf 13624713357) (lf 972882532268441612) (lf 13624713357) (lf 13624713357)) (node (lf 131407344877742) (lf 8117513223126915891208) (lf 131407344877742) (lf 131407344877742)) (node (lf 3440993) (lf 8117540285406610391122) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 155659) (lf 3482023) (lf 155659) (lf 155659)) (node (lf 57728185999369) (lf 7084369471799921393704) (lf 57728185999369) (lf 57728185999369)) (node (lf 102158438020456222074355730) (lf 882810540257738772) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315699) (lf 1098955282677268492) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624500363) (lf 92369916395560) (lf 13624500363) (lf 13624500363)) (node (lf 7583686697) (lf 837764093925867564) (lf 7583686697) (lf 7583686697)) (node (lf 103367511432038939215151126) (lf 990896932522786854) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389615675) (lf 1044926379994693668) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838659603) (lf 963877535526600768) (lf 5838659603) (lf 5838659603)) (node (lf 102816351084699) (lf 963870382258569270) (lf 102816351084699) (lf 102816351084699)) (node (lf 778319) (lf 1004411581708681284) (lf 778319) (lf 778319)) (node (lf 17249050873) (lf 846767996659007526) (lf 17249050873) (lf 17249050873))) (node (node (lf 86441664369572614215221262) (lf 6715398554930970476572) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1663171) (lf 1004384089891045384) (lf 1663171) (lf 1663171)) (node (lf 66528037642343) (lf 1099005867393450088) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506491) (lf 891816087560699964) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483101701) (lf 3375485) (lf 2483101701) (lf 2483101701)) (node (lf 129204361715851) (lf 864783494948585512) (lf 129204361715851) (lf 129204361715851)) (node (lf 64327672045651) (lf 1098983322371915796) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104933028053) (lf 8560181039900245147660) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 11611119757) (lf 963877534184423468) (lf 11611119757) (lf 11611119757)) (node (lf 16308986035) (lf 1135001672419491884) (lf 16308986035) (lf 16308986035)) (node (lf 8120901719) (lf 990896932791222314) (lf 8120901719) (lf 8120901719)) (node (lf 68727329366109) (lf 120952453529636) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 118757323341960) (lf 981901280086278228) (lf 118757323341960) (lf 118757323341960)) (node (lf 68723839311917) (lf 1116994970223247418) (lf 68723839311917) (lf 68723839311917)) (node (lf 1925349) (lf 972886383981690950) (lf 1925349) (lf 1925349)) (node (lf 3293449) (lf 846770195682263082) (lf 3293449) (lf 3293449))) (node (node (lf 352291) (lf 864776897878818844) (lf 352291) (lf 352291)) (node (lf 117661100425350) (lf 972882532000006152) (lf 117661100425350) (lf 117661100425350)) (node (lf 136355080077480) (lf 747672308692598792) (lf 136355080077480) (lf 136355080077480)) (node (lf 3490121) (lf 8560262135479863541828) (lf 3490121) (lf 3490121)))) (node (node (node (lf 4764803079) (lf 878294296783290396) (lf 4764803079) (lf 4764803079)) (node (lf 59926403964941) (lf 963862685677174824) (lf 59926403964941) (lf 59926403964941)) (node (lf 102762974726248130400518164) (lf 122609103093796) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577880279) (lf 7969741118750436147220) (lf 16577880279) (lf 16577880279))) (node (node (lf 3422724115) (lf 107214061289518) (lf 3422724115) (lf 3422724115)) (node (lf 31339772796967) (lf 1116987273641852972) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139091) (lf 990896933328093234) (lf 138003542139091) (lf 138003542139091)) (node (lf 1139548161054572732) (lf 990899676335603748) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 12550627467) (lf 1117012567442522202) (lf 12550627467) (lf 12550627467)) (node (lf 139101174472877) (lf 963886876006727764) (lf 139101174472877) (lf 139101174472877)) (node (lf 7315726437) (lf 111063493083210) (lf 7315726437) (lf 7315726437)) (node (lf 3178789) (lf 972880879511109688) (lf 3178789) (lf 3178789))) (node (node (lf 88859811120682653817520134) (lf 9150548916650155622428) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 1004396184787566604) (lf 1663051) (lf 1663051)) (node (lf 13429734148749317144620) (lf 1098953083654176776) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3359063) (lf 990900776921169990) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11342520455) (lf 878296496611885096) (lf 11342520455) (lf 11342520455)) (node (lf 103365704237196) (lf 7822203208151649861676) (lf 103365704237196) (lf 103365704237196)) (node (lf 134704738771093) (lf 860285396503117862) (lf 134704738771093) (lf 134704738771093)) (node (lf 113643749955257345633878072) (lf 9002893894868871446548) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10182981046450943836164) (lf 954870335600754742) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1405158271937331240) (lf 1116988373153349678) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 53332555767837) (lf 127556167467064) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023647) (lf 1098993765584617508) (lf 2023647) (lf 2023647))) (node (node (lf 103914386186381) (lf 8043537106642709839900) (lf 103914386186381) (lf 103914386186381)) (node (lf 1581121) (lf 1135024762163953750) (lf 1581121) (lf 1581121)) (node (lf 7986815079) (lf 1004423677678944344) (lf 7986815079) (lf 7986815079)) (node (lf 3162419) (lf 1098987168514752568) (lf 3162419) (lf 3162419))) (node (node (lf 57727112241189) (lf 7822194198753371848744) (lf 57727112241189) (lf 57727112241189)) (node (lf 1810573) (lf 1044957718492545036) (lf 1810573) (lf 1810573)) (node (lf 7584194665) (lf 9002983960264349253640) (lf 7584194665) (lf 7584194665)) (node (lf 3539297) (lf 9003056058540317540434) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1106053) (lf 3277173) (lf 1106053) (lf 1106053)) (node (lf 127554691580040) (lf 819747498674798632) (lf 127554691580040) (lf 127554691580040)) (node (lf 133605092909203) (lf 909832138022010900) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727597867109) (lf 846753699786588172) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1206988891270258698) (lf 1134999473396146216) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 7583834157) (lf 837764096207568940) (lf 7583834157) (lf 7583834157)) (node (lf 119311441748119) (lf 105014501408806) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980599019) (lf 846770192460890148) (lf 16980599019) (lf 16980599019))) (node (node (lf 1499287) (lf 107215269527616) (lf 1499287) (lf 1499287)) (node (lf 9224227824150620029098) (lf 1135007169977778230) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12986944728738600517664) (lf 1004421477313478724) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3162371) (lf 9002893904764476096550) (lf 3162371) (lf 3162371))) (node (node (lf 1826971) (lf 783712104586002460) (lf 1826971) (lf 1826971)) (node (lf 11953940565910645915652) (lf 1004393985495842824) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8121098345) (lf 630578721870413832) (lf 8121098345) (lf 8121098345)) (node (lf 3440961) (lf 8117540273311982485564) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630618117) (lf 3506557) (lf 4630618117) (lf 4630618117)) (node (lf 8633859947400709554314) (lf 963862685006020648) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 64327135158293) (lf 105014769303588) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664461525) (lf 8117540246923703418892) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5301985295) (lf 94568939651116) (lf 5301985295) (lf 5301985295)) (node (lf 133602945163411) (lf 9150539918246993887276) (lf 133602945163411) (lf 133602945163411)) (node (lf 8120967257) (lf 105014769844266) (lf 8120967257) (lf 8120967257)) (node (lf 114852675792889672658419804) (lf 882808885621522468) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1269787) (lf 1117009268907638868) (lf 1269787) (lf 1269787)) (node (lf 11658900736126696767532) (lf 9298140903429819285568) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1925351) (lf 1044957722384859206) (lf 1925351) (lf 1925351)) (node (lf 3260685) (lf 7969885246033140170794) (lf 3260685) (lf 3260685))) (node (node (lf 1466531) (lf 85769423798300) (lf 1466531) (lf 1466531)) (node (lf 7047012421) (lf 1044940126038065160) (lf 7047012421) (lf 7047012421)) (node (lf 7315742763) (lf 9002758780282980319240) (lf 7315742763) (lf 7315742763)) (node (lf 3293515) (lf 9003002007648207601732) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11208302727) (lf 878301993364799516) (lf 11208302727) (lf 11208302727)) (node (lf 4094009357) (lf 981877084186689576) (lf 4094009357) (lf 4094009357)) (node (lf 119311307530389) (lf 122610042732580) (lf 119311307530389) (lf 119311307530389)) (node (lf 2039929) (lf 891794094777892884) (lf 2039929) (lf 2039929))) (node (node (lf 10403094675) (lf 981891932828155950) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407757334) (lf 7084387489496965791790) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675210) (lf 105015306715186) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007727) (lf 945864778902454308) (lf 1007727) (lf 1007727))) (node (node (lf 1286173) (lf 136352529055840) (lf 1286173) (lf 1286173)) (node (lf 16980091037) (lf 9150566961834990714964) (lf 16980091037) (lf 16980091037)) (node (lf 7852630117) (lf 972892981051457618) (lf 7852630117) (lf 7852630117)) (node (lf 3309861) (lf 891820483057057848) (lf 3309861) (lf 3309861))) (node (node (lf 100616656707719) (lf 9298140883638609985564) (lf 100616656707719) (lf 100616656707719)) (node (lf 12175328519691862294538) (lf 882810539720867852) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1957999) (lf 7969876220142187741192) (lf 1957999) (lf 1957999)) (node (lf 3490135) (lf 1098987168515063878) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1138699) (lf 878301994170105896) (lf 1138699) (lf 1138699)) (node (lf 91277957943849737030778894) (lf 9150368781461153497132) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 134704470204565) (lf 860290894061338662) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641238745) (lf 7969939277134040809492) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1243039678521843716) (lf 1135014320695902262) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 1531963) (lf 7084387493895012302902) (lf 1531963) (lf 1531963)) (node (lf 121510733455517) (lf 134155384815672) (lf 121510733455517) (lf 121510733455517)) (node (lf 9445859000902036996286) (lf 1098997064119549988) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121508719730829) (lf 9297915703657241051164) (lf 121508719730829) (lf 121508719730829)) (node (lf 8657575993) (lf 1117012562409291866) (lf 8657575993) (lf 8657575993)) (node (lf 108203214782563847118569510) (lf 122610042896472) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3309875) (lf 1098993765584617528) (lf 3309875) (lf 3309875))) (node (node (lf 31338833174537) (lf 774711502401011752) (lf 31338833174537) (lf 31338833174537)) (node (lf 12322920488879339946054) (lf 1099000914021089292) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8255348851) (lf 1044909887589253128) (lf 8255348851) (lf 8255348851)) (node (lf 3309923) (lf 1098999263142969436) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1335431) (lf 3375481) (lf 1335431) (lf 1335431)) (node (lf 32438747504683) (lf 837761896110571560) (lf 32438747504683) (lf 32438747504683)) (node (lf 8929206032956583854226) (lf 972882532805312532) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13724936103172250681444) (lf 76973062160396) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11610988683) (lf 878301994438541356) (lf 11610988683) (lf 11610988683)) (node (lf 11289668611578869858322) (lf 8043645201829859950636) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 9076798002144061571222) (lf 105014769418282) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846250171) (lf 1044928579017981988) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282159239) (lf 117660831105102) (lf 12282159239) (lf 12282159239)) (node (lf 1548349) (lf 981886979388588090) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 1044957722250641476) (lf 843877) (lf 843877)) (node (lf 3252619) (lf 8560262118987189125158) (lf 3252619) (lf 3252619))) (node (node (lf 1564815) (lf 7084369465202851627036) (lf 1564815) (lf 1564815)) (node (lf 5839118407) (lf 882810539452432392) (lf 5839118407) (lf 5839118407)) (node (lf 108807751488355205487820840) (lf 74770549080072) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3178821) (lf 7969885260326791331908) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9463472261) (lf 3408255) (lf 9463472261) (lf 9463472261)) (node (lf 3020251173) (lf 1116985074618318888) (lf 3020251173) (lf 3020251173)) (node (lf 64327403610181) (lf 12818251812) (lf 64327403610181) (lf 64327403610181)) (node (lf 2023543) (lf 8560280119092047478796) (lf 2023543) (lf 2023543))) (node (node (lf 11745222795) (lf 1116999921515298860) (lf 11745222795) (lf 11745222795)) (node (lf 16443138197) (lf 9150548925446248644652) (lf 16443138197) (lf 16443138197)) (node (lf 16711885013) (lf 122607492333618) (lf 16711885013) (lf 16711885013)) (node (lf 114852675792886373586534460) (lf 972880879511109668) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6107144219) (lf 117660831187030) (lf 6107144219) (lf 6107144219)) (node (lf 12685107357) (lf 1135012667536048192) (lf 12685107357) (lf 12685107357)) (node (lf 1990891) (lf 1099000917913403462) (lf 1990891) (lf 1990891)) (node (lf 3277077) (lf 972870985248866346) (lf 3277077) (lf 3277077))) (node (node (lf 10773348921001831055364) (lf 8043735265026314502172) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7047012361) (lf 1099000913752653832) (lf 7047012361) (lf 7047012361)) (node (lf 16040943819) (lf 7305712368694143107080) (lf 16040943819) (lf 16040943819)) (node (lf 3457359) (lf 7969939304621831503942) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11208417415) (lf 963877533110681628) (lf 11208417415) (lf 11208417415)) (node (lf 59927477723173) (lf 1134999473396383784) (lf 59927477723173) (lf 59927477723173)) (node (lf 134704470319301) (lf 127556167467044) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528306077785) (lf 1044916484390191124) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14161207443) (lf 107214061568046) (lf 14161207443) (lf 14161207443)) (node (lf 1107989974220161190) (lf 864786793483468846) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810525) (lf 107764957872184) (lf 1810525) (lf 1810525)) (node (lf 2105583) (lf 1098987168514752548) (lf 2105583) (lf 2105583))) (node (node (lf 51131384569869) (lf 1135043458626453624) (lf 51131384569869) (lf 51131384569869)) (node (lf 532543) (lf 1135023662652194900) (lf 532543) (lf 532543)) (node (lf 7852564517) (lf 1044950575089516626) (lf 7852564517) (lf 7852564517)) (node (lf 3162411) (lf 1044942872669356088) (lf 3162411) (lf 3162411))) (node (node (lf 8486322024707362447522) (lf 1116978477548830748) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1663173) (lf 909832137485139980) (lf 1663173) (lf 1663173)) (node (lf 7449927727) (lf 7969885227341442498568) (lf 7449927727) (lf 7449927727)) (node (lf 3490139) (lf 9002983996548232970314) (lf 3490139) (lf 3490139)))) (node (node (node (lf 5033517067) (lf 92369916117032) (lf 5033517067) (lf 5033517067)) (node (lf 855780147877691534) (lf 819749695416352812) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9002984002601856041108) (lf 891817740720455718) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1153058410315284696) (lf 9002983966861419020308) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10537312389) (lf 963877535123947578) (lf 10537312389) (lf 10537312389)) (node (lf 32439015923739) (lf 864791190456238134) (lf 32439015923739) (lf 32439015923739)) (node (lf 16980353237) (lf 945860937725395004) (lf 16980353237) (lf 16980353237)) (node (lf 8658067553) (lf 127550597431332) (lf 8658067553) (lf 8658067553))) (node (node (lf 990895282651873420) (lf 774704903049543708) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 17181450430) (lf 1135043453861691488) (lf 17181450430) (lf 17181450430)) (node (lf 15638257831) (lf 1044957723861254236) (lf 15638257831) (lf 15638257831)) (node (lf 3522871) (lf 1098997064119550008) (lf 3522871) (lf 3522871))) (node (node (lf 2751766537) (lf 6862972514117985091624) (lf 2751766537) (lf 2751766537)) (node (lf 50033618231379) (lf 1004393986301149204) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986896947) (lf 765688905285795852) (lf 7986896947) (lf 7986896947)) (lf 3211625))))))
set_option maxRecDepth 524288 in
private def p28220 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaec72d405380a6371c7568207204a407c7b8854d1efa16d412a81bd0ea61c7c40186850bde1732342d0591efa416c8308f7e8d031a1436e8680a04b00bc756501fa0ae0f7c7ad4f79a0d21d4a3afc44b088a10cc72d8f791ee6036c3af501d8d5e174a3afc5330a62108c219904c80a73df40298eac810f14cc29683b080a7014c82d858d0ad2407c0434723900220ac3f8408780a63dc40438e19011e3cac2db9041035615348228279a08e1d4a029d05b1efe014c29a85331d5a40947ad804300521c8c10082788e4717e42fd8f7301ca3d1213ccead04f2396c01c905b1efe06ac2a681bf0eaa1c8c40b90251eb63df482a875b8d5e1124311427980a614d4299905b1efe3ab48128f5b008600a40668f7d0356153429780d91e8a17ec833874f0e321dbc15282f70eb63cac11d875f04f23c1a3afd05b1efe014c75685350a6640947ad8043005203647a281ab0bf615347be90670e9e1c6406d8f7320c610bc7bc87f1071215cc29585b507ca3dc213ccce919d609e406a475b8eb63ab482d8f7f00a614d429990251eb6010c01480d91e8a17ec2a68f7d20ce036c7b99063085e3de410e83f104d51d6e756905b1efe014c8128f5b1efa14d42998043005203647a280cd035617ec2a690670e9e1c643b782a505ee407415182cd0fe21d7c06d8f73071214bc2968ce919d608e479585b70a5615cc3ad8f071c32079403d82730441407629a852f047a092c80e506799d233ac825875b1c31412e0d580352095418e3aa8723102e188c830c6af20ab0fac7bc50259d5a00f41c181ab20b63dfc2a690550082396c812903aa0ab3ab401e81ab00a6416c7bf854d0a6a14cc0149021204b1e94393875720a9408e0d58247038140861c1903b072e396c21980db1ee5407611c8f2a8eb7030c06a4053a0c63df43ad8f4f0a6a14bc6748ceb1d5a00d470c901d1e5609940298238a03b418c75680571e0e07bc7be81ad00b23d9c2b8804b04ea4074812475b80ae3c1c0fa854d20b63dfc02580571e0e01647b38571003a418c8308f2b049a16dc358875b0e3240823adc24d0b6e000c0d685350a621d6c3af876f039e088c81182cd05ee0ae47a2506180ae3c1c0d6854d1d5a07bc7be906104be06ea831c0571e0e418c8334055876e3d6a029c05500a641b618581a2a0d71e84834c81d1005419e0d6854d1d5a07bc0df50639d5a012c02c8f670e9e1c643ad80571e0e06b42b881ef039a418c832c2751e55418e7be90618a5e14d402c8f670ae2015c783874f0e321d6c02581ad03de0734139823b0fe20e1482d858d0a9a15a4830852b0b6a0f7c7b8506180aa014c7bf8ce919d617ec7a2905f861e068a82ec2551ef9416e2b390599eb6415e299852d076e0f147b38dc700b20ec282ac201037d414e1f78e18a0a31c8c40b8622a09f3ab413080351efe06ac2a681c10706153429985310e9e1d5c38c87270f621e941cb903b084611142198e5b1ef23dcc06d841f098613347b8807d0b6a0f5a825c261038140fe32a812305c140c68188f71011e021c7958e19207e093c7be503fa0623dc482787a10e3e1cd40438e19207e01dc04a5031a07e153481887a50e4e1d5c828503f99d233ac01b803b0062386472d8dc7010640fa818c52d004a006c8188f7f0ac63dec1db83b11ecd40c61c1854d072e108c2988025004633a4675903b0866396c7b9841f02a2412c7b383b92062371c81f8e18a0a33ab47be81ab20820702818c4c3070601dc7568f7d208216d404a903107ad413e1c1854d0a62009401180871c3200dc1cb842320963d9c1db8f7b0ac63dfc22284331ef241367b984cd083d412e296802500360ec2824c7b110561e7a823c71f1006410a822cead006a0702820c24b04c23cac0428e18a03f3df42da83871d5a159c7bf854d0a6201dc01280232082396c1f68e1904c2407c1f58f790d5e035c40087190f620f5c26184c5083e3dca80fcf7d0b6a0e1c2b38f7f0a9a11cc2308f791ee61abc26280d7203e0f5a820d04107da3862821c5ef0b9d410601c8f7d0ace3dfc03b81ab04c21d343a983eb0e3e3de439a815b013140fe040903d824a068a81dc55d0076112c1cb5039886e034407a474d8abe07020c7c1a7031e14643a6883d0fc540de07a90358eaa1cfe404873ea0670264818c7b110561cc26cbc15b0135364e6c9825504a6365a6c9cd9304b636aa817c5a50bab19cc33c86f68ba3175429085d081af16d42e940d581ae03540d15025848a4092368c36d05051b3e36786db0da10f56004800307a940b608b812ca05740340d1502990561ec2811c007000a408a813c82b0ebd409600380030b6e08823ffc6b10ba51e2608c81a28e571cac3c447c78e461f1a38ec71d0ffd408e17c85fb05491dd6391877487ab16d41ea475d8eba20b43b850219002174a80fc7b11056200280ec7610399406e416875ca033158c2b28ed484ff0db413f47b78e4e1eda3b0c75d105a1d8280bc46d20254056415875aa0270e2c1cd47638ee620743b15011823a0484014500f823e046c014500d822a044c014437d86ce0df2805c06303c540263c5883d105d01ce03680730051401e12a8253047e3852802cef504b63822801cf0304b6383a800c1b3004214ec0f24fff876e0f141e08dde837b06ac0de4ffd8dc61b847fdc05b00be068a7fcc1a906f1) (q (ReplayFast.packedGroup 6 0xb4e1b182d284ef0d9413b41bf835606fa0ddc1ab037507060d581c0854b06c415242a183620a823cec35f1ff10de61af8378872f0e0c1cb440b8712102a204c3890811103e1c4840e8997142c26543f98a1e0fe23cdc79d0f351e463ce87908eff1e743bf47498fda1d223e0c7ed0f811ebe3f687de8f2b1fb43d740158f2a00523b6c7950ed91d663ca87588e771e5439d47798f2a1de2392c7e10e491ce63f087388f931f843e44577901e15da406c80f10191efe40787be8f5b203c3d647cd90461f323e9c8230fa51eae41187aa902f20cc41847dd90661f723c6c8330f191fd641e87f48fb720f43ed47cf907a1f3a3ddc83d0f751e2e41e878a8ef720f43bd48099012205a3c9c8090f251e1640487848f6720743d94735903a1cd23c1c82d0f051dae416876a8fe320ac3f8471790561c5a3e1c82b0f851b6642286d8907720fc36c47fb90861b623fcc8410db11fd641d86d88aef1fec2bb452b8fea14aa3f9c7f30a551fc63f8852a8fef1fe429547298fee14aa00ac72900291c9639280148e431c8400a471b8e36005238bc71700291a160d585570d090c0e1b08302860b0d84182430786c20c1a264c50b0991122e286848a891f1434247448d8a1a1232248c50d09210fde28783f687f7143c1fd43d7870e0f5a206c3890819146628485188a2b142428a45178a12145a73bc1a91ced0e6e1c5839aa10f06cc84350678a26419a847c391211d41862de9060a04b1844812503b870640ea825c55b2095021e02c8086a02f159480b428186da0a02119c1b5046508de0da8236846b06d411a44d78a22135a1eec38f07b90b7e1b582de85c70dac17142e586d60b9220cc39108310c761b4831c862f0da418b431586d20c520f1c1b303c507960d981e4847306d411c44218722108220dc391083507760d981dc8947144c25144a18a26128224fc513093d0b761b582dc85c30dac17042b9836e0ae211dc1b504750ece1c683b287630e341d843ad871a0eb21d7c38d075d107e1c8841e8937144c24d449d8a26127226ec51109b9136628884d889b7144426d5095871a42f2842c391210941de0da90768a93152484a503f86d640fa3a3c5090a321f94419874706c204f40c781670162024c065428383ba078c2c18282a18f0fac77c47418fc21d0407947d78fda1f5a3bec8230ef9430e8618620a18b051c0bc50c38f4a2062728ce4b1ca1430682a8818a17f1bdc13e81a2a17b018c2c483b2a177030405f8028a173015c02f84ef034e1be47fe8133026e12940b1900b213142de29d802103c13c461b5864d022e0b8273bc5090e1a1462726ce4d0852110c21f8e669c9b393421b84331cd1393673b844b1f4913f634c84fd0d9510761c8841c9c97392c726844b1e21392e21b84331c9542d60d28323216704f40b24fa7886e3e9a858c44b086e3ea2857c1510172068a856c7050a1a42941ff87db0fba20f441987e30fa241340c2848ea1571c1425984ef213242a60d390a78fde05943a5c79d0e9542960a0869307fe132228ec5090a390e6e021839aa147144c26050a186d6045c16e509f834e13bc84ec5090e0a4134333909b8fce20864118820a13314240d384ef0a31425e05481809f2b15fc2d34f1d9cde3ecc2158faa9e2f3a0c7db84351fd91076308841c9ca3394478e84351e2d3e2e6188d6b086a349a732ce651f2a10d47c5441d81ca107284ac53b0042078a18cc3690631424e0c8812c8ecf1e543b35091833a04b2847c0db083d42368419086a117422c21684251d99422e77384391d95422615c8029045a053c18d508780ae078a842c5110a261062841c5870b061bda151c1b10545420621584351bad41fe1c880db083941f61c8841c8e5f1f84397507b822e0b8a83cc38d0afa0ec20efc1b30afe077a18dc369063541de2e3808f04710a161b6828486f70d9c1bd50758bca178c2a55073835e01ec1115071a0e23ebc1df8f9ea0e30f141dc8fc6a0df1b9436d8682a0cf046424f460386d2180c303831ca0c700dc82e5061835e01fc111505d8ab20e5a3d2c7e10f49416e0c88132a0b3034401c84370e9a415e81a80f2a0ab1f843a04de78f4e1d0e3ca87429bb3379c6fa84331bb1413e29b85390d451fae2c487eaa09b12cc28c435186a2411e388837ca08b1c041bc47198aae00bc38c47ff8aae1ffa34ac6950e1e1bda820c38d0a260eca818c07f04411dbe415876e9f7b40c42af855b1f7940c676985571da94096072842085ab0d8c16a5021871a01741d942b78052403c15b82e08ed320f43b4501f8a12146c0b1900b8fca200e41987468d2f046409946958d2e1a542a541e1836607823f5c1b320150dfe1b3837e8f631e643afc7ed0fd51cb602280d500511c9e05e80ca8e4714ac39185d28e3f15540df45cd8ea220b439640538a9a014c7bd85651d5a3d6c0d5803d0b9a070482e8eac8e3306ac342c25f038117360298f7b0ac63dfc3ab87270f4a1a147a785cd1e8a17ec3a787190f621dbc2b28f5b1efa413c70c83831d5a00f40d5854d0a6a14cc298852f072e4084818842308661d7c7b98f71083e16d426183d7001e01fc1528f2b05ee099411c46858eae1c9c3d287530e3e200c0298f7b0aca3d6c1c18ead007a158c7bf8f7d0a9a1ac412f83970ba61d7c2da8f708b9b014c7bd85651eb6158c1c18f7f2076) (ReplayFast.packedGroup 6 0x25cc1bf86f90be617644b54dcb8d1e1e3440b83070d7a44ec09b84df09b625ba5bbcf851d6608042cb897296cb2d944c54b6f8e260dfa5b2c9df052a25d25a4c20b03fa3bfa41cc6ff13f2288c4ba8a6109e2172c41c4b2d965a08340ff8eb0965b372c1008d9e9653403c01482a905c12c9e14286df06fa0ce41a490e28e5b02140da872c96430dfc1bd836712fe02141a480bd0dbe0a1419c823900ea15040e986e1036a029c01480d5152740340964a7b834e04fc27289cfa11a14622d7c1a70b5d25fe05e90d5017a1c9c8a4914506ce0dfc37c86dd0db61b7c3708713050a16b44bf837b06960ce41a489cf00ae087403889cd14f6068c08b81190252044c09290870a720ae4164861516422dec5bf8acb0b962a4a590cb21159227d455d8a850b2e12bc1758f7a964338ec5908b230cca2c9612d82551c152c8e12d82551c012c865638665163f387c1298eb2958f3bfc1298e4095272cb45bf89db0d1e0cac09e830720121ae24bfc72706fe02f436f8285229225fc4e7837a9523069c27788458c322112547cfc51f5a0edc7f849cf86ce1b8406f839100ae1b6c36e81b506960ce41a48a8f00e200a4890882309ea046408b89cf20f92a3e06f805714f6068c08c81170842273e29c908692ff1c9c1bf8713017a1b7c14280570dc21b6c36e86f9229245141b3807106f60d2c19c8349139a29ec0d1811900ae29ec0d18129063e273c4bf8e3b130b261456384e51319261627184f1130929ee045823902aa14dc07090d303c5273683b81b509ba022c0a682390a8200a24bfc5150fca205c3f1878b0fce1eac10e8067169225fc53d83cd139a0e7c54786bd0b962c848a689b6951f1a3c3468b1e939b2734347868d1645273635e85cb164a2d9480289cc94f729ec35e85cb229e16745978b77200a277a53dcb290b2e2c9a4bfc5150fca205c3f1878b0fce1f4c3d5821d00ce2a444bf90d7073e0f2c1c98a7b0d1e1a345494a7ba0ee087435d861507e61414084847f0252068c09b808b060e055453d82a921a525fe4bf90f1151d2a4654890f113052d263f387ab1692455c4fd8ad315822abc2cc905c96931f8c3c587e70f56453c5c08b6f1692167482e5157a2ae166c2cb8a64a2af1f9c3d583cd052a29041cf8a54a00b04fc18349cfa0ee0c7c252914b210e14dc11c808b09ba273c5b8c4b709562d9c2718b70939f12dc25589cf16da2dc45948abf034e172c8114e3ba00a09541298e3aa2ab07f41058ef280ab3dec02a8f66a2a7048c25151518c8619a206fc0e301be068a8a7ca2114c643c44b9514d827a0c1a8a5d0d3022e0aec0984b278d1e1a345934413817a104c8a4c6d1228f1b7c1bf4413a28a2dfc19c8b2d0d1e0d2c4ed813d06922b2c18f80bd12aa255c10e808520ee08e418390e30b8a1e2c5bd8295105e172c37e8a5d0d7a074c26f84eb09e6029c5b98b5d0052104c26b5145869a411a8a1c34b06f5450627583d6828f051c19f8178a27f0da40a381a2a27b051c18d513b8e12172c34684e30d790b5608882d4a23b169410b45af827a1a4c2728307223a059a2d6c5ad0a5a16ba89cc0c103b20a12083c0fd020e00a289bc7c7081944d62e28238a2671a3435e513182360b72897c27f045a403a896c2b3217544ae3df87e8a253048c250512782321282892c519203e1aea811c6ff2045448e1c8838f09b10b5632382d4a2430f6c0a884daa1cb43943de511f829a068a594c68f0d1a2ca288ec7490f1d20e609e868f1072059a88dc2270da1446609f84c8a22f0744140827f0dda0664171511587ae0fe23b2c73b0f4d1c963928764a227407c28c5111822e04c2887c7dd0fc944363e787e30a39442e08c84a28e431dd439050ef827a43ba884c143028a00a2883c14b034543be19590eea20b1b7437286cca2071eec1fc51018bc20fe2305c60b0ded43fe3cc875f0a3943460a390d0a1fb1d3c0e050fb827a0c8c0b350f98f560f3287bc4f121eb1bfc28d50d1844a4344879c6e7063543c609e90ef8d1e0c1a876c56720251e262898788a1d71eb43f440f981fe03e401450e9843e0c1a873c7f921cb1f4c24850e384fe0a142f18238a1c31d643d350df80ea435486ec1990259436e05b83faa1b31a8426e50d789560e7c32381110921435603a80caa1a7045c17050d1844a1b4241cc6bd0e9620e2265c1410995433e10e826aa19b015c0f05023a046146a865c57f03c143262ad90bf84c242f682590af9ef2174a856c10302f5427e84f83f8a14b02f4368509f879e0fca84ec6370d8d42368058166a11304f40b3507b8bb20e7c1fd505d873e0f3282cc13f0d1a0ffc264504d8afe421a822c68d099140c60cc8132a0471af480fc8170fc91d9e3b387f6a03b1fd43f14747834e1d1a7fcc1b721113c761b690be856f0dac15b418f8a12063a141c1b30505365e32190ac908b12cc84e484386d641ea420c1b3211920fe0d3901e907b12cc84f48339c9a3c72418c705209920b60198d968eb7155c3ad482b8aae4072411c511215d207628590a4901f0d7c82247ed835641623f0c38320b91f7e2de90308e9b00e43a6471f8abe408a14fc1ab0e3d088e0d8829e837306ac0dc41af835e088a110c1af04410f661c383d88a37142428d42d786c60b5a0e7c1ad039d072e0d681ca839b06b40e641c9835a072216cc36305b1))) (q (q (ReplayFast.packedGroup 6 0xd5c4be4745986600e40e0875320d2325c87085d285eb30cc168803903821d5c82a88a50d4a03cc1688745193241cc63d84230ac630cc01c81c10eaa1e14809804705e941ce2118563088210d46458c8718df19dc302863c85eb108c2b182d1186631cc6378c8b085611046438c7b0c0a18f432b82f5040640145ca4c6f85a2108c2b186770c7a1814643843518f60e6c8b2474598660b4401c81c10eae41544528c6f191e11243a24c6f98660b4401c81c10eae1e9481d8b8387d631ea17fc5fb05fe31ba452c0d1019e321c32e8c6e8e8b30cc38cc03901e519761b4836b0bbf039430882b885ff0da41b585f50bf20ae40728c8685a330cc5fe8719058231cc64c855f192e4384168823d03fa06ec3a990690ba62ff438c82c119320bfc5e48c970d5e45c217fcbfd0e32325c61982c1193231cc049904b0eaa1e148b281fd05ea198c0958c8a85a32ff464b8c330e320b0464c855f05fe0b445e4826121790b465fe804505a10bfe1608c9906d20d9c35286af06b605d464742d197fa325c8708719057631bc1608c990bf630cc2af8c73063e2e0c37583690dc60d741b586f106da0d9c049817122d60d6c63686a50d8e092c26f8a6b114a2a3453e897d06020bfc16881690e8a177c30f8aa5103619fc3ac9017038200f463d45df8abe06ac32e82eb0fea06ec2ef85ae960b08fc63640498092405a38cd07318de0da41b580d90572184464385f518660afc64c855f18ee325c35887190eaa202431184230866457238ccc97186632642af8c7722e61c640dd8b05172942f687090bd186543862db916118d941ce6198c970ab631dc8b98c7303fa06ec3a78753204e41a483990e104d245842e986b522e30fbc6475073992e31dc8b98c3306d20d9c5e48271006a41cc546917118d945de0dc91758e6a02523b1c003000a06bc3b182a4a2e730cc12f8c96a2e330cc2ad904b22c21d5c3a9873920d2026c19585d2a1c30da41b38a8d22d643828b7c37118ed45b60cd812ca2d70da41b691588e8317ec067874105d245a23a0c2a30e821dda8b4c0f3218218825a0c7370e7e03b2582cc7718e6326437586e306d61bc41b38c970d921ac458282eb1682459e095867ea2cb067c065516380f602628b0c36906da16c42da823b011e320a8afc37105e941ce17c85b720e5457680f8c7a8e6b1cd43a9515b8aca404a8acc085046545363a8871d0ea641a42aa82550bde45328abc039206b03cc81a829ea29b173c292859ea29300e489dc0f3206a06fa80fc5650336407a892c60101a6102a890c56708d60e6a88dc621220320243aa50f1992e09845e450e185f231b285cc477211b012480950778ace0e6a80fd013200a012409650058aca0e6a7fec605211d3e1608481309c830dac1b68e1f80ae07726e5c3610d1e1fd2307d0e10379105e29c83b1082d0a060da81b30501105e20b84a28c17183c3054b778d1e1af2073c2b101ce18141644b65805242ec88d4b27807206e258ec643095e199a4d3c501134e13fc58e8333151a0c7c1f782709643426c3374b17816e440252cc0ab02fd17362e681be8c5f1c3c317867e92ff1bfc892496b817202ec014480b828a050c3c6c07100d600a2182c13d0d1e0c1232dc333043e43c20b0c0bd02c24522209c4f102cd05864bf80ad0cb605845b780bd12fe0214593827b164206d48a2878d06fe0dec36e86e10672104c11c85370a5e15047208f95101644e452c85cb14be25ac58b4a59950a27d44b5c2eb16591e364a98b6f16f6296c0428b2704f606d41bf837b0dba1b8419c82390a6e14bc7208f9510162cb489c82eb1625196e0b08b6f017a25fc0428b27164206d43c6837f06f61b7452d895306720d2411c85370a5e39047ca865a8f1b25fc056878c90773b140ff8dd28f1b05845b780bd12fe0214593827b164208740da914506fe0dec36e86e1063e0d2c19c8413047214dc29785411c823e5440591390cb6287c52f868f06c21bf44b88a15147643c4322878d0a1e20ea2d7c7590fed058605e897f010a2c9c59081b5012645141bf837b0dba1b841a58339069208e429b85411c8216bc0b0880b12d626964bb89610b9625ca4b5cffd026e005c37c8a9301d2042485c883f107313c452641618b5e25fc0da8085164202f4593837f0dba0dec1a48339047214dc2a08e4116de14bc7ca834b063e1b8437c827b01264514596880b002e44e402f8ffd152604cc09b80e9094a20e40d381612016147241cc83912d6172c4f182eb134925ae4c582eb12f520e64ef82eb134116be4bf81b5010a2c8405e8b2706fe1b741bd8349067208e429b85411c822dbc2978f950b5e196e5a48b2c8b5f196c4bf81b5010a2c8405e8b2706fe1b741bd8349067208e429b85411c822dbc2978f9520ee0d2c18f86e10db61be410e8093228a16bc6fb880b00c63f4c1f683b91f71202e1b3872d205a078a2d7c5af1d663734017829f0eae1cbc034804b009e0ec47b645af834e202c5328a250cca04f42d7851d14b21f94401816702c2137c074909309b5202e0d3883909e243dc330901f0d7d196e4bf8085164202f4593837f06f60d2419c823916de14bc7ca907706960c7c36d86f90a1208748a28b6516ee2d244bb896712c225cc1b0868f1b96202c70f896b0cb620ee2ec883a9c8300fc02b8b29210d387e1bd834b1642) (ReplayFast.packedGroup 6 0xb445db8e4103ce06ec3a990690ba61a943ab905506d60db402b81e50ad606ac3a28d35070a1d3c3f885390a5a066c37186f10bf618046c68d5f0bfe12843418c870c7a309c6a5c4231a5f033c07945ff83be0b441b5836d176e015c0f2856b189236242ad81ab18da1d1469a838518ee39040f381bb0e9e1fc43008d5f0bf636343a990690ba61d5c3d287390a5a11541cd8d1d072e34bc5f685ff18660f846598d7d09e6458a2ffc1df05a20dac1b68bb700ae0794296856b189236242ad81ab18da1d1469a838518ee39040f381bb0e9e1fc42fd8d8d0ea641a42e986011abe11546978bed0b9e0e6c2f585f10d120d745c385ff0ff61ebc3ab87392052352c1f9807d07ae137c88c80989a5f03245db4c7783be0b44624823d047e405a5dbc1df176e31dc1f681df1a5e36228b9d1750379405e17a8cb29a5f077c5f68c49176e00bc2ad826118da34bc6a5807d202e1d3c3ab875320521ce483483d70132174c2758d7d07d631de63b8d1ca02f412c6244d2f83be31245f682610ab62edc0178c33196634bc0ff81bc9a5f01ec8ba4c6d8b6e16d46598c331a9531260ef8c5f18ca31242db85b522fd3126168901706d60db402b81e50a7231246978bc500662fe464b8c3b006e31142968c6500ce31b42a78009000e41cc40087f10bf60e6c23b8c68a28341cc2db85b517bd34f6168874507da34f280bc1df05a21d1480b4c4d87d23132624cc491a5f34bc1f68c4497bf2f346198bdea0e7153c16885ef0b9e08f4122825b05ea2f32624c1df18be2f14632854f189230dc2db824f0bde173c83988049893077c62f85ef1a5e31140ef8c5f05a21d1462482f5047a30cc62685b507d6316403e854f0b9e201439c809902b60efc1dd8bf9172204ac62a50738e7231ea80bcc5f18920efc5c84d3d973e34361df8d0c9a5f077c168874518be0edc6244c7783be0b443a283c5077234d25d7c2d1047a0bd411f8cb69747181483e433581a203ca0efc36b05a20db40ef8211033604b41b582d106da077c0f38211033e0cd45d1855f175e31dc5cf917d037e1d5c3d28397088a2ecc1f780ca98ef0cd45d1855f06d60b441b681df03ce00bc0df8ba3005e0b441b5836d0afe079402581df03ce1d5c3978068975f0dac168836d03be15fc0f28017202e066c108813297470b441b5836d0afe079400b81df04221d146248b912282311480b83bd18a90cd61b582d106da077c0cd82110afe079400b8335202e04ca3c9c6b518ed0cde67a82bf19790cd65d182d106d60db42bf81e50036077c0f38211188a2e7c66f8d25005e45ec15f8cc103721d5c3aa87530e721e4c83482c119f20dc419a8d2f04e20cdc5d74d2f86d20d9c17a8a8d05f2328219bcd2f066e0fbc69086b51a3134be1b4836d05f20cac650823b0b6234842ad85d2975f0d9c056897c866b0b440ab8baf066a2f5c17c80af22f12ebe839809697470dac168836d03be08443a28ba31a7a2ef25d1c36b05a20db40ef82110afe1d142b18d2f17460ed48b98bae9a5f0b442b1857f0e8a0ee41e191731a5d46062da8d28a2ff30dc6198c4ca2fb00f40188b909a7b0ee469e517b847a08fc8bcc2f5194145ce33b85a4a2df03441b4836b0cba0ae43038d6898df0b0c16485630d8a31ba8a0c3b91721438606780d118761974628507380f601f47bccca1186634423b3c5bd0ece418217ac36906d60db411a82f504653266650824719f1325e1b4836b1927036415c4b0b85ce2c2a647c8090c41322e5de86611735321e06d846320f931ce63985b718663292641c085047531ee03d809498e71d141db8d2898db1d141b5836d0ad615c40f28057174509e62da803d04f20702619c36906da2ff62e3808f04752f26017829e972b1d3c0dd4b058abe06fa452c0cf20691d161b5836d0b12018c0f246658e8a19946bc86611ae1199633286631b191d166748cef0cbe33d217ac53700360792168cc33192e156c87088a505a240a440087450ba50b461688c7b186631b401a8bc9192e43840ca8b050dd60f9c26d8c83005e2e540018c8f05ea2ff41eb84c5190e11848478531073531b664b82d118f630cc6398bc907ce320c4528c770e8b1d141258c6c98ef156c0e08f7901ad22965828c8f05ea2ff435788a498e74384619855b160a323c17a8bfd04c2412c3a990690ba620ac452c6b519150bfe03e914101310b465828c8f05ea2ff416882ff088a229217fcc33007a158417a8bfd05a20e5c3d387a30eb220240df81c122e631dc1608c7319320bb417f8620991731dc1608c98960b2c1461983eb07de0f8463d8c971792320c01e904b170701f48ba48a599320b048b78c7285eb229417a8c990892112c5c18c8e85eb229421180e903360bd4647844718f6159c1cd812c98ff01641d942f599160bd43a79029114a108c074836906da0fac63d8435190e181432e82c30d8a41cc64983b718fe124c20c907d09861334011801d19060ecc29b823b18da45c603f85bd07ad322e4528c8b08822e0a452c8a5186600e482b82f5960a30cc01c82f5038145963d28396a2c3415c0e0515d884603ca878c7570e720262168cc7318660b44649820506ce43c451785ef192d43c61688214960b2c1461942d198660b44582cb050e8b08f4619916b21e10b4661982d105eb156c64b42d185a20bd43a250bd86aa)) (q (ReplayFast.packedGroup 6 0x31bc2978c5f143a2b5e0fc8c37042a09d44fe49a785f20dc457b429f898a10320f6cc3b03da2fe40ef82cf178a077c0e1836b0192084c0f88109142107b65e280e9175d05f60e585270545028e32e81ed053e31145e28c51014631a415f82bd17f230fc6218bab086a269c61b817d03be0da41b6836704ea0dc456b8adb13220cac31d8ae282fb2fe461f8c43134e30dc0ca817d187e077c0cd836d06ce09d41b88adb08ce04c24d3c03b06d20d9c8b58a1d047a31942d88371072e1e9c3d0874320d203d42e9815d065631644d38b1a814707b4622829f178a028c64b8bf900760da41b582b9019a197462884330e3d20563d387258e8603ca051cc650a7e287461b865d18a210cc2fc81df0b6e028c00790e117f20aec62186b1049a188c4099027056309d411040a38a7e287461b85b70cba314421985f901462fe415d8c430d620934311881520d21ffa051c65d18a210cc2fc8ba71032188c35280e90a7e0ac42a281b703360da41b386b10d5e310c62c817706b608f40518725007e04b2392c1df143a30dc13a803b070606b4014804b189a01fc39287de977b40540e64b898076112c068871f81e61cfc3d1903a853f07b4622855918c907b60f68561042f156c69041ed8cba077c14f81ed0e3e00f410b8be31782034421a8b8917a5085e5de82170cba357c21a80d1007a077c5c48cee842f2fb401e81df18e640ec10b87a698e700f432e8bf118db0e5c3d38759189300f45facb9b037d2fc622084351aae19dc6b44bed807a19740ef8bed084610d4223844b1ad2356c2b186070c7a339435286c503d606fc67f8d630ea6097c83485d30b6216dc50e8ca697db2e6c1aec03d06b92ef65de8c0897bf10cc1cb4bbd83be07ac01e81bf0eae1e9432e8c1b072e10b41f78c229767002c0e44baf833603240964bab819a45ba5d3c7a520752e7e2f581bc973707a40ef471f83da2f5c38f8c0e971307ac89d471f8072077c66f81eb037e1d5c397871f01922e7a38fc04d00d10cde2e986b507de3462123c2bd04d107b614f8c970a7e0aec0f68bd719be33e450e8ca1048e28746508cf9066e2874134433783be0db41b3827506e229aa0f6c1df007a07b440d82178eb207a40df41ed807a0afc32e81df03da2f8c5fa8bd3086617fa0f6c2bb192e14c429f8539057e19740f68217066e195c50e8b890e3e327c331812b19551c7e38f8cdd0cc604ac681471f807a17ac38f4b898b4a363250ec36906da320a19bc65d057e085c01e81df066e17fe0f5835c842f085c6b48427025635e210bc43f086604ac6ab41ed807a0aec15f865d03da06fc10b87550f0a0cdc2ff8a1d0866457c67f4a1d807a07b40df87550f0a457c68545ff807a07b41aec5eb037d0cde64b85f5053a0cdc1ae862083db077c0f581ed1735085e32b82bb192e14c42fa8539057e19742ff81df03860da46af8d8d1a0e085c2198623171204241928a1c8bff077c0e185fe97130d9c0848a288bff084c2d5435d8cba0a7419b843319c90a7e32e81df03de0d7401e85ff057e325c2fa829f0eaa20245c480c9078a2eac5de8c8b171b10cc3104b8997c62fd45e984331057198431045ff86ba17fc5e080c9078a2e322ffc5ff06b91d162fa86208bff00f40ef81ef053e1d5c82a865d0bfe2f8c068843501e517fe01e81df03de0a7c32e85ff01920f145d545ff8eae1e942fec435072d17ae8b2875686bb2f5c0ef81ef06ba0a7c0dd8039047a303c8b582bb19310d763a8871d1a4217bc0ef857303de16340e183670b3e0d7469282bd19f2337c10a8371145d0d763308cde85ff09840de42d18b6e20aa13cc07d098a0f5a0efc27907da17f42f58c4903be1554168874506ba17fc0de82ff0ea641a483985b70b6a32946198d288bff077c1008c4885ff077c1ae85fd0bd631242aa81bd0ea641a483985ef229a16dc2da85d10cae2f7c1df83bb0d4a09e4168836b06da0f7c1f582ff1a86351c02b86af03ca354c296853908d618f217fc75320d21d5c39c874f205209e41f583df0bfa17ac62481df0aaa2ecc5d380d70b6a0bfa1aecbf10bfa09e42f58c4903be155410081bd0eae1ce41ef8d4f05eb01f404a427998920b442ff8279047a0bd41ae823f17990d761298c4884f317ac62481df0aaa07042ff8c4903be155416887450ea641a41ae83b71a7241cc13c8c728bff17ac62481df0aaa0b442ff8b89175e2e7c72081e7037a0d763a9906906b92ebe0ef82d10e8a34325c4c5ff0bd631240ef855517122ebc5dbc20103792ebe62481df0aaa0b443a2875320d20edc1f1918120852e260ef82d10e8a0edc69c45ff9892077c1688745047a0bd42ff823f076e32925c3c207053d17fe168917b189117ae2f585fd989209545d745eb85a2077c62485550bfa39040f385eb037517f6624802f006a00f40ef8d3d171117ae6248035007a077c3a9906906ba0fb48a08bf086bb31240ef85551a42410c2db85b51ef1077e62481df06ba17fc01e80351a3a0fb45f6435d85a20dac1b68bb700ae07942b58c4903be36242ad81ab18da1d1469a838518ee39040f381bb0e9e1fc43a990690ba61a242e785eb0be214e429b8cef170e066c1b4835d0de20d9c669865d0572128c6af80230bf217f411d8d8d0db20af43bf82691a0e0dc454e8a7d02220b622ffcc7703be36246368c490ab6) (ReplayFast.packedGroup 6 0x14445e684e109de2d4c4e480ff07da347c36687b902e230a207fc5131afe138428884ef1392065c0bd8b1b01fe3584216842f1a3e43b46c7492b87d6347c0bf87b918522c6c6b084271ae60fbc09581a1019505fe0bf892b1a3e0fac0bfc5110a262d2c5a686e90dc235fc5e68b5302fe35342628d61210a1814363417f9afe144c2888b4b169a13944de8bcd16a6065c1f18bef02fe362c1ac8baf156124ae49583e11a9924ae289892b07de362c5f78bd1a0c600dc3d3873b04b60bd25e6c5130a22138c2768b4a96a7144c2888b5309c22da25e2cb6909ca27425e0c5130a22138c27889c89767379c0774baf84c2318a5d5c66f213614523dcc44b086a363c5c88d608b2b02b486a402d833a144c01684af096e12d45a68109025d00b628985111ae62ec42c88595078a0efc68b8d31212a0ebc1d68c8d0096006c00e85370a7206b41ee84211a8a35641f583ed070e35bc6bb8be9098a16d4016807d07ae1ee43db80150e52034406985f91842333415f8d7a974f036c2104b1b8a26144458d4b918c0a421258dc0db08352c0e1c8902495f72f7484a8bca95ab01641d749bf89c626fa50ec6a102a60c6a4fec2f70471269e02881cc8e9b09843a6477584ba1dd23efc69909ad1dd60ac903703811d8e0a484dc8e37073c80d871a8a57323c295475da0ae412a2ffc6390d91148e32a91528873034c15285bd038106be21c852303761d3c813876f035d10e615087630eea1d540dc4223a0361d420d7c2a1044614a400781ae83971d5c3d2803d02ef15841cb406f839605dc0378561007a108c63642178ac231220e5c17700de028c60780390396085c5fa41cb9982303c06780390846415a0bbc06f0146077c50e817719822f5c6078af90072033c6508439039609d40be45bd8ede1d3a0e5c1df03d6337a0bec17d0e9e06fc291851f05461d740e5417da02a1dbc0be4439814633040ef82cf19bd09361268ca087d3066c0984177943a01bc05181df033600f42b0817717a22f0406783e9179a2f4c16781eb037e1d3c80a876f0546149c2fa8601039e2f8c025805117b604c41b4836d09260ecc83e8537004608ea1f4c3e917a6077c1b5836d059e09d456a43e9819e158401e843508822f8c5f38bd303be0b3c0f581bf0e9e40543b782a30a4e073c025805117b6124c1d7417783be070c1b68af90bfe05dc6028c9d086a111c2208cc7199e332c65e8c6f19ae07ac5818cd282ef17fc2b0803d03be269c57d8177088e11142168439184e30bc60d8c1f0ac6181433b863d0d4a302461581eb049616dc85781be82ef17fc4d38afb03be0dac1b685bd086a110422581771b0a35f46ad8d6d0ac6181433b863d06aa33b46c082cf049609d45334177934e158401e8b9b037e1d3c813876f059205dc0ef81ad03860da41b5836d06ce1b141ad823d04ea1f7c1f48cef042a0b3c4fe43e98896110421a80cf03be158c1f48bf119ca18f416785f505450fa663783e91a8516f60ef8c23163630bc0f4843f183e10cc60d81df0b7a15ac2ba8c1309260eb258dc1770ac200f40ef836906ce1b141ad823d03823024615874f059e07ac2db8275204e40545d982208b7b158401e838303be06b42fd81bf0e9e1fc42de83e9182d2bee0ef81ef0ac200f40df874f202a077c2b98afb0b1a077c0e1836d19e22c0e10a82750bde281a57dc1df059e09d40e549a795f2077c0e1836b180210d42238441194e32bc6558c6f193e32cc65b8215059e07ac2f78a168bff17fc57c8c9d134e327c0ef836b06da0d9c1678ad515fa0a2454049a78ac200f44d34af984ca45aa2ffcae315f2158401e81df0bfe32f257cc1df06d60db413a8ad5059e33c256bc0d315ad2bde2b0803d03812b8e12585eb8ac200f42f54ad78c02103250ec0a30585283e8b58ca0934f08f42f5c5eb03811dce2db85d28e571e6c4144725854a1de43fb44db83e62e42126c27503bd01be0518c4500de30fa0fbc6a50ba507b62ae803b02e61e9c1cb4173819e1c92037cbc503da01bc0b98c51086a10cc5fc82c118d105ce0378173084630ec0ef82cf03860da41b5836d06ce07dc5fc84470882316462a817718de0d6c62f826515ad07de0ef81c306d20dac1b6836702e20b041ad8c6904ca10fc61b8c5503e209d4095821313f901be1268c3b03be0b3c1b4836b06ce310c16181f718a20e4406d806f134e30da037c04503be070c1b58367036a021401481f106e2283c037821283ef077c167860101a60a8c3b8878303e20dc41784173849a30ec0ef82cf06d20dac1b381f718860b0c16284db0c62314457c8b03085a0c8c62c81731345136e61d82c309b60b120fbc6a503ee0b043188ae283ef093461d81df059e31a4164855d0bf610fc30f8c5510361cac09582f303ee2e42126c65715c630ec0ef82cf049a31a422283ef18b10936632842309b6314430080d3085a0a8c62c877302e641a412682c11886267417c8c37143a14bc29f863c933b0da41b5836715ee2bec198899c849b156435286c518862c6c61b85b7049a174a58dc55922d6287411e85b10ba5136e63284230dd61b8c0ca80db0c0a107c1f78c5909b630cc61b8b1b05821b3258dc36906d60b0462186b505f22bea571c42317f210d42258447088231446348c5918aa2b8c36282c295c7181461d81df059e070c1b5836d0c7a)))) (q (q (ReplayFast.packedGroup 6 0x197c3d98c7d080e31f40ce85130dde14445ab894f08f2409466182e516220b3c67044078ae606b432f843b0aa20e1c2628d151636101c3a285f50a551ece68b8513212a0eec68740db8dde1164370867b002a00443d980db0cc2197c67549358a26323484a8d308f671ecc00847f7898a2d542568b4a8f73144c64d90951a7d036e06d87b3878235ea3a2c3d1168a139408189b8880f144c2888ba681b700dc2a98511088a0e5c3d1880901b611e45ab8b5d09c6189206dc4450aa6144c28880db0e8a108200ac459002200542038d1b0f66357407f83c11add1ece22c8015080e0ff423c80110f72346a203c01108da35bc1e383bb176a304c6994015802a00d462d40159b0e2c6c6ae85f900222ecc2a88d4900fa0e1c37085130dde14446c185b5177219ec6b784290cbe2d445ab8935080e121c3fb87b300292ee637086ef181d2ece28985730ae2272664890951a651ee609583c517691ece4e48d3288b31ecc00887b90f8a11624e4c04b0a260eba4dec3c502562eb23e2c56721191ee65c88c25183230743e287b8936b159c1cd90908f7330b42a785b504f240a440090428f6700443d98c25183226d403e842313921f0c5fd8555006a26f43ab87390f4a02641cb815f1822303422f82bd183a1ee460349c98e9e2fec4dec555006a07024dac7b30f8b094c5fd47b9898a2b5a3d9c47708b3024c1f944578cce20843fc417f8bf205fc81c43d5898a26d41cf89c88753426c33640ff88ae2c6a05ac5fb0c4500465f18d4d1b1616d41d48d1f002235fc07f8d61098a10b41ea80b51b1e17e4206800f000a0f5c82487e0816b03fc6b080111afe2f8c6a684c50752347c2168d8b07aa2b5c66a80b5057e30a21eac5b50f8a1f1c3d987a307ae000c3f040b58752347c0088d7f01fe35842168d8b0076034405a40ff802235fc6c583a91a3e144c2888391204a33546008c290076111c06780b5902a1f82008c4590022358422e8bb3185100465f18d4d016a00443dc879f08b2362c1d48d1f0ab216d41c380ff07aa30a423484751b1e17e43f8856b13790f5605a800f00061ee43d3874322ba116205ac459033a02d46148bb31ac22ee42338d7307aa04ba5dcc7b90f4e1d0c1d48d1f016a30a401d845908462ecc602847e97670ea468f803b0f721e9c3a184590846144c2888391204a34bc66a43d587aa03fa05acbe31a9a362c2da83a91a3e1ee43cf902907ae11642ac838701fe11742348d611ae6101c2028487016a34dc00380310fe22ee42b5805920811ee622c84231b160ea468f87e100762f3461484691ae511666c58be31a9a0ea468f85b501fe14441f78bef00fa00dc22c850502ae2ecc3dc8c29163605d46b08d0907fe098c81983d69767144422c850502ae0ea468f83ef17de00dc5f18d4d00fa362c28987e10f4e1d0c39d809904c634240ba8c29176603bc6b080cd083511661d48d1f07de2fbc01b8be31a9a362c2ac85b50d4a11643628d8f17a21f843d0906904b6174a5e8c44b08662f4461444598d4a0ea468f803717c6353403e8d8b0ab216d407f86e90dc2342436482631722174c6b08801100a40a43d283d707fe1f821d4c3eb08b20ea46b08c171b1e362c5f18d4d0dd21b842888d7f0d8e10bc2628b598d5e2d6222ccc171b1e0ea46b085f917c63534211845908ca11b46178d7f18521ed426280d1226d11661d48d61182e363c6c58be31a9a03fc37486e10dde14446b9867b08b211cc6bf86c7098a1abc5bc84ad16e930be1d48d6117c635346c585b508ca35fc13c83ed17dd11661d48d6101fe06746b9812f07ab121c6098d368753362c60b8d8f0aae0e2c5f18d4d0b6a0e1c07f819d0a2614448128bf919aa30a40d885fb019e30bc211845908a635fc097875b1826204c40c8d3720521fc482a83a907aa03ca617c5130a2230ae20d9085184f00642989012982f305c6b08c2388be2e4260bc567182e35cc235839b2122306e2b3846b2119305e2b380ff033a12942438d37182642e40974c138a262b525fad0510f452f365e68bf4981f19f485140b58a2603fc2438d37212a32540d68be31a9a0e1c05a4c0588a20cd46b0473781321cdc39f80f69803042458d4bf988c22c6a5fac3b51a6d0b4612782d097e314fc2104be397c60f8c5f74b5f8a22271c5ac84e516bd2f8e63180351b1609842ad8bed196a01ec2db8be30e621cec39c9027100e1d5c11085cf051e06f25f6c5110b8f023c2e383dc97c700d46c5826118f52f6e3628504976700cc0688389086a2ecc8314bd381a21c7e01d871e97a32c6c6b04bcd8a260f0c1d78059177102d638b804b075d02ce05980b50e2d2f16410866c975f144c2888b0296a7144c28883ad075e14dc00d83dc937b144c6b98487075a34da0bfd0c10c4503fe0bf83eb1a3e26f45f780ff0846362c1f08d4d07062f424dec3ef02ff144c2888d7f02fe2d8c5a989cb09d626f45b54b538a2614440bf8b63127e03fc0848c291afe108c0cb8157215a0fb41f18d8b1a3e353401d8559072e13143d38d610e86409407780cf19a905fe07f819702fe02ac856417f9afe05fc4dec0ff0dd21b8431d86c692572c0c240417f9782144c2888bc481ff144c288817f125635fc07f8b63137a2c6c6b084c5085a35341ef8d1e937b30a48488449088e363c83b8d1e81ff35fc37486e10a26) (q (ReplayFast.packedGroup 6 0xb2222cc3b7040d10f632b84c0881300642048c47089631aa204c40908462e446294409803210d462340198032108c29890850ace0fac204401988460e6c21182070a26144400c80e908460efc5d68437136a2efa204c4091b0e10dc6ae4409889210c46b540198032106a13cc43d08623562103c2070a261162103c20708de09e430e858d078e26f2103c2790c3a00bc10385550b1a108c1e383c5126a10242368015100a44ea237c2790c3a081c2c6852b002a15b423783c7126911be370846f0ade0dfc10d8a2905820dc43da452b8a561e84074865f084610d44da84088cbf09e430e8207100a00bc81a452b84f2187401782070a2614442c68391204a1ecc32f87b9172214ac21188a50029197e2898511072240943d9865f1372108c225841b210a309c20449b984f21874103802f1149197e13c861d040e144c2888391204a1ecc5e48755101217ec2aa858d002a15b407f86210cbe24d2204c513081115b613c861d0a2626e484a856d078a343a2b6c58d000e15b400a842316361e8428989b9212a271402290ec938b1ee421784331a660fc468749b98b1a00542118b1b0f4226e43dc8429137b2ee449a49b98b1a0054003856d008a09e430e89b9078a31f24dcc42321d925361d78017202520b622a8b90900b034406788050f4218443d947b58a261ed213ccc1318961634064856d04a609e43ab8739000e00cc41682f51a660f8469540ed8eae415407648058a26144406680d108421e822d8c76f03621fc415285b113f91fde36881e48f67144c3d947c7a20206fa3daccfd212a31e23d9ccc5212a31c23d0c513191242546964745886634b2392c205037d18762898ba5212a2e5a2e8c513075915be2898ce3212a31d22b6c51315f515ae04282368a57118c58d40158022001c5e1801507da304222dcc1d1606301a21dc3bb076e345a1f2cbcf17da2f82168cd51098a3592004c0d30c021c92003c00700122fea020c45b1721001e0208009000e00445f68c3907ca316c16883df188d0b462db824f00f6153c1c1803705a231ac1e08c5701fe314c21690630f3e1e9c3d087c30e7641a415f80990ba630f42758ad687cb0f94623843b0782315a239c6af0c3910ee1db83c516a604ac5d242d187061114168906b20c501060088041000d101e2fc8620808330b45a98d3b077e0eec5dd812b1aed005620383b71829004e1308249197100260038bed012609ac00882790ea641a43ab873904a600d42aa83e1001231ec65c40098a2217bc82185d115922b0c2db84e31961001e0088013002a001c01a825304f21d5c39c800905ea3542004c0110356155401a825304f200243a8871d040217bc21d852b008235542cf865f17723512004c7570f4a1174239847508d200246898d23087716d403e845d0ad6108c23984750ad909e601a855504a62eda004c3c104f1001e00980150ade004401b845d18ce001c1f58d14800f0fac2a780370012000c00385131a2610ec2da85ef04b6410c40090290fe20f5c2fc84050802349c23a8b4e8d5b1984552456f8ade319a354c76f054115be0088c4f0b6a153c12d9043100a1ce417a456d870e1d3c3ab87a5072e3454693843b0bf21fc22b5c5110eae1d4c39c90690132174c0ab86a50a09010623a801108ba35043ab87a50ad62ea4020856d21da344a2b6c38920c6109c0958d448ad70fac1e28d1283f715cc02681fb0399141e0ba851108ea2f6a23cc2cf18f9117622e8b1a88b330d484a8c4a84f3345c6bd8bdf1ab10056009801507d630441db8010802b004c0088c1518262e3c1f583c51821004e0088459002a309460c8013182209e460a840798260f145c74279876e3042087c27916ad004e61880110026043c610427996ba13944e2410f878e0eec5c78c131829004e2a880db183a17e4217810f182a15c4009410f8a260eb42b58013802616d461640db8a2614442298c2a80330064809401588b2005406d840708f209e45fc80110dc21bbc33d810f17f2141c26283c707762eb46098d2c8a0f144c2888b7309562d9a087c5070a222e146bd8d59098a2534354810e88f3005422c80db080e2fe400884790ada15bc2a8865f1ab217e421180110b22004c354c5b51aed15be28985111af635ac26284b7095e2d8a2b6c5130a2215b46bd8d6b084a1fda2b6c0110dd21b84288865f1ab210bc26286c716b235da23cc6570a2611b426044078022101c13c8d44880f0f1c1dd8ba9182634aa13cc46d1771036e00a84590022036c07f84070706154c01b847904f235046aa842d0bf20e5c3cf852b0fe206ac627452b8a2615cc2b88c85212a34aa13cc0110aa609e41e2852a84f300dc216827920920e5a295c01101fe2eb460983b71a5911e600a845901b6101c00880ff137a005422c80db080e00dc0088553085a0e5c23c8c6b0a5604ac5df452b8f4e1d6401b8b8688f314a422c801501b6101c21680370022154c1cb87a3101204ac3108661078a2e72203c0111a26349c203866119c1004e262838704f21ed43db87c70e52004c206443b8a2615cc2b8840998fa4254687410f885e13142fc8551070e09e43da87b710121f1c394861d081210342b6856f0ae21aa4356810f21cd101e69380ff1a2a10bc26286e10dde19f4288810916ad036e00a845900221b84377867b01b6344c6938d170876) (ReplayFast.packedGroup 6 0x1b243558aa717a20a441b883730b4629e45698733159a30ee25b83a987521472399c6430c8a2b04545812303a20b8a355c5630a5e14b435a86b11dfa3ad480c837107de0f847078ee5006e1aac0f3873305e91aae297852d13d60bd40f8828f0e62179c749902704f62d3c75145ff98561b7c1be86e71d620dc435585ff154d1aae75883710be21b7c1be852f0a5a1aac35a86b11df23c041f583ef07c23b447058ee3006e30dc10d8215010e3b6c3198aa5187609cc2f34c3b98c231742eb8a6b03a229f432287f910420ed43334c3793d60bd40f8828f0e623a3c8138b65169e3a7a615c6df06fa1b9c3768ec31d4a158c3648c2b17a22a9c2d1829115a629e41748a8b186b07444214c2b8aca3adc2b18ec70a6230ac3578ec107de14bc29685e7185f02f486a4c2b9d8e1abc76085c90dbe1bb416583ef07c2380c75d85ad006e01f417a867f0e621cec23490290f4e0f5c5ae84c30866423c75e4c298a5e14b406580bd0bcd309e3af851498470ee476f4bc58c8a19b204dc6451789025e04d8003012d2b8653186af15c1305e02c9078981f0a5c2e5829506fa28ca5e8c9fb05320df45534ae187de3b023b5c0ab01951cce399876b0bce09cc14d416d8d5a14cc29786e70dbe3b145e886c906fa3bfc759837102da168c570824104ae3a84042823704f6036610982cb058a03640394ae19d663c0c5538aa50d660b2c33186191df63bd42348a9a82db1ab47628bd11d660dc436f837d0dce1b240b682411d422d9474881f115c228ba0b6ceb31e060dc436f837d0dce1b2437986ed15462a9c4f586b305960b14104828f03e23bec6d58a6b1d22210415382db151a0cac4be816d1e392f462b18efe979302f413f4ae184ae1b7c14a80ab17a120ae3f4880d0be51ab6356882b04b22b842b38eb704ae0f140648da095c31ab4415824504b217bc2c6852f0dbe1bb433e82571d8e3a9474b80850cc2082c11b8a6104f60852415c5ef0dbe0df42c68aa315c2303c7528c170436085402b852d0dce1b7c31c882b15a22f240f2833104f644f44c44c178dbe303c752858d0dce1bcc4fb81f5165a3a1c420882b8a5e1b7c31c8bc9054e20aa607c58d041627dc606c07504352b862f786df06fa2a8c2c686e70dda1b2433e8ad1159e2b841b886b11d692b8676386611d491ab63568ae10ace3b4c12b83c5019236aa570c6ad0dbe0df42c686ed0cfa3b147598f030482082c1b886611d4228c459e821504f60a5c1458ae0980b298414b8a308d5b1b7c1be858d1d8a3acc105837113d6086c0438edd0d5a159c600c3b71da51ab6759858d0dbe1bb4781867d0d592fbe13d85e6979f2f3c4fb4be393d627ec19289e897c325e4148897c97b7064c06549cb877e3b7212bc9cb04b2095c70649cb9c06096c76241fb83f6272c6e98051010e3e3a5b2c52f0a5a2d925e8c29706fa28cc1998968979f165c4fc4bcd93f6258419889ea82e705cc3d34bc995a22a5c192837d15452eee3588ad096cb09ec0f0801b046d20ae3738317063209ec04582368ecf1b9c36f85fe80130e2400444398c0210e23aec0350eb90e1e1c3876685030a045b242b78a8a0ada2a8c55110552016270880488e7155c23945fd807617f23bac0350ee9229601c88a4958f2c945634413834e104a5dcc4ad1b2d21067208840937b069c4de482d89ca20b217fc03505fd2ede01c81be853f10c414f474d83561d325d9c037072d2ea62ac80d6974f12fc7c24b97869a42f25c3c34321a12e1627f909c96af13a482c48318a1220c25a7c24f16ad2c461088b4e823f047c588442b884610aa182c32b06092d9e0d390f696bb0e0c831479d8e1a1e72231c4631ff9228e4518289051a21aa451c87b050e228a0bfc43702fd2d6659681fd041636a25abc07b0b6e08825a9d0e304651c962a9803d0e492d4632a9128969f158c33b8f94969715e42bd86f6968b021404086d09637146c89583fa8b031c3c34c86830cfe1bdc2b19074882f14ec29985a4875f01841d7411d832205ea00ec01d023a105a090c5810761017637a86ed0a260484250805d03452c460eb82e295f7019c1048b2c93fb11142258e80939715cc0e64217842e06ec650824b1a4127160ef81ef03d633ba4dec4e50a3111be256846e869f0d3c82349b9810a08e24dac6df0dce1b1a49ac8230f1a144488f4443a1be01d4052809d152510ae21584430882349c5c88d14905b04fc3da4805894e207488785168f73069c0b247b5834e059a3d9c1a521f502ce0598731012911be382915082ff00e40bf43d59aaa2fb465d42078bf60a8a00cc207032e163400c87b318461ed42378be91ab2001c07483eb02f616340038d6f02b6144c28883df07aa35123dac3ed0f650a7e068829e8f67006421d82068f431f0c205456f890e4492295c0d1019e332222cc5130a221814210440981a2452200cc4590ade081c2958c470aaa102400c8039105a3454068913a8813163400a812b081115be23585670b1a15bc32fd08d002915be23580e9136914ae22c856f0a55187623589b48adf08141078c4722422e4a2b6cbc702b6316a295c201188111be1dd8206887b13ac4e54409877e2e8200cc207076e108c2378b91081200e42aa80190a2634542158d1719c208140df843d229a348a237c01901d2144c28884591a4e10dc68a8391204a))) (q (q (ReplayFast.packedGroup 6 0x1ecc2098a97031204dc18c831b014e0a745b282d301822a1a09cc0d913ee1b7c1bf89eb0e16024c4fa81a902720f3c4b086ad03f61f9440187b313d20d043b343cf94d602f4299852d0dea1bcc04e80a502861d9c0b7834703460eae60290e2827327b44fa89eb03521c2c4368093035614cc2a686e70bae27ec0558961179a13c45b38adf0fc61f9401c87bb100606f441684130e9e27cc0c58137027204ec58d83f90e2e0f3c02583ab09ba27c420a816b81421fe20b4c169030605aa356c6e70dbe137c27786ac83f7146c0fd84ef0c6e27ba4dac6e70dbe0bdc3d988bb06b507ee28d8b6709be26d44fd41d98bde07ea0a1c6f50de6403c89f81a321c6050c0ec8028990b0954803825316ca384263bc251165b09541298e2295bf13c45b3900b02d51f56031812081b3036403a8ade84fb091474a4073829601ca06ccadf04fa036436f8c7706fe1bd437986df0dda0ecc05e87d50ac61efc5b2827f0b5a068c094867e8fab1b7c3768ac7165a021c3ea85670cfa400c3308afa98f30bac5804a17945e0ba450b4c7781922b7a639c20b03e23a3a630c27f20552b7e56f8c28965b2c8c7594adf8dbe0dfc13e852f0a5a2cb4109821b0aca17dc630856b15bd318629685f70aca09ec56f4c0580be078a596c27d076602f406c85330dea1bcc5968565180a14b45b285f715bf2b7c63083b918e5313610481f11b352cb613e83b3017a036429986f50de62cb4602c27f0346029c6264c019dfe30046d54afb980a0a4c14a8b3c8f7f1efc57d4c6198c23b4a639ce9b048a3b72638cc731da51f566388ac7076e1f54639c25b1c0931c67038c6384b63b72630c2451d3130de27c86c687670ecc14b828b052a280218ec15306390ece1d98a2f0512281a611c06303c1303e6cd81f51b5130061e28ed297a3369c0f98e8a96b33bd41228e9c965b14b45b285f70be32b7c2f882451d3e0efc74d4afb9d42090c7064adf9b5627f61228d9c8f7f096c1228dfe8e570de4395866c893337b47ff8dd684ff064c630827e818303040cc912e81831bd437986ed034644b4172406196720a24576405d80ba030403043b385260a1c56f40618dea1bcc1d9902100360182060c6f50de61264090801b01821efa3ecce6d13fa3a1213ec0d904fa1f6403a89f70fb21b7c57d8acf181e2b3c4fb85ad0b3a3ac257dc5310dbe1bb459685630aca19fc5558c17097a12fc57d8abc965b1b7c37686330cf91f6629686df0dda2cb410d82130b46159456787d917a20ba454390d3022e0aec09647d98bee1f62596c9f70dbe2d645678c0f0b5a2cb25acc6df0dda272c2b185650cfe2aac298852d097a12fc55e83ad15f72ad41cf8ec918e23b7a4e5cafb16b122ee26f86c68ff3029c01447d99d4e318c6cf47d59dfe300476e406180c21efe871906d04fd017609083ad0036030402e90e3061609fa3b0c76103991dfe3b28b5c87ef0fdc3bf8da3076a36923bfc3bd07863b22356d09d13dd198e0d486ac8bef018c1d845f19dfe272c6d5427d8dbe0dfc13e4599857a0b8213ec59900ea09f21c3d0f90f7909f62cc8c0d18e61594297852d18ee09f42f34301863e2a8455390d50a2a0d045cb80930fca2a34401813d0f6909f62f88c37042615942b1858d0dea09f40e8827b03a641e4180838707ee198c80c8577984636b21fbcda71d9a0ee476c43878a66435463c84c1014e02840848a928603084c0e18c37154a2ab4544835f21aa0c0409a869702122afc55b839f09523b62180caad0a1e22ec299854d0dea175c2528c79157e191c088839f09223a6c76f87d50fb21f4c3df85770efe1fe41fb82d90bee0c041c34c798f12424c04180a701f600a263bcc771da531ce03a85651d4e084c6cf8c7318e929de53b8aa498ef084c6d583b91dba018c83c4c758a5e14b42f34c7383a641e4631c3b91d5129de1488a76986f1b7c37686330b4619f22ccca6b18c60a6406c8c730bfe166429986e70de61b7c37685ad1d623bfc175820903e231646d48e8f022e434c154914b025603243c68f1d1c8e382c0468033186e3b8a631c9eb01b231cc2ff86e70dbe1bb42d685971d623bfc1748c5921a60af42b48f0118c60fac3634c738a6214b436f86ed0c6619fc33e8565097e12f41d68c6f1dbe3b2463889ef05322a6a638c44b0866390c83f8ed698df317414c8a99073e2a7262ecc5d13d931b60ec82e298d34174632d0eb0a39318e4fd86af218d20a640f88290ef61e6c16b818506f13186185808b21c531761cf89f098b329f414c89e698a306a461d4c4d83324034042827e98930e7c2484a6b94d60a4414c89e494d727ac1478a6a985706a425b86ac981f0bb45e8c37f15452eee2ce89f695c3066406547b1877e0f147d047339cee1ec43ce46ad8e1a43fc3ce46ab87de1b1a2ffcaa5053227e21b9c693203905b627f86c681b314cc29786e70dbe1ab40b6837304b2091412b8ec31d4a3a5c2b180850d9208dc13d85ff01b209641228e970a5e095c042823704f63a240f885631d8e1b9c36f86c915c117fe60780c904250dce36f86ad02da0df43738373154617fc1b88eb10ac61b245dd8eb48bff1b7c3738ec30ac61b247638ad10bfe27dc2d18acf0c322ad408482ca8bff3a9436f837d15461bb410482ed1b422b3c8b382ca86e71b7c1be86e70dda17c461585ff0ac6) (ReplayFast.packedGroup 6 0x61c41387c120f5048e8a3841105322a8425b87090b360b9405e86f50de604643c4812318b20bac3228bc51876207c0c281a70ef625f416b913f028a070c871401b8036148c30890d28823451c172800b0bca16a436f86ed13d627d44f681a9082217fc4f884ab0d5a1f9c3e990d718b2181678886070cf917fe36f86ed023212f433d8605093d10464fa914713d606a438589ed05ca002c2f285a90da6175c2ff8a97096e1ab43f387e30fa620843dd87d518b2045c00d8a730822317439a89f094e7048c2608ac28fab0ba45e242e5a28e1b4c2f185e5001629cc2a58299114d0ad6314867c8247048c00d85230c2240fa00dc5e30bca1bb43ea83b117920b9400d82b504710b5632381110dce1bb43e9877d05a92c8608b813295a30aac8694ac393f227c462e8a97095e3f1a55dcab5159612ac55f4ab5896e12bc55d4ab1957612c45584aa99db60ee47684a6b94d62aa2208c5230722104483a4a978b2e2eea369c1b503662f2216ac48f05aa0ff414e86128cdf1044833466b8cde1b4c3354a7390d621bc83a47e985d62f1228bc7e90a2d204625881a709de2042535c39f157520c64188b58934f02dc3cac1110f2921b68898b768f2b0e7c3238794906308fc12a8f3e905b08040f48db2841b08340f981ff1d1d20ae11f8dba846b08d43dfd0070f7d20468538516901f0444247480d8dbe1bb433e451ba152146a3fcd00b0a311fa680587b480bb1f5402e479785720b22121c2431c0208fc709424384a6090c74a4795a1ca0fea39ac3fb0c86063462445f389e20cc439941cd8e06165c25785f3039a4172193c1a7064e4222356c7090a3918de38485148c5b3ccc11f8ed0879f165c1e745f7831a0fea24cd0710931029605283b314d62a8c1468a748b9b0f141df8ec88b93173403443cf896e0f3a2c0c03d072d0f3e384882b0a390eae07081a2801714d40058075185214d4005821318ea074c06285350a661bd437980a1014e00a406a85350a662a4a1d1caa1052229ca1bcc1530296107a169c12305c507ee01e81be83b32ef43a741cd8f2a20420b7cf431e6a0edc79c41439bee3ee41dc8fd281b315d44d3400b81b2002a09dc77b05ad0366297852d02c2179a04ec75f0f82145428e84df030e427a043c1a50662203a005c09d01b2002c0f48c8501b2002c0ff8201013a021c551828d14ea02f456480cb0e1a06a4555806b024204ec0a18abc810f07fc1008299010e29ac54c80bd15421c242eb806b024204ec6378a9d095641743d487ad0f761fa41fd81870a39021e3938a6a8017027406c80a5017a002c12a89f713da17bc065806713ea27ac0d48709010e04ec4f88143895631a209dc5330a621bd437986ed023224d425084a30976037c20f41398a0242b2052c3b314d627da005c09d01b202f4005900704a631dc5b2827f014a1c9c51e86f5010e38c41cf878914a1029663b900716ca094c05e82970196289c13f80bd0dea021c718839f0f1228aa005c13b013a03644fb89eb001602944b081a50e4e02f42a686f50de6021c4fa813916ca09fc0d1878913e2317425581291f9104e64f689eb0e161b9c37986df0bae38545e48f39006a210463781bd16a21d5c25287390a3a02543f1807900fa440a052c727017a153437a8157012e38540438b651c6209fc3c48c6e801727dc05e82730a9a04e40b78035037a1d3c3ab90150e72025400580cb028602940ec81cd1f3a15d460b8f8e827327b4139854d02ae025c6148139010e2d947188e11074615d40e6818ba02a2e5209dc0bd013a03642a686e70de61b7c10e823f179227dc065884102762584060816f063e1b9c36f86f3108227ac38580bd0a661bd43ea8e3118de048c5a889f5094a29ec49a89f282df388c0a1c7671799030601a80c118f504ee05e85330a9a1bd43798157010e025c7188c6f0246202c0d141398dce44f4711876717c5025e01a809701831cd40de409da28e0272052cf2f16ca3c3a04ec0d9013a0ecc05580a5047e095405e85330dea1bcc05080a70182070c63040c1819214b41f680c11b6a017478a83b91e3103062968b650bee36ec79a83b91e71029611f825504a23cbc5b28f0f03d2029452d897307de1b9c36f86cd1f3613c453140a5852e28b44b483ef0dce1b7c3668f9b09e228ca04ec6df06fe036409c820103fa024c29985310dea1b9c37986df0dda02945518ac9051a06a43868a7501820f3c18f809d0f3a26243cc862d0ebe1d2473b882d094a2b0c2c08b85159e12cc55a40c1954607a40fe8ad101820c7c3ce87990ebe02ac0fd40a584020a645358aa105a60c7c09d8379013b02f4299852d0dea1bcc04e80a502de0d1c0d18143075504ee18f8a990e12024c2a685d7154e02ac4be81a716ce2b7c3f187e50fd200e43dd8803101a070441684130be61d3c0c5813b0b9240a488a42d3853207fc10081fd05a62a9c055897d09e20fbc0648dc88c5b1b9c36f84df09de1b1c31b8ab4879f1b9c36f86c90d9a185431b862d09be2ad456784b3164220c21bcc97d034e29ac38480bd012614cc37a86e70de61b7c05080a7170a2a6c277851b0fca403440181a3026e1ed2169c7090dce1b7c36486cd0c2a18dc31684df153617fc2598baa83f72d9c4c440c1851a29d438681a915a2024c29986e70156262419884f106f21e5c3cc877d0e92)) (q (ReplayFast.packedGroup 6 0x1d1e2778732874740341d180288793002c1e4473584aa3cba365c2d708fd196e577881115d10c9e278865b0d961e3c12d8749064d1b2e199865b20122dda1b9c50906e626f231bc4e5027e063a209c4f10ff2104a313c2451d2d12365918b1e87f7256c14a8892816302c448b8293112102c614a829710f9006e24680b1003629d45b780a515920fec55e8b6f1546175c0d484ab0e1a2aac302c39f0c0a1472309c5790b51181689590da803f007c1d8448da28e006c005848c8b6701d4590455781f604144b5448d814a0f2603a841104350e8e07d812c860306cc109416383fe36c20a2c5390a7e179a058c6df0dda02c40b184bf028908660f2821282c702c400d9147014a01d40b18103025a06643b5416b83ca08620b1d147003629dc1d180b10e12029403a86e70dbe2f840b58163021218ec0968613021a0c7c1a0848d11761d1a0b5c01b228e0e8c0d380b10e12142405280750bae155c2788109026a04b425284bb022e14642d987350fce1f8c2cb83cf0c860d8c41087f50d4e2c720b1c01b228e12dc1d140b18792058c31886050036451c05281630dbe0f241d1816b0c620fec2d984a90d4a1c243738be109de42643f187e50f76200c36480b106820c0486a848d012626d2058c0b120f61b2a0b1c01b228e029403a816317c2040416cc135025a04642604163a28e006c53b83c90d4a0e8c16c80a502d612cc38480750016069c27790990fca200c0b184110431058e37a86e70de61b7c84181e500b6045486a81a3025a024c09b80e902c50b6600d9147014a01d4376811721a604b415f82bb05b10f2600d914702d60e8c05280750dda155c27683c907f616cc25486370fce1f8c3e9878b0eda2f84313873521ae1b2a3b6c3a309da12a431b87e30f761b2c3b580b120f50f2600d914702d6155c27687090a12029403a85d714ee12cc1e48be1020218dc09690930fc604643b685b3091a190c6e543c98036451c05280750c3212cc27687090a121bd437386f30dbe175c37690990fce1f8c3f288210f16205c1e486270e6a0d8c32282e9107a17fc3fa858d091a1a3410c8a9f210607940a98ffa8c4f045c31346cb8d962a623bdc5410bcd1db6373833f227a19bc0bc46278c4e0b8239aca67052229f2365c29114d919ee0d981b705bd19be2e0856a8c4f0a7415383050919184e37386df09fe1b2a302c6e70dbe0d5c36445ff9b961a3c195882f0d75174e2cb866c8b6729c41488a9c8b4f15e42d34557954e0a4453c448d951a0a4453444118af216921e4c7090c3213b414d866b0daa17bc35b42d98dbe1b9c00d82d905221b2455342d98dbe1b9c3648a78831b0a444bc416b94de0a4454d41458c6a19fa00dc01b028a05ac45c88b7031905ae0a2801b001622dc45c90750dbe1bb456782d9157a0dfc61a8aa3150e2b240d4816a85b302f40058145116e22e483a801b0bca1bd437690d500ea1e2404185a5003a086405381d300510b5625f867e82d71c3417484ad0a3a05ac3f342ab897619ba14dc6fb0c3219a20b5c82105aa18548a841458036002c8a38145116622d4550816b031b02f42f286f50de6435403a83fb075a0284053900d025a035401481d300c905ae2f285e302461bb4565816b094a12d455a866f156505ae2f285a5159602f438588b511661bd437986ed21aa30d403a8219150a1dac0e181d30936191417489870142029c4148323201a00a48838a94828b006c2f185e500161b7c37686d3028a129425884b7095605ac1fd8ab1115e104483a416b956e061c3378abe828b451c00d800b02d601d4376829b031a06a435687e70efa1f4c36980bd0bc6179437383fb028a151431482ab0c8e044424790d507fa0b6430942ab8ed606a437386df1306435404980a107de029c80686c7025a2b04074833115bd05160a2854b21ae22ba0c6c0750bca1bb41fd83ad0bc61b4c2ab81a90d5a1f8c3dd87e70fa61eac05e86df0ed618a415a867f0b1a0aac53f897b1506435425f907b073e2a040c6848d07920fbc27784331fa10aae0e882aa853702f454c8c3500ea0fec53e876b153a25f486b81a70f9e1f8c356416b8da602f4384801b0bc6179400586f50dce1bcc37685a5053606a435687e70fa620842d9849b155a22fc0c3807521aa435c10c8abf03a600740b545b38b4a1b4c05e85570a8a30d454490d500ea165c05080a7201a068c10c81d30052007406f80e11506184c30a8b1c8aaf152c61a889e8937165c3ea429b817a1c242848273228e006c0f385d70dda0a6c552876d0b2e201c86a8c3514fa0d8c32280ab12fa069c35683cf0fce1f8c41087f50cce16cc35385570ba51046313867e87f7046403a84bd02650b6614e82af05b226e40e18bc885570aac16f42b58dbe1bb415a42e587220e3424d42d7836e0e44308854a830f22f445f854a828b22a4455854a824722cc45a854a8037048c8a3800b15462b2436988b920ea2aac2f285a90dbe175c376870d0352006c55e84ab073e14743f387e30fa61eec86b83fb150e063462486430c0a2b3a00dc1a90e1a1b4c45c907513ee17942d486ed023217fc5678a9705da30ec322801b150d048e172800b0bca16a48a386df0dda104414c8123056a2a92091d14708220a6454c8aa10b36002c2f285a902460eb454e8c6f028a07f476d41458c8612dc3848c3b0cda) (ReplayFast.packedGroup 6 0x31263e48818986b092c57b4c2f840a2eda151c60105450d6628183588d5301ac09944a1897a12820d7c1eb059e06e40d7874f0a521aa22c4c0630b1130ae7fd81e49553389c71683b71c71173661585cd155116262c483b0985736a46d183b71b490c361869134985337046df83b51b79308e1cf8b4293770e7c4dd46098c1a182437b4c0f885e3b2a5f7c4331dd12f8e2bf81e297c340241834bcd8df61a3c87790090d752ef634684e70d6d18be25f862e977733ac67481a289fb1c3c31884fc9773193461a4bab812601ba250c64b09412e56023915a916722cc7b74b8582062b7e08e81308fb32b7c85887d896ef07a40fe8f0a830304040c04b6d871e0e2c1f940ed807203b40df4b65836614f429a911c81cf15142a380e700512b7e56f8fba803f14f400f4b598c8612bc6244b4b890611ec31584208c0f0b0c30382b8967f139c30c8f1686b30d643674b3b8c620d54367401980320042204c56101ef10d420440f181ee00140784b3983fe0bfa59bc96312e60a444b44967864a259a568c96914660cac50d4a4590e629342718a4495071c2437f8b3e92df295c52f84eb12e121ce277896e8d572a0c43942438d56260c1214a9994120a44518417f8abe05fa45ec4e11771170611488bc8b0717042c14a718ac22a62395c7030e551d9e2f090da85ff156c17f45798ca22b42169c65505a502ce2c48c2280f301e4059424394e215e412187670b512c9631d848096472c8c10281f91d152c8e77981eb1e3d2c7e78981eb1d992c560fc82051d192c067848f8103de3aba57fc35513652bee064827095df25044a583ff12652ba63868a30888320cc7268441084e39ea56fcfef086a3a1245ec14f11792b0e146829915cd2afe1748a1095572aac17382ed16292a0e541828d05322bb255ec90506462192439c87314592ad689385568b07160c5f74ab195c204b2556c9eb13f20ba44f34aab96760bac57f4aa7945a28541748a5c954706a40d38968953f11142168de892df13844b74a49940628a41488a48953b0a3c14c88ca94fb395473084331cb120b617682eb14f90836106882d181d21f6449887705d221f254cc5590aa63bfa54ac5550ab615847dc4a8d951a112c21a8f76951b3d8c21b8f58950f17e431146ab950e090c37386df0d5616b2543c0ad14e329c400e47678ece002a28bc1a70a2d2a0e59c828f15b921ce52d82911409201e4038873122e0a3c466487385320a3446f4807912221cc148887c8efb442c26045578efa12bc25b8a4e8a872b84099427b84f6201a256d00d026510460db84ac848701d42088c2f0822090c2a18ae1025a155c86a441180ea1b9c36f86ab07de1042355c6310d5522d670283b91c0d184630888b494ff01ec124917694ef156c0df46398ab23ef20b6c63b02d915a631c856888231b9c36f86c70822086a53ac0df083529ce73c84331cd529c636f86ed14db18c433e40c184920302245c6430915027e113809f04d5294e112834504d126d6112833d04d126ce056827090db21b4165409183220664048900c935b43bc3c7875f16cd12ce30c84b309da25fa4c1c35504e122fe02881ce917b0cf418d48bb89c626b2379c1a90a3912b6379802887531c1432184ad075122d6072841e9167373c1dc8f6291530404096486d867a1e5a41ec35302020b2a353c7f50d4e199a415c64505d21b2a3b3c3550ecd1fe63838c508deb13c443646f38dea1bcc06e83aa856f08a40484073829e01ca10ac2b70bce160c10a47c198ca0f323bdc03d007239a22a1c53d0a86179a395c7050e0e2ce2365c7070e55019605d8064823f047c59445f79f5a37ac1dc8fc48823158c20845d78152032a2d3c9b309ca2cda248c6070d950fee0da826a87930f241fd8956879312dc1e443fb895625121e4c4af127d0b5e0d38ade856f1bd437386f30dbe2d2c208852f0bcd0a5609b883e848714ec3bd40818b2e37c47e683b91f6901760418081034500761e4801b00ba0dbc14a87f915f6002c369801b06de02c483a8707052e0a4c51e80bd0bc617942eb80c9003a29442578a5b035214743f387e30fa61eec155401d816201ac09086f50dda04643c4801d09461e3416b808b0486434c50b42ab8c860e7c2fb8490852b006c02e836f07921fe457d800b0da6006c1b780b120ea0a4c14b86ed017a032c369836f14b61dac4b980a701420cb48068c2b142e31b415b427f8b3a28ba0b7c82b1b55017600583c90f82169c00d829500ba1fe405e86d3228e2bec0588a27145a165c0b780c9164905be03386f50bae0f3c0e681a7145625a4405878880bb002c1e487c10b4e006c14a86f50de61b7c3fc85e5017a1b4c065876b07da0fbc05380a102de0aac57d83fb00b905be2f2801b0dea1bcc36f8a2d111a01761be900d00ba068c0b7827b04fd0aae36986df00160f242d3801b107a0dfc14a85d70dda02c44b490750b2e069c15583cf145209542778ef8907b179436f800b0792169c00d83ad06fe0a545138a2b0b2e0e7c76d82551fa5201e2e082368f830f2400d800b0f821fe43699147016241d437683c900362bec517800b0b4e1b9c37986df0b3a2b44580884105d63c2c0f48eb08ff30f2436f837f01491f0600583c90b4e1b7c1bf89cb145d1df652e84ab14a517c604581a282df17c411f825502dd1db625b84ab16d9))))) (q (q (q (ReplayFast.packedGroup 6 0x28c6b680d71a0603d460f82bf18aa2eec6bc81eb0d66157c40d8759048a06ea07acc550132332c32e8d57014635b421880d71a06057406881df0336067c0ca803901ea1cfc3aa8bbb03d6091459340d7832a0264665865d014635b46ab81df0336067c15e82bb18aa35e460f8bbb0abe10bc06881eb2291028e05183eb0389026662a81c704c6026406b80a3038a0fc413740d781ae06bc01a8be6835f071c681809919560be413181df03361bac0cf86e3032a1b345dd80af1339035e0e38d03013232ac17c8263047a077c0cd819f032a06bc5dd409984c608f40e38d03014607140ef836906da2ff46a18099006a2f9c6ba855b03d206ec3a9906907e235b435a80d681330db41b48bfd1a8635d42da8263047a071c681855b0f2607046b687570ea61ce483480990ffe35e204cc55b014607141f88be700fa0bfc04c8c1e84c7071c68180a3038a0da41b6824504c632ac5fe916b1aea350c5f380350f260fac6b64263838e340c12281df06d20db417c827514d1091612f8d74838f028c0e281df0336067c0ca8c5507d20b045dd82cf1aea09140e3826104962f9c57c8caa848b31540ef81950336067c1f48bbb03d60b3c1608d790abe028c0e2823d03761d3c80a876f040e003406981cf1aae15cc2308d71200a04ca0e3c6f10dc619fc1b58a890cca042480f40a39aea0e4c0e38d79048a332c32e80a3057e31546ab8c1f04c210d42f5424598aa098c813874f048a30d4655426398aa0914655824b0ab200f40e0875320d2098c049839300de071c6bc877304960b0468182f90d6a10e48308d6d1aae350c266846284c709146558be718aa093c01b855903be43f48138275169d0916122803d18a909161228d0306da0da45fe8d43038e35e42ac82a105622f9c62a809980fa098c2da904b217e1d3c3ab90290e720f5c04c84c30656118c21c8d5685630914681836d06d22ff46a1916b18aa08f43c983ef1ad90a861228d0306da0da45fe8d430726307c0678bab17ce098c03e8159056109161b6836917fa071c6bc839315f20a8412286c507e50a861b6836917fa350c57c8be70542307c0ab868504c23152342c0cf00fa00dc158cb410131091657c8be706da0da45fe8d4303be066c0cf819506ce0d6c11e8c55177607ac12242a1838e0b046bc41c786d20db462a803d038e340c1508cab17fa2be46a18be700fa412c13091748543315401e8ae30866355c32e8ccb0ab2077c2db824b03821d3c813876f0542081c00782b08543077c0cd819f032a0b3c5dd41c798aa00f457184331aae197466585fb0c2a15641c181df035a1bac1b486e306da0c7c358825f0d0a1b243a787530ede41a45d48d43186632ac2db82f905421fc40e38ad8933b0b3c4ce4ae395c632ac5da8be716ba1e9c3ac904b18a92ed68b5823d0bd63152571cae318a92e0e88690d6967314e429885aa8c17182c15c4a8d8bf203448b44a7d8ac22eca26dc4db03bd299e0c88318941f1c4c1be49c986720dea2f8c0bd17921b440d185e51809022611980890be10a862fd82f90541269e5468a7c8f2b184429142a381a60a8a3b0c5d90f291cc62d085a30a95149663082c48a3f109c21f8e34875700d487881c0866f3d6c7b984351cb5093628f8f9e844314dc29785a482370dac08d83ab042f193417041c9a21205e20e2c3371a4231142ad81c5039209a4292806f0146330465085b7049a08f40ef8cdf059e085c3a782c1204e1dbc6928221001e081a292c1c9038a024c13541c983920cde0ef81e918890bfe0198159013107260e48bd706da0da45fe8d11038a08f46908c45048b0bfc01a8b828393077c0e28c4503d22be467c823d1a42156c0dd875320d20db41b48bfd1a2216d419b41c59a42071412d8245141e2f5a0e2c1c50392337c0ef819f06d60db453382cf1982028c04990d48393067c126916b21a907161b68367014905f60be874f001a40540e441858bc2269a09dc4b70e0a167417581c5178a30ec40f8185027514863188c58818319dc260404d98b6013406083ed1a3503fe289857c818303046378bb481830324026cbeb009a2ed40608d1b01fe1d842f540c1818214942b281e70b5215fc0f48c908183148468d80c107be3522060c9c901822faa290c04d176a2fac01a87610ac206f43ab87a5072e03fe377842301fe361c5c88d5d086a109c0038d6f182e076633b877c81ff10fc22584331ade309407f8d5c809b01346a483df167101360268d870abe2fac0ff80c180fa00d43b09172809b2fac01a8761035607fc0ec8d33070a0efc00885630182352403e8c6f1a36025402687310e2e148485c8c2481832fb465880c11393156c6c141d983fe013401a87610a26425464889c91a922fb4658827503b12ce66378d1a939301f401a8761012a1ce43ab8b391b050136289804d009e2722637c513078a0ee4008857d1a651f1e2af87c7150d1d8612a8d828a43034406785208a4b0804008452199a22ebc6ae451f9f9610cc7df440d8bf210320ecc07b03b2148428f8761044107660de81d90e9e1494813822083b307640de4c6d89e2069c4bf47dd89ce20723e8c7dd0fa131a61608130939f069c4e7457d8afa0eb20a6c151029931962be8c7e98c314d42a3863c829b05340144c598e1e19fa0a9c15321b1314627c84d68d67157c21786b3150d) (q (ReplayFast.packedGroup 6 0xfdc01e85610722179c1dc8de51b8e07f40df87570f4a18dc15f8bdf1bdd18de01e85610bce0ee46e381fd037e1d5c3d283911bca0e2c6cc9081072d179e166838d0716008429d83911bbe3efc1fb81ff098e07947b3843906e23e3420482bb1ce1131e1c6838b093214cc29d84b9842616a216ec2a705be0b743728a66806300c401e8da682c72f440f4816289131764493443787160e3c1c88fa308663f621fcc575117d0f461c583911c9a3ecc1e7ce7f086a3faa1a3c8f70a46251a0c7c36306ca231209fd145021b10e4299854107020e2c29d838d072221244668365086e246c4898509147e0d1c42d81a7097208f43dc848912de04fc056890b1222245c2f384e50e121ab458d8605031e02743f183a1121e04343dd8513093a128c1fc863f0dca1bc432583d10ff640bc48c8691098e0f3c2cb8fa90ab21c8a25cc8a7087223341458916868f10dc5d5891a827f10dc48d896f122204dc09f814110b623e4281834714b111062528440886f12e4489843710b6137c2718a448973244c37f8509097210e4466836507160e4431b89170bb61ee44858a3f0a2a02743f187fb0f76298483d8a268c6f10dc055885a886f10dc48944b9871e0e443478872886f122421b89190df6298421c88cd06ca0e3c1c88509034e13c451f85190fc61d7c3fd8dcb10e5122621c883f119910de3dc89130dfe13c421b86fd12221a3451f813f0972243c0d38509087223341b285190c6e1f8c3ed84c909121fd441fc5db122d1ee621c88cd016e242a37ec43709ea448c0c88ba6886f244c27881a70dfe10e4010838b0a760e3c1c8890d0dfa054c47c813d06561a3c438890f094e14644bf87e30fca1e2c40183050f720a74074843708963c447ac81e511d60b3c72546fd921a244c1c88911141217de27881a70dfe129c5ab910f0a3110e62fb8b8702c2246c37e88f910b610e40568913219e26b221cc5f7170e058448d86fd11f21a3c41f891710b6229c2e5843912251bf62fb8b8702c2246c48b86fd07220e3c0a9891110b613ac41f89b5114e172c89988370ebe2d9c489483f970e17dc0b0891b10b60c7c195833311f2229c11280ad04cd17de8a28b8710b6244c1c583910bee243427f8b6d0fbe024c48884e5027e245c384883f01d22c922fbcba912262e1c42d84ef08462bfc05e8a990126244c1c5838d071e0e4406483ef122e135c3848a3f0bee244453d831f0d9a4414387877c97532bfc45380bd21aa02c25c3cbab02c22ea40548b6d09be21ec488891b122e1bf448585d9017a2e1c47c868f06c2143c1c583910a02244c48684b10a2a02743f187fb0fb6298440e8a2697570e2c1c780ab0a060fca5d4c161175202f405590d4975302c44534b77869221425a7c5090a1e248a5a0c38d0722251c1bf86dd09452cfe1c78391027e04f4458815311412c9e4798523127d1af6346825b0d792be61c583911fe23fa42168fae95c72b8c4ab870912b52b8e381870512a512e625c82e495b3215c291885e95871b6c1be4a99804a1504373869b04721b423efc38f07221f7a54aca9509e613c44984a9590ba13b44314a6982321272172c64b05c929861c683910c8a190c4758523121d29160a48910947f0e4425b84ab144f2464504c2a1121d2806084847a933b0894133496f871e0e4434c8c5090f713ec0a4487391f21a340a9891090e30e4415041498292448a0c0c18110b91f6615c82c4830302ac0c047c191de148c49647bd84160dc476147938f263bac1058eaa8f2708040fe8f74896b1e4c52e84b5148d1e4e25b84b114951c4619284b281eb03d402c8589017a0482362c11902611ad6439896e8d6713fc240412182420a12342c2a7042d1a0e2f58f5e8ccb18cc340465d8c12107a1a1c34321890ec61d882e2879b2cb412b43b18b0a195463f4387870e1d9a09dc64502750e7681e817a856f053c15b427f89de273a07ac0c70cba02cc0fa80590762161429c852d15aa046400f866500e2197407a8c1300ce0e741c6827f06ce1e2449a9109079a1294095849309760e6c1bf86f90e2218f4282868314ba295c52f8b3f148d1a0e52285150fc61eec34289a70fb23c5c3308a090ece28fa1e6c367023224d429c906701be107c08c8f8484ff28043418a2704fe1d9c3de87ab079a12dc355466586de03d4033839d0d5606a438686650d0612dc28e87c10fc6165c3dd8a070ece28f2342ca350ece280a341ca9914c1199638681a905320a3457984b70b3a1f02136c35504d919762d680f5982e03d221cc4f1034e408a07ac4390cba031c6098059071a01c45b785d315aa0a8425e811901ea04c232ec5850c9631fa21cc0b303eb10e463981f48ba7223c438829110f515ce052801d05610bfe17f86dd06fd0b6e16d905e845f08bc2f190a48a3f1bb436f8682899b2a545388ed30a9e3b42261c51f1c6610cc71e449f8c96127a231cac315b60a3c598434986920dea230d0651e0d07d621c8e8703ea3ac221cc20116ed0fa677b8ebf058239121ebc2bd1e010bfe8a5837a856302f414242a18232192c25e849e84ff165c13f4275822e3012131c31f04a2095a122c5390a6216920e3c211209a3c442d541afa0aa03c20cfc64d108503d634186810dc6118c0a681a281af190c25785d281473fc42f78ff28133077c0cd819f032a0264665865d1aae) (ReplayFast.packedGroup 6 0xa5c0028890801f000c11e80250a82400411b8e8b047e3c12002c2cf038e0014001803107220a5c1b8800f04223c847458f1b1e1a10241608e4e801f0e3400782a5800608f401285410722158411f81fb0e9e1d443b7871d07ee3fa479e80d30c020a921fbc003047a00942a0838d07220edc2cf8fbf1e6e149c06982a584720bdc15241c7800608f40188021004a0e041c5853b071a0e447cf8fa51d9a034c30081c707ee0b341678f130a92079410884391f5e08fc14b85710aaa3cc42cf85b10ff90fde1c581c71d9a0e447d2838d1f3e0a74001803105461dc480d871d0f060fe41788f1307b208447d785710aaa0a5c2cf43d991263c4443b41c7871607f47664005800600140e383d907d342dc149843887b3071c2fd838b07222c7c2ae83d9059e07ac77382a30ef2206c5c643d983fa3a2a0e3c0050bf6185414e839111261a041ec83e90aba071c7458f1b03f610cc88d41c7806214cc29d81c687d300c4299838b0a76192a1ecc29d03860b3c43b82df8c9a0b7a002c00500620e2c1c6839103ce0f647cf8fa51f5e084478982cf05eb0bd415143d983ce00142fd80310aba0f6421986211026206c3b7875905460b3c0fd8e8b04223bca1ecc1e700620e341c88fbf1dce3fa401e8211037e3c6c3a782cf202a0fe2002c5fb07160e341c880051f7e0edc7d243d3801e3b32002c38d000a10cc1db85511db2206c3ac8724800b000c1c58ecd04a6001471343a787160e3402a43a18872234a17ac77120360fe20fbc0330e81073e084847e812f14cc29d85aa800b03240184003812e00140019052837b00c40648e18831700c41c5838d01922aa2001c0051d5a00141c78f71000600dc263400f9db20edc7794005800a003c001838f1dc23e442b0803d03fa06f43ab87a5072e10dc1fb82c11fbd003e0028003012e00c40078561007a07f40de87570e721e9417a818b019238820c5c39707de0e4471984c3086a0b046fe400f8006025c203818b07de003c704418b87223b9c21a843307d1003e01b83970f4e1cec17a4005863e104a001c18b07220e2c7d28003080207dc76681ab071e3e8c0188381071a3ec4092855b0b6a12747ad81cf0fe21d3c348400383ee0e2c766818b03560e447d2838f1f460e347cf803107023ec42ad85b5000a0e840018125093a073c00787290f921edc207839f07b1003e2fc8601001d0e861c58ecd1f62156c0fb8381071a0e3c7d183911f4a00c40e0874f024a12740e785af0c1e17e4007cf49057e3eca002c5b50ab6003c0028403038216bc3a783a120520f620fbc38b1f62062c1e8838b1d9a1dec211838f1f461514299855b0b6a07043a99069074e07dc31e43a787160e3c7d183911f4a3b340c5877b07a20e0417281cf0b5e18047a482bd066e058c7c341cf87160e347cf83a1074a247a0c5c38b1d9a179c1c8838b1f4a18dc06986011d9a06ac1c78fa3071a3e7c1c0818b0ef607043a787c315ae102c1d283a707a61fc20c5c38b0dfa3ecc1c88fa50c6e180414e8ecd03560e3c7d1838d1f3e00c429983810a763d6c0c581c71f5e15c410281bb0ab21d3a0c5cecd1e262c7c0c581ce8dfb0e2c31b829d1d9a00c4299853b0abe3d6c37e81bb040a2c7c0e38fae8dfb0e441c58fa50c020a7401885330a761d3c3aa876f10120a8c2a882cf1f5e192e0e38f128c6f0e2c7668f490c6e3ecc1c8838b1f4a17e42af8f5b0c96188440d87590d2307f40dd464b8716195c33084171f5d0f4e1e987168c6f0e2c76682bf0ef639a431b838b07223e9406891608c6f0e2c2f345af8356156c2da85af0381183e0d5839107163e941c78fa3070218042acc7f10b6a3ec20e7c0510aea073c16782bf1e91025e2ac803107160e3c1c880971d9a3b8484580c91c1200dc03e80950e761e9c2038bb28bcf156c7d840978ab200c4299853b00ea16a401880750bce0e2c1c6838f072218dc3078af9076e15541028fa31f4a03242628aa91112025c3ef84f31131183e01880750bce0e2c1c8860f1f5e081450088828c1f158401e839703fa183a31bc38b071a0e447cf8fbf1f8e158401e842d040a2e7a2f3c533071614ec1c685a900a91566018838b071e3bc47d68fdd007a032471b84c780fa025439c875715ed12665b7810c88270dc41bd810c880f156477a43f7871e0e447ec84351ce900c6018838b1d9a0fdc12a8fb087ef0fdc0f3838b0062375c01781b90eae1cbc1c68f9f009e01a21fbc38b071a14cc29d85a90931093637f841282c70c7c1b88a0f021901fe443839f110100c61c5838d07ee1584018807f093214cc29d839102c637946e381fd037e1d3c3aa876f10121e141518c29049a195c2d2424d8722379417883711ba20aec15e83d1080e37ba0b1c38b071a0fdc2b0803100fe12641dc81ff1ece06fc20b87550cae1e14179407f859a0e341c58499004214ec1c885e707ee00c42b0807f077207fc7df8f4b098e06fc30081e5082e1d5421c865710123d9c1b88f8d081239c4160824d0c423f2a03fc38b071a0fdc2b080310bce0b34010853b07223794614860100fe078c0f281e7087206fc6e3837105d21d546e88409101236641608b8d1bdd01fe1c88de501a618041c78de3071a377c0d585410702058c6d881bf00a21d3c38b90150ede01fc03e80d9054a36e46ca827305ee320a2f3c38b071a))) (q (q (ReplayFast.packedGroup 6 0x35c06c83730bb2176c48e88cf117a138421c841305d239dc3f385ed01350dce571818701ae0e341c884c706e613de32186450f810dce349850b06c203643fa83730fc6217437981ce898f2b8c349850b06c2036427085150fc61fd431f848981ae03641c683910efa0d1e0188347000507ee3fa81fa867717642f088de830f0cec47189570a12149c3f18ae312b612242ac81870fea18fc06b80d9071a0e4414584c68677256c21c829712ae142429387e315c6256c2448559030e1fd431f80d701b20e341c884c6830f0cec21c84f7129e1a4c483868d12be256c2a285330a8214ec14b8a53030d0cee4ad88e306760a44086433b89ee253c34989070d1a257c19d90468ab30d7c1b2843911c5149e4ab80d7126e13dc4a784e115c6143606c851489ef13dc43d886689ef035c49b895712de257c1c8838f02a6241c347836112b61224571850901b20e340d3909906561f8c37a87f50b9618fc263c77d0005130e31f877c894f090c158449d87160e3c05683f2874b0364334866b0c8a0f621a3c0c91c75035e06b838b072218ec08486b2866f1c144de42f586c20d9446442a5871a0e443218346839b0e3c1c887f51b961a341fb40d7839a035a10cc0210a7601d4816821885270e3c1c887f51b961a34464815311ad073620b8c0c82fb05ac144829711bd05ae45c82911139044603a812c81af035c4af817d128e0444382889901b216740b58869034e0734176843911ce24a411bc5e10c0907360d383a882d722640b59143052505ae084815711820d4c1d2909681af04440be86ff01ae12740b588931112138c06c81cd03f71f8c28a41cd910e03643dd87cf11020aac2ec889082d705ac0e6810d0532256a0e6c36f069607320b5c5330a7616742d5816b05da0bac21c810d216e0dfc36e884311ea0a3c462416b82ae04242119143021a06a41c88f751cbe034407887f907521cf432087a081af044406b884f10ce05f442f816b0b3a06a417683a882d7213c21c8855051e219206bc1110dfe05f406c81a709e214643f3882102d60c7c19983310872043485b837d0dba210c06b82f510dd035e21c81cd03f6235446f88c505d6035a0fdc0d90b3a0a3c3f488f4839b0a94147895a82d704440be816b128a224c49380d909e21bfc0d385190fc61eec3f387ab073e1d9c47184390be6082c104905c82d707340be8111021214ec29985ab01b213c437f81a70a321f9440b87e30f761f9c3e987ab02d6221c43782f506de17cc43e8117025a019c44082ab20ba1b5c33086ba82d703640b58439216e07d20e6c10902fa04440e681fb01b213c437f81a70a321f8c3c587e710420cdc2538889046e253a253c0d909e21bfc0d385190fca205c35e8a7a866f0e2c1c884f5090108de06c893b0c86167433682ed05920b2c086829d06720c1448041fb81b213c437f81a70a321f9c410838f07221854233897f0d0e1a3426b893b129e22242ce8b1c839b13c40d380d9004a15041c5838f0722000c23f823d0c2a25fc34681fb047208dc0a98439129e22240b5c2ed0be50446253886302fa24fc4ac81090a8a14cc2a0853b02220cdc0b541118a1a255c23786fb080e0364446859d12a60fa40888067124641740e687a90f5a209435341118df640b4479811105d6035c41387d716b2248a0b5c957094e130c4318109004214ec20b84c7087201d4816816a898f03640d2882b11e601d481644c38b2e254a0bec4bb02f9129e4ac89570df604241c58391093a2524285868d0a02120430a895308af11bc20380d907d2165c22b449d89ee0522237c38d0722190c3228b2688c31434285893a886f0cac8594413871a0e444768523123d103e38280d9071a0e44334846f068f19141a343d98b2e23d21e4c38d0722231429188d486a30e341c886430c8a2b620fdc0d91062000a06cc1fb01b1073e1a8810c81b312941e481cf01b224c425483d881b30f241ec84a7094a073c06c44098e1a1c044ac42f185e2236a149c2930219101e1af8365080710e446d43f79292054c48143e98bb2248a1ecc93f07b212c449643d9879212940e743a782120b0a1d2c50109fe21a21a1c5450a66150429d88631206048c0808342839f0e2c1c88635039d0cde199833102460bd61a4810c85e71c3c31886c885e30a444a942a58872043450788e283f712940be41bd8bb624920bec38d072229a206cc4ab1261025e0cb86f6800b025c002838b07223ab47ad8f731efe158430084330c4220643d28bb30379025e002809701b20b047a740d99d5a09440014097800a0e447b9860101a63ab41c58f5b0ac20e347b38003047a00c40128381066e025c1728635125a0e9c0be81fb11061d3c1d28211202a16c4783846101b105f60018293050e0e8204bc38b000a0e3402a800507223dcc30080d31d5a0e2c7ad8561071a3d9c001823d006200941c0809703ce08440fd8f070e9e15d411f85b11e550016002817d038f07f40f88e8a82fb00140f383e90005003e2b081fa800b000c11e80250a820e44002800f08720bc411b87810ede0a8c773823f1e75003e00281c7053a000c0188297051205f400782f3054a08441ec42f3800a0e4477382a30ee21e0c179417d871a0e440be8ee705ea3b620bec561007a05f40fd400f87223a2c78d8561054616f40fd400580060b34167800f0872) (ReplayFast.packedGroup 6 0x63e06c818702ca060c27681490fce20840c78645039e0a6a0c7c391071e054c06c818702ca060c27681490fca205c0c4870511e21a3435d831f031e10e4198832f10ae227c057899c831f151429980d70c7a06240c387050306059406c84ed02921f9440b8bbd0d1a1aec0c0875f02ce143c1c68391031e23142f084c30ff5073e17489c9021906260c381650c32060e06c818702ca0e441c780871212054c4a884e102921f8c3dd87e710421f4c3828167071a25742ec82ab128e122429186dd06fe23dc24d810c82cf05940c381670c3224a20c0c0d90006097c77b416782ca021c0c380d9071e0e4449488fb12461bec0a9850909da052449087e70fc61f943af868d0fa620843ed8817177a059c209864307fe123c0c4904482cf1bec06c83630c8a199c3fd85e91249059606b891d01ae24c406c818712720e441c7808711fa054c49784e30292142c37d87e30d1a073c0b287f50bb224ca0b2c35f06ca0e820a4c7050a2905061c6839111fe148c474409b8a8a14cc2a0853b1206026c09182970516100a04dc09b14a60bc204dc34f0219021e04d8087030e059443180d710ba0bec0868619152a1bec34781410692214419484b30d76060c5f04141810e061c0b2886301ae217417d843910aa043410f8b768137035c0b3814901360924498409b82ce05240b28087030e035c06c809b030224bc271814111de0a941a5810c813705240c381650df61a3c2a2853301ae026c31e82f701b2009c01285410c3213b417d814108720ae411d8f4d1e820be417e416789be061c0b286fb0d1e0d8406b80d909f605040fb81cf126223bc284816683ef137c27d81f7030e05941c68391049207ec31f910a83f7137c18385090df61a3c1b080d903f50c1e17d8439037b0cec0de88ce85fb1aec613883685f71a3c0d48710854b0c941748732849305940c3868f1292142c4a986190df6115a0fbc14102ca061c06c81f7049224fc237894911e60dcc3e887dc849305940c3814103ee186434785450a66035c04d863d07160e441248329096606a4080810d069639920fbc461030e059437d868f06c2035c06c81cf126223bc0b3c91d184e1e643fd85e111a610e419281f68283061c0b286fb0d1e0d8406b80d9071a0e44291846102ce073c498892f02822474613878f0f321fec2f088d308720c943ce82ed060e220c10e911682cf0e341c8852308c2061c0b286fb0d1e151429980d7013618f41b0838f0c32059c49f846f12921f741ff87af1fb63f0c3fd83f51245059e0b281870c320e341c88523059a1bec347816712760504124832909661aec0d4882f08721e2c87483c88493035c06c81698982000a0b3c46102ca151429980d7013618f40c388bd02ce0ca441e88b082cf22f432186190df61a3c25986bb035220bc21c8dcb11ae17844904165810e026c0c380d7071a0e4449c886902ca148c4a38959117a21ec4a84165813625640b4809b11ee021c4348165030e0a9406b893906c21424382824912a2050427081670fc61f6c3fa84cb099224a420085b909c2059c3f38821109a0e041c5838d0bc217741fa88e708720c84174840f0c3610cc3918fa082d3026c043886910f605a2124c09b010e21ec43441698136256404d89510a1623dc043886902ca061c15280d712720d8438284e102ce1f8c3f787f502d21e6c21c81f785d21e720b4c16911cd059e382850c82cb0e3c1c886870d261d8c4a840878a8a14cc06b809b0c7a0bdc0c380d9004e00942a0838f072204f4043893902ce256438281a70a321f8c3f287ef10061e6c0fb86870d26254426e8191049210e4086823b06b20ae417d816501d20f445a0848509810bee1c5839105fa0bec7928f2908663c9a1acc249021a0d6418f837a86b3021c04d818701ae24e40b38959034e036438285190fca200c1c683910a4604f42a285330c7a059407484c107a109260c3809b010e25640d380d90e0a035c49c81670a321f8c3f7879b03ee1a1c1c783910d26254426e81910fca200c1c683230f3a42d417480e911ee04c429184c083ef1e2c3828509054a04f41b087f502d2239c21c83230f3a0ba418382ed11ee087488b889882d31784494416789de2562043c15701ae2a540b480d7010e069c4984087969e05a406b891d039e061c37d824911a610e404385d901ae05a4499408786561bec347813d06c21b642ff874b0f361e4430b8167086e021c0fb830484931a3c1b080d90bc21fec3af8519126105a606b85450a66026c31e818702d20cac30c86fb0d1e1aec417878b060a0a74164416981ae1514299809b0c7a1a3c0c386fb065618645e686bb106e1d2441a87cd01b203a42278169216a10e406c83590256000c1248ef686b300dc1c6835914fe15da1acc1e7216e105c106409b92de026a0e7c18701ae0e341c884f68137061c06b80d9071a0e44571809b1266254c4a588bd09c2250429188f50a2a1f9c410813f0c8a036417487330cd20c84191861511720d64432409b95c6035c04d892f129203640e7886121321f94401813f09de1ecc14b8093130622c20e7c503039e0a5c24e88b081372b8c1b0818701ae03641c683910a161a4c04d846f12620fa43fd87d71246131c4798523127e0ffc1cf848a898f142c57183e9030e11bc3fa881f01b2126c09f437387fe203a04dcae3030e)) (q (ReplayFast.packedGroup 6 0xe44403821b054212fc33b88d511a60434018407f800a0a441b7802500120e341c8807f100e0a8403a8dc3073e235203fc0ad0e4e02f406c802100060094004838d07220a8425f85950256220c03f8e571eca10d41e54031873e3d5a010c00500120a5c24c4005804230341c58009004a0e44002838d1eae0a844a0839f1249001600480050cee00941c583910062269c095810d804a0e2c1c688b30866058a018c009000a12fc49940058042079c01880250012195c06c8545004e0e2c1c7839105ca001415c81531ee63ab47ad8561007a06fc4a08aef12961d542118635080a20243108f7e800b002432b80d9000a00947a240218062008429d81e3001214cc1c885a902ca043440380bd124a0a1437686df0cfa0a843188953081206a40a4416596de00220a0c265061900c604e80310012067c1c683910a46009406c8533071614ec0a0816500aa059e10885a882cb0094004838b071a0e4425f812b12662bbc4d38f651eb219dc1db8f74828300241c7839102a624144a98141063e0c94191895d09fa21920a0c02501b2198a018c1170012009406c8031097e254c49988a902821d1c4324163804a0e2c1c683911eca3d641dc8dc48283045c004868511522af2091c64706e502c62a285330a8214ec0914025801212641b78141100e0dbc0a08165001202c401290a517921bb436f801b0a9219f41238f10804b0dbc0a0816500120e441508167016212fc05e836d06ee0dd40b180d9043a05a401288871102223444188790a3a20143f387e311121f4c3c5851121ae21dc7888117053a068c09b8302804b05040fe820b004a150411c80090cae0e2c1c881f50f7a1e4c4e58ed10a9209940958a711e22382c72383d7006e10d45464169871e0e440a98225116221bc45688af07fe1e4a0b3c0bd06da002432b80d9004a15041c68003000a455428f823d00fe429414282391a623d2c16d854882cb0504299853b0b5105060a0817d0282059445582971249059603a80bd21aa024c0048bb901b200c425f8391054205041bb837502c6151429985410a761dac0a48297024622b44288b3f04fd052606c88f512a62e0c4a0414180ea036411e8003001202dc10c8213024e400410b82bb136504fe08080ab21bd02de05e8594813b1264004409b8e1e29b2043c3f90446003a004c169013a0024043809b12a5027609f8009013a249405b834f14a6043406bc291119d02760c38705001204fc34d80d701b20e2c1c68391016e08f41a78a53015a0d14001810d067613043be809d0a4618fc36e88270d9218541d281810ccd02de0c38705001204fc34d80d701b20e341c8814109821df4291863f0dba02dc26f81490fce20848a28341021a1b240b38615074a05940c0c2e907b102de004869b016d050606c8346827f00244b78087030e03644818859120223ec19b87e70fc61f4c41087bb027e24140438903030e1c1406c85d909360aac0a04169975600220b3c6dd0012021c42c869b030e218c382835101b21b2430a86670b2e21920b2c1a5030e1c1c06c85450a66150429d8667104e1d7c0a488f302460cb441540b786821b32004c00912b202dc0b281870c321bec00481670a1e151429980d70c7a021c1c6838f0722240c203846f02a625245de8fd7105e07341fa8fe4816f00240b28087071e0e4405b84e707ed02de05b8165030e186437d800902ce143c04380d9071e0e44481840708de054c4a4868d0d7620d44178821039a0a6c2f088db08720ba417688f3111a0a9c0e890a0816f05940c386190a8a14cc06b863d0302002418f80870a8a14cc2a0853b016e0434198832f10c6048c0578342816f0e4406b838d06fa1b743be4009831e06f40048439071a0e440c7852301b2061c0b2818309da05243f2881703121c1406b80b70d7e0cbc0b440b78306061c06c816509da05243f388210e0a06243338591030e1c1406c8165030613b40a487e71042062433380b70bde153c345858d071a0e440c7852301ae021c0e788010b9e096c260818a839f1a243458381071e0e440fb87f102a6211a05bc18701b2060c0b284ed02921c140c4838d0722063c29187e5102e151429980d70c7a1aec35b84c1030100260c3870501b205940c184ed02921f9c41081890a8a14cc06b863d031e06f433380b706be0b343af8167010e0e3c1c881cf02a60a9c0048505067e0b12004c50f07160e341c783911f6e3f447f68fe31e9a154c2b883f5036200242dd87fa839f06a406c8141046e232205bc18f01b2061c0b2818309da05243f38821016e06f414d40b7821a0e440c780d9030e05940c184ed02921f9c41081890e0a151429980d70c7a021c1c581bd0cce02dc85b81cf041e07e46db8f21025639420e7c87906720b7205bc18f037a079c05b41bd871a0e442918087030e18fc32188ff054e434a05bc18f059a0bbc0c3870501b205940c184ed02921f9c41081890cce059c0de818f059a1f8c3dd87690ebe143c2a2853301ae18f41c783910f021e0c80a9029039e054c0fd82930ff602dc58b87670d1a45c41fc827683f70e441b28d6711ae0ffc1e441f787021a34345868910961fc20e7c087030e0e0442382f5120a1fec2c9858f0d161a243f9418f81b2061c0b2818309da05243f38821010e063c474864505360ba421c810d1192241414583491141) (ReplayFast.packedGroup 6 0x1b1c1278c311af62fe409c8d6b090e097c26283df1aa9097e00285130a222d8c0818bc0849f0e1428886af02723234610857517f235642fc824f18460c9c5f683e7195a004e00985b70e45093e289851116d20f7c1934139800a144c0cb8511049e2da45b584e513a20fb409c424f8956072e1cf8b46818317e42fd80c118a506f62ad855f1b2106ee1f68bf6825f144c2888cd916063592076c25f03761d543a9880920d2188c29487fe81832ebc61e402d8b2e166c4ba4005849e00b400285130c621302016c1bd01da09e401681bd01da09e4008812f01820d0c21d8c131a61043e0e5800e81db03040768511021d0b061768b0a84f3093c00284df0dd2067437086cd05820ca409841bd849e18c4002412f833a06f413c812f20ee093a13cc7c5049d06f60de824e8183093c28982790862109419f83450182159c8468c20868b093c19f856704f210c432f433f84f210b421886e9000a1b8426f86cd049e0b0460842798dd2001437084df0d9a093c5c882791a2a111c1608c1c86770f140084279849e2e442b38279211a307213cc24f172206f413c424f8dc21ba426f86c7000905de2b68bfa800b03b4002817716bd00162888005049e138427389dc849f144400289d709da274a0bbc0ed0a2205dc4df89c082ef144427884eb16a9055e5818ce681db05dc127819d18d204041278177057a2e441ab81570652004400a8019067e0cec2aa81ef01d90cee0ce86ef05c2144461e8c53188210c41678b0d160e138c584417782020674289851106760d140bb80151862130432b812d17f60b245818c1d0bf20d048028c1086831574861858082ef05dc19d83450202055c0ce86e10a261bbc28884c10cae03c4096867d0e7e40143d182c9068240ec58185f91a2905de19d83450202067437085130dde0d4439f87a306b21304096867d200a05dc6354359807231aa1a8c33b068a055c07843478a26144406680d1083635aa1a2c101068a112421884471ad6036c6934345986210bc2228c1d01b630421a1c513096e12bc5a6417782ee349a1a0d05510321884239855f18cd0cfe2898511019a106c295433b82020cde0ce8130865319dc851424f89be065c52c4013866e0ca45f6801318ce093c61c432985a20984194433797e62f1c5f2824b098a0f92194cc4f098a314a193cd45098a3562192c15d1a010c862fc85fb1a2a0c365d78cc285ab1b6c37282d483f327140fc43078c6618a412443058aba11143578bf50fc106de34c8c3682d306dc0d9816886070ed471742fd815614040c0c2fb02f5003605581788003000400680f282cf1c1c0c082e90c8a20a2091c57f02cd035e06b81228007000c398414d800605320e4c00303910bee001910885f3000c25642f780062a4a17ac00308210246001809080e7000c039411f8006047a178c00307450b96001893485bf000c22142dd80061e32155c00310150a060018280854b000c4b542a180062ca207cc00301f1041e0018106853b000c396429b800641d2149c0031ff109de001869484d3000c806424d80064042014c00300510926001854a848f18342678420846f094c12a8e2a844b1c841034223836e06cc16f4219843212dc255894284332554257893c842f06cc0fa41f983be317c0fc8c3e812f065404b41898a620622107c1a7049907ee255818483ef2e6c26d41d18aaa30ba0e7c1150d5107363868a82837b306c30e4141810a05020c7c00304e602bc85d418b834e146a0c4c5390921061e255823683071bfc19341818e0e1f520b2c165036601d4109417d830205f448a80af04e62a720c0c0af04e6174a0bec28d015d05960b281b504d2228c057416b8a6a14f42d44165941e0592057c6d3015d05a6850887482cb06dc8a283a70a49058e08c84a082a714d40d9853d0971035e3e8881c815f02bc44d80d711960a5c46e410d847e1cd205bc6271d8902be0da8269015e0d5447240af863e02bc429833d118e04f446c84f107f6024c3da874b016d02be1a980ae821706dc0d990a0815f06d4057826e81af06dc0d980d72142230a06bcb6f0692058c42980d7118e4514472868f11c22374381810b021a06cc44d85cb0d7220bc3c5830502a63a441678eb282a7042c47088dd0e06043406b88c7228a2394347889b0b961ae4417878b02a6058e0db810106960b0a0a9c89b01ae231c429823f21dd042e18f80d7118e06dc16282c3228a2394195885316de042c630410d821a4514472410d96de04320a4c1b701b1043630a81b711c2186446880d982120b2206bc1b7036a0ce45618316816f069c27887ef21e902c63828bc4813b15fc108908680ff124c84a403186320c542e2856a804f19c433a86f6804319242c540099c9a20cc22083ce800b13a427984ef16e9000e010800301620274002829905e202dc446400380121264010800302d6008400180050e12002406c8391087222ac379829900361f9c43782b10fa6074444f90d7054222ba012c12b0595000e002800305320272001c00909320094013800300ea2202013c0d70009009606c80050e121bcc3f387ab0061000e05e802501b2198c18f85d70006213c2f983231132294c43c400381b2008400180090a8a009c10d8213136a19dc0e887d880630014148836f00fe019c01880ad0e4d00c606c802100060094004838b071a)))) (q (q (q (ReplayFast.packedGroup 6 0x14026819d025e00f4234812c807b04bc0e5817f016a080c0178005009a1b8428986ef0a22130432b867d212203fc22e8049007a157c0df8755101206ac30f86210d4a14140ba81d919f61ac469141d987721d120d5c3210bf20ee4696412f835604ba0e5c1cb025e001402683ef212207bc002804d08ea03a402086ef03b20cec0038bd883b303fc0ec41ef800a013423a87c4839712940d540b5816a2e4c0d58c56816b067405a8b9317f6072c00880ff0092093c62541cb97261634002804d01d2001c5e383f1039507b60208d2c83970f1462341bd800a0fbc02640ef81de04be5d88005009a04bc00883c507d6345a077c005009a06ac07783eb174104be078812e81df0e4c1da80ee8377144c288845a835f0014026842b035e349c618842708ba35aa0d7c42b000a013421f84291822117468a41ab800a01341de83eb01dd05fe0ce80b5173a06840ce819702fe2eec60581ab01fe012467183b919c106ae002804d0022001c5ea83f1078a33820bfc19d094a04ca0bbc2cf1999055e5df8bad08662e82097c0ff05a203bc69840f3800a013428985d108ca14b44a640f1800a0fac02640ef81de004407f8ba50786343a077c3c1035503b623890768183154c2fe4013800a004c026403d977e349c1dc8d3e8027119c1944005802603bc009803d0032004406081ef0aaa00142118bb722921d5c066905508b20d44192403d802600440608555000a108c26f80ed007a081407880e9114a12041ae830c81e3004c077c0f3002900f60768013002203042aa80050846338467b803d0b021e9c3ac8201160903b6060801301e600540778cf707da2f54076873f0eaa1d3467940ef802603cc00a8005002203042aa8423040a074445291490eae1d540689055101203c40ad81bb0cc203bc31240f382120012077c6af025d03b600284230a2614440ad803301de03cc0688157197d03060bb80ed00260044002842317263104623817f18d60fb40608bc7000e056c2a881af103105fe002819d08ee44840984177802600440768b9318260edc62540f39a960012076c005002603b4084801481db067403380b581d204b2009c005033a0c9c079846d025a0c9c00280f308a6004c6298013037a07b410381768027001419380f30732072c229846d08d603fc211801319c634fc60a8d2d190200e40de81eb0f8d004e002832701e60e640e58013016a06f40bf81ec816b00e4377819d05c60c9c00280f308a611ac2118ce71ad632246b2855f03d61abc0df80ed0eae1d543a98d0120aa20248348623016a092c2fa8cc919521c6418480cd0571004e002832701e60e640e5846b0025072e10884bf1f2905fe1038327000a03cc23586e10dd2137c363817f1aaa0f541f385b721922fda0bfc0d1000a108c2fc817f0eb6204c3e1840d081613940e54207864e0014079846b0dc21ba426f86c708da03fc2898511098a2d0c5b4839f1a7e30542fc829f18921d6a0bbc327000a03cc23586e10dd2137c36381bd064e0014079846d01fe137c0cb8c4b189e0f9c0bd817704f107b60de8327000a03cc236846b0846364461685f918ce157c0bf8a8702b6204c5f987c307ce0a7c6a841bd83da1abc0de8c6683db06f4193800501e611ac63541bd864e0014079846b040e06f40f6420787da03ca0f6c327000a03cc236846b0732108c25f81ed19ee30c4068914903ce07ac7ca8c9a83db0014079839908461abc10380d103da45245ea81e703d63e545e54207864e0014079846d185907b612987ec82e733840ce86ef05c2330c04e8479054503ce0028109067e001426f8335090203cc1a1820700762ebc002842303da336c0b987e11b2107b601d8baf000a108c289851103da0d1406684210bea0c1466c4345800a108c38f4207833a1bbc5d782e1013a00142118c0b1862301c5ff855d059e081c2c08bfa840f17ec28985110f3e1e8c80a876f10120fe4103862103ce033432b8b3908410d0e079800509be0cd4240833f06860ee45c74343975e0d0c06783b917310d0e00284230e3e0ee45df40f3800a137c19a8481175e108c6088d271986033c2fd834501e6415440c875b1a450cd619a8343068b304401c8c46868700ec01e8bfa866b0cd4623833518220c9c00284551a2a0344670842321221c64588873f18fa1d540f58a771a450cd60028423066a0d0c2b0858106ba1e9c3a181e7064e19dc2b1800508aa108c7ca834506a31c6415e852a86870c9c00284550846314c5fd80d101e61cfc3d183428497092c3b94335864e001422a842321222c441a187a70e861d6419a8561037e0c941a2cc0b03d62ffa192c00508461c6407880d106490cd6629833517f50d0e0028423072e1f842b08c66867f03fc62580ff1a1e0014211856106ba0c9c07f8ce3000a137c0ce85130dde14440f5820319022e94588809d05c204ac4954327833a3e1400242d185a22ec41dc8d1685a30ef41da8ba084f3144c4dd89d084bf2fc41ee424f8772311a0d5c43b0a26345c68783c715aa2e8205ac55f016904e66898bed1945004e37086e909be1b1c0028013185a2fe42368d651aee121c09c825f07be0b42009c005070a06ac37086e909be1b1c28985110ab6093c236845318622ffc60e86af0aea17e40098c2316d1004e60e84c518322fb41f380131805093e37086e909be) (ReplayFast.packedGroup 6 0x271a01fcb35066626aa018c0590b120482015c001047a094411f825504a6388c7978085005602f4018828516a6002c30982130dce059401f806d00e60bd418c403184aa094411f8f2f04a6388c0008031017a0db42b080c91ba620ec1dc83c31f1e3e64031807f009a3e4c07b8e628057095412882531c463e74015803187da3e22015c3c50192374a000c031000201a402383ed1d6e00ac11e856b0b8a14bc29b866f016e3684621801507863afa034c0b700d104366d083c51d8502de064804784ae00c611e802b00020954023803122d619bc2b58dd30a6e14bc2e280b707da3e2400a83c31f3102de023806986f6013e10d83b2808f0324018c001165900ae00080b7021a0006128824104b2000475040178252003a000c1cb047a098c04282330ad614dc0e0825104b207441b881d9042636ac01880170056011402381e51c923b4c16682ef0f0e41543978069009e00041e18edd086a3bd403f8eec806309641288dab04c608f401880631dba0fb41dc8ed28063059401481e502960acc01841d9810a08cc0b2803f00da01cc01882ad005107460f8820916923a440768daa83970dec1d941c18382094412c8eb283833a9412a8f54808701d402141bf84c60f320dec243003106ee5b785ac83630fac23e41af84d60c2c13840b59c3602d47c141ad93ce27b44f881fb13c905de1308176816b098405a41ab855e068e121835a83433ab40f48f06833b13542e183dc832f134c04b417f95822abc53c8acd03f62a2a03ec07d02b600cc39b404380d6010a0bbc07d016905d6028800f025211f20acc3db09b1010e80280430c6a16b2067cf47019e3972021d0050086056429e810905fa15ec2bf85390b5a12fc0cf8ba705aa18bc33f82690e2602840bb812f05920d6c184817482ef09a408985c10f2d05d61ef809082e7053c0a5802882b315942d440f980d60aac00780b9018603e40bd415786d6045c0074139817a003a097c1090c6a0b2a08dc22d029e43cc368405f942e0bb463c405b80be016c007410f821e046c73d84451ccd046e216842f1cdd043e5398e8281e3031c08b8f11001e0b9406680f10556022c0aa40278d1e0cac6364005800a009a07fc005073903ce002865c81e3001416d40ef800a1752044c0050111037e002860a81ab00142f840cd800a046a060c00514e90176002805c810f0014304407b800a30aa028c00520790136002829c8083001406f403d800a420a01dc005108100660028276802b00148174013800a0352008c0050ded003e00281a2800f0c2415387f6800b001400981bd000e2fcc12a8bc6800f0014009825304b6319a002c019001e144c01e8ad5000e001402686e10dde0054008803b076e0144851867d008234b421a80d1102a0302028c0070022144c01e8ad5076e006400a800f000a0134211846708a234fc5e98d2c803301ec0074013800e0064007807b002601442f58005009a0f846274051837a021c02880070bd62f1a028c0070efe0142043c1bd000e2fcc6168d9100a21d9481d4051800e01f401b80948033003c01e807b002606f42898ad5000e0e5400c8d3f0896305200cc423000e0e4c1c1803d033a144c3778511003233dc7c58bf718620d1c5d790850836336c170853f004606c404e83dd193635542ba805103e20b3c03e871a8033108c0038383007a067428986ef0a22112c2198c0b178630740dd8baf210a106c0d882e10a7e0334011809d07ba2ffc60c8051059e01f4112400f81de065c0d0819d177603bc00c8d7b000e06f41c98513007a2b54698843b00221b84377867f0b5a001c5f4803d0a2614440f3821118ae323400780870eae0b3c3d28ccd160635642198a7c8033001c1c98513007a2b540778d31087600440d0819d032e03c46108bbb0032084462b8c8d057e05dc043401981de065c0d0819d1776315c0fe86e1000a013407780f11842141c289803d15aa34c41be8197034206745dd8d0508ea01046ac8019073e0dc451540f181de06840ce81971776001c0778005009a01046ac843501a2315c2b081bd17d21dd468280f30726144c01e8ad51a6210ec00881eb01e23232079c10f000d03c601e819d0dde166404e4087800e07ac04340ef800e0ed407780110782001a077c007007a305c07881bd17ba34ec0778b5c81e3001c1c98005009a06bc21381ec81df00f460b87a70eb2412c62540ed80ae0844865400781e2001a03dc12b0079001e62381bd17b200d40038d270abe01ec12991750381036e0ac825d075502d6825803522e9012629c85310b51001e0248007037a2f6200cc5130a2228e451a83ff146d001e002804d000e11d42338336800f001402680410092345401e819d0a261bbc00c8d17016a30440038c171a1e121c15f817305c2330c6708777013a1f2463e856f059e12c458740b58092348c02480191a2e10ac002804d00823454068875d188d0066024807b0652001c019801880f701f403d813880330014026804100923454068803d1826343c194801900a2338400881ad07121c5c3a781d1188d0126002804d01da00f601e8005009a144c02480ef08ce1304848867701d2001c0de8b8a809306740998005009a1b8437780b501e6119406d877d0cfa012484840b5807a2efc05a8005009a144c5d0909108ba11a45d68157098217e432b8340807b)) (q (ReplayFast.packedGroup 6 0x11ec0208b4a80b3016424140f3808203ca0e3c0c7001d016e13a805b027207820e0c1bf1b3e07cc74341bf83d207fc0fe8dae835707a461f41a1838e06820c1c041083d052e0a582dc82e7055c04682dc82e320b455282e7151105be1b4816e816702cc1d8408785f6021a01ec1df0079044602b90cd1c3e14e401e815702220534014814b0d4505be0b980168283053426c413d907225b2004c41d001104460a8814f0d4503be27784ed12ed00be01785c881bf25d44b282e912d1021e0b9835a810b14b429c863c80f702340a683dc803b007417c406d84d200a40098130802317140084061943228cc1748a6480b3091c23f401f820a04b200ac31101bd002e09e818a8007424c816807a800301b405e836d0002007c11e80610f7e0054001805900160a142bf80f1210d0186000806d017a000c00f823d00160a142bf85a90aca1624030406d802a000c5b783b2802b000c00a404d811608e200ac5ad003d000600f8001000606ea000c003003e000411e801506da0324026857f04ea04cc2d6800b010a4292026c0bd00160a1200ec0450269002e0058612802b0ecc001c003003e08f45b7801d002a03bc00f8221000208f419c8234802b000c0b08087008a000c03a830101420be4134801f0002084c2bf837f0db61b7437c914502e2024c11e8b6f003a0d9c06281ef07de005400982210b1204dc2b180290ad6075c03684a501d2000418f833902121df41fe804d0516044432d8998822304440a08ae515e2186427985cb1fed050610790ab15d504464cd8993132a172c30c84ed1fed0136000831f0306050408886d50c8a19640268b1918da2c4a0a0caed15ea083c4cb4111822205045ad8b7d16561864279821f1799050610790ab16c104464ec89b713c2270c4d485090bc2372c30c84ed0f96113207fc7050df62df2043c08721bd03be39382110561021e03a83010107029c05082f680ff15742b086391e0501364c7828b1341000e00190d50172021c05d804d00ea0412030c16f1b25013686f8003810e01d4000823d000601140b882130386077c03081d3017a013400990a500521bb436f800b003a0a6c0d180830c0601a433f406180ea000400f80030426070c0ef857f02e2024c03f80ef094a049c02e81c303be021c000831f0212041407f805b026e018427785168007021c03a801f000208f409a90dd205a0b7c088819b022604540a0821303aa06fc2d1867700060b240d5829a837f00742d290a5168a158c0df41418222066c03a902d2126007c109807b8afe01ea082c10505e103be2d980750266416c109819b00f502160a0808504f603ba0dfc1c10591006637686df0cfd000e2d186730b420064077835b0d3a1a7c001416f837e0ee410481bf077222d412a8e3080573d846e683b91ed9007e01580c9003d03de07b80888057083471d816f00560ecc5b78ac7003e03d4246837f04161b7455a420d847a05bc01583b306ce1efc00f8001018e04a400b830b0111080627888ba810f02bc145808680c3018414b828b15b9060e5bd89df165e2e040c18af282df01d400f4087815e0a2448a40738d420c72036c06d1e5a08fc759406d84aa09f202cc0af05160a1c447404f810e41f200fc01f15c2007c02783670056000411e833901121efa00fc3ed009e007c1a68000803f086c027809306ce00ac000831f047a028405580a7045a0834036801f00e607bc09b8201046601640b7828b046e258c502820f14150806100804e846f0f1c1e1862c845b086c01580b300d908261298c62809f00ac02740ff81fe2cc41448ae680ff082403f89ae84130a5c145899082df05bc12a89fc83df031400740ff852e0a2c56d402b81fe09cc057823d005642920bdc3070cf904362f18307101903fe0b080bd04e602bc1b6810d02f602ac28180cb055603fa0bdc001044a02f46068273015e0db4121828502f6032c035807103de2b1c1168275210e04e4172911101e2022c0aa82a105521954104422d847a02f4121828501960db429b85870472022c00b87890a4238ec2ab820b091905ee05e824302f60a12104c2c90c7613020bdc5890411043611e8c0d017a09cc057836d000208941ad81010156032c07a82ab02f6005c0864225817a0db418581cb001e029c0388ae084130fb4064806c83a309cc057836d00220a140e8858703c5081e01e81e2840b111c0874203821e112c78b420186720002086c3eb021907be13980af06da014400981010616022c0a681548383001c0e0410d821a07b412981ef1c4a0eec71440e784d2039a0f7c3c1060507b60f68ec907763b420f6c3c1076a3b6a0f2c04120f9076627f83f283a3194c3288248839709cc057836d045a0c2c134800e838308e429f82b8837f08dc638406d8b9a095403641439d4e3ac41db8ea8821b2aa412983d281ef0c2c00740b786da09a409c407f8512265a039c24d075d01b60a187b11bb60edc6f04069824e003a02cca21140e25cc52d818314c5011e17986e5013500ae005801d056a0a6a000c1bf0056000411e80bd0192011c142800b07da01a412c8eb700b20432034c1bf047a000405e8047050a002c1f680c90056300402cc2130c25011e0df80c9005601646d083ed1d6e0ee40234059837e032401582591b560fb476983b90b123b72023c5891d7100fe01f832f065a) (ReplayFast.packedGroup 6 0x1ac02f8149059200940b780a1005203741b386e300c31bac0b6402d83fe018200ac109002a00b402f8131022e0b2c19e82c90bbe06c200ac02d02b6017c23284bb097e11b4229801480870aa40b940158252129403a804300e201ac06383df035e2bec13583fb063e08740a0834906aa0b2438a80b500c207d40fc80dd00290186058821100c2037c4d68204816b0dac0ab808981ba04e2016c15b00e2017c06383eb07be00b40c8819b024a045c0ba82cb02920b2404883090bbd00b67c283df07d6056c063839900ea010c038806b00be12ec25f846d08a62b540a482c902de05040ae8367228a058406e808905ba1efc03b80d3016a00b44c28a6b019d02d608d820b01690576164807100d6050456a807502ba3904026800f01ba15e409c818f014905760fa800101a5056e1f68ae1029f04cc236812c8273022c12e411b9c7e3be47fa81771fc1034e5e78c5d019d03465028a4f142a061451d40b1816203443958ae8816303445518663037202c451840d194ba25c45168a5b0b2e0692067cfd51f8239cc3f68eda805b2a5c130802c8147022c135407d8466013603a8e1f210e015c09c85370099017e23b847108d6017c0558ade80bf11ac23b847108be18d403e863b026a010c1bd813500e204c40b282690236028403b8117023201d402f821902ba028c10280df09e2080417680608147056c0168f7a80bf033c10280df00be0a14051405f8eda017c1038f96819f3d447578f811cba386c2aa80da80fb18d42358477026a01d40218131022e04640c88071039e11c422f842300fa0af431d834902c20774067821901a2034c59183df1c76136413240d186920f9c11f81f509b220c413240cf81a2053c58a8ef903d63c8a03ec63508d611dc09a8075008604c408b807108e2117c21182bd0c76033c10c824301a6081406f83df09e238ec03e81fd00c1090e0388075014205f413440d39c323ab47b98f451cb6034c3ae8f7c8433046410c827d023609a2067c131023204d403a80c9019e090c068c55701a1033e75780cf1f0639743ae8e1a816b02d4757414f9d5e3d1c7c08e5d160222920a5c14f029506be1b481af038d0a1657d8001157509f60ae8b71095e2dac21e8b6281a339f47f38ef11fe203448ab40b18a3a0ea43f38a13104202c213cc4eb09e2295a132c9f313ea138c4fd42018402169a130cacb09ca2b12126ca9b0cc62aca111c4f30bfd000e076800282f7088c0bd423f84ca09820edc5e503b5080e369824c82bf080c26f815e833b02340ce411183660442073c54701cd03c6078819e800745b4001417b8c9a05ea102caab154d080e1c9820282bf0e4c102415d84f2276c4f184e313a900fe01f823e82b7056c0af815d1bf109e613c84f109ca2de20adce531ea2056c70b418f831e0a6c368424184823762103c27d167900562c18015040d01f67228ee100fa3822079c497092a03ca09ec6b5027903be077813c84f309e45bf4283834e147213ec3311701078607f86ff0e122e0201ec03d03c1087e13e821f181e3b5213ecefd17de3b3a120ca9f1baa10bc6ee413d827a291a0acca1d0c22056210fc445085a3bba06fc21f01bd08d61208234843f087c17682e7134501ce1ad82bb00e509ee5408ab705d22a6a008d16b002226e20b6c16d06b509e62758b7284ef11a423382ca84eb0b1464982ca82e305c455642738b362b3a0dfc58904e5007681880cb037e2c84050801c8383070452784a9148d070625584b1148506fe4e581bf0afe416c0fb805a81e703cc00741bf838206fc626427385a60eb41d7858505c5098e23f848309ea2c0a130c33902c2456212ec30f02a9096e7da85eb1df107561ed81d484b30374149423f95360cc44c0414d829a1372057c001015d08ce052801b056107a61b580dd226102be057886b051e22da070c01b0da2029206ec0dd01c1043e0f4810f089208fa0f6c1ed07a507ce37886e30cf9050e3418142837307cc0dc4055846601520edc1db0041065e02b8bc881e7065c079425780364294052423384663d7c1da8f6a84ab286c14889fe84670eec1e08f5683e716741198b3c837308cc517403595ee00d40dc41c983e6072414c8b3684a7294451e8a5b030e281a023c355008d094629b852f0b5100e62318a48806b00d401c8dfa83e707cc4d7415982b20de418a402d805a277c2ce8972849f25d452e8a65135a288a126c29b0509092e89c82808467166c2cb8a3083e72cdc146899683932cdc1478990807b413c01e40579c82015c70f80bd050500262118008835705940e441898a7e06220acc69d03e5054611981aa81ff1c0c07f411b82a2056205fc0bf023504e61b68138807b070c01e40d586da0352123c67b0541006e000801a848707f41058ef884830b0457e82eb1665083e5238a4d041e25b211fc431040a3eaa11ccf5d1ed20ee46e442379f6e3f441dc8df4846b292c55f8a2884570d54179420d845609aa070c0e1001d007600e8697041a02ba119c1f103bd07ee5218a35142207ec50141ab8356077a116c0e9052a01a210fc9b105d6267a104c0fb026107fe10481fe8423286c50682e914450836445887510fe07ec44241a5834a20ac3658643142508265688331064628920ffc97712ce25a20f9c2af062d01962be806483df022c11d41e99e2e080c7d3810e83ab))) (q (q (ReplayFast.packedGroup 6 0x1ac0098b6f046606cc720816f009a00960788256803727ac4f789f513e227a44f981a91009004e003807500260d9c72082328027001c03a800100ae00542608129002607d4033823313f227bc4b089f513ce45143228a9113f5004e0e380c7002a06cc2c4814b05ca0134008c795207d001e00d8007097a1294008836d06d607dc01240118052001c25e80b116de031400d802b024e01140a986790ce601a4009801101c100ae096902d022a2f8c1194029803602c4062800716de024c2528015139600044f589ef12c227dc4fa81a90e161ab427787e510061ecc4f48369045a21ac041401b80020c040f3801501620fb4062800716de12f4049821b042619dc33986790b42168c0e1808303be03a4022812701f606f402e83ef00fe047c178804b03a6013c0bf802f007e006a009c0a100ca0bc2003c0070b5a272c014914501620054062837b063e0dfc36d83670126129416c84c1024e01a400982bb00ba058419c8137207e0fbc1f1815509ae124c05380010a1e27b2014c007016216b44e583ed0002258400a89ef13f208cc4fb83ef13ea162427780808023160c0084007843602c40628015172a024c2528213038615fc0ef85a50ac6001c1bd914506fe130416c831f0df204643c480e9008a004c02e813700c60fbc000801b012e00a40158619046d00ae565827f131500a65698acd2156263200dcab313020b5c55c40078436084c2bf85a50ac615340e181df0442091405880c5060200545ca81e7000e0114093801300ba018c1f780290096074c0eb856b0002006c13a81590d9e00bc13d802b1571006e0f380150162086c5ca82130386077c003812700ba011406280130afe16942a683010052012c11081d30ad6000410a81d709820fbc034813701d2158c1228093094a0c7c02c801b04f600bc84780f300e61be413f8b97031a262200dc24d0cc6017a003c21b042615fc2d28563048a02c4062812d205a0b2c1648113022a0ae400d8006816302c457080cb017602e409680af020902364f7808d156502d606580bb01722b8400f40b1819602ec05c8ae1015304b41808104812f02a427784ed1319004604b8313002100be120802f043d01fe03f8fbc80c706cc031802881532b342798986814f083c05480ef03c209fc4d280a68153281450a8a1f14ba297c52d89710bb6191407f86190445029e6f98fcf077e3fd2048ca4f12e2285452b8a1f09d2035a047c9fb13de27d44b089f10bee27ca046ca6f150204ec55b406785a6067c260404f83ca0514027406183f6291a02fc81112f901665428aa11596059c56485971595005602c801500be01ac081807101520d4c0d5405f80b201d4057805900d60054081807105f9016605880ab002900f6038806b06d601b40d98058802b0054064803c80b301d416681e903ea05a416e403d821240b401e40438142029c134403d821200f2015c02b11661abc11c403d802a032400a80ad026a12fc2528043002a00f42d689cb01061b4c012404389761b1201ec135097e00545b28082804b00040d680d0802b00940b28015033202e405d8107018e04b200ac03d00be032c0128043002a00f40848131022604640b2807104d20164315826f058608a415c405980b20b1c2e081890571010e01e804300bf045c7c24043804a0dec065807500e200f40128165002a0004084812f026216b402b817104d213347588e1d1cbe3d4c03b80da807b00f40128270807b009401e80cb02ca04ac00a82770586010c1f9403d897e032c03a8071004a0594035816f02520dec0268572805b055c0e580d4804b017c058802500c200f40ab80b100be018401e8349005900f60358199017204c41fd8106805b0184016819b1f0900b602f83fb00c202c403a807100d6009400a81c700a21e240368067011a0adc1f9809109ea087411380b50b5a1c5401e81f50aae00b2046c3e103a9019e27f81d503b101860308025016204a41b581c680c30094058812900c20d9c0e340618162031c00a80b100ea12fc2d68025002e0da425d84a500c2087461981f903b200b2030c26b00bf02c40388025011e017c08b810b02ae0234098405f80c20584012806106ce02c403a808f16de031c3c4806b03ba06ec03381f50aae38ec02f408f80c20d9c05880250252071a02fc05700bd0186058802500c20dac08b81c680c302c403a8071004a005403081c7014a1b4c06a8269044a023c0ec835a80c31b8c1b48060816b18d413180d881630424558408d81fa0a9202fc9e513da31741c3405780be2f3a012c191021204c425d8195032600941a4816101ee2f6c03a8ba7228a01c4035801506fe1b7405782e50f7e108c02b8ad50b5a108c233845101a6017c3c9808d03fa050a046cf011da22e24723405f952e09ca02bc7bf0b5a0fcc046824700ae05fc02f81f504f22f3c12d40879482282c0c38a54804b2f6c0c88109026212ec03a807100d606540c9801502fa0b94012808704d6022c2e382dd07e6037423382c8804b18ec27f802480fb052c03e405f92f225844c3898b027625ea012c48107e6038c04684d104bd005600a80ab002a00942808b84804b0054012807100d6040c02f846502920602012c103029e04d4232811c802b0054056815b00ea009400a8071015e042409880a104d1009600a80ad08da056c00a80c300e2) (ReplayFast.packedGroup 6 0x16b4024816b037601b40088c65001e004a00cc0750376073c038816b00da004e11982570afe022c02d40118232004c24f400f800e031c00181cf00e201d4002816b00da0324007833d0452099a007c00700ea001400885630246031c02482030376005400185ad0c6218540b180390d56003c25881a08023001c03a80050b5a031c00181cf00e205ac03680230092006414080ed033e21b40088050801f07040134005800e01d407a8007018e01d4001800f003e04643c48b51224e1b741bf8004803f003c00380c7019201d40388003039e005400f901307d60f7c29885350ace079403686810282008429681e303ea12d471d8053011e45140b8401f801e001c06380750006007c01e802182ae022c17f8256803f001c063800f00ea000c00f812500a20084634837b0009008600380c7003e0144092800f00ea01c400181cf002a02bc340806d05ca052c045804d032e07d40529145027a141425a8a8e803f001c063800f00ea01c400181cf002a04c40c88113003a007c28f906f16de1994318862900520594161806d04b20ae470f831b004208c41244029800604c40c8807500e20d6c01680a4803f0054001800700ea03240078131022600740c880710052029400f86d3016e02fc3034029a28a058470f81f5096a38ec02b802913dd007e00a8003000e01d400780c7026200740c88071039e029401686d3016e08bc1ad81a30ad21b0c36081d0803b1a041648009003e058400e401f846a015200ec0010119003e00380c700ea000c0078119224e29a4327834902fa004a007c007018e003c028834900ea05f4008c007018e03240388003039e028c036400f800e01c4001801502624444089800f202614c42b3886c801f000c098811322220d2400380c7019201d403881cf0022003c28f82811c3e00840be806d041a0c1a007c00715f6000c0038011222204c41a48075002a0cf41aa8085180a07d40038075018e000c0e78071002a3184036800f0c2a12d401340118262044c0c89111069201d403881cf002a21b416480e7001200e4007c227032d001e001801d0266001c1808042801702b4003c0030a850016057807c800700c4095812900e201ac0088b6f097a00ac00384a5002a000c1b6836b0dc60da4375802f038a001402486770016077c1b681f1007230242258cf48017002c0db800e801701840ff80270d56072400f844508960734005400f80c210640af822b0a0900160a881f30c2a0da41b680c701921294002802709f2003a013c6ab0392007c55181cd004e021a007c36d007d001606380c9006a00fa001c0310022031c064812900e201ac0158007002a003c00186d305ca0014802825100f60fcc282803301e209aa019cbe3094d001600884bd0062031c094800700061b4c17280710056003c56a80c90256001401980cd03b6092c36f85e302f500ce0648015032e171c02240058082022413540038056000c0b58003005609440188129018e003c064807100d6001c0b781ef04d5000e00182170062031c095812900e200445b784bd0056005417280c10076004401880c7002a04a4172802b019204ac003802f006a12f400a812905ca0304007812b00e201ac5b783f300f606742df8005006d000e01880c70022001c01980030da6011c066809f05b9011e018807100d600ac0638007002219dc095819717c6089c15882f50591000e00a8011097a00c4063802b006601240f2867704a24014094800f019204ac038806b16de001c001819f00c2043c0be816f05ca07bc1368504806700445b7802b02fa00c400884bd15aa031c0158033008e065c36881db0219011e0198031018e04a417280c9025600440038015044e171c16e80dd0082011601a83f2808344841644033802212f401880c7002a04a417280c100e201ac015816f001e04dc0958b6f000e00cc01dc19f0c9a433429685370736026c08885050cea00de0878038806700bc0198035808e1412019c4a500c20244551823d021e185459d81ff027a07340e4801f139e062c013803301d6290444a8a19112e295403c876104a500be064802e806300445b7802b02fa001c05680b4803f09545104011800e00ac0568015098200c408c85ad003e00d41b58067037e40fc29181b30022039441182dd139500d600a802b0b5a001c05684c10062007c01a8e1f03e900d601585ad139500c608c801506da1c9c05e86d305ca00c40088197044e0b7402084a30dba1b94376803b0561007e00a84c1023200ac00f80c7006a0b341b580b302d20b940084035803e031c095807100d600542608119000e02b402283fb006a0d9c1a782e50a0900d600f807100d600ac0638007015a00542608119025601141fd816f07c20fac2d6823d094a2bec135831f043a260c282824f05ca1cac37581c500de053401b841505ba07243558077050602543f187390f161d5c8a780350b2e317a022c0c7015a00bc01fc3fb07e609ac0b78bfc805f44840d7839b04d614bc298823b004621b200fc02b000e00542608119069202b406580bb017205f400f402b805602ec05c819900ea02a2015c595000d00960d980248053025c4fc896113ea279c4fd81a70c8a2112012c1f510d5004e00a82e50305001e0038075002616b40dd802903663904012809c805301d41194013800e031c094807500e2)) (q (ReplayFast.packedGroup 3 0x1e000800502d602d2002c13f0005000600180ab0006040400480c700ea01c40358003002a06ac007814706a60d2c1ab80110556005c3c48007000a2e8c0048075018e1e2400b807100d6005400080f50466095c02d808520de273400d805503fa07b2002c0c7000601d4035807103560d4c00882ab02ae0d2c00a8005003a00e43f58120802306d43df8024801f000c00a839b07d614d408e80f88013002400181011561002e1a98002801302ac001400782260822002c0090591000e001800506da0d9c00380750149000e0058075000a000c04c836d06ce005401c84b10d55001600181cf000e01c403a80c7000a) (ReplayFast.packedGroup 1 0x3020200040ca8003001a002403a800103be070c1b3800306a608ca000c00301560014000800302d6001c06382ab00a2005c0bc800b0031))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28220 : (runProg 6 (evenMask 217) (s28220,get4 s28220 0) p28220).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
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
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h72 h76 h82 h88 h90 h92 h100 h102 h104 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u72 Z2060 72) 102) 104)
  have u112 := (R u104 (R u102 (R u72 Z2071 72) 102) 104)
  have u120 := (R u104 (R u102 (R u72 Z2072 72) 102) 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28220 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3810,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z983 24),Z5211,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2089,Z6110,Z2089,Z2089⟩,⟨(R u49 Z2932 49),(R (R Z6905 u82 82) u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4224 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1177 u88 88),Z5345,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2187,Z6260,Z2187,Z2187⟩,⟨(R Z3121 u92 92),Z7167,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z4496,(R u90 (R u76 Z497 76) 90),(R u90 (R u76 Z497 76) 90)⟩,⟨Z1465,(R Z5605 u120 120),Z1465,Z1465⟩,⟨(R u102 Z2392 102),Z6512,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u63 Z3268 63),(R Z7291 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z723 u80 80),Z5081,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1659,(R Z5872 u120 120),Z1659,Z1659⟩,⟨(R u113 Z2632 113),(R Z6694 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3581,(R Z7682 u92 92),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3860,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1046,(R Z5255 u120 120),Z1046,Z1046⟩,⟨Z2135,Z6152,Z2135,Z2135⟩,⟨(R Z2989 u26 26),Z6987,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u102 (R u72 Z277 72) 102),Z4268,(R u102 (R u72 Z277 72) 102),(R u102 (R u72 Z277 72) 102)⟩,⟨(R Z1257 u26 26),(R Z5369 u112 112),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2240,Z6310,Z2240,Z2240⟩,⟨(R u127 Z3166 127),(R (R Z7200 u82 82) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4632 u103 103),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1502,(R (R Z5684 u103 103) u120 120),Z1502,Z1502⟩,⟨(R u49 Z2510 49),(R Z6562 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3323,Z7391,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z755 79),(R Z5124 u120 120),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u36 Z1771 36),Z5992,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2682,(R Z6753 u82 82),Z2682,Z2682⟩,⟨Z3635,(R Z7739 u118 118),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3883,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1078 24),(R Z5291 u103 103),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2151,(R (R Z6188 u82 82) u92 92),Z2151,Z2151⟩,⟨(R u63 Z3019 63),(R Z7034 u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4312,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1333 90),Z5407,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R (R Z2289 u100 100) u112 112),Z6410,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨Z3210,(R Z7244 u82 82),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z634 15),(R Z4684 u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u90 Z1533 90),Z5752,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2535 113),Z6608,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3418,Z7485,Z3418,Z3418⟩⟩,⟨⟨(R Z889 u26 26),(R Z5174 u112 112),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u36 Z1832 36),Z6030,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2739 113),Z6813,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3686,Z7784,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4172,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1095,(R Z5310 u120 120),Z1095,Z1095⟩,⟨Z2171,(R Z6223 u82 82),Z2171,Z2171⟩,⟨Z3086,(R Z7117 u92 92),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z449 65),Z4362,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1390 u92 92),Z5462,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2349,(R Z6456 u92 92),Z2349,Z2349⟩,⟨(R u127 Z3251 127),(R Z7267 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z692,Z5057,Z692,Z692⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5851 u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2551 49),Z6664,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3519,(R (R Z7650 u92 92) u118 118),Z3519,Z3519⟩⟩,⟨⟨Z966,(R Z5191 u120 120),Z966,Z966⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6072,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u63 Z2826 63),(R Z6854 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3756,Z7812,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3823,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u24 Z987 24),Z5220,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2104,(R Z6122 u92 92),Z2104,Z2104⟩,⟨(R u113 Z2952 113),(R Z6912 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4236,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1184 24),Z5350,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2205,Z6272,Z2205,Z2205⟩,⟨(R u63 Z3125 63),(R Z7177 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u90 (R u76 Z501 76) 90),Z4512,(R u90 (R u76 Z501 76) 90),(R u90 (R u76 Z501 76) 90)⟩,⟨Z1478,(R Z5634 u112 112),Z1478,Z1478⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6524,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3272 63),(R Z7339 u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z5085 u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5954,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2636 113),(R Z6702 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3587,(R Z7695 u118 118),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3864,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1057,Z5261,Z1057,Z1057⟩,⟨Z2139,Z6160,Z2139,Z2139⟩,⟨(R u90 Z2995 90),Z6998,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u72 Z287 72),(R Z4282 u103 103),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u90 Z1264 90),(R (R Z5393 u103 103) u112 112),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u36 Z2244 36),Z6328,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3183,(R (R Z7229 u82 82) u92 92),Z3183,Z3183⟩⟩,⟨⟨(R u76 Z600 76),(R Z4648 u103 103),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1509,Z5700,Z1509,Z1509⟩,⟨(R u49 Z2518 49),Z6570,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3327,Z7422,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z768 15),(R Z5135 u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1782,Z6000,Z1782,Z1782⟩,⟨(R (R Z2696 u100 100) u120 120),(R Z6761 u82 82),(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,⟨Z3652,Z7756,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3930,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1082,(R Z5295 u120 120),Z1082,Z1082⟩,⟨Z2155,(R Z6198 u82 82),Z2155,Z2155⟩,⟨(R u127 Z3049 127),(R (R Z7051 u82 82) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z4324,(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R Z5412 u112 112) u120 120),(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨Z2318,Z6428,Z2318,Z2318⟩,⟨(R Z3225 u118 118),(R Z7248 u82 82),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4696 u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u90 Z1537 90),(R (R Z5836 u103 103) u120 120),(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u113 Z2539 113),Z6616,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3456,Z7592,Z3456,Z3456⟩⟩,⟨⟨Z938,Z5178,Z938,Z938⟩,⟨(R (R u36 Z1839 36) u40 40),Z6038,(R (R u36 Z1839 36) u40 40),(R (R u36 Z1839 36) u40 40)⟩,⟨Z2755,(R Z6825 u92 92),Z2755,Z2755⟩,⟨Z3704,(R Z7789 u118 118),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z4188,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),Z5315,(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨Z2175,(R Z6230 u82 82),Z2175,Z2175⟩,⟨Z3094,Z7132,Z3094,Z3094⟩⟩,⟨⟨Z459,Z4424,Z459,Z459⟩,⟨Z1401,Z5492,Z1401,Z1401⟩,⟨Z2355,(R Z6474 u92 92),Z2355,Z2355⟩,⟨(R u127 Z3255 127),(R Z7279 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z696,Z5062,Z696,Z696⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5856,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6670,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3536,(R Z7656 u92 92),Z3536,Z3536⟩⟩,⟨⟨(R u24 Z971 24),Z5196,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u102 Z1959 102),Z6084,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2860,Z6873,Z2860,Z2860⟩,⟨Z3761,Z7834,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3831,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1006,Z5240,Z1006,Z1006⟩,⟨Z2112,Z6132,Z2112,Z2112⟩,⟨(R u113 Z2958 113),(R Z6930 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z244,(R Z4244 u120 120),Z244,Z244⟩,⟨(R u24 Z1191 24),Z5357,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2214,Z6280,Z2214,Z2214⟩,⟨(R u63 Z3136 63),(R (R Z7186 u82 82) u118 118),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4536,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1491,Z5645,Z1491,Z1491⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6538,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3294 127),Z7356,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z747 79),Z5091,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5962 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u36 Z2655 36),(R Z6712 u118 118),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3596,Z7707,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3874,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1069,Z5266,Z1069,Z1069⟩,⟨Z2143,Z6168,Z2143,Z2143⟩,⟨(R u90 Z3004 90),(R Z7007 u118 118),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z300,Z4296,Z300,Z300⟩,⟨(R u90 Z1271 90),Z5397,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u36 Z2253 36),Z6336,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3195,(R (R Z7235 u82 82) u92 92),Z3195,Z3195⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u92 92),(R Z4660 u112 112),(R (R (R u76 Z614 76) u80 80) u92 92),(R (R (R u76 Z614 76) u80 80) u92 92)⟩,⟨Z1516,(R Z5735 u120 120),Z1516,Z1516⟩,⟨(R u113 Z2527 113),Z6584,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3372,Z7448,Z3372,Z3372⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5146,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6012,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2700,Z6774,Z2700,Z2700⟩,⟨Z3661,(R Z7761 u118 118),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4128,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1087 24),(R Z5300 u120 120),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2163,(R Z6210 u82 82),Z2163,Z2163⟩,⟨(R u127 Z3057 127),Z7067,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4342,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1345,(R Z5416 u120 120),Z1345,Z1345⟩,⟨Z2339,Z6436,Z2339,Z2339⟩,⟨(R Z3229 u118 118),(R Z7254 u82 82),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z659 79),Z4708,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1542,Z5841,Z1542,Z1542⟩,⟨(R u49 Z2543 49),(R Z6624 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3489,(R Z7639 u92 92),Z3489,Z3489⟩⟩,⟨⟨Z948,Z5182,Z948,Z948⟩,⟨Z1885,Z6050,Z1885,Z1885⟩,⟨(R Z2777 u38 38),Z6834,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3718,Z7793,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z178 72) 76),Z4194,(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u118 118),Z5321,(R (R (R Z1128 u82 82) u88 88) u118 118),(R (R (R Z1128 u82 82) u88 88) u118 118)⟩,⟨Z2179,Z6244,Z2179,Z2179⟩,⟨Z3100,Z7140,Z3100,Z3100⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z4452,(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨(R Z1416 u26 26),(R Z5505 u112 112),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2364,(R (R Z6486 u92 92) u118 118),Z2364,Z2364⟩,⟨(R u127 Z3259 127),(R Z7283 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z714,(R Z5069 u112 112),Z714,Z714⟩,⟨(R u24 Z1617 24),Z5862,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2597 49),Z6678,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3555,(R Z7662 u92 92),Z3555,Z3555⟩⟩,⟨⟨(R u24 Z975 24),Z5202,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u102 Z1968 102),(R Z6094 u118 118),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u24 Z2874 24),Z6878,(R u24 Z2874 24),(R u24 Z2874 24)⟩,⟨Z3765,Z7843,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3848,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1021 u88 88) u92 92),Z5246,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2130,Z6140,Z2130,Z2130⟩,⟨Z2977,(R Z6977 u92 92),Z2977,Z2977⟩⟩,⟨⟨(R Z272 u38 38),Z4252,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u24 Z1200 24),(R Z5365 u103 103),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2224,Z6290,Z2224,Z2224⟩,⟨(R u127 Z3153 127),(R Z7192 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4548,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1496,(R Z5651 u120 120),Z1496,Z1496⟩,⟨Z2477,Z6554,Z2477,Z2477⟩,⟨Z3318,(R Z7368 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z751 79),Z5100,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1755 102),Z5980,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2665,Z6743,Z2665,Z2665⟩,⟨Z3618,(R Z7725 u118 118),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3879,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1074,(R Z5287 u103 103),Z1074,Z1074⟩,⟨Z2147,(R Z6176 u82 82),Z2147,Z2147⟩,⟨(R u90 Z3009 90),Z7028,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),(R Z4304 u120 120),(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1287,Z5402,Z1287,Z1287⟩,⟨Z2271,(R Z6344 u118 118),Z2271,Z2271⟩,⟨Z3199,(R Z7239 u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z619 15),Z4672,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u90 Z1527 90),(R (R Z5747 u112 112) u120 120),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2531 113),(R Z6594 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3378,(R Z7459 u118 118),Z3378,Z3378⟩⟩,⟨⟨(R Z885 u26 26),(R Z5170 u103 103),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u36 Z1822 36),Z6020,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2712 49),Z6788,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3670,(R Z7766 u118 118),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4144,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1091 24),Z5306,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2167,(R Z6218 u82 82),Z2167,Z2167⟩,⟨Z3075,(R Z7112 u92 92),Z3075,Z3075⟩⟩,⟨⟨(R u65 Z440 65),(R Z4354 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1367,Z5453,Z1367,Z1367⟩,⟨Z2343,(R Z6444 u118 118),Z2343,Z2343⟩,⟨(R u63 Z3247 63),(R Z7260 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z688,(R Z4720 u112 112),Z688,Z688⟩,⟨Z1546,Z5846,Z1546,Z1546⟩,⟨(R u49 Z2547 49),Z6656,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3496,(R Z7646 u92 92),Z3496,Z3496⟩⟩,⟨⟨Z960,(R (R Z5187 u112 112) u120 120),Z960,Z960⟩,⟨Z1897,Z6064,Z1897,Z1897⟩,⟨(R u63 Z2814 63),Z6844,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3724,Z7803,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4208,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1167,Z5326,Z1167,Z1167⟩,⟨Z2183,Z6252,Z2183,Z2183⟩,⟨Z3114,Z7159,Z3114,Z3114⟩⟩,⟨⟨(R u76 Z486 76),Z4472,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1452,Z5596,Z1452,Z1452⟩,⟨(R u102 Z2382 102),Z6494,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3264,(R Z7287 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R Z718 u80 80),Z5073,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1629,Z5868,Z1629,Z1629⟩,⟨(R u113 Z2621 113),Z6686,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3561,(R Z7678 u92 92),Z3561,Z3561⟩⟩,⟨⟨Z979,Z5206,Z979,Z979⟩,⟨(R Z2001 u40 40),(R Z6102 u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2920 49),(R Z6889 u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3813,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z984,Z5215,Z984,Z984⟩,⟨Z2093,Z6112,Z2093,Z2093⟩,⟨(R u113 Z2943 113),(R Z6906 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4228,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1179 u88 88),Z5346,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2188,Z6262,Z2188,Z2188⟩,⟨(R Z3122 u92 92),Z7169,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u76 Z498 76),(R Z4500 u112 112),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1468,Z5606,Z1468,Z1468⟩,⟨(R u102 Z2394 102),Z6514,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3269 63),(R (R Z7292 u82 82) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z726 15),Z5082,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5891,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2633 113),(R Z6696 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3582,(R (R Z7683 u92 92) u118 118),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3861,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1048,Z5256,Z1048,Z1048⟩,⟨Z2136,Z6154,Z2136,Z2136⟩,⟨(R Z2990 u26 26),(R Z6990 u118 118),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u102 Z283 102),Z4270,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1259 u26 26),(R Z5370 u120 120),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2241,Z6312,Z2241,Z2241⟩,⟨Z3175,(R Z7201 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4636 u103 103) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1503,Z5693,Z1503,Z1503⟩,⟨(R u49 Z2511 49),(R Z6564 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3324,Z7392,Z3324,Z3324⟩⟩,⟨⟨(R (R u79 Z757 79) u80 80),Z5125,(R (R u79 Z757 79) u80 80),(R (R u79 Z757 79) u80 80)⟩,⟨(R u36 Z1772 36),Z5994,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2688,(R Z6754 u82 82),Z2688,Z2688⟩,⟨Z3637,Z7743,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3885,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1079 24),Z5292,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2152,(R Z6190 u82 82),Z2152,Z2152⟩,⟨(R u63 Z3024 63),(R Z7044 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u72 Z380 72),Z4318,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),(R Z5409 u120 120),(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨Z2295,Z6412,Z2295,Z2295⟩,⟨Z3216,(R Z7245 u82 82),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z645 79),Z4686,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1534,(R Z5831 u103 103),Z1534,Z1534⟩,⟨(R u113 Z2536 113),Z6610,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3420,(R Z7486 u118 118),Z3420,Z3420⟩⟩,⟨⟨Z917,(R Z5175 u120 120),Z917,Z917⟩,⟨(R u36 Z1833 36),Z6032,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u113 Z2743 113),(R Z6820 u92 92),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3697,Z7786,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4176 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1096,(R Z5311 u120 120),Z1096,Z1096⟩,⟨Z2172,(R Z6224 u82 82),Z2172,Z2172⟩,⟨Z3087,(R Z7126 u118 118),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z450 65),Z4364,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1392 u92 92),Z5463,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2351,(R Z6460 u92 92),Z2351,Z2351⟩,⟨(R u127 Z3252 127),(R Z7269 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z693,Z5058,Z693,Z693⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5853 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2569 113),(R Z6666 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3521,(R Z7651 u92 92),Z3521,Z3521⟩⟩,⟨⟨Z967,Z5192,Z967,Z967⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6078,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u127 Z2847 127),Z6858,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3758,Z7814,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3827,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z988 24),Z5221,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2107,(R Z6124 u92 92),Z2107,Z2107⟩,⟨(R u113 Z2953 113),(R Z6914 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4238 u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1186 24),Z5351,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2210,Z6274,Z2210,Z2210⟩,⟨(R u63 Z3126 63),(R Z7183 u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4524 u103 103),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1481,Z5636,Z1481,Z1481⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6530,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3273 63),(R Z7340 u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z732 15),Z5086,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5956,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2645,(R Z6704 u118 118),Z2645,Z2645⟩,⟨Z3589,Z7696,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z35,Z3866,Z35,Z35⟩,⟨Z1059,Z5262,Z1059,Z1059⟩,⟨Z2140,(R Z6162 u118 118),Z2140,Z2140⟩,⟨(R u90 Z3001 90),(R Z6999 u118 118),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u102 (R u72 Z288 72) 102),(R Z4284 u103 103),(R u102 (R u72 Z288 72) 102),(R u102 (R u72 Z288 72) 102)⟩,⟨(R u90 Z1265 90),(R (R Z5394 u103 103) u120 120),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u36 Z2247 36),Z6330,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3186,(R (R Z7232 u82 82) u92 92),Z3186,Z3186⟩⟩,⟨⟨(R u76 Z606 76),Z4651,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1510,(R (R Z5702 u112 112) u120 120),Z1510,Z1510⟩,⟨(R u49 Z2524 49),Z6572,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3328,(R Z7429 u92 92),Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5141,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1783,Z6006,Z1783,Z1783⟩,⟨(R Z2697 u100 100),(R (R Z6762 u82 82) u118 118),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3654,Z7758,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z88,Z3954,Z88,Z88⟩,⟨Z1083,Z5296,Z1083,Z1083⟩,⟨Z2156,(R Z6200 u82 82),Z2156,Z2156⟩,⟨(R u127 Z3050 127),Z7058,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4326,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),(R Z5413 u112 112),(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨Z2319,Z6430,Z2319,Z2319⟩,⟨Z3226,(R Z7251 u82 82),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z656 79),(R Z4700 u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u90 Z1538 90),Z5838,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2540 113),Z6618,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3458,Z7600,Z3458,Z3458⟩⟩,⟨⟨Z939,(R Z5179 u112 112),Z939,Z939⟩,⟨(R (R u36 Z1840 36) u40 40),Z6040,(R (R u36 Z1840 36) u40 40),(R (R u36 Z1840 36) u40 40)⟩,⟨Z2768,(R Z6826 u92 92),Z2768,Z2768⟩,⟨Z3707,Z7790,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),Z4190,(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,⟨(R (R (R Z1125 u82 82) u88 88) u118 118),Z5316,(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨Z2176,(R Z6232 u82 82),Z2176,Z2176⟩,⟨Z3095,Z7133,Z3095,Z3095⟩⟩,⟨⟨Z466,Z4428,Z466,Z466⟩,⟨Z1403,Z5493,Z1403,Z1403⟩,⟨Z2358,(R Z6476 u92 92),Z2358,Z2358⟩,⟨(R u127 Z3256 127),(R Z7280 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z697,(R Z5065 u103 103),Z697,Z697⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5859 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2594,Z6672,Z2594,Z2594⟩,⟨Z3546,(R Z7657 u92 92),Z3546,Z3546⟩⟩,⟨⟨Z972,Z5197,Z972,Z972⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6088,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u24 Z2863 24),Z6874,(R u24 Z2863 24),(R u24 Z2863 24)⟩,⟨Z3762,Z7836,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3842,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),Z5241,(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨Z2116,Z6134,Z2116,Z2116⟩,⟨Z2961,(R Z6934 u92 92),Z2961,Z2961⟩⟩,⟨⟨Z247,Z4248,Z247,Z247⟩,⟨(R u24 Z1193 24),Z5358,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2217,Z6282,Z2217,Z2217⟩,⟨(R u63 Z3140 63),(R Z7187 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4540 u112 112),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1493,(R (R Z5647 u112 112) u120 120),Z1493,Z1493⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6540,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3297 127),Z7357,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z748 79),Z5095,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1712,(R Z5964 u82 82),Z1712,Z1712⟩,⟨Z2658,(R Z6714 u82 82),Z2658,Z2658⟩,⟨Z3602,(R Z7721 u118 118),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1070,Z5267,Z1070,Z1070⟩,⟨Z2144,(R Z6170 u82 82),Z2144,Z2144⟩,⟨(R u90 Z3006 90),Z7022,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4298 u112 112),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1273,(R Z5399 u112 112),Z1273,Z1273⟩,⟨Z2254,Z6338,Z2254,Z2254⟩,⟨Z3196,(R (R (R Z7236 u82 82) u92 92) u118 118),Z3196,Z3196⟩⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u92 92),(R Z4664 u120 120),(R (R (R u76 Z616 76) u80 80) u92 92),(R (R (R u76 Z616 76) u80 80) u92 92)⟩,⟨Z1520,Z5736,Z1520,Z1520⟩,⟨(R u113 Z2528 113),Z6588,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3373,Z7450,Z3373,Z3373⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5147,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1817 u103 103),Z6014,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2705 49),Z6776,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3665,Z7762,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4130,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1088 24),Z5301,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2164,(R Z6212 u82 82),Z2164,Z2164⟩,⟨(R u127 Z3062 127),(R Z7107 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4344,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1362,Z5417,Z1362,Z1362⟩,⟨Z2340,Z6438,Z2340,Z2340⟩,⟨(R u63 Z3233 63),(R (R Z7255 u82 82) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4712 u112 112) u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u90 Z1543 90),Z5842,(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u49 Z2544 49),Z6626,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3491,(R Z7640 u92 92),Z3491,Z3491⟩⟩,⟨⟨Z949,(R Z5183 u112 112),Z949,Z949⟩,⟨Z1891,(R Z6054 u92 92),Z1891,Z1891⟩,⟨(R Z2778 u38 38),(R Z6837 u118 118),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3719,(R Z7794 u118 118),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4196,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1129,(R Z5323 u112 112),Z1129,Z1129⟩,⟨Z2180,(R Z6246 u92 92),Z2180,Z2180⟩,⟨Z3105,Z7142,Z3105,Z3105⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z4456 u112 112),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R (R Z1418 u12 12) u26 26),(R Z5506 u120 120),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2367,(R (R Z6488 u92 92) u118 118),Z2367,Z2367⟩,⟨(R u127 Z3260 127),(R Z7284 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z715,(R Z5070 u120 120),Z715,Z715⟩,⟨(R u24 Z1620 24),(R Z5864 u112 112),(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u49 Z2598 49),Z6680,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3557,(R Z7673 u92 92),Z3557,Z3557⟩⟩,⟨⟨(R u24 Z976 24),Z5203,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z6096 u118 118),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R Z2880 u40 40),(R Z6879 u118 118),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3767,(R Z7844 u118 118),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3849,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),Z5247,(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2131,Z6146,Z2131,Z2131⟩,⟨Z2979,(R Z6978 u92 92),Z2979,Z2979⟩⟩,⟨⟨(R (R Z273 u8 8) u38 38),Z4254,(R (R Z273 u8 8) u38 38),(R (R Z273 u8 8) u38 38)⟩,⟨(R u24 (R Z1203 u8 8) 24),Z5366,(R u24 (R Z1203 u8 8) 24),(R u24 (R Z1203 u8 8) 24)⟩,⟨Z2236,Z6292,Z2236,Z2236⟩,⟨(R u127 Z3154 127),(R Z7193 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4552,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1497,Z5656,Z1497,Z1497⟩,⟨(R Z2478 u40 40),Z6556,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3319,Z7383,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z752 79),Z5101,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1762 u100 100),(R Z5982 u92 92),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u36 Z2666 36),(R Z6748 u82 82),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3619,(R Z7728 u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3880,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1075,(R (R Z5288 u103 103) u112 112),Z1075,Z1075⟩,⟨Z2148,(R Z6182 u82 82),Z2148,Z2148⟩,⟨(R u90 Z3010 90),(R Z7029 u118 118),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z4305,(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨(R u90 Z1320 90),(R Z5404 u112 112),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u76 Z2272 76),Z6348,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3200,(R Z7240 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z620 15),Z4676,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1530,(R Z5748 u112 112),Z1530,Z1530⟩,⟨(R u113 Z2532 113),(R Z6596 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3380,Z7474,Z3380,Z3380⟩⟩,⟨⟨(R Z886 u26 26),(R Z5171 u103 103),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u36 Z1826 36),(R Z6024 u118 118),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u49 Z2717 49),(R Z6791 u118 118),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3680,Z7767,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4148,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1092 24),(R (R Z5307 u112 112) u120 120),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2168,(R Z6220 u82 82),Z2168,Z2168⟩,⟨Z3080,(R Z7113 u92 92),Z3080,Z3080⟩⟩,⟨⟨(R u65 Z441 65),(R Z4356 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1381,Z5457,Z1381,Z1381⟩,⟨Z2345,Z6448,Z2345,Z2345⟩,⟨(R u127 Z3248 127),(R Z7262 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z689,(R Z4724 u120 120),Z689,Z689⟩,⟨Z1550,(R (R Z5847 u112 112) u120 120),Z1550,Z1550⟩,⟨(R u49 Z2548 49),Z6658,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3498,(R Z7647 u92 92),Z3498,Z3498⟩⟩,⟨⟨Z961,(R Z5188 u112 112),Z961,Z961⟩,⟨(R u102 Z1906 102),Z6066,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2815 63),(R Z6846 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3733,Z7807,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4210,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1168,Z5340,Z1168,Z1168⟩,⟨Z2184,Z6254,Z2184,Z2184⟩,⟨Z3118,Z7162,Z3118,Z3118⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),(R Z4484 u103 103),(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,⟨Z1454,Z5597,Z1454,Z1454⟩,⟨(R u102 Z2383 102),Z6496,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3265 63),(R (R Z7288 u82 82) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z719 u80 80),Z5075,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R (R Z1653 u80 80) u88 88) u92 92),(R (R Z5869 u112 112) u120 120),(R (R (R Z1653 u80 80) u88 88) u92 92),(R (R (R Z1653 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2622 113),Z6688,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3572,(R Z7679 u92 92),Z3572,Z3572⟩⟩,⟨⟨Z980,Z5207,Z980,Z980⟩,⟨(R Z2002 u40 40),(R Z6104 u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2921 49),Z6891,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3816,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z985,(R Z5218 u112 112),Z985,Z985⟩,⟨Z2095,Z6118,Z2095,Z2095⟩,⟨(R u113 Z2946 113),(R Z6907 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4230,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1180 u88 88),(R Z5348 u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2189,Z6264,Z2189,Z2189⟩,⟨(R Z3123 u92 92),Z7171,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),(R Z4504 u120 120),(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,⟨Z1470,Z5607,Z1470,Z1470⟩,⟨(R Z2397 u112 112),Z6516,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u63 Z3270 63),Z7302,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z727 15),Z5083,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5934,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2634 113),Z6698,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3585,(R (R Z7685 u92 92) u118 118),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3862,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1051,Z5257,Z1051,Z1051⟩,⟨Z2137,Z6156,Z2137,Z2137⟩,⟨(R Z2991 u26 26),Z6992,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u72 Z284 72),Z4271,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R Z1260 u26 26),Z5371,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2242,Z6314,Z2242,Z2242⟩,⟨Z3177,(R (R Z7227 u82 82) u92 92),Z3177,Z3177⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4640 u103 103) u120 120),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1504,(R Z5695 u120 120),Z1504,Z1504⟩,⟨(R u49 Z2514 49),Z6566,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3325,Z7413,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z761 15),Z5126,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1773 36),Z5996,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R Z2694 u100 100) u120 120),(R Z6755 u82 82),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3639,Z7754,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3886,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1080 24),Z5293,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2153,(R Z6194 u82 82),Z2153,Z2153⟩,⟨(R u63 Z3025 63),(R Z7048 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z4320,(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),Z5410,(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨Z2300,Z6416,Z2300,Z2300⟩,⟨Z3222,(R (R Z7246 u82 82) u118 118),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z646 79),Z4688,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1535,(R (R Z5833 u103 103) u112 112),Z1535,Z1535⟩,⟨(R u113 Z2537 113),Z6612,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3451,(R Z7573 u92 92),Z3451,Z3451⟩⟩,⟨⟨Z922,Z5176,Z922,Z922⟩,⟨(R u36 Z1834 36),(R Z6034 u82 82),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2744 113),(R Z6823 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3701,Z7787,Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z139,(R Z4180 u120 120),Z139,Z139⟩,⟨Z1110,Z5312,Z1110,Z1110⟩,⟨Z2173,(R (R Z6226 u82 82) u118 118),Z2173,Z2173⟩,⟨Z3091,Z7127,Z3091,Z3091⟩⟩,⟨⟨(R u65 Z452 65),Z4366,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1393,(R Z5490 u112 112),Z1393,Z1393⟩,⟨Z2352,(R Z6470 u92 92),Z2352,Z2352⟩,⟨(R u127 Z3253 127),(R Z7271 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z694,Z5060,Z694,Z694⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5854 u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2570 113),(R Z6668 u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3524,(R Z7654 u92 92),Z3524,Z3524⟩⟩,⟨⟨Z969,Z5193,Z969,Z969⟩,⟨(R u102 Z1955 102),Z6080,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2850 127),Z6869,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3759,(R Z7817 u118 118),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3829,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 Z989 24),Z5235,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2108,Z6128,Z2108,Z2108⟩,⟨(R u113 Z2955 113),(R (R Z6915 u82 82) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4240 u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 Z1187 24),Z5352,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2211,Z6276,Z2211,Z2211⟩,⟨(R u63 Z3127 63),(R Z7184 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z512,Z4528,Z512,Z512⟩,⟨Z1482,Z5637,Z1482,Z1482⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6534,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3274 63),Z7348,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z735 15),Z5087,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5958,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2647,Z6706,Z2647,Z2647⟩,⟨Z3591,Z7700,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1063,(R Z5264 u112 112),Z1063,Z1063⟩,⟨Z2141,(R Z6164 u118 118),Z2141,Z2141⟩,⟨Z3002,Z7004,Z3002,Z3002⟩⟩,⟨⟨(R u102 (R u72 Z289 72) 102),Z4288,(R u102 (R u72 Z289 72) 102),(R u102 (R u72 Z289 72) 102)⟩,⟨(R u90 Z1267 90),(R Z5395 u103 103),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2248,Z6332,Z2248,Z2248⟩,⟨Z3189,(R (R Z7233 u82 82) u92 92),Z3189,Z3189⟩⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z4652,(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,⟨Z1514,(R Z5703 u112 112),Z1514,Z1514⟩,⟨(R u113 Z2525 113),Z6580,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3352,(R (R Z7432 u92 92) u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5143,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1812 u100 100) u103 103),Z6008,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R (R Z2698 u100 100) u120 120),(R Z6763 u82 82),(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,⟨Z3656,Z7759,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3970,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1085,Z5297,Z1085,Z1085⟩,⟨Z2159,(R Z6202 u82 82),Z2159,Z2159⟩,⟨(R u127 Z3051 127),Z7062,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z406,Z4328,Z406,Z406⟩,⟨Z1341,(R Z5414 u112 112),Z1341,Z1341⟩,⟨Z2326,Z6432,Z2326,Z2326⟩,⟨(R Z3227 u118 118),(R Z7252 u82 82),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z657 79),Z4701,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u90 Z1539 90),(R Z5839 u112 112),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2541,Z6620,Z2541,Z2541⟩,⟨Z3460,Z7629,Z3460,Z3460⟩⟩,⟨⟨Z940,(R Z5180 u120 120),Z940,Z940⟩,⟨(R (R u36 Z1843 36) u40 40),Z6042,(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨Z2775,(R (R Z6827 u92 92) u118 118),Z2775,Z2775⟩,⟨Z3710,Z7791,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4191,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z5319 u103 103),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2177,Z6234,Z2177,Z2177⟩,⟨Z3096,Z7134,Z3096,Z3096⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R Z4440 u103 103),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨Z1412,(R (R Z5503 u112 112) u120 120),Z1412,Z1412⟩,⟨Z2360,(R Z6478 u92 92),Z2360,Z2360⟩,⟨(R u127 Z3257 127),(R (R Z7281 u82 82) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z704,Z5066,Z704,Z704⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5860 u120 120),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2595 49),Z6674,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3551,(R (R Z7658 u92 92) u118 118),Z3551,Z3551⟩⟩,⟨⟨Z973,(R Z5200 u103 103),Z973,Z973⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6090,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u24 Z2866 24),Z6875,(R u24 Z2866 24),(R u24 Z2866 24)⟩,⟨Z3763,Z7839,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3845,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),(R Z5243 u112 112),(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2122,Z6136,Z2122,Z2122⟩,⟨Z2965,(R Z6944 u118 118),Z2965,Z2965⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4249,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u24 Z1195 24),(R Z5359 u112 112),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2218,Z6284,Z2218,Z2218⟩,⟨(R u127 Z3151 127),(R (R Z7190 u82 82) u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4542 u120 120),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1494,(R Z5648 u112 112),Z1494,Z1494⟩,⟨(R Z2475 u40 40),Z6548,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R (R Z3316 u112 112) u120 120),(R Z7360 u118 118),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨(R u79 Z749 79),(R Z5098 u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1727 36),Z5966,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u36 Z2661 36),Z6726,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3613,Z7722,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3876,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1071,(R Z5285 u103 103),Z1071,Z1071⟩,⟨Z2145,(R Z6172 u82 82),Z2145,Z2145⟩,⟨(R u90 Z3007 90),Z7026,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4300 u112 112),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1274,(R Z5400 u120 120),Z1274,Z1274⟩,⟨(R u36 Z2256 36),Z6340,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3197,(R (R Z7237 u82 82) u92 92),Z3197,Z3197⟩⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u92 92),Z4665,(R (R (R u76 Z617 76) u80 80) u92 92),(R (R (R u76 Z617 76) u80 80) u92 92)⟩,⟨(R Z1521 u26 26),Z5737,(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u113 Z2529 113),Z6590,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3375,(R Z7451 u118 118),Z3375,Z3375⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5167 u103 103),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1820 36),Z6016,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u49 Z2706 49),(R Z6777 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3666,Z7763,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4132,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1089 24),Z5302,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2165,(R Z6214 u82 82),Z2165,Z2165⟩,⟨(R u127 Z3063 127),(R Z7108 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4348,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1364,Z5436,Z1364,Z1364⟩,⟨Z2341,Z6440,Z2341,Z2341⟩,⟨(R u63 Z3237 63),(R Z7256 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z669,(R Z4714 u112 112),Z669,Z669⟩,⟨(R u90 Z1544 90),(R Z5843 u112 112),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u49 Z2545 49),Z6628,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3493,(R (R Z7641 u92 92) u118 118),Z3493,Z3493⟩⟩,⟨⟨Z950,Z5185,Z950,Z950⟩,⟨(R Z1894 u38 38),(R Z6056 u92 92),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2779 u38 38),Z6842,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3721,Z7795,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z184 72) 76),Z4202,(R u76 (R u72 Z184 72) 76),(R u76 (R u72 Z184 72) 76)⟩,⟨(R u24 Z1130 24),(R Z5324 u120 120),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2181,(R Z6248 u92 92),Z2181,Z2181⟩,⟨Z3109,Z7147,Z3109,Z3109⟩⟩,⟨⟨(R Z484 u26 26),(R Z4460 u120 120),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R (R Z1420 u12 12) u26 26),(R Z5507 u120 120),(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨(R u102 Z2379 102),(R Z6490 u92 92),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3261 127),(R (R Z7285 u82 82) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z716,Z5071,Z716,Z716⟩,⟨(R u24 Z1623 24),(R Z5865 u112 112),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u49 Z2610 49),(R Z6682 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3559,(R Z7675 u92 92),Z3559,Z3559⟩⟩,⟨⟨(R u24 Z977 24),(R Z5204 u112 112),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1989,Z6098,Z1989,Z1989⟩,⟨Z2912,Z6880,Z2912,Z2912⟩,⟨Z3771,(R Z7849 u118 118),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,Z5251,Z1023,Z1023⟩,⟨Z2133,Z6148,Z2133,Z2133⟩,⟨Z2986,(R Z6979 u92 92),Z2986,Z2986⟩⟩,⟨⟨(R u72 Z275 72),Z4256,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1235,Z5367,Z1235,Z1235⟩,⟨Z2237,Z6298,Z2237,Z2237⟩,⟨(R u127 Z3163 127),(R Z7197 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4624 u103 103),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1499,Z5662,Z1499,Z1499⟩,⟨(R Z2479 u40 40),Z6558,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3320,Z7387,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z753 79),Z5115,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1765,(R Z5984 u92 92),Z1765,Z1765⟩,⟨(R u36 Z2667 36),(R Z6749 u82 82),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3620,(R Z7730 u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1076,(R (R Z5289 u103 103) u120 120),Z1076,Z1076⟩,⟨Z2149,(R Z6184 u82 82),Z2149,Z2149⟩,⟨Z3012,Z7030,Z3012,Z3012⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z4306,(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨(R u90 Z1321 90),(R Z5405 u120 120),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u76 Z2278 76),(R Z6402 u92 92),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3201,(R Z7242 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z621 15),(R Z4678 u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u90 Z1531 90),(R Z5750 u120 120),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u113 Z2533 113),Z6598,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3412,Z7480,Z3412,Z3412⟩⟩,⟨⟨Z887,Z5172,Z887,Z887⟩,⟨(R u36 Z1827 36),Z6026,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u49 Z2719 49),Z6808,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3683,(R Z7768 u118 118),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4164,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1093,(R Z5308 u112 112),Z1093,Z1093⟩,⟨Z2169,(R Z6221 u82 82),Z2169,Z2169⟩,⟨Z3084,(R Z7114 u92 92),Z3084,Z3084⟩⟩,⟨⟨(R u65 Z446 65),(R Z4358 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1388 u92 92),(R Z5460 u112 112),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2347,(R Z6450 u92 92),Z2347,Z2347⟩,⟨(R u127 Z3249 127),(R (R Z7263 u82 82) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z690,(R Z4728 u120 120),Z690,Z690⟩,⟨Z1553,(R Z5848 u112 112),Z1553,Z1553⟩,⟨(R u49 Z2549 49),Z6660,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3500,(R Z7648 u92 92),Z3500,Z3500⟩⟩,⟨⟨Z964,(R Z5189 u112 112),Z964,Z964⟩,⟨(R Z1923 u103 103),Z6068,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u63 Z2823 63),Z6847,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3735,Z7808,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4212,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1174,Z5341,Z1174,Z1174⟩,⟨Z2185,Z6256,Z2185,Z2185⟩,⟨(R Z3119 u92 92),Z7163,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u76 Z489 76),Z4488,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1456,Z5601,Z1456,Z1456⟩,⟨Z2384,Z6500,Z2384,Z2384⟩,⟨(R u63 Z3266 63),(R Z7289 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z720 u80 80),Z5077,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5870 u112 112) u120 120),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2623 113),Z6690,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3575,(R (R Z7680 u92 92) u118 118),Z3575,Z3575⟩⟩,⟨⟨(R u24 Z981 24),Z5209,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2083,Z6106,Z2083,Z2083⟩,⟨(R u49 Z2926 49),Z6896,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3817,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z986,(R Z5219 u120 120),Z986,Z986⟩,⟨Z2096,Z6120,Z2096,Z2096⟩,⟨(R u113 Z2947 113),(R Z6908 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4232,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1183 24),(R Z5349 u120 120),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2191,Z6270,Z2191,Z2191⟩,⟨Z3124,(R (R Z7176 u82 82) u92 92),Z3124,Z3124⟩⟩,⟨⟨(R u76 Z500 76),Z4508,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1471,Z5633,Z1471,Z1471⟩,⟨Z2401,Z6522,Z2401,Z2401⟩,⟨(R u63 Z3271 63),(R Z7338 u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z5084 u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5943,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2635 113),Z6700,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3586,Z7692,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3863,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1052,(R Z5260 u103 103),Z1052,Z1052⟩,⟨Z2138,Z6158,Z2138,Z2138⟩,⟨Z2994,Z6996,Z2994,Z2994⟩⟩,⟨⟨(R u102 (R u72 Z286 72) 102),Z4272,(R u102 (R u72 Z286 72) 102),(R u102 (R u72 Z286 72) 102)⟩,⟨(R u90 Z1262 90),Z5372,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2243,Z6326,Z2243,Z2243⟩,⟨Z3182,(R (R Z7228 u82 82) u92 92),Z3182,Z3182⟩⟩,⟨⟨(R u76 Z595 76),(R Z4644 u103 103),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1508,(R Z5699 u120 120),Z1508,Z1508⟩,⟨(R u49 Z2515 49),Z6568,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3326,Z7417,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z762 15),Z5127,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u36 Z1774 36),Z5998,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R Z2695 u120 120),(R Z6759 u82 82),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3641,Z7755,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3926,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1081,(R Z5294 u112 112),Z1081,Z1081⟩,⟨Z2154,(R Z6196 u82 82),Z2154,Z2154⟩,⟨(R u63 Z3037 63),(R Z7050 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z4322,(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨(R (R u90 Z1337 90) u92 92),Z5411,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2312,Z6426,Z2312,Z2312⟩,⟨(R Z3224 u118 118),(R Z7247 u82 82),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z647 79),Z4692,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1536,(R (R Z5834 u103 103) u112 112),Z1536,Z1536⟩,⟨(R u113 Z2538 113),Z6614,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3452,(R Z7574 u92 92),Z3452,Z3452⟩⟩,⟨⟨Z935,Z5177,Z935,Z935⟩,⟨(R u36 Z1838 36),(R Z6036 u82 82),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u113 Z2745 113),(R Z6824 u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3703,Z7788,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z141,Z4184,Z141,Z141⟩,⟨(R (R Z1123 u82 82) u88 88),Z5314,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2174,(R (R Z6228 u82 82) u118 118),Z2174,Z2174⟩,⟨Z3092,Z7131,Z3092,Z3092⟩⟩,⟨⟨Z455,Z4368,Z455,Z455⟩,⟨Z1399,(R Z5491 u120 120),Z1399,Z1399⟩,⟨Z2354,(R Z6472 u92 92),Z2354,Z2354⟩,⟨(R u127 Z3254 127),(R Z7278 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z695,Z5061,Z695,Z695⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5855,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2575 113),Z6669,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3525,(R Z7655 u92 92),Z3525,Z3525⟩⟩,⟨⟨Z970,Z5195,Z970,Z970⟩,⟨(R u102 Z1957 102),Z6082,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2855 u103 103) u120 120),Z6870,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,⟨Z3760,Z7833,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3830,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z990,Z5236,Z990,Z990⟩,⟨Z2109,Z6130,Z2109,Z2109⟩,⟨(R u113 Z2956 113),(R Z6916 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4242 u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1189 24),(R Z5355 u103 103),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2212,Z6278,Z2212,Z2212⟩,⟨(R u63 Z3128 63),(R Z7185 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4532,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1490,(R Z5639 u112 112),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6536,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3291 127),(R Z7351 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z741 15),Z5089,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5960,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2652,Z6708,Z2652,Z2652⟩,⟨Z3595,(R Z7703 u118 118),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3873,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1065,(R Z5265 u120 120),Z1065,Z1065⟩,⟨Z2142,Z6166,Z2142,Z2142⟩,⟨Z3003,Z7006,Z3003,Z3003⟩⟩,⟨⟨(R u102 Z293 102),Z4292,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u90 Z1268 90),(R Z5396 u103 103),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u36 Z2250 36),Z6334,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3194,(R (R Z7234 u82 82) u92 92),Z3194,Z3194⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4656,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨Z1515,(R Z5705 u120 120),Z1515,Z1515⟩,⟨(R u113 Z2526 113),Z6582,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3357,(R Z7442 u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5145 u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6010,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R (R Z2699 u100 100) u120 120),(R Z6767 u92 92),(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩,⟨Z3658,Z7760,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4124,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1086,(R Z5299 u112 112),Z1086,Z1086⟩,⟨Z2162,(R Z6204 u82 82),Z2162,Z2162⟩,⟨(R u127 Z3056 127),Z7063,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4340 u103 103),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1343,(R Z5415 u120 120),Z1343,Z1343⟩,⟨Z2327,Z6434,Z2327,Z2327⟩,⟨(R Z3228 u118 118),(R Z7253 u82 82),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z658 79),Z4704,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1541,(R Z5840 u120 120),Z1541,Z1541⟩,⟨(R u49 Z2542 49),(R Z6622 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3488,(R Z7638 u92 92),Z3488,Z3488⟩⟩,⟨⟨Z941,Z5181,Z941,Z941⟩,⟨Z1871,Z6044,Z1871,Z1871⟩,⟨(R Z2776 u38 38),(R Z6828 u92 92),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3716,(R Z7792 u118 118),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4192,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R (R Z1127 u82 82) u118 118),Z5320,(R (R Z1127 u82 82) u118 118),(R (R Z1127 u82 82) u118 118)⟩,⟨Z2178,Z6242,Z2178,Z2178⟩,⟨Z3097,Z7136,Z3097,Z3097⟩⟩,⟨⟨(R Z481 u12 12),Z4444,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R (R Z1415 u12 12) u26 26),(R Z5504 u112 112),(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨Z2361,(R Z6482 u92 92),Z2361,Z2361⟩,⟨(R u127 Z3258 127),(R Z7282 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z705,Z5068,Z705,Z705⟩,⟨Z1606,(R Z5861 u120 120),Z1606,Z1606⟩,⟨(R u49 Z2596 49),Z6676,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3553,(R Z7659 u92 92),Z3553,Z3553⟩⟩,⟨⟨Z974,Z5201,Z974,Z974⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6092,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u24 Z2872 24),Z6877,(R u24 Z2872 24),(R u24 Z2872 24)⟩,⟨Z3764,Z7841,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3847,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1020 u82 82) u92 92),(R Z5244 u120 120),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨Z2125,Z6138,Z2125,Z2125⟩,⟨Z2976,(R Z6971 u92 92),Z2976,Z2976⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4251,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u24 Z1197 24),(R Z5360 u120 120),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2219,(R Z6286 u118 118),Z2219,Z2219⟩,⟨(R u127 Z3152 127),(R Z7191 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4544 u120 120),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1495,(R Z5649 u112 112),Z1495,Z1495⟩,⟨(R Z2476 u40 40),Z6552,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3317,Z7361,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z750 79),(R Z5099 u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1737 u38 38),Z5968,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u36 Z2664 36),(R Z6729 u118 118),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3616,Z7723,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3878,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1072,(R Z5286 u103 103),Z1072,Z1072⟩,⟨Z2146,(R Z6174 u82 82),Z2146,Z2146⟩,⟨Z3008,Z7027,Z3008,Z3008⟩⟩,⟨⟨(R u15 Z320 15),(R Z4302 u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1277,Z5401,Z1277,Z1277⟩,⟨(R u36 Z2259 36),(R Z6342 u118 118),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3198,(R Z7238 u82 82),Z3198,Z3198⟩⟩,⟨⟨Z618,Z4668,Z618,Z618⟩,⟨(R Z1522 u26 26),Z5746,(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u113 Z2530 113),Z6592,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3376,Z7456,Z3376,Z3376⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5169 u103 103) u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1821 36),Z6018,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2707 49),Z6778,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3668,Z7765,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4140,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1090 24),(R Z5303 u112 112),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2166,(R Z6216 u82 82),Z2166,Z2166⟩,⟨Z3071,(R Z7109 u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z437 65),Z4352,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1366,Z5443,Z1366,Z1366⟩,⟨Z2342,(R Z6442 u118 118),Z2342,Z2342⟩,⟨(R u63 Z3238 63),(R Z7259 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z671,(R Z4716 u112 112),Z671,Z671⟩,⟨(R u90 Z1545 90),Z5845,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2546 49),Z6654,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3495,(R Z7643 u92 92),Z3495,Z3495⟩⟩,⟨⟨Z951,Z5186,Z951,Z951⟩,⟨(R Z1896 u38 38),Z6062,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2806,Z6843,Z2806,Z2806⟩,⟨Z3722,(R Z7796 u118 118),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z194,Z4204,Z194,Z194⟩,⟨Z1155,Z5325,Z1155,Z1155⟩,⟨Z2182,Z6250,Z2182,Z2182⟩,⟨Z3111,Z7158,Z3111,Z3111⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4468,(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨Z1447,Z5587,Z1447,Z1447⟩,⟨Z2381,(R Z6492 u92 92),Z2381,Z2381⟩,⟨(R u127 Z3263 127),(R Z7286 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z717,Z5072,Z717,Z717⟩,⟨(R u24 Z1624 24),(R Z5866 u120 120),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨Z2619,(R Z6684 u118 118),Z2619,Z2619⟩,⟨Z3560,(R Z7677 u92 92),Z3560,Z3560⟩⟩,⟨⟨Z978,(R Z5205 u120 120),Z978,Z978⟩,⟨(R Z1998 u40 40),Z6100,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u49 Z2917 49),(R Z6881 u118 118),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3773,(R Z7851 u118 118),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3858,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1025,(R Z5254 u112 112),Z1025,Z1025⟩,⟨Z2134,Z6150,Z2134,Z2134⟩,⟨(R Z2987 u26 26),(R (R Z6980 u92 92) u118 118),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u72 Z276 72),Z4264,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R Z1256 u26 26),Z5368,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2238,(R Z6302 u92 92),Z2238,Z2238⟩,⟨(R u127 Z3165 127),(R Z7199 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4628 u103 103),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1500,(R Z5682 u103 103),Z1500,Z1500⟩,⟨(R u49 Z2509 49),Z6560,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3322,Z7389,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z754 79),Z5116,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1770 36),Z5990,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2669,(R (R Z6752 u82 82) u92 92),Z2669,Z2669⟩,⟨Z3632,Z7736,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3882,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1077 24),(R Z5290 u103 103),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2150,(R (R Z6186 u82 82) u92 92),Z2150,Z2150⟩,⟨Z3018,Z7031,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z340 79),Z4308,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1324 90),Z5406,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u76 Z2284 76),(R Z6404 u92 92),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3203,(R Z7243 u82 82),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z622 15),(R Z4680 u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u90 Z1532 90),(R Z5751 u120 120),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2534 113),Z6600,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3417,(R Z7481 u118 118),Z3417,Z3417⟩⟩,⟨⟨(R Z888 u26 26),Z5173,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u36 Z1828 36),Z6028,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2738 113),Z6809,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3684,Z7782,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4168,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1094,(R Z5309 u112 112),Z1094,Z1094⟩,⟨Z2170,(R Z6222 u82 82),Z2170,Z2170⟩,⟨Z3085,(R Z7115 u92 92),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z447 65),(R Z4360 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1389 u92 92),(R Z5461 u120 120),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2348,(R Z6454 u92 92),Z2348,Z2348⟩,⟨(R u127 Z3250 127),(R Z7264 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z691,Z4732,Z691,Z691⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5849 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2550 49),Z6662,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3517,(R Z7649 u92 92),Z3517,Z3517⟩⟩,⟨⟨Z965,(R Z5190 u120 120),Z965,Z965⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6070,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u63 Z2824 63),Z6851,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3739,Z7811,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4222 u103 103),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1176 u88 88),(R Z5344 u103 103),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2186,Z6258,Z2186,Z2186⟩,⟨(R Z3120 u92 92),Z7166,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u76 Z496 76),Z4492,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1464,(R Z5604 u112 112),Z1464,Z1464⟩,⟨(R u102 Z2391 102),Z6510,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u63 Z3267 63),(R (R Z7290 u82 82) u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z721 u80 80),(R Z5080 u103 103),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u92 92),(R Z5871 u112 112),(R (R (R Z1657 u80 80) u88 88) u92 92),(R (R (R Z1657 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2624 113),Z6692,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3579,(R Z7681 u92 92),Z3579,Z3579⟩⟩,⟨⟨(R u24 Z982 24),Z5210,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2084,Z6108,Z2084,Z2084⟩,⟨(R u49 Z2927 49),(R Z6902 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3794⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28220 ok28220)
