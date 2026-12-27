import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s37151 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178765) (lf 630578722407284744) (lf 57349)) (node (lf 778263) (lf 14362894422) (lf 7748542329347709157414) (lf 778263)) (node (lf 58829979639883) (lf 1135012667535654952) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040927463) (lf 1004418175557320724) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624254603) (lf 3293509) (lf 945830694713180168) (lf 13624254603)) (node (lf 7046897705) (lf 7084333429808762830864) (lf 8707800049377184710706) (lf 7046897705)) (node (lf 1080987069898670224) (lf 9298023806540972556346) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7449731119) (lf 882810542271004722) (lf 7449731119) (lf 7449731119))) (node (node (lf 5570224147) (lf 3309929) (lf 8707773006888699510796) (lf 5570224147)) (node (lf 1548473) (lf 8855220865286147522584) (lf 8707746011679214305340) (lf 1548473)) (node (lf 119311441748167) (lf 8043744303011894837332) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880279) (lf 103361878417468) (lf 16577880279) (lf 16577880279))) (node (node (lf 84628054252200188107194376) (lf 963877532842246168) (lf 7969840197942238478356) (lf 84628054252200188107194376)) (node (lf 12953559227) (lf 7600923335263932383260) (lf 972888576361168970) (lf 12953559227)) (node (lf 68725718605853) (lf 74774576095240) (lf 68725718605853) (lf 68725718605853)) (node (lf 140754468946108) (lf 1004418179583852624) (lf 140754468946108) (lf 140754468946108)))) (node (node (node (lf 106662426919046) (lf 3375389) (lf 747672311108517896) (lf 106662426919046)) (node (lf 8191210140627507527822) (lf 963886881576763476) (lf 801734199945347114) (lf 8191210140627507527822)) (node (lf 15906463885) (lf 1117015860944044072) (lf 15906463885) (lf 15906463885)) (node (lf 13282196222757368004648) (lf 860285396503117862) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1155211) (lf 3539279) (lf 7748299120674179547148) (lf 1155211)) (node (lf 12684976269) (lf 9298023783451228373008) (lf 7748479288848530505784) (lf 12684976269)) (node (lf 133604958691475) (lf 9298086860234290741312) (lf 133604958691475) (lf 133604958691475)) (node (lf 7584194665) (lf 1062947375842582578) (lf 7584194665) (lf 7584194665))) (node (node (lf 15944596496389) (lf 3342709) (lf 6567788569145960087572) (lf 15944596496389)) (node (lf 9076653869361651925158) (lf 117657945423896) (lf 7969939299124273365052) (lf 9076653869361651925158)) (node (lf 66526426882073) (lf 9150593986731289870426) (lf 66526426882073) (lf 66526426882073)) (node (lf 113643749955258445145505848) (lf 107764958068804) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 7969714099905612644488) (lf 107214866432040) (lf 891794097865015316) (lf 7969714099905612644488)) (node (lf 532543) (lf 8265069172313467502620) (lf 8707908152260916215888) (lf 532543)) (node (lf 1827035) (lf 1004406080392364044) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 115461539463250) (lf 2056431) (lf 2056431)))) (node (node (node (lf 11208302727) (lf 3309867) (lf 8560090965708674318344) (lf 11208302727)) (node (lf 10805780625) (lf 1117015865977405536) (lf 936842187156095018) (lf 10805780625)) (node (lf 43435743043599) (lf 116559910174766) (lf 43435743043599) (lf 43435743043599)) (node (lf 7181262891) (lf 1044957720237375526) (lf 7181262891) (lf 7181262891))) (node (node (lf 11745222795) (lf 3490135) (lf 6936777489418304241676) (lf 11745222795)) (node (lf 1071961176664227982) (lf 8265123208911926280208) (lf 7748542339243313807416) (lf 1071961176664227982)) (node (lf 51132995624981) (lf 138552290541646) (lf 51132995624981) (lf 51132995624981)) (node (lf 8255348851) (lf 1004421476508172344) (lf 8255348851) (lf 8255348851))) (node (node (lf 14295474325) (lf 3383707) (lf 7453250299084138692628) (lf 14295474325)) (node (lf 12416639129) (lf 8855446045267516456984) (lf 909834883042984004) (lf 12416639129)) (node (lf 136903762026649) (lf 630578720997998600) (lf 136903762026649) (lf 136903762026649)) (node (lf 8389615707) (lf 1004418178912763974) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698111115) (lf 927848737299611694) (lf 945837293393559572) (lf 14698111115)) (node (lf 1597507) (lf 9298239962830412316700) (lf 1062977063193772136) (lf 1597507)) (node (lf 1013431976446263456) (lf 972854491702034444) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 8658034785) (lf 1062968266563772504) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 84122371432583) (lf 3359035) (lf 8560136001704948105224) (lf 84122371432583)) (node (lf 88859811120682653817520134) (lf 7084252365015470014480) (lf 8707709977384637136946) (lf 88859811120682653817520134)) (node (lf 62127843434513) (lf 9150449851752004452406) (lf 62127843434513) (lf 62127843434513)) (node (lf 1639378441600868458) (lf 936842187357421610) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 114908697059469) (lf 3375457) (lf 7231970430594467725324) (lf 114908697059469)) (node (lf 1466419) (lf 8264843990133075312664) (lf 8560262128882793775160) (lf 1466419)) (node (lf 117112149942421) (lf 136354475212896) (lf 117112149942421) (lf 117112149942421)) (node (lf 13724936103172250681444) (lf 936853738470637628) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12282159239) (lf 13087408144) (lf 801722105317441556) (lf 12282159239)) (node (lf 102816351084699) (lf 7084333436405832597532) (lf 107759924904004) (lf 102816351084699)) (node (lf 104576584825608357357895706) (lf 909832137216704520) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732084829) (lf 972888583004946506) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 85837127663781805736280076) (lf 12482797626) (lf 7453313359374526644262) (lf 85837127663781805736280076)) (node (lf 1630279) (lf 1080963973643681832) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 1004396185324437524) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 1062977062656868447) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 548869) (lf 3293453) (lf 6936642379230459625480) (lf 548869)) (node (lf 1319055) (lf 16107044899) (lf 909818391979180070) (lf 1319055)) (node (lf 12175328519691862294538) (lf 14630469672) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040911047) (lf 105013293318164) (lf 16040911047) (lf 16040911047))) (node (node (lf 7453250302387237781643) (lf 3227975) (lf 1062924286098636808) (lf 7453250302387237781643)) (node (lf 32438747488267) (lf 9150368766067990708240) (lf 945853786067976242) (lf 32438747488267)) (node (lf 50033483997203) (lf 9298113878533520130106) (lf 50033483997203) (lf 50033483997203)) (node (lf 16175194287) (lf 1004413779524010034) (lf 16175194287) (lf 16175194287))) (node (node (lf 10134659219) (lf 3244397) (lf 936825696092291084) (lf 10134659219)) (node (lf 103366442500244) (lf 8855256894083166552088) (lf 7674755365147364638780) (lf 103366442500244)) (node (lf 135804116164807) (lf 8265123246295321624660) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577650871) (lf 1004411581708681284) (lf 16577650871) (lf 16577650871))) (node (node (lf 119307280507017) (lf 1135014318682636312) (lf 846758101591228436) (lf 119307280507017)) (node (lf 16980091067) (lf 8855301932278463594524) (lf 1044946171204436042) (lf 16980091067)) (node (lf 68725718556701) (lf 1004384090159480844) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056887) (lf 114355585384528) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1409392645) (lf 3522845) (lf 6567806576947399835656) (lf 1409392645)) (node (lf 4362346525) (lf 1117009268907638868) (lf 828755796099006506) (lf 4362346525)) (node (lf 15906414733) (lf 6863008546213539004462) (lf 15906414733) (lf 15906414733)) (node (lf 136355549880550) (lf 860290894061338662) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 1286285) (lf 3260753) (lf 8707529812508821061644) (lf 1286285)) (node (lf 1941693) (lf 119856431841296) (lf 8707709980683172020280) (lf 1941693)) (node (lf 8929206034056162730178) (lf 8855446067257749012544) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 132507192107241) (lf 97864320278578) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10182981046451145187346) (lf 3449251) (lf 7453232284685629177876) (lf 10182981046451145187346)) (node (lf 1515577) (lf 136349643374616) (lf 972880879779774524) (lf 1515577)) (node (lf 66526963769369) (lf 9298240000213807661152) (lf 66526963769369) (lf 66526963769369)) (node (lf 136905775325369) (lf 1044942872669577284) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 7969822190145161560200) (lf 327715) (lf 8560199058696801173524) (lf 7969822190145161560200)) (node (lf 1581247) (lf 9150539909450900865052) (lf 972892976018292818) (lf 1581247)) (node (lf 53332555800657) (lf 891817738975625228) (lf 53332555800657) (lf 53332555800657)) (node (lf 2023647) (lf 1044957723190165586) (lf 2023647) (lf 2023647)))) (node (node (node (lf 11208417415) (lf 3244337) (lf 7231952413996934955016) (lf 11208417415)) (node (lf 15100813457) (lf 1135043453861691459) (lf 1062942977796309034) (lf 15100813457)) (node (lf 100949364644899552838074382) (lf 138550143057966) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906726091) (lf 105014501474342) (lf 15906726091) (lf 15906726091))) (node (node (lf 13892968591) (lf 3277145) (lf 801717707270930444) (lf 13892968591)) (node (lf 4362461201) (lf 9150593946049359642640) (lf 909828287583830072) (lf 4362461201)) (node (lf 51133264076869) (lf 131955623329876) (lf 51133264076869) (lf 51133264076869)) (node (lf 8255332403) (lf 1044940129259290680) (lf 8255332403) (lf 8255332403))) (node (node (lf 1677910023) (lf 3506559) (lf 8707628896098669903892) (lf 1677910023)) (node (lf 16711688377) (lf 783712100156768284) (lf 8707800059272789360708) (lf 16711688377)) (node (lf 9150593986187843240088) (lf 860278797419986952) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 16980599027) (lf 1044943978019749958) (lf 16980599027) (lf 16980599027))) (node (node (lf 15944730714125) (lf 1008913530592428078) (lf 1044916484390486036) (lf 15944730714125)) (node (lf 680003) (lf 864786790262095912) (lf 680003) (lf 680003)) (node (lf 843877) (lf 1044940126306500620) (lf 843877) (lf 843877)) (node (lf 8657838145) (lf 122610042962008) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 10201669766) (lf 3244349) (lf 882780299929878536) (lf 10201669766)) (node (lf 100067236438150) (lf 8855139796094808195088) (lf 882803389674061874) (lf 100067236438150)) (node (lf 1513271052884099088) (lf 131953610063926) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16175177963) (lf 1004421475568648234) (lf 16175177963) (lf 16175177963))) (node (node (lf 114909770817673) (lf 3490145) (lf 7969840193544191967244) (lf 114909770817673)) (node (lf 12282388627) (lf 783709901133512728) (lf 1062950674377703480) (lf 12282388627)) (node (lf 118761551708308) (lf 138555109113976) (lf 118761551708308) (lf 118761551708308)) (node (lf 13724936103172250566740) (lf 1004418178241675324) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1253401) (lf 981891930814890000) (lf 7453313349478921994260) (lf 1253401)) (node (lf 7010609527555859234970) (lf 9297942725255005323292) (lf 7969903275824812474438) (lf 7010609527555859234970)) (node (lf 138003407855771) (lf 936823495659749384) (lf 138003407855771) (lf 138003407855771)) (node (lf 70926889558109) (lf 111057050501194) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 6936696433977169445004) (lf 981891933633462330) (lf 8560118003799113007142) (lf 6936696433977169445004)) (node (lf 12027664488512300269574) (lf 12482723880) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7315726437) (lf 860290892853379092) (lf 7315726437) (lf 7315726437)) (node (lf 3227907) (lf 127558315049064) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 286739) (lf 3277077) (lf 666607517815701512) (lf 286739)) (node (lf 1269903) (lf 16913031292) (lf 945847188998209574) (lf 1269903)) (node (lf 14698504331) (lf 16912449576) (lf 14698504331) (lf 14698504331)) (node (lf 15503777959) (lf 1044957719029415956) (lf 15503777959) (lf 15503777959))) (node (node (lf 1206973497100812292) (lf 3162443) (lf 1062924286635638792) (lf 1206973497100812292)) (node (lf 11745452171) (lf 7084387473004291375120) (lf 1044932977064902706) (lf 11745452171)) (node (lf 102157552558725185994768402) (lf 9298276008120105762874) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040911023) (lf 972882534818578482) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013723795) (lf 3285391) (lf 972854491500707852) (lf 12013723795)) (node (lf 65424767508531) (lf 9297996766251510611992) (lf 8560199080687033729084) (lf 65424767508531)) (node (lf 9076798002144061472918) (lf 9298167936022699835476) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 70926621122665) (lf 936856487451033668) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 101715094446217) (lf 927848736091652124) (lf 7969876226739257507860) (lf 101715094446217)) (node (lf 12953559197) (lf 117658213859356) (lf 945870278742392912) (lf 12953559197)) (node (lf 12839492372788973043740) (lf 860280996711710732) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 974943) (lf 1062963874087403600) (lf 974943) (lf 974943)))) (node (node (node (lf 1006706695) (lf 3522847) (lf 8707628889501600137224) (lf 1006706695)) (node (lf 6509830169) (lf 1080981571400237142) (lf 7969876238833885413418) (lf 6509830169)) (node (lf 129756332376204) (lf 9297996778346138517550) (lf 129756332376204) (lf 129756332376204)) (node (lf 16644964585) (lf 1004410480183771174) (lf 16644964585) (lf 16644964585))) (node (node (lf 5301739535) (lf 3195219) (lf 7969741114352389636108) (lf 5301739535)) (node (lf 3154468903) (lf 138548129792016) (lf 882806688208945208) (lf 3154468903)) (node (lf 8929206034056095482002) (lf 9298239982621621616704) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9445818464107210014928) (lf 882806688410271800) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 86321931657363) (lf 3219847) (lf 747678908178284564) (lf 86321931657363)) (node (lf 31339772715033) (lf 9150539907251877609496) (lf 1044938474623041596) (lf 31339772715033)) (node (lf 123709622509781) (lf 105014501302310) (lf 123709622509781) (lf 123709622509781)) (node (lf 136904835801273) (lf 1062972120760156228) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 6107389979) (lf 119859854393384) (lf 7969930269934786052116) (lf 6107389979)) (node (lf 1581121) (lf 9298122869240100470812) (lf 1044953867785830488) (lf 1581121)) (node (lf 70925010313249) (lf 909804096918732812) (lf 70925010313249) (lf 70925010313249)) (node (lf 1827007) (lf 115461539659858) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1122313) (lf 3227955) (lf 828737104401334280) (lf 1122313)) (node (lf 352291) (lf 7084234350616960499728) (lf 7453313365971596410930) (lf 352291)) (node (lf 8781650092566125297862) (lf 8855446057362144362542) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846250155) (lf 860290894329774122) (lf 16846250155) (lf 16846250155))) (node (node (lf 1140973577) (lf 3539291) (lf 7453313345080875483148) (lf 1140973577)) (node (lf 7583834153) (lf 9298275985030361579536) (lf 8707800052675719594040) (lf 7583834153)) (node (lf 48933972254741) (lf 123159664394326) (lf 48933972254741) (lf 48933972254741)) (node (lf 16846315731) (lf 105015709433912) (lf 16846315731) (lf 16846315731))) (node (node (lf 5838659603) (lf 116561319460899) (lf 7305712375291212873748) (lf 5838659603)) (node (lf 1531963) (lf 10469310492) (lf 8560235113882099269700) (lf 1531963)) (node (lf 1794139) (lf 1004400582565707784) (lf 1794139) (lf 1794139)) (node (lf 16846315739) (lf 1062972120894373958) (lf 16846315739) (lf 16846315739))) (node (node (lf 51129505521685) (lf 878307492667850806) (lf 1044916485195890708) (lf 51129505521685)) (node (lf 1728707) (lf 1116988373152940072) (lf 1728707) (lf 1728707)) (node (lf 942183) (lf 1062926485121916940) (lf 942183) (lf 942183)) (node (lf 17249050817) (lf 129755190755420) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2885787659) (lf 3440961) (lf 891787499184635912) (lf 2885787659)) (node (lf 1035927981531652230) (lf 837748699420753936) (lf 8707755013380910923826) (lf 1035927981531652230)) (node (lf 16174948559) (lf 9150566945342316298294) (lf 16174948559) (lf 16174948559)) (node (lf 1974509) (lf 1044957720505810986) (lf 1974509) (lf 1974509))) (node (node (lf 936836693155233932) (lf 3228003) (lf 846753703544717324) (lf 936836693155233932)) (node (lf 16308920467) (lf 10200875032) (lf 1062950674914705464) (lf 16308920467)) (node (lf 1761367) (lf 9298113889528636407886) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 122608163717180) (lf 8121147479) (lf 8121147479))) (node (node (lf 31338296188949) (lf 878287699444989976) (lf 828743701471100948) (lf 31338296188949)) (node (lf 9224227823600260169882) (lf 7084387479601361141788) (lf 8560262136579375169606) (lf 9224227823600260169882)) (node (lf 1126021967331868826) (lf 105012488011784) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 68727329366077) (lf 1044957722653294666) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 846763051944411276) (lf 1135014320964337722) (lf 7969840207837843128358) (lf 846763051944411276)) (node (lf 127008023109831) (lf 1116994970222805032) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315693637) (lf 1004410478975811604) (lf 7315693637) (lf 7315693637)) (node (lf 3293443) (lf 5460866824533992112136) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1597575) (lf 3408153) (lf 6789149491433807593480) (lf 1597575)) (node (lf 1564823) (lf 1008919579315667022) (lf 972868786762481702) (lf 1564823)) (node (lf 15906513099) (lf 1135023662652096552) (lf 15906513099) (lf 15906513099)) (node (lf 66528037642281) (lf 105013293514772) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9731940491) (lf 3293515) (lf 6936642381429482881036) (lf 9731940491)) (node (lf 1053944579064422538) (lf 105562780467216) (lf 1044932977870307378) (lf 1053944579064422538)) (node (lf 133605092925651) (lf 123158187999296) (lf 133605092925651) (lf 133605092925651)) (node (lf 62129856946281) (lf 122607492628530) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14161436819) (lf 3195253) (lf 76973599326220) (lf 14161436819)) (node (lf 101717107859607) (lf 8855301930079440338968) (lf 936852082760745020) (lf 101717107859607)) (node (lf 66526426882133) (lf 9150566962934502342742) (lf 66526426882133) (lf 66526426882133)) (node (lf 66527500640313) (lf 945863680263340100) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 119307817394313) (lf 1008913529384468508) (lf 882786898610257940) (lf 119307817394313)) (node (lf 2072765) (lf 136349911810076) (lf 972891876506665040) (lf 2072765)) (node (lf 778331) (lf 860288693293219852) (lf 778331) (lf 778331)) (node (lf 2105583) (lf 122609506091088) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4764917767) (lf 3309863) (lf 7674647250169005228040) (lf 4764917767)) (node (lf 10805813401) (lf 1080983770423492698) (lf 909820589391822890) (lf 10805813401)) (node (lf 44535523139655) (lf 8265006131814288850990) (lf 44535523139655) (lf 44535523139655)) (node (lf 7315742795) (lf 1004418176765280294) (lf 7315742795) (lf 7315742795))) (node (node (lf 9731956875) (lf 3342675) (lf 747674511742386188) (lf 9731956875)) (node (lf 131403384971431) (lf 8043735258429244735504) (lf 891813887463702584) (lf 131403384971431)) (node (lf 64327403610195) (lf 119860592590926) (lf 64327403610195) (lf 64327403610195)) (node (lf 1153054011731804368) (lf 1004417078461595704) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 117108525670547) (lf 3441021) (lf 6567806583544469602324) (lf 117108525670547)) (node (lf 66524816023593) (lf 9298122867041077215256) (lf 1044938475428446268) (lf 66524816023593)) (node (lf 123709622509721) (lf 122609103093823) (lf 123709622509721) (lf 123709622509721)) (node (lf 1121531562716496056) (lf 909835989198389318) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14698127515) (lf 878301994572759086) (lf 936830094138802196) (lf 14698127515)) (node (lf 1153027620231151800) (lf 9298140883638609985564) (lf 1062968267100749912) (lf 1153027620231151800)) (node (lf 106390194929471084095471648) (lf 945860934504169484) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658067569) (lf 118753631895640) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 9739988966106397196292) (lf 3359031) (lf 7231970428395444469768) (lf 9739988966106397196292)) (node (lf 30239724199943) (lf 8855121781696298680336) (lf 7231970451485188653106) (lf 30239724199943)) (node (lf 8781650092016033906830) (lf 105565330604086) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727060930667) (lf 1004410480452206634) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5435957261) (lf 3277149) (lf 828739303424589836) (lf 5435957261)) (node (lf 1369155863667130408) (lf 85772107743256) (lf 8560235107285029503032) (lf 1369155863667130408)) (node (lf 64327672045589) (lf 123159932829786) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727597867123) (lf 882808887433527356) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12282175639) (lf 878285499884830736) (lf 7969795161945964691476) (lf 12282175639)) (node (lf 94905178124558541550665754) (lf 1080949679992406044) (lf 8707836088069808390212) (lf 94905178124558541550665754)) (node (lf 51133398212635) (lf 882780300131205128) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846119099) (lf 1004417079669555274) (lf 16846119099) (lf 16846119099))) (node (node (lf 51131384569877) (lf 963877534855512118) (lf 8707664934791293583398) (lf 51131384569877)) (node (lf 1459221259480481796) (lf 12214255656) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 106994141370981130044981282) (lf 122604942688268) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17248952545) (lf 12818743388) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 5033517067) (lf 3178821) (lf 7969930263337716285448) (lf 5033517067)) (node (lf 31338833174537) (lf 1008885487810969616) (lf 7748569357542543196210) (lf 31338833174537)) (node (lf 16175079633) (lf 7822284280641524072506) (lf 16175079633) (lf 16175079633)) (node (lf 7584210991) (lf 105014769909802) (lf 7584210991) (lf 7584210991))) (node (node (lf 1543675923) (lf 3178857) (lf 7748542315054057996300) (lf 1543675923)) (node (lf 12416606357) (lf 1080947480969150488) (lf 7748515319844572790844) (lf 12416606357)) (node (lf 47834326425623) (lf 9298122896727891165262) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130803) (lf 1062954528037240892) (lf 16712130803) (lf 16712130803))) (node (node (lf 48932092846089) (lf 878307490654584856) (lf 7231970434992514236436) (lf 48932092846089)) (node (lf 68723570860061) (lf 8855274910680699322396) (lf 7969939306820854759498) (lf 68723570860061)) (node (lf 68725987057755) (lf 1044957718224109576) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658288700) (lf 111063493148746) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 778273) (lf 1080971125838446656) (lf 7969876236634862157862) (lf 778273)) (node (lf 1035941177349128326) (lf 954868679756480552) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7986815079) (lf 1004413777510744084) (lf 7986815079) (lf 7986815079)) (node (lf 3211529) (lf 7969624018563054534664) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 90117) (lf 3195149) (lf 6124985639985762959368) (lf 90117)) (node (lf 86441664369572614215221262) (lf 14630469699) (lf 7969903258232626429990) (lf 86441664369572614215221262)) (node (lf 12175328519692063694914) (lf 13825065000) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16577798375) (lf 972882532805312532) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476885643) (lf 3342661) (lf 945830696323792904) (lf 11476885643)) (node (lf 7046766601) (lf 95667175669776) (lf 936846586813218866) (lf 7046766601)) (node (lf 1728595) (lf 123157785346106) (lf 1728595) (lf 1728595)) (node (lf 16175194347) (lf 882803389875388466) (lf 16175194347) (lf 16175194347))) (node (node (lf 3422773267) (lf 3506539) (lf 909804098328018956) (lf 3422773267)) (node (lf 12685090965) (lf 7084369463003828371480) (lf 882808888842813500) (lf 12685090965)) (node (lf 135804250415315) (lf 8265105231896812109908) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880247) (lf 122608163913788) (lf 16577880247) (lf 16577880247))) (node (node (lf 84122774184073) (lf 981891931351760920) (lf 846758099980615700) (lf 84122774184073)) (node (lf 1548475) (lf 7822284264148849655836) (lf 8560262138778398425162) (lf 1548475)) (node (lf 68725987057749) (lf 122604674252808) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153060609606910140) (lf 972891875097378896) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 872488965) (lf 3391773) (lf 8560036922513145774088) (lf 872488965)) (node (lf 1318945) (lf 981901280086278228) (lf 7453313361573549899818) (lf 1318945)) (node (lf 15906513093) (lf 1117024657037197352) (lf 15906513093) (lf 15906513093)) (node (lf 13282196226605860044840) (lf 1004400584578973734) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 10537279629) (lf 3178833) (lf 7969660049559096819724) (lf 10537279629)) (node (lf 15906349227) (lf 113259361976336) (lf 7969840217733447778360) (lf 15906349227)) (node (lf 133605361377491) (lf 8855392024062220468288) (lf 133605361377491) (lf 133605361377491)) (node (lf 7584194641) (lf 1062954527366152242) (lf 7584194641) (lf 7584194641))) (node (node (lf 46731190542357) (lf 3252619) (lf 6789149498030877360148) (lf 46731190542357)) (node (lf 9076653869361651925142) (lf 119856968712216) (lf 945859282015502396) (lf 9076653869361651925142)) (node (lf 66526963769429) (lf 9298167939321234718810) (lf 66526963769429) (lf 66526963769429)) (node (lf 113643749955257345633878072) (lf 107758515617860) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 7969822190145161576596) (lf 105557411561507) (lf 7748542319452104507412) (lf 7969822190145161576596)) (node (lf 516155) (lf 9150512887853136592924) (lf 1044949470544724048) (lf 516155)) (node (lf 1827031) (lf 882810539720867852) (lf 1827031) (lf 1827031)) (node (lf 2056415) (lf 115455097012306) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13355786375) (lf 3326251) (lf 8707664918298619166728) (lf 13355786375)) (node (lf 12953329817) (lf 1135030264486920288) (lf 8707800044979138199594) (lf 12953329817)) (node (lf 61028197523471) (lf 123156980039726) (lf 61028197523471) (lf 61028197523471)) (node (lf 109412288176133265261412394) (lf 1062954526560845862) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 13892706443) (lf 3539287) (lf 801717705660317708) (lf 13892706443)) (node (lf 4362461225) (lf 8855419019271705673744) (lf 7969903268128231079992) (lf 4362461225)) (node (lf 64327135158341) (lf 117661971955796) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852679251) (lf 105015709237304) (lf 7852679251) (lf 7852679251))) (node (node (lf 954848893111279762) (lf 3408255) (lf 7674611227969055965204) (lf 954848893111279762)) (node (lf 16711622839) (lf 9150593950447406153752) (lf 8707773037675025088580) (lf 16711622839)) (node (lf 136904298930329) (lf 1004379691844468744) (lf 136904298930329) (lf 136904298930329)) (node (lf 8389615675) (lf 1004421477447696454) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698373275) (lf 954870335063883822) (lf 972858889547218964) (lf 14698373275)) (node (lf 565315) (lf 9298275991627431346204) (lf 565315) (lf 565315)) (node (lf 1153045214564909216) (lf 1004421473555382284) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8658034753) (lf 1062972122102333528) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 83572548509830) (lf 3391803) (lf 8707709954294892953608) (lf 83572548509830)) (node (lf 100617059360903) (lf 85771570872336) (lf 846774594265645106) (lf 100617059360903)) (node (lf 62128917192721) (lf 9298023804341949300790) (lf 62128917192721) (lf 62128917192721)) (node (lf 1639378441399517284) (lf 945860936517435434) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 114908697059465) (lf 3408225) (lf 7453331359479384997900) (lf 114908697059465)) (node (lf 11289920813158002606098) (lf 8855139800492854706200) (lf 8707836081472738623544) (lf 11289920813158002606098)) (node (lf 119311307415701) (lf 138553498501216) (lf 119311307415701) (lf 119311307415701)) (node (lf 13724936103172250681428) (lf 936852082962071612) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 14429642887) (lf 927848735286345744) (lf 6936804515414115024916) (lf 14429642887)) (node (lf 138001260109995) (lf 95667980976156) (lf 8707908145663846449220) (lf 138001260109995)) (node (lf 104576584825607806998102042) (lf 909801897895477256) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 68727732084797) (lf 972888576562495562) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 86322065875085) (lf 13087752250) (lf 7674674288259443916838) (lf 86322065875085)) (node (lf 56630687948871) (lf 1116992771199516712) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925315) (lf 1004400583371014164) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 1062977070374420584) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 90119) (lf 3326221) (lf 7231790284410349322248) (lf 90119)) (node (lf 1564833) (lf 16107044931) (lf 7969930279830390702118) (lf 1564833)) (node (lf 99740291233317385788735498) (lf 15033172008) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911015) (lf 81370236551188) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155085) (lf 3260743) (lf 74774576070664) (lf 1155085)) (node (lf 10994736874783047434250) (lf 9297942718657935556624) (lf 8560262125584258891826) (lf 10994736874783047434250)) (node (lf 63228026216531) (lf 9298140900131284402234) (lf 63228026216531) (lf 63228026216531)) (node (lf 16040943823) (lf 936853737799548978) (lf 16040943823) (lf 16040943823))) (node (node (lf 10403094675) (lf 3260781) (lf 945832893736435724) (lf 10403094675)) (node (lf 1499191) (lf 9150404799263056248856) (lf 7748542341442337062972) (lf 1499191)) (node (lf 9076798002144061571270) (lf 9150566961834990714964) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2039929) (lf 909834889686761540) (lf 2039929) (lf 2039929))) (node (node (lf 119309428007063) (lf 878301993364799516) (lf 7453367392674450538516) (lf 119309428007063)) (node (lf 1581245) (lf 9150449837458353291292) (lf 1062960569982353482) (lf 1581245)) (node (lf 12839492374438441861204) (lf 860278797688422412) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1056863) (lf 122609505894480) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4630618117) (lf 3359007) (lf 6789167505832317108232) (lf 4630618117)) (node (lf 6509830173) (lf 1135023667417153620) (lf 8707691958588081111082) (lf 6509830173)) (node (lf 129756332376260) (lf 7084387489496965791790) (lf 129756332376260) (lf 129756332376260)) (node (lf 136355549880550) (lf 1004406082137194534) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 1171471) (lf 3293521) (lf 666609718449569804) (lf 1171471)) (node (lf 1941645) (lf 123154966773776) (lf 846777892800528440) (lf 1941645)) (node (lf 8043744303020015894674) (lf 9150593972437638709312) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507192074449) (lf 122607492825138) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10182981044251920580612) (lf 3506553) (lf 7674593213570546450452) (lf 10182981044251920580612)) (node (lf 35737953558569) (lf 138548666662936) (lf 8560262131081817030716) (lf 35737953558569)) (node (lf 12691900407449987498068) (lf 9298276037806919712880) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 141303956185305) (lf 1044957722250641476) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1269787) (lf 1597480) (lf 8707773011286746021908) (lf 1269787)) (node (lf 1564859) (lf 9298113862040845713436) (lf 1044950569250947154) (lf 1564859)) (node (lf 70925010313305) (lf 891789698409218060) (lf 70925010313305) (lf 70925010313305)) (node (lf 2023615) (lf 1062964973599031378) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13355901063) (lf 3326257) (lf 7453313342881852227592) (lf 13355901063)) (node (lf 15101075617) (lf 5756068777307456864272) (lf 93466273742890) (lf 15101075617)) (node (lf 114912858300615) (lf 8855392014166615818286) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040943819) (lf 91267250511910) (lf 16040943819) (lf 16040943819))) (node (node (lf 1187857) (lf 3359067) (lf 6936804511016068513804) (lf 1187857)) (node (lf 7583834159) (lf 9298167898639304491024) (lf 7748569360841078079544) (lf 7583834159)) (node (lf 64327672078421) (lf 136353669906516) (lf 64327672078421) (lf 64327672078421)) (node (lf 7718199347) (lf 1044957721445335096) (lf 7718199347) (lf 7718199347))) (node (node (lf 3691192343) (lf 3539327) (lf 765693308298412052) (lf 3691192343)) (node (lf 16711622809) (lf 819740897712603164) (lf 936856482417868868) (lf 16711622809)) (node (lf 1117012018962530456) (lf 1004393985495842824) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 16980599019) (lf 1044957722384859206) (lf 16980599019) (lf 16980599019))) (node (node (lf 33537051025429) (lf 1080971124630487086) (lf 1062930883168403476) (lf 33537051025429)) (node (lf 1614019) (lf 11677319208) (lf 1614019) (lf 1614019)) (node (lf 876645) (lf 1044912086343999500) (lf 876645) (lf 876645)) (node (lf 17249050873) (lf 127556167467100) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 10201727113) (lf 3326269) (lf 8560172030501967134728) (lf 10201727113)) (node (lf 126456052433063) (lf 9297861653864642740240) (lf 8560172053591711318066) (lf 126456052433063)) (node (lf 12396716473473078771728) (lf 136351656640566) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1941739) (lf 93464864456746) (lf 1941739) (lf 1941739))) (node (node (lf 720655664502898824) (lf 3514795) (lf 846753701934104588) (lf 720655664502898824)) (node (lf 16308953267) (lf 819738698689347608) (lf 101162855137336) (lf 16308953267)) (node (lf 972894631594852500) (lf 7896161339924160348238) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2023543) (lf 972882535489667132) (lf 2023543) (lf 2023543))) (node (node (lf 13745439023113) (lf 1008913528579162128) (lf 7674674278363839266836) (lf 13745439023113)) (node (lf 9224227824150620029098) (lf 7084369465202851627036) (lf 7969930297422576746566) (lf 9224227824150620029098)) (node (lf 138003407790235) (lf 1004417075240370184) (lf 138003407790235) (lf 138003407790235)) (node (lf 70926889492573) (lf 122609103241290) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 720662262378037388) (lf 1008913531397734458) (lf 8707691956389057855526) (lf 720662262378037388)) (node (lf 12027736546106338197510) (lf 954865381221548072) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7852597349) (lf 1004406080929234964) (lf 7852597349) (lf 7852597349)) (node (lf 3252619) (lf 129755190820972) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293461) (lf 8707529810309797806088) (lf 77978150488493595035746308)) (node (lf 1564827) (lf 954876383787122766) (lf 972868785151868966) (lf 1564827)) (node (lf 129207314800843) (lf 981901273039798312) (lf 129207314800843) (lf 129207314800843)) (node (lf 9076870068535266164902) (lf 1062954525352886292) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1206980094371930122) (lf 3195211) (lf 6124985642184786214924) (lf 1206980094371930122)) (node (lf 15772016811) (lf 102264245534736) (lf 1062947375842820146) (lf 15772016811)) (node (lf 102158438002440724053245970) (lf 116561118134336) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040714415) (lf 1004421476105519154) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161207443) (lf 3457393) (lf 8560262104693537964044) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 105563317338136) (lf 8707773033276978577468) (lf 93696104730989123407855638)) (node (lf 9076798001593970114710) (lf 9298239993616737894484) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528306077785) (lf 936856481008582724) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 119307280490633) (lf 954870333855924252) (lf 882786896999645204) (lf 119307280490633)) (node (lf 16980123837) (lf 119857237147676) (lf 972891874896052304) (lf 16980123837)) (node (lf 12839492374438441811996) (lf 765688908842614796) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 115457138689183988937637950) (lf 1062963868517261392) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 2617319431) (lf 3162407) (lf 765686711228645384) (lf 2617319431)) (node (lf 4362346513) (lf 1117010368419266646) (lf 882798991627550762) (lf 4362346513)) (node (lf 129755929673868) (lf 105564793733166) (lf 129755929673868) (lf 129755929673868)) (node (lf 1925227) (lf 1004411579695415334) (lf 1925227) (lf 1925227))) (node (node (lf 5301723147) (lf 3227987) (lf 747674510131773452) (lf 5301723147)) (node (lf 3154468879) (lf 7896134284241535614992) (lf 882806689819557944) (lf 3154468879)) (node (lf 1744981) (lf 9298276011418640646208) (lf 1744981) (lf 1744981)) (node (lf 1153054011731837160) (lf 1004410481391730744) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10268876947) (lf 3375485) (lf 8560036929110215540756) (lf 10268876947)) (node (lf 66524279136297) (lf 9298113859841822457880) (lf 1062952873400959036) (lf 66524279136297)) (node (lf 136903762043093) (lf 122608700391487) (lf 136903762043093) (lf 136903762043093)) (node (lf 1153058410315186392) (lf 107764958265412) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10537361555) (lf 123158389325864) (lf 936830092528189460) (lf 10537361555)) (node (lf 4362575929) (lf 8265123215508996046876) (lf 118755041181784) (lf 4362575929)) (node (lf 106390194929471084095537232) (lf 936853735249412108) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 9445859000902036996286) (lf 115456506323026) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13745036271623) (lf 3277107) (lf 8560117987306438590472) (lf 13745036271623)) (node (lf 417827) (lf 83572547584016) (lf 828760194145517618) (lf 417827)) (node (lf 8191291231262545068174) (lf 9150666020136072118318) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15772246187) (lf 1004406082405629994) (lf 15772246187) (lf 15772246187))) (node (node (lf 18143082815497) (lf 3178845) (lf 7674674273965792755724) (lf 18143082815497)) (node (lf 7583637521) (lf 702645107438092312) (lf 936849885348102200) (lf 7583637521)) (node (lf 64327403610133) (lf 131955757547606) (lf 64327403610133) (lf 64327403610133)) (node (lf 16846315699) (lf 101162855161912) (lf 16846315699) (lf 16846315699))) (node (node (lf 5838921751) (lf 119859854393379) (lf 7453286327881157722132) (lf 5838921751)) (node (lf 33539064487979) (lf 954848888546983964) (lf 945863681672626244) (lf 33539064487979)) (node (lf 51133398278219) (lf 860288693024784392) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315707) (lf 108859436556358) (lf 16846315707) (lf 16846315707))) (node (node (lf 51129505521677) (lf 13087719478) (lf 1062930883705405460) (lf 51129505521677)) (node (lf 1613893) (lf 1135002771930857512) (lf 1613893) (lf 1613893)) (node (lf 942187) (lf 1062972117002059788) (lf 942187) (lf 942187)) (node (lf 17249018097) (lf 129749620613212) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 5033271307) (lf 3506497) (lf 7969903241739952013320) (lf 5033271307)) (node (lf 3825541159) (lf 864770297587630096) (lf 891810590539431986) (lf 3825541159)) (node (lf 14027448465) (lf 9298276005921082507318) (lf 14027448465) (lf 14027448465)) (node (lf 2072813) (lf 1062954526829281322) (lf 2072813) (lf 2072813))) (node (node (lf 936836693155233928) (lf 3260771) (lf 7748515293456293724172) (lf 936836693155233928)) (node (lf 133602945163411) (lf 927825091356852248) (lf 7305793462074738245692) (lf 133602945163411)) (node (lf 48934106587207) (lf 8043744299713359953998) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147447) (lf 1044940129527726140) (lf 8121147447) (lf 8121147447))) (node (node (lf 31337759285257) (lf 878297595049787416) (lf 8560117993903508357140) (lf 31337759285257)) (node (lf 1548349) (lf 102265050841116) (lf 108859436531782) (lf 1548349)) (node (lf 1126021967331803290) (lf 74773166784520) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 68727329235005) (lf 1062960575552520266) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 846764701413179532) (lf 12885426211) (lf 846767995585265702) (lf 846764701413179532)) (node (lf 118211393151111) (lf 1135009369000722472) (lf 118211393151111) (lf 118211393151111)) (node (lf 7852564549) (lf 1004411578487455764) (lf 7852564549) (lf 7852564549)) (node (lf 3318163) (lf 6789032397843495747592) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204363) (lf 3424537) (lf 6936723444023752441864) (lf 1204363)) (node (lf 1826967) (lf 1080977173353726030) (lf 91267250487334) (lf 1826967)) (node (lf 14027415693) (lf 1008923970718318632) (lf 14027415693) (lf 14027415693)) (node (lf 13282196226605860044900) (lf 81371645861908) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 9731940491) (lf 3342667) (lf 7231790286609372577804) (lf 9731940491)) (node (lf 1548459) (lf 7822284257551779889168) (lf 1062947376379822130) (lf 1548459)) (node (lf 118211795902611) (lf 131954281152576) (lf 118211795902611) (lf 118211795902611)) (node (lf 62129856946257) (lf 1044932977064665138) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7748434236364146507923) (lf 3228021) (lf 8707908114877520871436) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 9150449835259330035736) (lf 8560226102284798001212) (lf 135802102669479)) (node (lf 48934106603545) (lf 9298140915524447191126) (lf 48934106603545) (lf 48934106603545)) (node (lf 113643749955258445950943320) (lf 1004418178778546244) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 119309428072601) (lf 1116999920441557020) (lf 7453376399873705295892) (lf 119309428072601)) (node (lf 16980091037) (lf 138548935098396) (lf 1044949469739319376) (lf 16980091037)) (node (lf 778327) (lf 1004403881369075724) (lf 778327) (lf 778327)) (node (lf 2105567) (lf 972892981051457618) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4765048839) (lf 3162411) (lf 7748434226463977652232) (lf 4765048839)) (node (lf 10805813393) (lf 1117012567442522202) (lf 8707773023381373927466) (lf 10805813393)) (node (lf 61028331806791) (lf 9150449847353957941294) (lf 61028331806791) (lf 61028331806791)) (node (lf 7315742763) (lf 1004421475300212774) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731956871) (lf 3359063) (lf 6789167508031340363788) (lf 9731956871)) (node (lf 855780147877691534) (lf 8043744265628499492880) (lf 8707755016679445807160) (lf 855780147877691534)) (node (lf 48933972369429) (lf 123159127523406) (lf 48933972369429) (lf 48933972369429)) (node (lf 1153054011597586640) (lf 945860937456959544) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 10537345173) (lf 3506557) (lf 6789167512429386874900) (lf 10537345173)) (node (lf 66524816023577) (lf 8265123213309972791320) (lf 1062952873937961020) (lf 66524816023577)) (node (lf 136903762043033) (lf 122609640030271) (lf 136903762043033) (lf 136903762043033)) (node (lf 9445854497302006923448) (lf 1004413780866187334) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 12550627475) (lf 878304193596047406) (lf 7969939277134040809492) (lf 12550627475)) (node (lf 9445602264933595545760) (lf 8855446047466539712540) (lf 1062977062656868444) (lf 9445602264933595545760)) (node (lf 106390194929471083827036192) (lf 945832893937762316) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 8658067553) (lf 122610042765400) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 9740061023700435124228) (lf 3424567) (lf 7674692286165279014920) (lf 9740061023700435124228)) (node (lf 56628540203047) (lf 9150269686876188377104) (lf 7674692309255023198258) (lf 56628540203047)) (node (lf 1712209) (lf 7896071254737473241142) (lf 1712209) (lf 1712209)) (node (lf 13429788193594314408036) (lf 891817740988891178) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 2214731785) (lf 3293533) (lf 8560117989505461846028) (lf 2214731785)) (node (lf 1369155862459121680) (lf 7600761203478323494936) (lf 8707809059874974351416) (lf 1369155862459121680)) (node (lf 64327135043605) (lf 136354072559706) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867109) (lf 1004410481660166204) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14429659287) (lf 878287698908119056) (lf 801722103706828820) (lf 14429659287)) (node (lf 94905178124558541550600218) (lf 1116978477548240924) (lf 972885279436898372) (lf 94905178124558541550600218)) (node (lf 67626072694859) (lf 1004410478170505224) (lf 67626072694859) (lf 67626072694859)) (node (lf 9298289549712696230074) (lf 945866985240674378) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 51131384569869) (lf 981891933365026870) (lf 801732000922091558) (lf 51131384569869)) (node (lf 11953940565910645915652) (lf 927841584031383592) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925351) (lf 860278798225293332) (lf 1925351) (lf 1925351)) (node (lf 17248952513) (lf 7785406556) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 9597722763) (lf 3195205) (lf 8560226073697495678984) (lf 9597722763)) (node (lf 57728185999399) (lf 1080943082922639376) (lf 7969930286427460468786) (lf 57728185999399)) (node (lf 15101206673) (lf 8265006138411358617658) (lf 15101206673) (lf 15101206673)) (node (lf 7449960527) (lf 93466273767466) (lf 7449960527) (lf 7449960527))) (node (node (lf 1812111379) (lf 3211625) (lf 7969903243938975268876) (lf 1812111379)) (node (lf 1548467) (lf 1116976278524985368) (lf 7969876248729490063420) (lf 1548467)) (node (lf 103367511432038939215151174) (lf 8265123242996786741326) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130791) (lf 1062952873400983612) (lf 16712130791) (lf 16712130791))) (node (node (lf 84628054144109948558278664) (lf 13087473688) (lf 7305757411287486660628) (lf 84628054144109948558278664)) (node (lf 68723839311901) (lf 9150422815860589019164) (lf 945866978596896842) (lf 68723839311901)) (node (lf 53332555816989) (lf 1062954524547579912) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672121417788) (lf 111058459811914) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 221207) (lf 1116999922857476160) (lf 882796792604295206) (lf 221207)) (node (lf 1035945575395639430) (lf 1008911876090232872) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274567) (lf 936830092729516052) (lf 7047274567) (lf 7047274567)) (node (lf 3227913) (lf 630578720796672008) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 155653) (lf 3244301) (lf 6567707497755597504520) (lf 155653)) (node (lf 1319067) (lf 14631329882) (lf 909818390368567334) (lf 1319067)) (node (lf 12175256455500754599946) (lf 14227767336) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15638257863) (lf 972858889748545556) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624369291) (lf 3162439) (lf 8707836055084459556872) (lf 13624369291)) (node (lf 57728185999369) (lf 7822203192758487072784) (lf 8560235103986494619698) (lf 57728185999369)) (node (lf 50033618231379) (lf 131953878499386) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194343) (lf 1004410480989077554) (lf 16175194343) (lf 16175194343))) (node (node (lf 5570256915) (lf 3178861) (lf 7969930265536739541004) (lf 5570256915)) (node (lf 1515669) (lf 100065759117336) (lf 7969885255928744820796) (lf 1515669)) (node (lf 119311441748119) (lf 9150548947436481200212) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781975) (lf 891820491177246788) (lf 16577781975) (lf 16577781975))) (node (node (lf 119307280507029) (lf 1008913529116033048) (lf 8560136008302017871892) (lf 119307280507029)) (node (lf 16980091067) (lf 8043645193033766928412) (lf 8707836091368343273546) (lf 16980091067)) (node (lf 53332555767837) (lf 860268902083624972) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105000063164) (lf 1004421478118785104) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 1409359877) (lf 3440925) (lf 8707610875103090622472) (lf 1409359877)) (node (lf 2214830105) (lf 1008922877850550356) (lf 7674674290458467172394) (lf 2214830105)) (node (lf 14027366541) (lf 1135039055815114792) (lf 14027366541) (lf 14027366541)) (node (lf 13282196226605860028456) (lf 860288695038050342) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 10537279629) (lf 3211601) (lf 666609716838957068) (lf 10537279629)) (node (lf 15906201741) (lf 116557896908816) (lf 846777891189915704) (lf 15906201741)) (node (lf 120410953375891) (lf 9298113881832055013440) (lf 120410953375891) (lf 120410953375891)) (node (lf 7584161873) (lf 1062972119552196658) (lf 7584161873) (lf 7584161873))) (node (node (lf 10182728842672787832836) (lf 3375481) (lf 6936723450620822208532) (lf 10182728842672787832836)) (node (lf 9076653869361651826838) (lf 123155503644696) (lf 8707809062073997606972) (lf 9076653869361651826838)) (node (lf 53332287332377) (lf 9298239996915272777818) (lf 53332287332377) (lf 53332287332377)) (node (lf 136905775456473) (lf 122608700588100) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 7969822186296669536392) (lf 105557613084712) (lf 7969903248337021779988) (lf 7969822186296669536392)) (node (lf 516151) (lf 8043735265026314502172) (lf 1062963869054238800) (lf 516151)) (node (lf 1827023) (lf 882782499154460684) (lf 1827023) (lf 1827023)) (node (lf 2056383) (lf 122609640112210) (lf 2056383) (lf 2056383)))) (node (node (node (lf 11208351879) (lf 3178801) (lf 801715508247674888) (lf 11208351879)) (node (lf 15100813465) (lf 1117024662070427760) (lf 945849388021465130) (lf 15100813465)) (node (lf 100949364644900102929465358) (lf 131953073193006) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040960235) (lf 1062940778773078054) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745222791) (lf 3211609) (lf 8560090967907697573900) (lf 11745222791)) (node (lf 3154452497) (lf 9298140877041540218896) (lf 909828285973217336) (lf 3154452497)) (node (lf 46734814781461) (lf 119860995244116) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852679219) (lf 101161445851192) (lf 7852679219) (lf 7852679219))) (node (node (lf 1237015) (lf 3441023) (lf 765693306687799316) (lf 1237015)) (node (lf 136901614297241) (lf 9298167903037351002136) (lf 909834884653596740) (lf 136901614297241)) (node (lf 1117015867454570708) (lf 860268901815189512) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 8255266907) (lf 108858027245638) (lf 8255266907) (lf 8255266907))) (node (node (lf 8043618171440365453450) (lf 963877534318641198) (lf 8707836061681529323540) (lf 8043618171440365453450)) (node (lf 581699) (lf 819750793317302312) (lf 581699) (lf 581699)) (node (lf 1153045214564843680) (lf 76972190040076) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 8657969249) (lf 118760074543192) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 83572548509830) (lf 3506491) (lf 846751504521461768) (lf 83572548509830)) (node (lf 127005875364007) (lf 8043483056850111528976) (lf 7453367409167124955186) (lf 127005875364007)) (node (lf 1513271053890756686) (lf 117659958689846) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1639378441600868452) (lf 1004418177033715754) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 114908697043081) (lf 3440993) (lf 7674692288364302270476) (lf 114908697043081)) (node (lf 11289920815357025861650) (lf 9150287705672744402968) (lf 972878682367131704) (lf 11289920815357025861650)) (node (lf 118761551708356) (lf 136355548954736) (lf 118761551708356) (lf 118761551708356)) (node (lf 13724918087124272316500) (lf 1004417078730031164) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14429905047) (lf 954870333050617872) (lf 7231952420594004721684) (lf 14429905047)) (node (lf 138001260109979) (lf 7822203199355556839452) (lf 1044942873474957380) (lf 138001260109979)) (node (lf 138003407855819) (lf 1004413776705437704) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732019293) (lf 1004421477716131914) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 88521223348365) (lf 927848738104918074) (lf 7969822193439333613606) (lf 88521223348365)) (node (lf 47834057990151) (lf 1135007169977434152) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990851) (lf 860288693830090772) (lf 1990851) (lf 1990851)) (node (lf 3195139) (lf 127556167565416) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 155655) (lf 3178773) (lf 7453151213295266594824) (lf 155655)) (node (lf 1826977) (lf 16107724912) (lf 936839988132839462) (lf 1826977)) (node (lf 14698537163) (lf 16107044904) (lf 14698537163) (lf 14698537163)) (node (lf 16577781959) (lf 122605479362580) (lf 16577781959) (lf 16577781959))) (node (node (lf 9887580933094851559428) (lf 3293511) (lf 8707908112678497615880) (lf 9887580933094851559428)) (node (lf 10994736881380117200906) (lf 7084369458605781860368) (lf 8707836078174203740210) (lf 10994736881380117200906)) (node (lf 50033618214931) (lf 9298167921729048674362) (lf 50033618214931) (lf 50033618214931)) (node (lf 16040943791) (lf 936846585403932722) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013707411) (lf 3309933) (lf 8560235083095773691916) (lf 12013707411)) (node (lf 31339772796967) (lf 9297978751853001097240) (lf 7969903270327254335548) (lf 31339772796967)) (node (lf 8191327264458147414166) (lf 9298140914424935563348) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528440393833) (lf 909834883244310596) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 88520954912905) (lf 878304192388087836) (lf 7674728321559367811092) (lf 88520954912905)) (node (lf 12953559197) (lf 9298023790048298139676) (lf 111058459787338) (lf 12953559197)) (node (lf 12839366271999406669852) (lf 747674510333100044) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1007727) (lf 1044949475577888848) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4630683653) (lf 3440927) (lf 7231889363602151653384) (lf 4630683653)) (node (lf 2214797329) (lf 981902379597906006) (lf 828755797709619242) (lf 2214797329)) (node (lf 114362766885004) (lf 7822257252446690033710) (lf 114362766885004) (lf 114362766885004)) (node (lf 16108036326) (lf 882810541465698342) (lf 16108036326) (lf 16108036326))) (node (node (lf 1140973575) (lf 3342673) (lf 6789149493632830849036) (lf 1140973575)) (node (lf 129754989936780) (lf 131951059927056) (lf 7748515317645549535288) (lf 129754989936780)) (node (lf 8929188018558074372242) (lf 9298167925027583557696) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507057856721) (lf 860290895269298232) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10182981046450943836164) (lf 3539321) (lf 7748380189865518874644) (lf 10182981046450943836164)) (node (lf 35737953558553) (lf 8265069170114444247064) (lf 8707836083671761879100) (lf 35737953558553)) (node (lf 12691792317210438565912) (lf 122605479125012) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 141303956185273) (lf 1062957277017636932) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3959660571) (lf 116553870016547) (lf 909808496374530068) (lf 3959660571)) (node (lf 1564855) (lf 8043744272225569259548) (lf 115456506298450) (lf 1564855)) (node (lf 53332555800609) (lf 1004411577950584844) (lf 53332555800609) (lf 53332555800609)) (node (lf 1958111) (lf 1062964968028889170) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13356032135) (lf 3162419) (lf 7674674271766769500168) (lf 13356032135)) (node (lf 8265006124671490523280) (lf 684626310882066448) (lf 8707908131370195288106) (lf 8265006124671490523280)) (node (lf 131405666967755) (lf 8265123225404600696878) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943787) (lf 122606687518758) (lf 16040943787) (lf 16040943787))) (node (node (lf 9346855575561) (lf 3391835) (lf 7231952416195958210572) (lf 9346855575561)) (node (lf 7583686673) (lf 9150666003643397701648) (lf 7969930289725995352120) (lf 7583686673)) (node (lf 51133264076821) (lf 138552693194836) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577880275) (lf 1062954527768805432) (lf 16577880275) (lf 16577880275))) (node (node (lf 5838675991) (lf 107214061027363) (lf 6936777493816350752788) (lf 5838675991)) (node (lf 136902151184537) (lf 837755296490520604) (lf 7969939303522319876164) (lf 136902151184537)) (node (lf 1117015867454570648) (lf 860280996443275272) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16980599003) (lf 1062958376529264710) (lf 16980599003) (lf 16980599003))) (node (node (lf 51129237069845) (lf 1116999921649516590) (lf 81371645837332) (lf 51129237069845)) (node (lf 1630403) (lf 954858784151683112) (lf 1630403) (lf 1630403)) (node (lf 942181) (lf 1044957718492545036) (lf 942181) (lf 942181)) (node (lf 17249050865) (lf 127550328922204) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1138699) (lf 3350935) (lf 8707745983091911983112) (lf 1138699)) (node (lf 126455515504774) (lf 783705503087001616) (lf 8707746006181656166450) (lf 126455515504774)) (node (lf 1513271053890756624) (lf 138550679928886) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16980517101) (lf 122606955757610) (lf 16980517101) (lf 16980517101))) (node (node (lf 7674566190327676371080) (lf 3539297) (lf 8560136003903971360780) (lf 7674566190327676371080)) (node (lf 12550824083) (lf 837753097467265048) (lf 8707908139066776682552) (lf 12550824083)) (node (lf 117112082825364) (lf 8043735292514105196622) (lf 117112082825364) (lf 117112082825364)) (node (lf 8121147507) (lf 105015977672764) (lf 8121147507) (lf 8121147507))) (node (node (lf 31337759301653) (lf 1080971122617221136) (lf 7748461254658811691028) (lf 31337759301653)) (node (lf 9224227824150620029082) (lf 100066027552796) (lf 945864779573641286) (lf 9224227824150620029082)) (node (lf 1126021967331868874) (lf 1004418174752014344) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 70926889492541) (lf 1044946177043005514) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 846764701413228692) (lf 1080971125435793466) (lf 7231970444888118886438) (lf 846764701413228692)) (node (lf 12027736550504384708614) (lf 981886979388424232) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047258181) (lf 882810540257738772) (lf 7047258181) (lf 7047258181)) (node (lf 3260675) (lf 129750157590623) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1138823) (lf 3326229) (lf 666607519426314248) (lf 1138823)) (node (lf 1826971) (lf 963883583041880142) (lf 8560262118987189125158) (lf 1826971)) (node (lf 8634058124478159274122) (lf 1008922871206674472) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1908841) (lf 1062930883168428052) (lf 1908841) (lf 1908841))) (node (node (lf 1206980094170578948) (lf 3244363) (lf 6567707499954620760076) (lf 1206980094170578948)) (node (lf 12550758539) (lf 8855274904083629555728) (lf 97864320254002) (lf 12550758539)) (node (lf 102158438020455122562727954) (lf 117660629778496) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8855513644349823500462) (lf 105015306584114) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12013756563) (lf 3482023) (lf 1044912086343974924) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 8043645190834743672856) (lf 909830486607085628) (lf 93696104730989123407757334)) (node (lf 1777753) (lf 9298276022413756923988) (lf 1777753) (lf 1777753)) (node (lf 66528306077753) (lf 1004417079266902084) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 119309428007061) (lf 963877533110681628) (lf 8560172037099036901396) (lf 119309428007061)) (node (lf 139101174472861) (lf 123155772080156) (lf 8560262142076933308496) (lf 139101174472861)) (node (lf 1826911) (lf 1004396184787566604) (lf 1826911) (lf 1826911)) (node (lf 2105595) (lf 1062972121565462608) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4764803079) (lf 3211559) (lf 6936777487219280986120) (lf 4764803079)) (node (lf 6509830161) (lf 1135024766928781398) (lf 882798993238163498) (lf 6509830161)) (node (lf 129756332327052) (lf 7822284274044454305838) (lf 129756332327052) (lf 129756332327052)) (node (lf 7449976939) (lf 1004413778718703654) (lf 7449976939) (lf 7449976939))) (node (node (lf 5301723143) (lf 3277139) (lf 8560036924712169029644) (lf 5301723143)) (node (lf 7449468971) (lf 8855364976076177129488) (lf 7453376419664914595896) (lf 7449468971)) (node (lf 51133264076883) (lf 116562057658446) (lf 51133264076883) (lf 51133264076883)) (node (lf 1085498367919587536) (lf 1004411580903374904) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 117108257235091) (lf 3391869) (lf 8707610881700160389140) (lf 117108257235091)) (node (lf 66524279136281) (lf 8043744270026546003992) (lf 103361878392892) (lf 66524279136281)) (node (lf 119311441764505) (lf 107764958093380) (lf 119311441764505) (lf 119311441764505)) (node (lf 1153058410315186360) (lf 107759924928580) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10537361547) (lf 131954482479144) (lf 8560226080294565445652) (lf 10537361547)) (node (lf 96718788228421268288241696) (lf 8855419025868775440412) (lf 8707908156658962727000) (lf 96718788228421268288241696)) (node (lf 106389051217826615441096736) (lf 936825694683004940) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 2105473) (lf 122609640308818) (lf 2105473) (lf 2105473)))) (node (node (node (lf 22541666230281) (lf 3309875) (lf 8707691939896383438856) (lf 22541666230281)) (node (lf 1368103) (lf 7895891089861657165840) (lf 8707691962986127622194) (lf 1368103)) (node (lf 8781650092566125297806) (lf 9298239972726016966702) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9224444023324234301610) (lf 882810541734133802) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1140957193) (lf 3195229) (lf 7748461250260765179916) (lf 1140957193)) (node (lf 7583834129) (lf 6862891440528599253016) (lf 7969939296925250109496) (lf 7583834129)) (node (lf 64327672045637) (lf 136353804124246) (lf 64327672045637) (lf 64327672045637)) (node (lf 16309182643) (lf 122607895478328) (lf 16309182643) (lf 16309182643))) (node (node (lf 10268893331) (lf 131954482479139) (lf 7674647256766074994708) (lf 10268893331)) (node (lf 67623924949035) (lf 981870486713860124) (lf 972885277826285636) (lf 67623924949035)) (node (lf 51133398278171) (lf 860290892048072712) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846250203) (lf 122608835002438) (lf 16846250203) (lf 16846250203))) (node (node (lf 33537050976269) (lf 927848737836482614) (lf 7453286337776762372134) (lf 33537050976269)) (node (lf 1459221260487139394) (lf 837769590141796392) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 876611) (lf 105012756643852) (lf 876611) (lf 876611)) (node (lf 17249018081) (lf 129757338239068) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 2885804043) (lf 3522881) (lf 909801897694150664) (lf 2885804043)) (node (lf 2751782921) (lf 9664004112) (lf 7969903264829696196658) (lf 2751782921)) (node (lf 123709085573265) (lf 105565599039546) (lf 123709085573265) (lf 123709085573265)) (node (lf 1957999) (lf 1062942977796333610) (lf 1957999) (lf 1957999))) (node (node (lf 936836693155217544) (lf 3309923) (lf 882782498953134092) (lf 936836693155217544)) (node (lf 1089973376620322962) (lf 981868287690604568) (lf 7453367414664683094076) (lf 1089973376620322962)) (node (lf 65426915254343) (lf 8265105228598277226574) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986798647) (lf 1044957721713770556) (lf 7986798647) (lf 7986798647))) (node (node (lf 48929945329673) (lf 878301993096364056) (lf 8707691946493453205524) (lf 48929945329673)) (node (lf 35738222026781) (lf 7822257242551085383708) (lf 8707800062571324244042) (lf 35738222026781)) (node (lf 9224371956382669815962) (lf 122604674056200) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68726792364093) (lf 1062960569982378058) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 270359) (lf 12885450816) (lf 8560136018197622521894) (lf 270359)) (node (lf 1035945575865442498) (lf 12885426216) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1892455) (lf 909832138022010900) (lf 1892455) (lf 1892455)) (node (lf 3326211) (lf 6936606350433440595976) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1597579) (lf 3490073) (lf 7231871349203642138632) (lf 1597579)) (node (lf 1564815) (lf 1117005970372755534) (lf 7674647268860702900266) (lf 1564815)) (node (lf 15906463941) (lf 1080981565829988392) (lf 15906463941) (lf 15906463941)) (node (lf 108807751488355205487820840) (lf 122605479559188) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 10537246859) (lf 3359055) (lf 7453151215494289850380) (lf 10537246859)) (node (lf 1400973) (lf 8265006115321614434320) (lf 7231970454783723536440) (lf 1400973)) (node (lf 133605361361107) (lf 136352327729216) (lf 133605361361107) (lf 133605361361107)) (node (lf 7584211049) (lf 1044940128856637490) (lf 7584211049) (lf 7584211049))) (node (node (lf 1220629) (lf 3277173) (lf 1044912087149379596) (lf 1220629)) (node (lf 135801968418983) (lf 9298023787849274884120) (lf 8707800054874742849596) (lf 135801968418983)) (node (lf 66526963769431) (lf 9298167937122211463254) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955258445950812216) (lf 972885278027612228) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 119309428007049) (lf 1135014318951071772) (lf 8560181044298291658772) (lf 119309428007049)) (node (lf 16980091037) (lf 7896134290838605381660) (lf 1062963868517236816) (lf 16980091037)) (node (lf 778319) (lf 860290892316508172) (lf 778319) (lf 778319)) (node (lf 2105535) (lf 972892974609006674) (lf 2105535) (lf 2105535)))) (node (node (node (lf 9597689991) (lf 3195179) (lf 7969795155348894924808) (lf 9597689991)) (node (lf 12953329821) (lf 1135026965952036954) (lf 909820591002435626) (lf 12953329821)) (node (lf 44535523106831) (lf 9298023799943902789678) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449960523) (lf 91265841201190) (lf 7449960523) (lf 7449960523))) (node (node (lf 11745239183) (lf 3408215) (lf 8560054939110678544396) (lf 11745239183)) (node (lf 1071961176664260774) (lf 8265105194513416765456) (lf 891813889074315320) (lf 1071961176664260774)) (node (lf 51132995625029) (lf 131955220676686) (lf 51132995625029) (lf 51132995625029)) (node (lf 1990771) (lf 1004418177973239864) (lf 1990771) (lf 1990771))) (node (node (lf 117108525703317) (lf 3539325) (lf 6936741465019331723284) (lf 117108525703317)) (node (lf 66524279021593) (lf 9150566928849641881624) (lf 891820484533469252) (lf 66524279021593)) (node (lf 136904298930389) (lf 127558314950719) (lf 136904298930389) (lf 136904298930389)) (node (lf 1153058409375531192) (lf 936857586962661446) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 14698111123) (lf 878307492130979886) (lf 945837291782946836) (lf 14698111123)) (node (lf 1153027620231151776) (lf 9150593952646429409308) (lf 127551134302300) (lf 1153027620231151776)) (node (lf 123709622460577) (lf 1004418175020449804) (lf 123709622460577) (lf 123709622460577)) (node (lf 8658067521) (lf 1044957723592818776) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 9740061028098481635332) (lf 3506487) (lf 7969840191345168711688) (lf 9740061028098481635332)) (node (lf 88859811120685952419553314) (lf 702640709391581200) (lf 846774592655032370) (lf 88859811120685952419553314)) (node (lf 62128917192783) (lf 8265006136212335362102) (lf 62128917192783) (lf 62128917192783)) (node (lf 13429788193594314408036) (lf 1004411579963850794) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5435957257) (lf 3342685) (lf 8707691942095406694412) (lf 5435957257)) (node (lf 1369155863667130384) (lf 7895909108658213191704) (lf 945857084602859576) (lf 1369155863667130384)) (node (lf 119311307530437) (lf 138553095848026) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727597867093) (lf 1004411581171810364) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282159251) (lf 878297594512916496) (lf 8560090972305744085012) (lf 12282159251)) (node (lf 103916399648923) (lf 1134992876326158364) (lf 1044942872669552708) (lf 103916399648923)) (node (lf 67626072629275) (lf 891817738707189768) (lf 67626072629275) (lf 67626072629275)) (node (lf 2072701) (lf 945866978798223434) (lf 2072701) (lf 2072701))) (node (node (lf 85837127537679366701088780) (lf 1008913531129298998) (lf 6936804525309719674918) (lf 85837127537679366701088780)) (node (lf 11953940565910645915652) (lf 963870381587218472) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990887) (lf 1004393986301149204) (lf 1990887) (lf 1990887)) (node (lf 17248821441) (lf 14966227036) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 10403029131) (lf 3227973) (lf 8707800026287440527368) (lf 10403029131)) (node (lf 57727112241161) (lf 1116971880478474256) (lf 936846585202606130) (lf 57727112241161)) (node (lf 16174948497) (lf 8855301948771138011194) (lf 16174948497) (lf 16174948497)) (node (lf 7449927759) (lf 122606955954218) (lf 7449927759) (lf 7449927759))) (node (node (lf 3422724115) (lf 3228009) (lf 909804096717406220) (lf 3422724115)) (node (lf 12685041813) (lf 1134990677302902808) (lf 882808887232200764) (lf 12685041813)) (node (lf 103367511432038939215151126) (lf 9150593980134220103758) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130775) (lf 1062972120223285308) (lf 16712130775) (lf 16712130775))) (node (node (lf 84628054252200188107210772) (lf 927848735823216664) (lf 7453331363877431509012) (lf 84628054252200188107210772)) (node (lf 1423205656265465884) (lf 9297996768450533867548) (lf 8707809069770579001418) (lf 1423205656265465884)) (node (lf 68725718605909) (lf 1062924286098661384) (lf 68725718605909) (lf 68725718605909)) (node (lf 140754468946156) (lf 122609103437898) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 221199) (lf 13826023502) (lf 882796794214907942) (lf 221199)) (node (lf 8486466157489704943750) (lf 1080969471201902632) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047274535) (lf 1004417076045676564) (lf 7047274535) (lf 7047274535)) (node (lf 3293449) (lf 8559919828922833928200) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 286725) (lf 3260685) (lf 6789068426640514777096) (lf 286725)) (node (lf 1319063) (lf 15033983072) (lf 8707773021182350671910) (lf 1319063)) (node (lf 12175328513094792527882) (lf 14362001448) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15638257831) (lf 1004421474092253204) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624500363) (lf 3211591) (lf 1044909887320719368) (lf 13624500363)) (node (lf 1400875) (lf 8264925050528321617936) (lf 8707809056576439468082) (lf 1400875)) (node (lf 63228026200147) (lf 138550948364346) (lf 63228026200147) (lf 63228026200147)) (node (lf 16175194319) (lf 1004411580500721714) (lf 16175194319) (lf 16175194319))) (node (node (lf 5570453523) (lf 3195245) (lf 936825694481678348) (lf 5570453523)) (node (lf 1548437) (lf 8264961083723387158552) (lf 891816086486958140) (lf 1548437)) (node (lf 119311441649815) (lf 9298122900026426048596) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781943) (lf 891820484734795844) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715094462601) (lf 1116999920173121560) (lf 8707709960891962720276) (lf 101715094462601)) (node (lf 12685107357) (lf 8265006121918684200988) (lf 972888577971781706) (lf 12685107357)) (node (lf 68725987057693) (lf 666609717040283660) (lf 68725987057693) (lf 68725987057693)) (node (lf 140754468831420) (lf 114362027835472) (lf 140754468831420) (lf 140754468831420)))) (node (node (node (lf 4630585349) (lf 3490077) (lf 747672312719130632) (lf 4630585349)) (node (lf 2214830097) (lf 1080980471888609364) (lf 7969822195638356869162) (lf 2214830097)) (node (lf 15906513037) (lf 1135043453861691432) (lf 15906513037) (lf 15906513037)) (node (lf 136905372803303) (lf 1004403883113906214) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1187981) (lf 3244369) (lf 8559955859918876213260) (lf 1187981)) (node (lf 1548429) (lf 117657408552976) (lf 8560136028093227171896) (lf 1548429)) (node (lf 133605092909203) (lf 9298140903429819285568) (lf 133605092909203) (lf 133605092909203)) (node (lf 111225898279995991999184976) (lf 105015306780722) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 83418980732527781374738436) (lf 3424633) (lf 7231871355800711905300) (lf 83418980732527781374738436)) (node (lf 9076653868811560468630) (lf 131951596797976) (lf 945859283626115132) (lf 9076653868811560468630)) (node (lf 66526426865689) (lf 9150666047623862812768) (lf 66526426865689) (lf 66526426865689)) (node (lf 136905775456441) (lf 1044942878508122180) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 7969822190145161576584) (lf 107215269134376) (lf 909808494763917332) (lf 7969822190145161576584)) (node (lf 516143) (lf 8265096193911231774748) (lf 972892974407680082) (lf 516143)) (node (lf 1843297) (lf 1004410478438940684) (lf 1843297) (lf 1843297)) (node (lf 2023663) (lf 1044950569250971730) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13355835527) (lf 3211569) (lf 6936804508817045258248) (lf 13355835527)) (node (lf 12953329809) (lf 1135039060579942512) (lf 1044928579018391594) (lf 12953329809)) (node (lf 100949364644900102929432590) (lf 136351119769646) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846266603) (lf 1062972118746890278) (lf 16846266603) (lf 16846266603))) (node (node (lf 13892706439) (lf 3227993) (lf 8707664920497642422284) (lf 13892706439)) (node (lf 7583686697) (lf 8855446040869469945872) (lf 8707773031077955321912) (lf 7583686697)) (node (lf 64327135158293) (lf 123159530176596) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986896979) (lf 122607895281720) (lf 7986896979) (lf 7986896979))) (node (node (lf 1677910035) (lf 3473791) (lf 8560054943508725055508) (lf 1677910035)) (node (lf 12953526425) (lf 9298239960631389061144) (lf 936856480807256132) (lf 12953526425)) (node (lf 1008925627905638552) (lf 1004384089891045384) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 8255135803) (lf 122608834805830) (lf 8255135803) (lf 8255135803))) (node (node (lf 1286173) (lf 981891932828155950) (lf 972858891157831700) (lf 1286173)) (node (lf 614467) (lf 837765192095219752) (lf 614467) (lf 614467)) (node (lf 9445746397715736690848) (lf 122604942491660) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 8657969217) (lf 118755041206360) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 9664798854) (lf 3522875) (lf 7453367386077380771848) (lf 9664798854)) (node (lf 127005338427527) (lf 8264843985735028801552) (lf 7969876243231931924530) (lf 127005338427527)) (node (lf 1513262256791076880) (lf 123157516910646) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16175177963) (lf 972882534281707562) (lf 16175177963) (lf 16175177963))) (node (node (lf 114909770817677) (lf 3473761) (lf 7748479264659274694668) (lf 114909770817677)) (node (lf 12550856883) (lf 9297861658262689251352) (lf 1044936275599786040) (lf 12550856883)) (node (lf 972894631594852500) (lf 138554572243056) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 13724936101522781798484) (lf 945860937725395004) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 7896026202252887867526) (lf 963877532305375248) (lf 7305739396888977145876) (lf 7896026202252887867526)) (node (lf 138001260044443) (lf 8855220867485170778140) (lf 1062957271984472132) (lf 138001260044443)) (node (lf 120410684874907) (lf 936853734980976648) (lf 120410684874907) (lf 120410684874907)) (node (lf 70926889558125) (lf 111063492952138) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 103914386137229) (lf 963877535123947578) (lf 828753597075750950) (lf 103914386137229)) (node (lf 12027736550504854511682) (lf 864793387331960872) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 133056612319426) (lf 1004403881905946644) (lf 133056612319426) (lf 133056612319426)) (node (lf 3219847) (lf 127551134302303) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155659) (lf 3227925) (lf 7674512142180183867400) (lf 155659)) (node (lf 1269911) (lf 16644595832) (lf 8707800042780114944038) (lf 1269911)) (node (lf 15772278987) (lf 16643981352) (lf 15772278987) (lf 15772278987)) (node (lf 16577781927) (lf 1044940126843371540) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887580933094851559428) (lf 3342663) (lf 1044909888126124040) (lf 9887580933094851559428)) (node (lf 12550791339) (lf 100065222246416) (lf 972875383832248370) (lf 12550791339)) (node (lf 102158438020456222141603906) (lf 9298239979323086733370) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040911055) (lf 945860937054306354) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161191059) (lf 3342701) (lf 945832895347048460) (lf 14161191059)) (node (lf 31339772796951) (lf 7084387477402337886232) (lf 909830484996472892) (lf 31339772796951)) (node (lf 9076798002144061571222) (lf 9150593983432754987092) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528440393785) (lf 1004413780731969604) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 119307817394325) (lf 13087506460) (lf 7748515297854340235284) (lf 119307817394325)) (node (lf 16980123837) (lf 113260167282716) (lf 8707809073069113884752) (lf 16980123837)) (node (lf 12839492374438441861148) (lf 1004393985764278284) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 974959) (lf 1044957723055947856) (lf 974959) (lf 974959)))) (node (node (node (lf 1105927) (lf 3490079) (lf 8560054936911655288840) (lf 1105927)) (node (lf 4362346521) (lf 1008923977362178134) (lf 8560136020396645777450) (lf 4362346521)) (node (lf 1062963874826322060) (lf 8855274920576303972398) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16644907238) (lf 882796792805621798) (lf 16644907238) (lf 16644907238))) (node (node (lf 3154255887) (lf 3162451) (lf 7453232280287582666764) (lf 3154255887)) (node (lf 1433647) (lf 136349106503696) (lf 7969876246530466807864) (lf 1433647)) (node (lf 8929206032956583854226) (lf 9150666030031676768320) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 141303419314385) (lf 882810542673657912) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10182981046451145187332) (lf 3187075) (lf 7969741118750436147220) (lf 10182981046451145187332)) (node (lf 66524816023607) (lf 9150512885654113337368) (lf 972880881390387260) (lf 66524816023607)) (node (lf 12691900407449987498008) (lf 122606687084582) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 141303956054201) (lf 1062957271447494724) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 6107144219) (lf 116553870237736) (lf 7748569341049868779540) (lf 6107144219)) (node (lf 1564847) (lf 8265105201110486532124) (lf 1044950570056351826) (lf 1564847)) (node (lf 53332555735073) (lf 909832137485139980) (lf 53332555735073) (lf 53332555735073)) (node (lf 1958079) (lf 1062972121699680338) (lf 1958079) (lf 1958079)))) (node (node (node (lf 7305658333200028598407) (lf 3195187) (lf 7969822176946659196936) (lf 7305658333200028598407)) (node (lf 319523) (lf 6420151563962208682000) (lf 1044928579823796266) (lf 319523)) (node (lf 113813078204559) (lf 9298140893534214635566) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846250187) (lf 1004403883382341674) (lf 16846250187) (lf 16846250187))) (node (node (lf 1140973581) (lf 3440987) (lf 7305739392490930634764) (lf 1140973581)) (node (lf 4362412049) (lf 9298239956233342550032) (lf 936849883737489464) (lf 4362412049)) (node (lf 64327403610181) (lf 119861129461846) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880243) (lf 1062950674377728056) (lf 16577880243) (lf 16577880243))) (node (node (lf 3691175955) (lf 1597475) (lf 7231925398996240449556) (lf 3691175955)) (node (lf 1116998273120780440) (lf 864776894657396764) (lf 945863680062013508) (lf 1116998273120780440)) (node (lf 1117015867454554264) (lf 860285394489851912) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 16980598971) (lf 1062958370959122502) (lf 16980598971) (lf 16980598971))) (node (node (lf 18143888187405) (lf 878304194132918326) (lf 8707908119275567382548) (lf 18143888187405)) (node (lf 1663171) (lf 1008901980485435432) (lf 1663171) (lf 1663171)) (node (lf 876647) (lf 1062954524816015372) (lf 876647) (lf 876647)) (node (lf 17249050849) (lf 127558314950748) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1006739467) (lf 3408193) (lf 882780301540491272) (lf 1006739467)) (node (lf 126456052375686) (lf 819734300642836496) (lf 882803391284674610) (lf 126456052375686)) (node (lf 15101206735) (lf 9298122883533751631926) (lf 15101206735) (lf 15101206735)) (node (lf 16980517101) (lf 1044940128319766570) (lf 16980517101) (lf 16980517101))) (node (node (lf 936828446616682632) (lf 3162467) (lf 8707709956493916209164) (lf 936828446616682632)) (node (lf 16308986035) (lf 864774695634141208) (lf 1044936276405190712) (lf 16308986035)) (node (lf 118761551593620) (lf 8265096221399022469198) (lf 118761551593620) (lf 118761551593620)) (node (lf 8121147495) (lf 103360469106748) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143619751945) (lf 1116999919636250640) (lf 7969822183543728963604) (lf 18143619751945)) (node (lf 9224227824150619963546) (lf 9297978754052024352796) (lf 945864781184254022) (lf 9224227824150619963546)) (node (lf 999919527894007962) (lf 1004421473286946824) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 68727329366109) (lf 1044946171204460618) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 846764701413228684) (lf 1116999922454822970) (lf 7674692302657953431590) (lf 846764701413228684)) (node (lf 98531217821735768159698950) (lf 1080966172666970152) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852630117) (lf 882786897200971796) (lf 7852630117) (lf 7852630117)) (node (lf 3285391) (lf 129757338304620) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204359) (lf 3375385) (lf 6567788562548890320904) (lf 1204359)) (node (lf 1237135) (lf 981897981551394894) (lf 8707836071577133973542) (lf 1237135)) (node (lf 14027415749) (lf 1080980466318344232) (lf 14027415749) (lf 14027415749)) (node (lf 66528037642343) (lf 1062972117538930708) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1206980094371930116) (lf 3260747) (lf 6789068428839538032652) (lf 1206980094371930116)) (node (lf 15772115115) (lf 9297996761853464100880) (lf 8707908135768241799218) (lf 15772115115)) (node (lf 120410953392339) (lf 119859653066816) (lf 120410953392339) (lf 120410953392339)) (node (lf 1974385) (lf 97862910967858) (lf 1974385) (lf 1974385))) (node (node (lf 14161240211) (lf 3178869) (lf 1062926485121892364) (lf 14161240211)) (node (lf 101717107957927) (lf 8265006119719660945432) (lf 7969930291925018607676) (lf 101717107957927)) (node (lf 53332287348821) (lf 8265123247394833252438) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528305946681) (lf 945863686705791044) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 101715631349897) (lf 981891931620196380) (lf 8707745989688981749780) (lf 101715631349897)) (node (lf 1548445) (lf 131951865233436) (lf 8707836094666878156880) (lf 1548445)) (node (lf 794719) (lf 1004400582834143244) (lf 794719) (lf 794719)) (node (lf 2105591) (lf 114356994695248) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2617368583) (lf 3227943) (lf 7231925392399170682888) (lf 2617368583)) (node (lf 6510092321) (lf 1008926176385433690) (lf 7969903260431649685546) (lf 6510092321)) (node (lf 1695823) (lf 7896071250339426730030) (lf 1695823) (lf 1695823)) (node (lf 8255283307) (lf 1004417077253636134) (lf 8255283307) (lf 8255283307))) (node (node (lf 5301985295) (lf 3293523) (lf 8707610877302113878028) (lf 5301985295)) (node (lf 96218744414351) (lf 9150512881256066826256) (lf 7969885253729721565240) (lf 96218744414351)) (node (lf 48933972369477) (lf 117661569302606) (lf 48933972369477) (lf 48933972369477)) (node (lf 1153054011731837136) (lf 1004413779926663224) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10537312403) (lf 3416479) (lf 747678909788897300) (lf 10537312403)) (node (lf 35737953443865) (lf 8265105198911463276568) (lf 8707908141265799938108) (lf 35737953443865)) (node (lf 136904298930391) (lf 122608834625599) (lf 136904298930391) (lf 136904298930391)) (node (lf 1153058410315055288) (lf 122608700784708) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 12550643867) (lf 138551552344104) (lf 8707800032884510294036) (lf 12550643867)) (node (lf 869299194305118368) (lf 9150566931048665137180) (lf 1044953868591235160) (lf 869299194305118368)) (node (lf 106390194929471084095537184) (lf 1004417075508805644) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658067577) (lf 118760074346584) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 79790579942186610048679940) (lf 3326259) (lf 828737106011947016) (lf 79790579942186610048679940)) (node (lf 30239724216359) (lf 8264825971336519286800) (lf 828760195756130354) (lf 30239724216359)) (node (lf 8781650092566125265038) (lf 7084387493895012302902) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1941613) (lf 882798991828877354) (lf 1941613) (lf 1941613))) (node (node (lf 44531361882121) (lf 3244381) (lf 7969822179145682452492) (lf 44531361882121)) (node (lf 1369129474180055056) (lf 7084252369413516525592) (lf 945857082992246840) (lf 1369129474180055056)) (node (lf 51132995510293) (lf 138552827412566) (lf 51132995510293) (lf 51132995510293)) (node (lf 1126035163082014898) (lf 882810542942093372) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 10268893319) (lf 136352529055779) (lf 7748434233061047418900) (lf 10268893319)) (node (lf 94905178124558541550665770) (lf 1008892084880736284) (lf 8560262135479863541828) (lf 94905178124558541550665770)) (node (lf 67626206978123) (lf 882810539452432392) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846250171) (lf 936859779543466058) (lf 16846250171) (lf 16846250171))) (node (node (lf 51129237020685) (lf 954870335600754742) (lf 801731999311478822) (lf 51129237020685)) (node (lf 1459212463387459588) (lf 864791188308672552) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 876579) (lf 76973599350796) (lf 876579) (lf 876579)) (node (lf 17249018049) (lf 7785381951) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 5033287691) (lf 3547567) (lf 8560199052099731406856) (lf 5033287691)) (node (lf 7046766631) (lf 954842291477217296) (lf 909824989048946738) (lf 7046766631)) (node (lf 132505178595473) (lf 7600923351756606799930) (lf 132505178595473) (lf 132505178595473)) (node (lf 7584211023) (lf 1062972119015325738) (lf 7584211023) (lf 7584211023))) (node (node (lf 1204243) (lf 3342691) (lf 882782500563746828) (lf 1204243)) (node (lf 1515699) (lf 1008889885857480728) (lf 7674728343549600366652) (lf 1515699)) (node (lf 48934106488855) (lf 9150548944137946316878) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 1062952873400721468) (lf 7986667575) (lf 7986667575))) (node (node (lf 48932092846101) (lf 878304192119652376) (lf 828743703081713684) (lf 48932092846101)) (node (lf 68723839311931) (lf 8264979100320919928860) (lf 936859780952752202) (lf 68723839311931)) (node (lf 53332555817045) (lf 1044940126038065160) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672658419804) (lf 1062972121162809418) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 270351) (lf 13087801408) (lf 7748515307749944885286) (lf 270351)) (node (lf 963883583311200390) (lf 927847081589604392) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7449944167) (lf 909808494965243924) (lf 7449944167) (lf 7449944167)) (node (lf 3178761) (lf 7231754255613330292744) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597587) (lf 3522841) (lf 7969741112153366380552) (lf 1597587)) (node (lf 1826959) (lf 1135020368882270286) (lf 8560090984400371990570) (lf 1826959)) (node (lf 13624713357) (lf 1080987063388209192) (lf 13624713357) (lf 13624713357)) (node (lf 13282160193960349040680) (lf 860280998456541222) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 10537246859) (lf 3490127) (lf 7674512144379207122956) (lf 10537246859)) (node (lf 1941675) (lf 9150449830861283524624) (lf 7674692312553558081592) (lf 1941675)) (node (lf 120410819158163) (lf 138551351017536) (lf 120410819158163) (lf 120410819158163)) (node (lf 62129722695761) (lf 1044957721042681906) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 15944596496403) (lf 3309941) (lf 1062926485658894348) (lf 15944596496403)) (node (lf 7010591510958326464662) (lf 116558433779736) (lf 936852084371357756) (lf 7010591510958326464662)) (node (lf 53332287348761) (lf 8855446081551400173658) (lf 53332287348761) (lf 53332287348761)) (node (lf 113643491687329514818043960) (lf 1004421477313478724) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6789122479188201341064) (lf 107214061027368) (lf 8707754996888236507156) (lf 6789122479188201341064)) (node (lf 1564735) (lf 8043708243428550230044) (lf 114356994670672) (lf 1564735)) (node (lf 1843423) (lf 846753702135431180) (lf 1843423) (lf 1843423)) (node (lf 2056439) (lf 1004421478253002834) (lf 2056439) (lf 2056439)))) (node (node (node (lf 10134560903) (lf 3244331) (lf 801715506637062152) (lf 10134560903)) (node (lf 15100813469) (lf 1080987068958376032) (lf 7969930282029413957674) (lf 15100813469)) (node (lf 61028197556295) (lf 113261375242286) (lf 61028197556295) (lf 61028197556295)) (node (lf 8255266891) (lf 122606687322150) (lf 8255266891) (lf 8255266891))) (node (node (lf 13892722831) (lf 3424599) (lf 8707628891700623392780) (lf 13892722831)) (node (lf 1071961176664260750) (lf 9150548910053085855760) (lf 7674755362948341383224) (lf 1071961176664260750)) (node (lf 64327672045651) (lf 136353267253326) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986913395) (lf 972882535221231672) (lf 7986913395) (lf 7986913395))) (node (node (lf 14295441557) (lf 3359103) (lf 7231889370199221420052) (lf 14295441557)) (node (lf 12953526455) (lf 9298140881439586730008) (lf 891820486144081988) (lf 12953526455)) (node (lf 123709622493337) (lf 860264503768612872) (lf 123709622493337) (lf 123709622493337)) (node (lf 2056315) (lf 1004417079401119814) (lf 2056315) (lf 2056315))) (node (node (lf 12550627467) (lf 13087653934) (lf 8560235087493820203028) (lf 12550627467)) (node (lf 1153027620231119008) (lf 9298167905236374257692) (lf 129750157590620) (lf 1153027620231119008)) (node (lf 1153045214564909264) (lf 972882532268441612) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 8658034801) (lf 1062968272133914712) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 9740061028098951421956) (lf 3522871) (lf 846751502910849032) (lf 9740061028098951421956)) (node (lf 88859811084653856798556166) (lf 6862891436130552741904) (lf 8560136024794692288562) (lf 88859811084653856798556166)) (node (lf 53331750412305) (lf 8855301946572114755638) (lf 53331750412305) (lf 53331750412305)) (node (lf 1639371844329750628) (lf 936853737262678058) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 79724190736521) (lf 3318163) (lf 828739305035202572) (lf 79724190736521)) (node (lf 1369155863667081232) (lf 8043483061248158040088) (lf 972878680756518968) (lf 1369155863667081232)) (node (lf 119311307530389) (lf 131956428636256) (lf 119311307530389) (lf 119311307530389)) (node (lf 112434676557187077582389332) (lf 909830485197799484) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14429642899) (lf 878301992559493136) (lf 8707664924895688933396) (lf 14429642899)) (node (lf 138001394393259) (lf 6862972507520915324956) (lf 1062957271447470148) (lf 138001394393259)) (node (lf 104576584825608357357961242) (lf 1004411577682149384) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732084845) (lf 1004418179181199434) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 85837127663781805736280084) (lf 1116999922186387510) (lf 7231952430489609371686) (lf 85837127663781805736280084)) (node (lf 14228693186) (lf 1008906378532012072) (lf 14228693186) (lf 14228693186)) (node (lf 1892547) (lf 860280997248581652) (lf 1892547) (lf 1892547)) (node (lf 9482761497348356702400) (lf 1062977068226936936) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 11476770955) (lf 3260741) (lf 936823497069035528) (lf 11476770955)) (node (lf 3825541129) (lf 1134986279256391696) (lf 8560226096787239862322) (lf 3825541129)) (node (lf 132506252353681) (lf 9150449853951027707962) (lf 132506252353681) (lf 132506252353681)) (node (lf 7449927727) (lf 1004403883919212594) (lf 7449927727) (lf 7449927727))) (node (node (lf 5570207763) (lf 3260777) (lf 8560199054298754662412) (lf 5570207763)) (node (lf 1466517) (lf 7084333434206809341976) (lf 8560172059089269456956) (lf 1466517)) (node (lf 103367511432038939215052822) (lf 9150666037728258162766) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130743) (lf 105015977869372) (lf 16712130743) (lf 16712130743))) (node (node (lf 84628054252200188107210760) (lf 954870333587488792) (lf 7674692292762348781588) (lf 84628054252200188107210760)) (node (lf 12953559227) (lf 105563585773596) (lf 945866980207509578) (lf 12953559227)) (node (lf 51133398294557) (lf 105012488208392) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153060609606910140) (lf 945870277333106768) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 188431) (lf 14228676692) (lf 7969885243834116915238) (lf 188431)) (node (lf 1663051) (lf 1116998268757737512) (lf 1663051) (lf 1663051)) (node (lf 6912794663) (lf 945837291984273428) (lf 6912794663) (lf 6912794663)) (node (lf 3326217) (lf 8707493781512778776584) (lf 3326217) (lf 3326217)))))))
set_option maxRecDepth 524288 in
private def p37151 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x131c2619190a37746ec26d934c960b47dc5828af1065a2f62582c337160947de5898c5906622fd2256c3d10959449e893912d09b647da893c4c70986449aa84c3af017a502aa83c22906ea54160d681deaa07131c9a7535189b6131c9a848bd838202e411041f58f82166ca7e8485119623344a0893711c222f4a4781f509f954063e085230b0a53cca7fc22b11da077c414c877105153f60d88747090a157a2ddc5970b7553ee2d1859f0a8944be303862ea16344bc8f881d5216153e634286830bcd53de1d68159063d53d647289279252249aa79c597045616142db4aeba9e653d4577832f15d553d619d833517ad53ce19e833306722c0a7facff529e607640ed8ff0a9e740440ea8ffaa9e3181c3154ff5a0123fd40eb905e897746649ad84bb26a553be8e69361098a4eb2a76c7970f3e1df2a75c3c3005a04aca4a83da96372ffc5ad837517e112b636a84ac95f72c6c57d54e987a20f2c27552118f9a19bc3bf51fda26e484426291fca9cf38747da84c51e6d53968c49327098a4c0a256c1190959538e1e786530bcd538689890b303aa47caa6fc5df003209ba1b6c3ab06d93186102820f033d2f8e0208062908721b44214b1b96360cdc1968be296372ffc1988c609617083410d819e95f72c2c57d832b1635537608784aea9b7006403154d9a9a25352a6bc5a30b3e1522a6ac04104dd534e2d085a309515346307860b0f650b8e12982e2a99f08e40cf54cd87a2043c25654cb8e9e0db2a2fc7cd28bd53263e883baa98f0f442564b05960a0cac58954c592021ff646f87fca98709040d354c1832601a2a5fc32502b2058403454bd879a18141fc533fa67e4d1421c934aa977181c13554b98752090c1c783ba86df0eac1b754b787561d3c1b754b5836e07ba160c3af058152ce1d4823d076d52c62f68620a95f0354536ca6d14e60b2c53d53438c7619049a154ad857a1a36348868d0bcd0f5e1e183d6a9570944038828ca953148428f8ce0877f1f741df54a78bda0f6a226c415089a10d2a52d3f91001528e06c80dd1fe51ee63dc8778a7cf0f1c32093e72939528601583dca93f081410781a0a93b094403c828c87bb17c41ee488191be2202a4dc205041e069a409c8df1025526619e86e4a92f0f0c0eb942528b65256441881590da2052a49d0812116130c83454918bb617743ad53d18c224f42a47c5230b6d52361d487dd04960eeaa45c7d10f0552263ee824b0779521e05e80f0872b0e54a42c7d107791ef63de83b4a907165c3e284630b71520612383bca8ff0f0c2f883d8a89301c4a2453f38bde4fcaa3ec7490f961eca0d4c7dd03512a06393872d0f65213603c828a81eb24bc42640ef81ea082407745c7858e0b4454041a98b3e092c2e341a5834a081c0d4547b823212c2189c3a5062551e601383d900b251de3fc887aa8eb009c1ec521d84a2094c90e547380424f541798322a8e3082c10e80eca8df238c411c9371045502629494088e931d2c3a485e6a8db0ea41df546b848e03d2a34c1af0ac111562d280c908a9519e3a8849d0ae1519643988e991d623a2a31c74703620d62a30c3ab0eae517e34187b2a8bb02f40f9c24701d507c60f8820503e551162ec94450cc5516e26d80fd025951662ff803b07d91fe649887f8a8af039403354558d121ada39ec74f0f651ce639e87970e71514e3e6877ca8a3174c373544f8506413aa26c8bb1282205aa25c76f0cc5512601180d70121511e3f18878a88b241449788eea8871dbc26c86e6a883032c032543f8c72197aa1ec63b0cbd50ee3b886609023090c0d147ef90fe1fbc408812ca8730f64331943790fa24264918908a86b0ac491354338ee21b9aa18c6a10c3d50be3f7891d0dcd50b6384816506452246448892f10f11fae43e87eb121250a2a15c0d5209d50a6350865ea84f075c04a418d831a060c11054258be600b426d83dca847131c07f812ca8431c240b2850ea83f08ac10185b710562504470541d87921b0c07f8494a83724444085419912224bc400541783ae025aa0ac14d0de2504e0bf872128232074475892aa81f11c4a06c6870d6d502e34482c0a8130e940a586f3062a501e390885912822492a02c59f0b8d1aee392872b0f650c6630383190ccb012413746618cca172c33046b58d6a1e6435d54038c72198aa00d189060245da9ffc2fb22c1042e3ab836a8213042c0848220a7f72134497891690674fec41944558d2611529f5c3af057d1e1e2d2869308b11e163c287950f0d0026004800327d54ff60ac8341033d4f862d28454911b237c446483ba7c220ea442c92f11211f8e3f18884a7db001c00293eca7f724bc47c53f9925e20ea9fbc88711254fd600380030c760a2a9f9c7710cc54fc60ad8220916b1fbc45a53ef8012000447dc5fb07d51f9e3f388faa7db0d4c36282e490a71fbc42948878fce221a9f5c639080d4fa644a892311654f9e20393e58fe621029f1c89127c324bc482489988460ab241ac93110690aee1d782ba8fe71fcc44c53df89c60f7a9eec92f10650f7e1e583dea7b7214441fc923107d4f662fe8620a7af057c0b18020a7ab05840ae8020a7a7055c0aa8020877b0ea41de53d1809a09ba9e7c861128224ca9e6d0d901aa41429e5c209042207ba9e4c6a30d4a4cda9e3c6a30d4a4a5a9e2c4b7099246f29e1c2370769) (ReplayFast.packedGroup 6 0x1e841b75597835a56563a1835aa7e3168c9f855938fb255a2ac8c91d10dd04c60988020ab1f085ca05555990da23da0fec0ab03fa5562ab2c1b92ac954e62dd952d02fd520e3e29539290556363f38906aa9b1f3caa6558b842e067aac4c2450b8555261da954902fd561e9ea8324888f02dc22355858eb215d204cc0990041560e0a984fe8deb19c435a467f8e8606b41d185870f7608ac2cb88e111c62184411891d06b60d640ef81e10ef61de4a0f80710c761b1407e865f120a4fe407a88ef05160b8c37a867f11e5560612080eaaaff0564191557d817a55ee14793eaaaf320a449e5577849202fc079557583621d1c1ad456183621582ab9c209042e0682ab8c159064955be020826caadb54e42dc556b8c0e09b2ab4c23f0b89559e10880ecaacb10342b95563847204f40f55561833a01aaaafc1c30eb215caaaec7a70a21556e05380f0aab30d6c14393eaaaaf02f49f55555817a5512aa9d4650b715546a8d83d4aa9f029c21a554d849211ec2e2481990462062aa5c32902fd552640e8872aa8f529c03355458d124faaaa1c69327d55506302862eaa7f22d443f5531915e54c2a9ec7410abd54ee10b81a6aa731deca9bc91d11c50efe1d483beaa6b22044175521908620c2a7ec8f311c152fe3fa88e0a95b08f4a3654a7807a00fc11054978fe220baa47c24328d951e610188f6a8eb1a1c22b54738be65472a34c09f004123ee3a088faa8bf1eeca2dc5870b6d512e3389454a8871a2415e543990ce23b2a0fc7790bde1dea226c3cf0899505e1d69472a82b165ca0f5409878650e20fac6f103e94ffe1d694bea7cf0ebca5653c3878651e257dc521282912ee8dd84ba92971f04a4749498052505a4a3c5ef288525162f7944a92870cd4a0449418756548245ec5a1117924de2cc94fc926b009ca53474b8e96517a498c07927cd24be5758afa8b8f0b4c2e347bd87421ef21eec3c307b924a61e19474924700b4a4b484d8c82213248ac7db0d6d23ee2cc946891d70f1447d48df805a516a44fc30727fd0a36128828c85170944145440b878e102a2dcc5970b710f9e1e283e687db0f141f64315874a0c52130c24f04c10976127825c84bf093c12f4407878e101a1abc3a306ad0b9612982e490ef0e849e143b587420ed21ecc3c307b10f561e183d489270f2424943e9878a0fa21f5c3c507d50fbe1e283ee891f0f242474491879212422b0c5990ac111162ce8444905b21dc416487590ee21d2433c87710cd217e43b885e903f21dc40f420391d6080a413c8eb104d21b6475889e903b23ac40e401390da004a435c86d10d5212e436884a901721b440547ff90da1ffa42bc86d10ad1fc646f87f091b7237c46d48ab91be22aa404c8df101122de46f88b69227245448948bf925222fa48ec9371269233649b88cc90c724dc43148f3928223ca3fac9410fe9232e4a088ca9177250445d489d92822272430c94110c121664a088589223244448e48d992222362464c9111191235e49188d6914f248c453489592462252434c92310d121264918848900b248c40248c592622312452c9311149211e498884691df24bc47747e1925e1f82457c92f115d1e4e4a38792927f252c3c9490392861e4a47bc9490f2523d64a2879291e724fc3c946439206190a2ecc8f30bb123c647885d891df23bc2ec483191ee1762417c8f50bb1080e4178202905b20c4101482b905a080a3fac82b0405004e3fa80128fe31fc400947ed8fda004a3f4c7e900251f963f280128fc31f84009435987460d621adc3a306b5158e2cc85628abf16642af44fb8b3613ea27ec59b09f913fe2cd84fe8893167422444478b3a111a202c3c7080910261e3840888070f1c2014495879212522dbc5970b6d16ce2cb85b28b6b165c2da53c589a24f12a85c2372a1553261d494c8877f092c1df54cb8756532aa6ec3d129b952e61a394b8a90708d4a41549d8c825272a3dc6d528f550961e19424a8c70e8ca315459878a5162a33c5a128cd502e1d7940a82170eac08542bd875e0af222cc5a508b115b62d0856c882b0f3c20a44538b4a114a228c5a508a1115e2d2845686430eb41904325875a0c92193c3ad064d12a61e884a886e30eac1b8436b87560daa1b4c3ab06d112c61e884b089570f4425543fb879a0fea289c5a30a2514462d185108a1f168c287431f875a0c7a191c3ad06450ff61e683fc87f30f341fc43f5879a0fd21fbc3cd07ed12be1e884ae8a17168c285450d8b4614321dcc3a907710eee1d483ba876f0ea41db45c38b3e170a2bac5a10ae915c62d085708adf16842b745738b4215ca2e0c59f0b8116fe2cf85be8b8b167c2e25513879a544aa86c3452a19534e1e894d2872b08f41ca54218b465082a16c3ad285954ce079804504d954c648b86e4aa5f05f4a96c8e5103724a440d42bf84d209bc30582be80c70aec06280bd00c554ae0969529a92a0f6aa93c0ff29d5549642e88c191d6230242dc92910b5548e34486b2aa430a3c1b4551f848203caa8ec6e507b6546e440891ea3fb03f4a755127a24e47f2a8cc813123d545e022951104d9545630786070e69544e026861107f9544606280c100410f6e1e183daaa1f177c00c826caa1b0eb437f81590645542e2cb87c90b6d47de3e485250b0a048ca79946f2a0d46ee8dd84b909a6133c8c751bba376)) (q (ReplayFast.packedGroup 6 0x38b63d7879d08b61ae410e84571b9236a46d784390d4a2ad2714c7a5042613742b84e25875a0ebc308804d04e1388606c80909c3f17ec1f34ddb8d3e197a6c5c5011a93010c1fd4d3180f219042044c8180e602525b8c71309a61b923b3c42903d50e7e1d583ad06ab046436a82f486232424331430f8006001414693db05c90ad635c84270d6507263d283ab0f3a0ebc1d481c9053a0aac1538e1f1c8638a415a8e2505ee39243bf8e210ee20d4c5f98c310586320215ac1c9054e0aac71483b31c861e943d7879d075e0ea4724877f0ee230f460082c5058e09fc5508cb11a92039435b41c99b165a0c6ed802916e23894b428e2907320bec154829b072e38847248e431c3e17bc0e48e2d05671b1407e81cf05c6215407a8813122e04ac19d86e4839f0cbc1969688839317bc07e8d8b005234c41d5839f075a0ebc1d496870392073c716949917ce2f5c5e48c0106aa0c3c18882b505661d9ca3c54998d8a03f4b4582e310aa03d44098917293204aab45c33106665a2609595190dc938b62598e2cad0f00a41d683a92cfe2d3c5b588070662506c09256859c4a376c6c5821d0416084c1d783a906e607541d981e9169e2d8416282c714c22e2423e80f096e35a0c6ed8d8b0f4a0eac1058213075e0ea418082f71c5207a47248e2103aa5a1c5a78b7116c20d4c1638e1f17120a7c90896851c855a1e71483ab075e5a1c14f8e1f06a62d341618b5ead0f392471487a50f3a0ebc721877f0ee22da41618b5cad0b1dc45c65683860e38a417f8e21060a38941d5879d075a1eac1d483b32d065a14b44829f1c3e0d4c62b833106662c3cb438c7ead1338a47128e490f4a1e741d687ab0752390c3bf877118c60cc41998b1d19665a1e0c98736ad0b0c1c71482ff1c4239243d283ab0f3a0ea45f383531c3e0a7c721877f0ee23002b41cd8b043a082c1d48d4901d6035413f8a72ad0317a4a144e2d89b60f7c716567f80e20252b3ec63b295559ee1a982e4acf317ec01a83ecacef17eca5856758a025332b39c6cb020e124ab38c6c50dc95496a9284feacdf0d2cb36c13f034559ae1d683af2cd30104134547588ee51d2b19c5212c65599e1d1874311e55996b32966719761184555566788c611745515665955a32f422f8cde894f17741fc84a70a251b3e36986ceacc71d0c3bd55cf80425444ae7447f8fb2092423f85c4acc3092423f87d92809597e2db94f50e4559760ad81a0acb71e5c3d386b2acb30294b2bc23b03dd595612183b6aca700cc013805d28ee0f5ab28c1c30eb215c2b27c7cb0e6d54de3dd9536ac9b1f5439b564b817202ec010563b8faa58eab24c1b50366591e0308020ac8b1f3c2e24359835a1d0c1ac54b7871252daae9c24b2ba5590e3e796418ce60e243c1563f8e0e0c9ab1ec7bb0af216e2b1dc23f0b8558e61c883bcac6f1bdc0a98314ac6b161c0f05633829a1bc427e5603814e580ab18c61916511e4e35389130f2558be1a487d728d91e3e47288e7124e244c390878f0d4d217e42f88ecac5b4f5401082e9064558ae176836c956f338455b8ce4ac5311745cb560b866a582ab13c3352c4b052c3798314ac47588c97687172781588e389871925e1340e29085271a05588659294a919a15816b028b28ac3f07640ed90a2ac37075c5a85603a8ba580c05e82472c360d1c1c583b6ac3b587428e8cdb0af233a2b0ecb910b0e335ab0dc799058258660208068ac2f5834603561582ca144aa9cc2312a71584e2bc8ae6ac2308c40bf560fac1a33542948b20ac1b147428f8b28ac17052caff4113822e044c1105609892e142ab03c525199558162918b1eac07091c1c583bcac03005403455ff8f8208c42949538abfb0e3ca4255fb875606dc11055f98a7e0f7a67fc13900412ade22e8cbe90df21bc6938acd08be33fa437c86f08c6118467e486f9592117455b486390c621baafbcaaf08be32faafac0c504c60b0209ac135004157ce24b850ea97f165c28f814d297e16eaaf8c03304c1578634995e0abdf085c19355ed8e821deaaead5d503bd52d60548387296904e60d9813903d557ae0b28510abd3056c28855378b6e54dc3bc55e7896213b2ab6c7bb2ad95796a8882c0abbf577c24b879f0ae1578e1e883cf0add578606482c0a8d3083c0ab815528d2558aaefc4970ade143c20893d6abbb10440e08572abb31034aec48a1905a2282aedc1bd044157663ca87990ae6575e10893e0aaf355e40f055d5904e2192ae9c7dd0b8957462f683d8ab9f0a449f555cd842215caae5c8131081214e308804d07f50e061c08852aa870324aa155c98122202c44147e9881222543f455c78fce21eaae2d32f2302136c97d55c3aa6e16daae0c66f0d6d0606115852502460604a7955bf82b2068aadec0b901e156ee05587f4ab73233447155698f9e55a2a25c7d9289556663e6866f28a9214eace828f077a081410495988fdb22ec47085ba82931f6ca4041478292051c17188530fd956560d69594ab6f06cc0da8020ab2b0de4aca5485848e5212adac1b903dd0606a968180ab67198cad8c80b121d56be38087b2ab5b1a0422246cf8d9e1ecaad5c7db077956a643995a791d216eaacdc1b72b3556960218064ab4706b41ba81e0ab43089cacf867f86f219faacfc5870f7616e2acec28f0f2a1e641b782112af5566e1479599aaf6) (q (ReplayFast.packedGroup 6 0x353615883b305ad351615882d89a7f1c543724ab58d7a1b9254ac2b1179129b631d8944926301cc2a984088b8f17ec2e348fd80b6531430f45c78d4a187a0e4d6b30392171c53688fd1b9259ac0118d7691fb0724b3585c714da24c40e48e25152a00940118d851b520c142fd8d99050a39bc47e89092d0218ec31c8e9c861f0d4c1874a958392171c5368d671a7e00a46a28e251aba0f4c4988e5b1d1623f448496810c762a52536c9310b8e5acc0e48d7b14da009c01685f11aee5a546a2829d1a9a396c350863b1b6529b66bd89310cae5acc0e48e250f5e08743ce820b156a29b420f841b0b8a3c4422b86b101e6599255ad6b3043a082c793842501e62ad2536cd7b1262195cb5981c91c4a1ebc10e879d0416358472f8f0514da35726b0c6572d661ebc10e879d04163c2c6b08a6d884a1ac46b880f314d9397e49886390bf635ec2e38ef31ae210946ab8f210bd20a0c350861f11fa242432d876f1e6535c66b8829d1cbd3bce21c800927ee4fba6bdd66b039124c62e381c92cd63bcc6bd89311acf359c01380231b45359e6ab802b1a7d24c60e4966b2d6638943d7879d08461074a3886b91ace35dc4988d3e9acf5acc0e48e250046359a6bdcdcf004635ea779c0032d6607247128ef3084a107c2148f911ee63f7c7a6843927de222444a84070c820a747394ef3839259ac7798027055635ea779c1c92d6638943d7821d0f3a3c147938f2d0842109c22c8f0b1e2210e435c86a519792ad6b598f27156a107c7b64ab58f5e0724712821d07fe11643ce96b30cae1acc7938f491aee10947c686a30872037455a4ee180e6024440187f900b53a766c896911b5d3a2e2fd8e6f8bd250c2716c5fb0c3d35fe6bf890c9c1f17a42fd869f1b67187cac6865e9aff2024b4c4d679b6603747164931843a1ebc22b8d5d1ace358435280d908722ad22e3c5c7126135569fb840692630eac1d781c9075a09ac2ed8269002a0a64b3596b30f5e1e744988e551cde353454a80a7055610943598e5f14db03745364a9587560ebc0e483ad04d6176c134801505325acc737966b1afe353410e820b0ce203ac707493192622a526a7c775173524c66b881c9075e0eb41d5826b0bb609a400a82992d0e59acb598e25043a082c0758d7f0ce20aa47078d5d1aae353c6aa8423083a24c2707c3af07520a0c53694af01ba368c2118db29aff087410580eb04321ebc3ce83ad0f560ea435982ad060e0c040cf8735125e36646a980d514d935c60e496872cd65acc71287af0f3a029c15582a70d6635c46ae8d571a9e3554212841f12630d4c6b38d61087224c26b8cd711d02109453680dd1d1535c61d58d711e5a3b5c14186a106a62fba6b8c7a507561e74212878314da03747c88ee11f0e1a841a98775191d29b61d783a9050629b254ac1c92d0e59acb5983ab0f5e1e747938d771d3a35c46e484250852029c15386b91f1a3f7c77980dd0d460d4c54a4d71ad6607247128f49078a5a1c74e966b1aee09441d783ad04d200bc03880d52d32200440187e10ff203f402d8d7f1c1d171e0e4966b07a65acc0e496a91ae2171c6bb8d452d2a0f6443c888310f64fe440587e71cb6187c35086a51af6359c14f8419084e35346b08d3f0c8201e404882cd0515396e14083051aa5171e6b885c7050635c42e381c907a65accb54892910fa242443d87e71106202c7128fe51e723cf472d4f3983923894b48829f1e723d3431c94289e7b07241d683af1e7a187c2fa826a9e7b072471286a10d4a3d3479e8419084e3ce46d48079284f03540484fe59ae2171c1e996b32d5224a443d87e711061ffc1d783a9006a17ec02d861f1d930b3416a8c328b8f07241e996b32d5224a443e890911061ffc43c93f91c4a3d242e38e6f1c1e00d41288d7f00b6035406e8dc91f1a109c20d8fdf1eda18ec42682cd0cbd35feb59827f060a3b226b8c1c907a65accb5483ab075a0ebc6b8826904d65a1c00a85db053235fc494887901ea0a0c74e8e6f04fe03f476483011fca509c7794d7f87560ebc0e483ad04d6176c134801505325a1c1e996b32d5235dc6a78d4d050203f41ec8d5310f20c0407a8d7f1aaa509e362967a9ae307241e996b32d523894b5b8d771aba17ec1ec888310f6202c3f3861f0d421a946bd8d67053e10642138d4d1ac235c469f8079284d5ade0e483d32d665aa41d683af1252220c3ff96b7005e09a2b5bc3af0752016cb5acbf505922f2ab59c1c9075a0ebca5d56b1a8ee0f6ab57c07100e63954b488f0aad5b0ecc3b9837cad57009c1ed947700b55a760b494ea911750bc44555218c825484a4e45c79c4a3d24b358d77006a009c10e820b075e0ea4b488f6d053e3f7c31c83d9110621f43ff8909053a197c6e480eb0b8e5a72b54d6a91e4e17cc7f256a98bda17ac79956a790b620aab52c19300c95a8ea08817cad43244437251fd89b647f2b4fc03500b95a7606a805aad0f0eac1d683af04d209ac00b9686ad3701fc14c569980e20242b4bc7e70c3d5a5671283ad075e17d42fd827100823572b49c88112515a461d583af2d1f194c0438298ad1b230447b568b8c7623baad3c641080d2176ad3885cad0f177417a56858a52345a5b8c5eb16e15a0e1f68493116a222a724c51f1a412af6290852915792afe55f8a5b0a3e2b22721c59d016e080a5b8c6c516e1) (ReplayFast.packedGroup 6 0x249c3904385965a14745974303966238447f48fcf0b3e16845728b35070a050418196291dea3ea43b984bf16652cc67e7859f0b422b9459a8385041a085408e830103d92c562d185a12cf52bd62d185a51f7a13cc1fa8f4a95cb0e143d1879b06021e0256ec12b15b754643734793841a08542d08b3d0af615dc5728b31073605040f643859f9e1e8c3cd87a90b423b2c39a8add0f020e6c1c78b37070a2cf42bd8ae4870b3f3c765879b0f521cd456e87a30efa1e041cd838f166e0e147f48d3d0b421f043878793162a0ce457a47938cae16542d2857b15b62b543a3866d0f262b8a59bc59f16862c5c19c8af68f2719dc22e879295bb3f3c2cf879b0f521cd47f48ecb0b462cdc59c8add16852ce62cf85a1166a083410a85790aee2ccc0a080a903d52cde2cf85a10f361ea439a8fe91d96168c59e8add8e2e2b7259ad4af166a2cec2c38b3e966b15ec2c08b4495bb15347de4abb8b3e168c2d08abb166a2cdc7e7857b0af22b7459c87a30f360e6c3c04bb18e6a15325d6ce8b11052aee2cf85a30b423f3c5d68d1715762ebc2c08bb11a392aee2d185a10b3e2eb468b8a2f157604fc7088fcf096608540e39563014a5adc7c78427084a106c7f18f2b1ee200b42f883db0aa6220c7d4881528f6049c07e8e9e975b2aec09f8e111f9e08545d69563038e2aec259859f0b4a0294b5b8f8f0902109c212841b0d2e3f8c7958f71005a17c41ed863910f2220c43e8885102a2424093865b001e15e42044bad9f9e2eb45d8c7a30f360e643c04badad7a168c2d08bb095771eb43cd859f0b461684b5f8fcf1576345c5d696291f52154c25e8f711e56105c20e8cd2975b384426b96c095773f3c3d1879b0b4616842d28d1b0aee16146838cf3175a5b0c0528abb08be3e3c21284271e561e0cb5481e71c215b0e2d18fcf0aee16842c28bad041a08540f596291f5212f4b60c3df1e55334e7c786b119a657c2b5fc5a31985346e2d185a10af2160c6804d078b46168468385771a352ec668d857b17615af62d185a10af2161c5d656bba92a049ab5cc52d118b231443d56b78b3e16942d18aa719a2117c65b56a989b63fa2b0ac8050ff557c62cf85a319a1334e2d185a52be2168c66955f188ba32da72dc2b104bd370eb5496151b8637342f68dd9099e1c4cb5b951d2be2396c6d056b78b46168435e86c31b7a4f6608784b09cb717b472d82ff1b36365c14086c527b21b94b59c91111fd5aa6b0a8dc31b9a17b46c4802d09a20f6c43f887b12221f9c6ec871327b20a046cd8b7105ee365ab14c5a30b425aa2b0acdcd2c5236842f6821b0f3608343d49615004e00b46a18d891cb6064c17f8d9b07761cd4191892eac2b3734b5985ed2d6e366cb5c83db10f61f9cb0a93d8ad731e6c3d484b32d721cd4a6b56b9ad72362425985a30b4204cc6ec84ab098636f2b5cc4db1bb15adeb148da10bda396ab59d6291b4217b41408e5b1b355aa608784aa9cb70c1417b8d891bb2365c01684db0d8a03f41ed8879110621fc07a88151cb559ee1e8947aac5359ec1409628ad2b0c2c171567babe217b41ec887b0fce4f64b0a96298602366a6dcc61f1b72016ab0ac7151bb1584e6d695131b1d57c601683071b11571e02183f6a7b317b42d185a52cee36b4a8993d91b1d2e962bc8ba4ab271d640e1836e961f0dec1bc8b0eab1b18e46bdc5f11af5559e23c95928d931b243a182e4869b090c1a6946c9297165c2c186dd129653d438e54cb870a532a5c7d629171d52be56f961315c151c63e9873a8e7b1f3439e5433ab8e187a55fc2052acd2af655e8abea7ef00ec12f53ef8e6218ba7f5c5d309293f960968fdfa836201a7c8c0ff03ae154cb3f8495115e20027c6c945121624443618946916f22dc42a4f87892600341f64f6d8e2614aa7a6c74d0ad93d263b98baa9e7b1c4c30d4f3981ae025a790c0d51e2301cc0484ef980e63be277fc5fb006a0faa77cc639080d35766ae81d5123e204ca114ef3862e09ba773c5fd2be13b362fd86208fcb20d43f24eadad42176274ec8b91d1720540954e6f8e125852731c295037e0da272fc25f05b6212441b4e5b9222394617288df06f21b9a03ac0751ca9209649388249c87041c36584949c4b0ac44264de99c8623da6efc17500b9372600782e49b730b3412f4c8b8c76198a496c87512592df66458c8d0af62df26d9c90111020f526d4c911121536761728857106136661588b5e80eb0ac40e44037849e01d401b80129b23154c24a4d858c0a362a6a6c2731a9935c648493f2839f364417f8da9073e0bec17b8db3039e3abc6f28ebb1ae23ab20e7cdb305f6364417f8da9073e073c6d18ed7053a366472a41cf839e36146f4829d1b32377a0e7c79d0cae1e943bf8db9039e35c46ce41cf83920ea414e81cf1ca21dc413983b31801073e07f86c309b600b40e483af075209cc1588dc9039e2f226e4c3ad075e2f126b8cd5d1ae2247a6dccdb91dce0a746cc8e629b670bdc17d8dd51dfe3b4414e8d991cf136466c88dcf05ee3b3417d8ef9053a39cc6ccc3b3039209cc1d783a9152936461558d9105ee36626c8c2fb053e36440e483af0752367413982b107662f226d4cda90be617bc6d182ab1e5936a679985f11baa0aac7f54d7b87b650dc32f4d7786f2315a6b8c88128493586019817300ad357626386c32865)))) (q (q (ReplayFast.packedGroup 6 0x1e6c5d68d791ee21e8c2cf85a3082e107468ecfcf1f1e3f8c3be85a90ede34726bccfcf00e6549c7a583c5079600240b485a30b42154c7d4947b1c423a7c708825301fa00a40eb812d101a203c3f08805005e51040474baf9b9a00240b4859f0b46083410a85a10a8e13742718fcf1f5238440f581d7175e3dc42a98b92975f00240b4859f0b46151c2718e1109ba3ea45d78fce9a7b16842d284390aa62e7a5d7cd07083a39c47f1863b1f192cbe3648f2b001205a45978f711a7a2ebc5984d3d965e3dc43648f2b0f361ea47de8733082e35e46e6800902d2087c2cf85a3041a3e3c07680d715792ebe6bc8fcf1b9a087c106821509c638440f581d7082e3e3c07680d714c52cbe6e68d790d923cac0048169041a08542d08fcf165e2cc426e84e31f5238440f5855329f52cbe0048fbd175a05d42a98e111c423ea2468cfe9001205a42cf85a309662cbc70884d311a12cbe2598fe9001205a42cf85a31c423ea425c88d18a8e3ef2364cfe90d9212cc59746c98d9200b47088baf11a10c46188891a975f2ebc7de800902d21e6c2cf85a30f520ca45d84baf8d9200b47088fe90be60f5443f8911175e3b2c38b86e50d8a0bfc74f4baf805a0c14708492384621f042db88cfa9ea1c82364cfe90d921b0c49185f307b621fc488888310161b9c4678fce91a30c1476548cf8b4216942a985810ede3dc47f184210c9210546e6806d01291b264918fe90be60f6c43f891110f203d444180091a7a168c2ca85a11f520f44a3d8e9f0d8a00dc70896291d163ef43728fcf1fd21b1400485210a52167c2d186e70b0205045d740378d8a20542f983c311be03f437386e5044a06bc36482e505c616042af83790296233c468885b10ce20b4b1380372b2d248e7f485f307b621fc4888883102a21e407a83c3001234f42d185a112463ea41e8947b1d3e094c3628fcf175a3a2c70888df01fa1b9411281cd05c65a142c386e6ad0b167c2d185950b42169468b8cfb02a658cc05a88bf10553a2e26f9628975b00243cd859f0b461ea42d08fbd0e662eb47248d18975b167c2d185a10a425a1257ac14d0462147c3dd952f0b6d248e7f485f307b621e445786c3092a03fc7088009091e390c74f81690f361ea44918e8b29ae0be439a49239fd2120c1e984e50be60f6c361887f122200240b4859f0b461b94181c70b0a9900264918f7115ea18e40048f2b1f9e0c0c7d48553097a2eb47f486c3092a003c0028409278722441ee4bad8c7222cc45a889510fe102400183dc86073f3c57a80091e56168c2d083d128f63a7c1818e11005a135c07e8bad07b90c0e9e18302965f136c2618b2f1c215adea9380ecad531dbc686400980123ea47f489231ee22bd432b87a30f3616847e78abb8efa154c3b78cdc87c718e42a9840280132bd47f485ef0796248c7b88639078e0c0c55d821b0b4608342d0947b1c423a7c70882530d8a03f41ef84b309ba3f3c0d089472a4e245c48f8f4b110a23bc40983e3001204aaa93c5a30b4a571a77ad42f10fd2bd677a8af51b9a3f8c1818429027e3cac7f484b30b46168470884ed005a50941e8947b11063a7c40a951981fa04aa77acaf51b9a3f8c2d185a11dea3ea4b1484ab1c2203dc7f48fcf09b210a45998f2a9deb3f3c7f18af51b9a248c7b885531dea12f42148f2aa9f7075c5c94af595ea3f3aa57c1950e6a53ea745c59f0b4234243cd87a91f7a1ccc28e8d0a968b0254403941b025d2bd67f489231ee201cc7f194af168a38440eb8095100e506c57a4b45a95e248c7b88fe900e63a2c79585f309aa0f6c441880b012a076c5a254af805200ac7088e8b1e554f0e09f96289deb16846624e8b92463dc47108fa90aa60f7c2cf85a109c63ef466c85a908463e3a710c4e12c51344626e83de95eb00a40eb84d9025d248e2cf85a30b4216946838e7115ea3ea44918e112c52138408784b31e5612c47e78fe90bc217cc20a80811b9a00ac1ed888310fa202c4848a6d1fc610647c79699019619c4b324b378bc212c2491cb371b9a168c2d083cf15ea3ea4a3d8e9f1a223f8c20e8f2b1f9e248c7f44d11966e37340148d071ce201c431d8fcf03ae0254405890f128a3fa259bc5a30b420f3c57a8fa928f63a7c07e84211fc6107c7e78f2b09ae17c4a754af5966e37342108fe3083e3f3c79585f1097a2bd4a938e1095eb2aec2d285a1166e373420d841f010210542ed8af51f9e3cac25e84211fc617c43d6879b0d623e3c1e783030f46064c6bc8e210efa3442710c59f0b4a04d4017966501964f0a688cfe30276334c3b78fe899a7167c2d08bab1a1a15ec6884b3786062cdc708813b19a5313e1658c4e99a70c0c59b8e1119a63f8c7e78e21027e2aec2d08b450eea076c5d584851771388666987a30f361df268dd43727e5341e2d085a519e7021c329841499a716842d284190c9210747c784151e563f3c036802b097a0f5c441880b1c412d161838ef4966f03fc0148b371fc610747958fcf098a075c0938b3ba83621fc1eb4b37805203fc08e8b3716763cac7f484c7024e203c46b8fe90cae022c3d6879b041a08542d28fcf03d61dbc2c984171f1e2cfe3588b8e967700a407f83c9098a5aeca504b3783ae3f3a599c02d175a5092598c59f0b46151a597d6291f510e162cf85a5070902d605980b50fc12cb648886de95cb) (ReplayFast.packedGroup 6 0x21fc48880cd1ada3a2c7da85d31575033674580d501990406310805d0e1a1c44b469632819b135401585ed07b6220c405808f03b60c1c77440318bda00c406696ab050a0c1475e40b38ba600041c285ab005600242f68595097a0f6c43c8883115e202c55a8d391efa34646b280b3092a003c0068101020a07dc33d844901a6123406696ab050a0c1475b448d91421112069c02b03a6034c04744498116116c21641f78b42169465c40b39a7200ac2f684bd07b621ec3f3887927ba1f8c2e785a30b2a16943a2855501663bfc79d95131c6a00cc13e8ee704be594c31096ab0c3e1bcc33c814b0e220334069947881671d1469c802b0bda12f41ed88791106175c1e185150b2a02ccaf8848d089202d403881f68893168c2d2848d1af2004c79d80332a2638d20fbc08b0c8502ce33d85550e8a00ac2f684bd07b621fc4888883101621e445787e30ba615e436f870d0e2223cc47b88e110da02cc22485af09f23732059c1f7016631c42dd45af90da080c2d784449a332ad47be8001070a16ac00485d31a31190e33d8433085a195c22d8642903f207c49f4dcd8ba6173c7c34d79891a0f943f04c71805615ec6384d3383261e6c2cf85a30f5215346bc87349a3300ac2f684bd07b621fc4888aba98e3117c0474ab580020e142d5802b001217b425e83db10f222bc5d68ab517470bfc7554ab58ba600041c285ab097a00ac00485ed07b621fc4888ab515771b940c9859f0b460c0a55ac001070a16ac25e802b001217b41ed8879115e2eb42a9807310f61f9c43f89111106202c2cf85a30b422e8c66c8abb0e161c542a6819515692aee66285d30b9e1b7c66d86210a82161c55d8b2297470bfc6a84abb80aa023a55ac2ff1cfd20be17f83051cfd16ae004859f0b463c3c79b85ab0e161c546e68eb28023154c1e38931112e1fcc45a882f0022125247fc5a30b4a17f42fd85ad9c62544c78445ab9e6e3a2c78d80090bd616ac17f8e848b5712fc3619531175913de09f854c870b0004004879b0f521ccc5d18f0f1e6e3c7c265871309ee16ac71883851c623c7c10d859f0b461ea42d08d0b1a32348451d84e50a3e51ec59e8e85064e0644638830d1d650e162fe824f0e26132c2f583c70aa63c6cb148e11070a1af475645ab9e6e3c7c3898d330b461694a8984f51e1115662ac855728f113d62cf85a30b2a16842d284f489ef002479b8f1f0e26132c69987a90f361ccc2cf85a30b2a16842d28d5b004623fc71895131e1213d665f8ce119b63354220843f0b5a16ac2ac855709ee13d4a3c48ff9e3e3cdc38985eb0bfa09f40198621120223fc3fe891100ba2aec55a84e497471ea43cd8733000200247248ba30e2a1c4c1828ec0974733dc5d14e9f8b46169471d95131e8539260048e491ce317f42fd8c129c9300247e487a90f361ccc5d18719060a3b526bcc1912c3133f62a98d090a3a340267bc02b0bda167c2d085d10bfa17ec6098cf709aa13941ed8d0b1a1e21fc2bc8b2c99ef00acb1484b32a39304e2d185a51c9a544c7aa4ba3805617b41e185a30b42304c7be8fc909920f6c43c88851af239241e8947b2c523aac12988ef19b60e162cf85a30b4a100467e8cf70af6147c5d1813d070939262d084e51f6a154c6854e118b4616849ec4d798b4616842e986bd12624f647da4c13805617b42cf85a109aa0f6c43f8911182613946858d0f1a3b15e43744c1389aa17b455ac5a30b42043c55a84b0800300242d185a11ed63f7403985eb182612cc0008d1d1e4a35e47d283d128f63a2c74c8fbb0d8a1c4ca8e4d799ed601cc60980091fba000468e8f250bd612cc1ed887b0fce220c4058d790e163dac039808b0b3e16942168e110d2e120406580909c23340c30d4d7998263dac03980091fba000468e848309ca3c942f584b307b621ec3f3859f0b4635e438a8ec71b9b06542a64d798012340c2f586211af20a0c6ba4d798b3e168c0c9854c9a3b00247ee85eb0f361ea471084e31f4a1ccc7dd87131a060f1c2cf85a30b42169468e84f31e8e544ca938e3f1aea093c019827d0c4223e448087e10ffa1234724805c9a3b168c66a40018966340c00080050056008c7928d751c42138ca938fa51f763d1c36184f32d05304e609802b1a39304e7ee8c1300112cc63cd87a9295e2cc2609cc131a3b0f7c7924c139a3a58a47d286c31a0617ac7b58073078e130c1ed8879115e23bc6098e431a09304eb148fa5078e168c2d28c13080233aa68ec2531a0b0bfc74c4d038b4616942fe85fb19db38fca898f46982712343f08ced1e8e13cc01a8fbb182635d2676c02f0b4616941fb4c138b3e168c0c985468c87111443686429573154c10f859f041a16842d28ced1a12304c2d4843908be3d0cb5b8ab8982716842d18d01001216947c284f31e7e544ca938e371ad609f46094baf87be37c25d6c5531c851fbe3f783d6965f249c47a4abb9576167c2d18d050a3e343a55dc59f0b4614a468148d1807617fc1f546c98d862b6ca1140099fd21e8c3cd85a10d923cac4688b2f1f7a3f3c00484dd1f52107c2148f7115763f8a004cb2f1f7a00240b48b30965f23443648f2b1fd21e8c3cd859f0b462cbc21484251a392cbe3d4879b0a2a1ccc004859f295123463648f2b1fd200243cd859f0f522ebc7de873329523fa43648f2b11a237345978baf1f7a)) (q (ReplayFast.packedGroup 6 0x85479283071db607bc0ed80d90116002410f820d0ce203c43528a6883ef076c04a41d39bc237f46f885ed00560f64082c88310160364b4c40cd820a033470380011a0e37841c280091c1a074c70e84f9175d074e70682850bd2387431d825109f21dbc6f884dd1c020f2422440cd820a022c004879b0b3e083410a87a90a2a387439987131c1a07ac0664105870a00040fb80090bd2341c22081051cda39641e181d31cd23a2c73284bd294221fc488848d0d861002246cd071cf9074e72c802b1cda17a426483d910fe24440e98e7d08031dbc36f41d38d7a384473286c3080104160fb80091a0e041435e8e11091a1002082c105088207dc00485e90f461e6c3d4877d0e66074c27d8cf71a0513ee1e1863b04a213ec4778fdd1f7621e426794a083a718ec12885e911fe3c9479b876f14925112082c25103ee00242f48d071d1612342aa85571e360f240e989050209155e00481f71d1612342aa85e91fba13ec7da86cb17451556738800889f700ac1e1863b04a223c44779445100a21e4b3f85892941123631d82510bd212341e184f91a063e9426186c32a6a5282246c63b04a217a478d88ff09f63c92220c1f7001217a4683848d1d16110472c8f1b11fe3c9479b82510c7613ee1e4876f08931b0ca2244419a0e0ffc2208e7d0e2a1122220c4fb1fba18ec038802b0bd2167c2ca85a10b4a502422083d90ed61d943768879110621f49fc880b121259f4145967f2d32376c32f83a30b02161c057869919f65564ad644fb80563a2c27c8fa50d861102246cd07001212343898e691e3e3eec27cc3c309aa29b4a1b94a0891b0024683840088930c1472744418c7609442f483c307b221e443e88ef1212185c32f44018bd23cdc73e802b07b218ec3f541f780121e6c3d483df09c61ccc2008fc903ee3f7420b80090f5a1e6c2cf86b11f321a7c2d48d2688030f7c271808b001207dc3d4879b09c61ccc3d1877d00121eb43598417043e167c10685a501e221bc7c5876f0d4234aa0fbc30503ed0f961588e5e870b000470b8d0701163f5473b87a30f36167c10682150b423fbc3be830705fe0dbc77e81ef1d4a0d4c3b98b7c8073168c2d285fd0bf600e20e9c63b11de1b0c79b41519a4a053e2bd8d28820b3cc472c863b2851040e1838efc81a710e446840b3860e3c0a02ec5fd006609f412f40399ea2544c7234001811600242d1820d042a16542d280011c1a37e469681eb1c3a0f1c03985eb016637c401584d507b621e4441887b27ba22143ff880b0fce041428a8285007210242eb863d0c7e040c6f995132a4e37746a3803301a609f43f094b100ba09840a7870d0e2a1c4440f817c820738747068df109aa17ac01583db10f22214039808b041a08540f585150072102431f863d0bae174c20283c70b4616842208151199e13542f5802b07b621e41f281030fc1054670e8e0d1be213542d0848309da3312081c15109aa17ac01583db10fe23644888d2d0b4616542d08e0107a251ec6f1810303a61bc437241d389fa230c45f882d11ea074c2d8858c80730a1426a85eb00560f6c43f891110f21f8c1e38d2d0b4616542d085530aae38041e8947b1bc6094c36296710e1a1c44477863d080223dc460838509f613f401c83ea870b167c2d185a519ea15ec5ce42858b4616942fe85fb1bba544c6f941059c3a38346f884d500121e6c2cf87a90b42381c39984ef0e26041468540b39c3a00243cd859f0f5202cc70387330e26033608080cc820b343c2bd8ba882032e642bd8ce0819b168466d40b38bd6344470085530d8612fc05981011be617ec06641018b4616941fa85f5019b004421186391c2d02ce045821f041a16846fe80311be6549c2468d46806316842d28439197100060008031020204140598e210f361ea42d08733050a03341c28553096a342a1c2c7a30f36167c2d08fb50996342c68785790b5234547c084230ef9033625980cc850b16847cf855319b504160008031020238840048105050a0e142f587131f3e1b0c2a984b30116002410f820d0b42169465c84491d3e3d0c2fe9527002235bc31c8fc308463e14246c0ed01ae2aa2224c5fb087200447c2863908463f0a1c2c59f0b423f247da855319b2168c2d0851d199d0a162cf85a30b420a147e48fb5096a33f2142c08b00121e8c3cd85a10e263e7c25f85531572108c3be96a91f8507de0fb87150e263b020fbcfc90e323b52082c70b0b3e168c2718544820300247be810502021c543898eb71eca065427194d6820b1e6c2cf85a30f521ccc39a84e3032a151a080cf7d1c423d7c25f80cd01663d92066c59f0b46168466d8ce119aa332cb06857b027a2e62059c4e3166100c60008009070a3a2c2d583c30bda00ac05980311ebe3df425e86c307b621e406688ef04a60bfc74440cd8b4616942fe85fb1c6a544c79d4031805600242f683c31d16168c2ca85a500e6041469d8fb5019a135449a803110f2220c43d87e327ba22143ff880b0fce102420380d30aae0a0c0808f412a2638e42fe80331dce097cb2986210c3e1bcc33c814b0e221562080c5fb006a10fc08083ec820b00ac25e893111220f6a066c0090bda3a2c2cf85a31f6a35b426a81932a4e0f6c7a0887b0fce1534699870b1c7209dcb3b40b380020e142d5802b001217b474580b31ebe3ed403984d507b6) (q (ReplayFast.packedGroup 6 0xf7a01bc0370bd6304a01bc039091a185400080250b4616942d884b3006e304c2ab8e9f09ba11240a98173070a074ca898e3f050a0c042aa41d39e8e0a142d741538b6200dc2ab8e9f09ba11241e58c13088212cc30a800109f600e424680250256203440980f5115e247c24986e50e2a0e1417b81d305c6054c2d54557982618540008039091a047410d879b041a1ea428a81750e2606843998b28806f16942d185572a2616b41e185b1096600e4246893510fe244444188790c2a000401280371c7d18f60b483032a39155e2d683c30b6212cc01c848d126a21fc488888310f2185400080251e8e00de609881501ea16b41e184b309f604742ab85a30b2a168427683d1090651ec22081d304a6237ca8e94eb0dce0b8c0e681d1006e161cb4245b18c2a000431e83df0b6216b231ec3df0c2a000408e8039091a086c10685ad0c7a0f0c01c848d126a21ec3f3814f0b3e168c31f85490e160a0ca58463f8c2a000427d969c8c7b3a7c0d08175163d188638594d68b5b168c2d285ac8b571b2c17184932c6e1bdca9244fb81fe03f427d84490daa074a2aac5a30b4a16aa27dc5a30b4203dc07f84b1089100e6a9380388883168c2d086c30d8a1124a3d81d2807338cc0208c1300720e1430a80011c660bdc0e980fd0d8a16bc2fc8e9f16e2245c48d80f512120b9427d83531cb900e630a8001023a38cc60985eb0f361ea419487150e6a11041848b1508920f2436184c70dca245c48d8909007111063d8821f04361ea417d829b06460afa01cc7150c2a000408e814f041a085476e84fb1cba110401c81e905563d4227dcd07053e3cec7a8863927e5110676e820d06521e6c1dd87a3042a0dbc1408b1a83a7168c2d284fa829f17ec2fe85f50c2a074c2aa8e9f088238cc2fc848d029e00022fcc19d2c31053e01285fb0bfa304c2fa85551d3e053c47f84411c66074c3108449098e17e2310c59f0b46168426e84ab002e185e1378341068615222fcc5fd0bf6074c2fa84410b5e304c2e48d03050b07643b986c8829f17ec2fe8285029e16c626d8c12829f17ec2fe8c13050a00b42fd85fd03a617e42fb85c90ba217d42d185a52a3a1c440a7802d07b621fc48886e72a3a155c2d185950b4a544c2d888f510b6175c17b8e868baf00b41ed887901ea03f4171962729d516c62d285a32a261d8c2d7c3011db9155e2d185a51a6e544c69745558c2a00042ab85fb0bfa304c38985150f5218543cd873303a617d408e85550b422cf42cf8b431a061e4c59c4555843608340d083410aa9155e0e985fb0bfa17d414281750aae1234a938e3300823bca2abc5fb0bfa304c38985570b921744372891701ea17d40ba848d2a4e38cc74394d501fa5a522d5cedd2a2638aa2acc87d1212196a2abc5fb0bfa304c30a84d30001074e30a81d3000113ee74395131c45074e10d820d03a604740d185fb0bfa3a7c1c281770f5218543cd873b0e322ca20e9c5fd0bf60e142cf85a309f62c540e9848d050a04740128b0b089203fc2d544498b46169471c95131e810a1630a800083a71e6c2cf85a30f5218545d884fb162a17eca938f4108920a142ab81d301fe17f41c281690256204c48f8c130b92174469f4557896613141ef88fe8893064c22441d38bfa17eca938e3300821854000802903a6029c03344fb8bfa17ec2fa821b0f520c8c27d82850ab238cc2ab802529aa357a2abc5fd0bf61564719821b0f520c8c2fa94d509f6155c14285fb0bfa0e142ac8e8701fa167c2d1848d0b57151c0b985fb0bfa17242e884b30256204c48f8d3f182515662fa84408aaf086c3d483230bf617f42fa8b0b0aab549ca6a8e3289f7185427cc11d000112362d185a51abe544c6a544498c2a1e6c2cf85a30f522ec2220c5a30b4a0fd21c2c5a30b4a3ad4a898e2683a7168c2d29612829f0fd47194103a7ba1fda066c2511c4902ce3ff888e8063154c018403984a217a4b4540018f461e6c066877d03a6033400080391fde3f743ba80b2807300e43b78773020500e67ea8771060e3bc2000c1d3019a000400487ad0f461e6c10682150d66053c01c8dc71faa0a9c14e86a1077a3bc4736836f1962323c1d98353105d053e3d6821f0f3608342d08d250d42374c153829d077a4fac6278ca68073168c2d0814f0d421a946e980391f2a0a9c14e841b1dfa39dc7bb838504a20f1c1e8947b1c4238447528f310d7a0d4c2f69520829f167c694814f0aee0504689414f829e2f021c2cf770aa63eba0a8c1511781074e70680cd1c2e00046c480090f5a1e8c10f879b041a0a9c14e80a71bd61e0c9f586b3077a1dd43508cb118aa0b2456740cd800203341558d88820b041c3658d9c819b0a7c06681d3070a0c1c10a87a306de00243cd87a905fe0c1439a8781085236546d08dd91b2e04146cd43858852371a0e9c307042a1e8c1b780090f361ea472c8f251db60bfc1828f370e6a1e047428eb3020b1dcc1a98715192103361558dc2800300242d085a50002341c06686490832107420a806d03a611040828e6d1cb20c1cae883851ca5110604580090f5a087c3cd859f041a08542d0802b1e4a3c5407886b9060e03643528ac3158e07bc2bd8a68820b16842d28649082a01b420e8419001204147c58f15060e574477283859106202c0fb4105883a10640048385020a57421c2c08b041a) (ReplayFast.packedGroup 6 0x50b29ecc165064d4e561a3948ea41f052c40d892702fe0a0c57251e980aa582a6cecd9d1c8d46d6a7f85b8a0a7052c5eec14d17b94066118822d14f13fe6a3785b6816700d4b3c80b300b53fae3dd85830b6d3fa6a26817e9fc7161c1bd8e369f9f052ca9c4fc385ce532a189c14b062521de3e4955310ed13fe37884fe9f7b08c442e4fa9829605f242ed6270a5221727cfce331c593e3e08481669f1b14a464e4f878de60cd43904f85822a08827bbc7750ee24baa3afc75f11e53dc62a784970a993d962ff83ee9ebf070c0dd84ae9ea305fca08871c9e970ac49074f4381ba2ab279fc16506493cee2ff93f69e73501cb1b4f2b869238aa78fc22906f61ef278ac24908f603c2781c1af2af257b277ec7310c613bce0fd81de9dd31c2c3184d8f9d3e01346c74db39b6652c2446c5ff0076223412f4ee7810e105276dc7c31db53b96772905304ee4062772c28304ea47a25f0caf917fa0cb45f04edb845e5522765c03f0a253ab63ae86e69d3f0134136405fa8ee017a744cb27106733942948cde8c3f17f402e88330c3d39f662796049b3b00946ce4e698fee016a732ce691cc939de9ca86a1272d39c68ca87b123a139a635286a3239d39968db86a12369397e379814b28f139763e082310a5216ea729c42501e534b60138d2c9c9f08dc71a4e49809a52f2446c839111a5162720c22f1c81391ea9785ba9c8314a471a4e3b8506415271cc21701d538dea85946510ed38d63e495a910ed38cea62805a9c57091ca364e25a0aa035486e4e238e2a4ee270bc74729f9384606a960a9bd7044c25848cf919e16ea572c6f30e41025e3798ae48127025c00180929b9b009c6e64de1aa6a50926edc0432979374e1a486309b9b016ca3b8928922708ec05280ea91cf02f415d46a791ce244c35342b985721a526e1c809011936e6102821101d53676019805d0206016a6cac23b03d1364636280fd05c9363e349886c9af350cc1ec4d61921a220468c4d5d85ee0db26a5c12d001e025269fc23b01d534ee07e84f29a7300cc43c888310f64f743ff87e71b7104161e481048d93131c3644d37878e5482699c231297d1136325844c9a5f1794a0b4d2d8be25022693c5eb1a7d155e2bb8556880317bc2004d2584f2358268cc02b07b1252e3db894a9a2b17bc6ae4d1380463ce2687c22b2c6907d628e81f49a1759aca6c4d03899e2aea3b1c22b0ec50e1628e8384850b1304142473d87561cf267ec02b07b533de2f8940298e31504b374c4f8a52581a609c3872b35250e3e08942975f1f6ca364ba984fa3b9a1acc37906b12e8e26f9674973b1d3cb214b7d8456567a59fc3c3294124d61e18934909b094442648778f9221da31ec46f0c792cf605f947496731f44a5c4b318022390258dc205042203c2585c5ed12512b1e038863b05152b0e26883da957717cc1ed4ab98e1257aa55ac6010c061eca524c5872905260611e96389297148c4a543138de60c4a03fc07f00f64faa47fccd91552117c65c48c3847e1702460c7a70f421b5ca7c48a180960fda447c20f040e07aa253c01702be129a437c64b082921b630483f8905f011c11047ed8fda207e06e80d91ff11fb683c80d522091fae11d80bb04411ec626a84db23911e4e1a1826a8ed7169405f82208ecb08bc0be47638af616da376c9810bcd1b7e1148233045e292a345c8d71165190e2928585238518fe34585e68c7b1034310d5d90b8a081410485730f424f8230bc7990f421df22d8c241117a591c2d095da869b1f5c1a645af88e602fc2d6c2472ab516ae23e86b68aaf145c49b95b90b69155611581de89f708a4ad144f5816202d4400809089e71b1417144498b3e168466c8b930b0e33721c2c7c104621fb4b19428581fe36420a9ccc30a3e331a008c615000239342798153002238c430a84410bda0f6c43f8911070a38e422482851c761b0ca7586e502d21882279c011070a123608e84ec8063154c7f5893080230e1471c8153029e393471f85eb0d8600c42128d8f082e108c71a8e470c720042018c3851c7238fc08e8037041a085430a8e37006238d420f8d8f03d6075c3d6879b0b3e169420e8b3f17290e160a982851c7618546888e310bda11046888e310b4616841e8947b1c4611242cf8e4d0d8a18f4a7542858c2a0e14718828500010e1630a8001070a38fa224c5a30b4203fc07e8e392cf6388a1c2c615088200dc2f6815307b6220c40a88790fc604740a7859f0b46083410a85a1070a333c66883ed0af6003401780351722049c6a581eb014a05a403243858c2a110401b85ed02a60f6c43f891109e60e1471c4441805a00021c2c5a30b4218541e8947b1c4600045b88e4c850b145408e879b0b3e168c10682150f52168430a8e3f050a38d420f8d8f03d6075c5c88b95172614743998100850b00dc6978e3f1c9a14543cd87a90c2a1c4c39984f483a70a3ca5b4153807218540e984b3023a167c2d185a102a60e1426d84d129ce39347e484ab050a534a1c2c4b30b3e168c2d08e311e6e3c6c26984ab29a63c7c142c0170bba185a0a9c4b30436168c3d485a102a638c478d83d128f612aca698323002e177413741538966047410d85a30f52168426d84d129ce39347e483d128f6534c0a983230bba53520e9c039098a131c79b41538f36167c2d187a916161cd42a440398966))))) (q (q (q (ReplayFast.packedGroup 6 0x5ca4199833918b1182e3058d8eae5704fc277572998d60cac64e57278d525482b92c7c10b6d5c8ea1b83d4ae432294483571f84e60a0490a571d802e01a2b8dd52d2c215c660218068adb7330c29196da9987331c665851d198547c6995827723e15c5e021886c9837308460d852115ed5c5625d91bb09a212dc8e056d9adb25c5462282c319355c5616382d118655c4e3d087a70a26083c2b857118b1643ce46b887c985b131c8794b65985a30d41ba8b64a75f4ebc26291d0ae1f06fcb424c4b85860b446254149871e05225a1c33916855c3617b832697db06bc0d68becae170dd46175709817a03aab83d2e104ee4792b82c60b04d5316e0a68c5aadbb31741988b16a89f513c9704c51adba0b0c1688c50ae0757c4606570187325a32b7fcbf5181e0cbc5ec56fd97ea303c19d8af0937b26f45fd56fb95f22bbc1658ae88d4f1f1435385b8adf327e45fe42b98c160ae2911c6390c76488aa52d449294a2b1ab7bce3929855bd612096f39c720682b78cbfb17be0cbc61055a780f2569aa39c4d528e55326123838f29915bbe01d9496addb2f345fc82cb182d5bae8b29177098645b2b74c02728e5584e26f9612adcf5b9c26d84c525b95b9e95984c7255940ee36186c520755b9648896e38d861b9ab70c61919c15b7e1638afeadbb32a41638c3893f32fbc1ba8b58937b307c1658bce934f269cb6e89f9058e26f2b6ec2d10586272a4d3c9b5133e0b2c4d356db8a323342b6ccbcb17ea0b2c60656d78a9e15140ad8512adab334428d8b24ada7303c605851d180d5b466078c0b0a522bc2b67cc0f180a148c6055677896e133c841405f9252009c02f55db805a136ca3946d58daa59daad9c63b00e256cc04855a38f421e643bf4ae195c2568aa26c54f289a1532ad1d5db2b455b3608984aaa37b08dc1178b2493f725d44fd4e7da37a130c8c94555835e15ec2aa4c4f9cfa313c59249798a22570a4bac975067625e2321c1230c855b2e2948c98ad931e643d38734ad8f081c10b80ec991b2e542948ad895c3576c117822915c12dde646837706f62dda646cc8d06ea2efa1c3c54f093615320dbc28f036e0e1c1b756c5814e3c52b61c10f0dad50e65be94392b29324628a969c93f727ec4c34b7b99220ddc1bd8b7a99232f0c1ba8c90ad83415c06a90dead7f298455056bd841e085c04493d2ad6f06e4ab156ab8dba148c2c19536a09b434c06a904cad5300ec13056a3828207c2a2dc7b70a52516a548c11d02f9298652f8a6106f22a429e7d3cf2b295a7639195c294bf0ddc1bd8a5ead2b1a9435193c0ad1b1e843cc8780ad1708bc1128a60ad0b0e0c1b74b858af22e12a45c39329155a0e48e8776a91719cca45567f8f4256a2467c7c10de214744675677823212bab3ac13b299d59be3d087a7070654d6173953506d93d9601d8f64acc31bcc5475643937e0b244fb4ec9acc23b24b215661955a2a641658a82989f05a473e8c4f0a4e331a55ec1691579590e62282c9193558e60ed8a6aac6f0e5c09b81e892eb25e4197897493f727ec19689deac6b11f42175621823239baa3dc58728f557661c182e71cc51f1e3e383b4995b020caec4c7b8f860ed25c3cb8718f60de46565613821e050a5a3cfe3168d2dce1bb8b72ac1f4c74350931aac1b583435286a120f9583683d86a32119581e05f8452ac0b02ec02755f1a5c61a8497055ed8936143a73bce770d4a1a8c9da55db846e576aaf5c0fd0fc1576e115823115ad57663268298abab2ae4ae146098c120fd271cc2071c71574605d8161009d01f6727807c98fb32c45c4837918f9329e5c6857b194d570eb079620ab5b05340a58c64ab530e649084723a9a61c8a079c20701e547fe2fe91feab472c5c1128b8680fb01f466f559f814e03baacdc2ad06da0a62acbc51d192955e62f88dccaab74fe406654fd8bbe53f203ec2cb188501ee03e807b0441556602383f8aaa711ec07755498b0a38daa58d3d329620082a9ac20f0645313e6278ce093a30cd44e85533824616243dd85251de5544e1039512a79f4f3cb31553188f2574a70bc5971c2e1d8aa14c57b035e5052a0bc3d12ca228f27fcc5871ff2343a6ced6a30e4127463db82250a4e048c36e942890bb08c4a0b88e5124e14a43e0814b10ba3674b05497992f20cd44e8552f86961cdaa92c5432cc15486300862ca96304cc0cf54af8c2a52c2496c341295d1ef6114837b0f7a24b4a6c542982961bcca14551d86460c840b0826c81e7085c0794139814a03c409c964aaa27085c07854ff8cda1df2342c6850c5d53f62f18694a9eb0ddc727494b8462252a38fd4f50e3d3bce11285b711ca238c40d88231de605f2a7dd6670e860de44998778919b233448154e786b20de40d695d48d1f1804314463f8d1e18fa2aec5410e6d11162ae8444a9b31edc36e871ca9af1e843d384990dad35761808d5ca9a70f441e6850a9b3b367457254bf87a21b542f354b985d60c8aa5bc3412afd52c61978ae4a95f0bacabf520f846214a4a0b920f11c91e263a381b10abd1c8e9eb85108e3f1c8c3c4871ea953116c2d954a188fa1ad2a41c20f0a250d5e3a18356a8f7570cb314e4186763902a20c54d2882153aa3ac14d28cb1eeca9c544d89ba144aa20c4971cdd50ceab79532a8535a8c38e54178a5250263e085baa80f11e435a53f785ce) (ReplayFast.packedGroup 6 0x16642cb8fb31ed25e9c6fb57afaf5204bc2cc85971f8200e4be68dd11fa60f7c27184dd1c2a3eb40eb97af091d5f3601c97a91f8204bcbe68897116a123c6888facaf9b107c73acf7508160a7473a57a9825e16742cb83df09665ea2be5c59d0b2e5ea6bd48f6caf671f542df46498c92179a9f4c0d708cd000e2f5859d0b2e5ecc2ce85990b2e000c20293e911255f264528464af8700ac7d9889107b15c866dd97211b5635042ee97c2af8f387c44497c5914e16742cb86a52f41102e2ce859900f219042054e839d060be475857c39b163702be0c63908064f8c32d57bf88063aa445657bd8b3a165c20184652f7722944494f6d8b36165c7b657a9918e229cbd457b988561034bda57ad8b3a165cbd657b78b32166c66757b58b3a166c65b57ab90fe0f52bcdc59b0b2e133c38983d5118a14aa7d9c59d0b323ecab90cdbb1b0e36ac5d18dc0aa7f166466248ad8b32165c4564fc789863b4e1ed953f091f16642cd86c3091d39ee2ce859708ce5df41ea468b8b32166c36184bf1cf61a2c2474e7b8b32165c3b784bf0b15386e124806485fb16642cd84c30d860bf41ee48ad8ede162a248c4d51e890bf6a9f848e825f39ec79a812f1da60bf470d859d0b36165c1ef849109665e6c7e38fed02ee14b446388a707cf1a8c232412f9cf63cd417e8e1b025e36041f388a3115a221440597211bae035c4a48fdaae4310a47f68403083e3dea201c59d0b3218e4201452f82ea14b21f3c3e72f563f9a1f3c12f1b0216742cb83e71112229c06e846687cf04bc6c082fd1c3616742cd859707ce1a5c23288a9119214bc897862f1c961814a2c8f528a5f166c2cb870b0e623f1c0ba852e87cf0f9c31686051ea504be09788a30fc65c8445488c91cf63cd42cd859700d205a40ce8fc7007214b270fc59d0b36387a097c59d0b36165c22d846508ce1a5c06597ab1fce5584035862d0c625484b878187025e5e1cba08cf4af670f64bd8c87b27d32294bd443e78b3a166c1f385f50c593ece0398404892316642cb83df092212cc26e97b11bad1246bcd8fed0b3a16641ef841f096613747bd8fb30c72100c9f48490af633f6c7d981d709225ebe345858caf4f075c2c644918b32166c07f8490af3716742cc859708520f7c6eb841d09663f6c7bd81d700e616342028ea9910a234a17ec2fd1fda39ec79a979b1ef65e9c451859d0b2e119c21480d91bad0bf673d8f352f363dec1ef859d0b3218e42018897116a5e9c4698597096613847ed8fb30b162eb43ba8ea905fa3c02bd6c69f08c95eae2ce85972f531a9423257a78b3a16644428403080a18e40398fed0852375abd2c5970b3a32eabcdd79b1cf60f7c79a57a3840e1432bcfc7d90b7d5e6e73d8f3509c23ecc259979b1fda16742cb841f1bae5e7c35197a181b211aabcfc599114622bc72182ff1d515e7601a83e8af3739ec20e8f34ae4316742cd802f00860fa47a94e7baf36375c2ce8597053a0aac73d8fed0c761a8c2f8865f2e421192bcdc0d9005616742cb8467115a2294405887b28fe3fb414f96991cf55e6636582e2af2f1f441dc54c380c2530abcac63908115e4e011805aaf2314ecbb14877846e21dabc7c04100cd47a61d686ff0f6519a633485e687f3118c8f4404d809a0fe2bc6c2450b815e2e31385e6af131bf439a43f98c220fe2bc3c7050a215e162ed862e835311e40d4431b84de0c6c3d9578396a2015456c40c1802a0304137940a8d9b1b4436687b2af031c043d986d10a255dfea5e86052ab20134a05577d914e21f2bbdc4790d711dde3a0857d0eed5de63e994549d830dec2aa4ebf9d823afc11057778df61be42f35775868e5dce12487dd28d95dc61a58630aedf1bf42998732a8333c44a0c8ef889ff053429084feaedb1f5c71557698f8a5da2bb5c7cb0ef95da611a84630b755d9e23e8430aecb1984ad88092aec71bf4288576189b250948798590aebf17cc46f86c515b55d36054974caebb192420a575b87ea182430687b2aeb32ad4314575790a60b043498608aeab1f542a185c2aea70084a88804105815d465ff8a7d05aa308aba7c3cf079610caba6c397027607c2ba5c57d090a4eb2ba4c7a706495d1e2ee8628a75f4ebc9b257458bba5562ba1caa519920b54649574180ce00f4021845687f70fec02393e0ae7f010c033439d873a5cf63398784ac6f082410880a32c6e592ab9dc34907715ce63d087950d655cde05481f0ae6b0e643c25733869655c2b98c7a10f2a1adab97c11d2a0d5cb63138748825f09142a187d5280904a6097800502515c3e302862c9f3f00d435085e905063e7a5accb4916b20b2c5a74b4d86ee2d32b85c38b291158ae5f48b5106ea2fd2650c2d105865c2cb874c77810e5a3cb158020960f0cdc1958b0697032e0463b837919415ca65a78c0106f22f9ab87cb79170f0ddc5e04b7796ee2e1a658c7c50f7632c2b6dcd1f1a5216045dd49bd98a226f28fac273050247d2561c025158534662f68d189a4b0094692568b8be2346268ac0291a2907d62bb81f48c9b0a54b8742b98c9a0ae2aefc22d2d1552e63a685729e7f1c0ca5c4313866a0c4a223c681088d129e38084a69a07009c681492d8e0624b274fc7091e7d13d63088e9e80df01bc27a4ecbabc6577a0a3c14b028d33560218eca9987330cb6d8ce10a2e3352b7fd6ff1b1f)) (q (ReplayFast.packedGroup 6 0x105c7b58639084a371c03983c70c2a053c2f48001118e00a401b8d752a4e3d1c1ef84b31fba24044188e3f2c325e3c0b480cb01223f7c0954831849e5bba01bc4251b8e18540008029118e108c7ea85e9029e105c7b5863900e60f1c5598cc5006e093c009883112023f72662c4251b8e1854000802908463f5465fc0d51f3d32ee2d185a5095532de21486b698f70244b4c80731cda341c7b54ba3899e136c2618fbb1c1a3a2c7d24b23ab9224a2559c5a30b4a00cc01a8cec918f03fc07e88c692031b1436188c79d322c547d248b181fe131c24ac6c309291ef63de91610986455a3dec4db098a4a223c8c5cf27f20a2a3acc7db0d651d2e27a80c900991a462c3822b2a6d1926103946c8c431bf428545c1875e1a443d944ab8c0a0fd2209c1c10825128e12383b6892309242e0440f8ef2564463d43f1865e1ef20e1c1c30eb20db20fcc6051a9104be1e786488007116c00183f10b7e188422d800303f20fc425587970922128c097859d081e32d2310c45b000607e41f884ab0f2e0f7c248c4912be512ae2ce859b196e128e1f8863d03f1104e0de8020881f5ea42678e7a87e316742cb8cbb03f2000c09785950b2e116c20783d10c42125c2518cc70c7e12ac28483f10eaa179c209845527c2310c10e80bf0f662aac3a582cd19bd1d2e2ca85970e961f4c67186dd19c112ae31f845108ae104c10b97870bcd103e0fc840d08b612ac0fcc8a30b361664667840f0006116c0fc850f0923081c2e0440f88b6000c3cb85be83f3228c001845b081e12442df85c10f2e1e6410383d10b3a16642cd8ccf1972126428881f927c112464518003025e166422d85bf0faa1f3c24841f987e207e2207c00308b608242e041f9881e179a001c0030b32165c0fc8cd88f17114422987a708cf085c28941f988ce07e422d853700061e2c2cd85970a0233423c5c46703f2116c25546218b36165c668453788a2114c3d095cc895715b42b787a12bad119e2ce8597000632ea100c1c32b09000e00197b703f2116c31097b5000704bc29b84ab08b6000c0fc85310402119c45887910b3a1e2a3c8d3e108a208241f885c50fb218a2233c12f000614c429b84ab1162180431742018b2a5914458820904021e4423393e08f2316742cc8cb88f171e2c65f47558ea21d542f344ab8006145429885390a6e116cae98ccb0b3a116c65a8b1f19260cec255805101ba55dc55241f98b3616740fc840d196e07e4206859d0f22231c29b8cbe918f16742cb81f9081a32ea3c8c1f9081a000c097859d0f223f3446388b11969231e00184b3092e24047d3479183f21034bd281f9081a16742988cb508b616543858201025e16743c5c6dd19810806b2287cf0e9a082ca7f975883f314542cc97b7118e228c298853915662c8c22d95d3000604bc2cc849119b6325cab4833b1726048c3c881f904021e2c6ce4ab38a6254fa480c003025e1a2c2478fe1116a1074210887f1e52372c2f98cfc91ab02fc22b48c7af6e16642cb853719b122c67e684d507be3ca2454c5f31f8d228e2cc859719b112ae3c881f904021e2ca094491998a337436e8cda88cf1a1c34742a38c061c042f340478f9a1ada001c2a3008e000c34f812f0b3a165c2338491096613747d1848f2f9222c2248c3df008d119e001869f025e16742cb84651152236401c88ac808f04bc00180471e4604bc001876f0d3e16742cb8465114a241c33042a3825e000c34f85eb0b3a165c151871308ca229445589071202186c2e7865e85470a8c6e08fb9025e000c0238f1d0d3e17ac3b797c1083e3d8a151c12f0006011c78e869f0b3a165c1ef84b31f7222b446a88a52f41020627083de808f1a7c2f597ad2f7a5e6c45188a50fc621ec70f942507aa51fc49484d5098600acb908f6907aa130c26a84911f4602041e783d509aa24a4a128e0b1ae6043c0218020800704bc15180031e5e011c227c4d51fa5011e2f58f2f2f363f0422d83d510f21f8c4578e1f091e3d3c7d685012f725eda001c2ab08b60a8c2168003054604bc2f5859d0b2e011c22797b107a9113e09782a30006011c2ce85990b36165c6d28f232f8e3c1c2278d591bfe228c45488af11b2123c2c68f1903ae14046f784df2a7e1034675444f9e4634d42cc8597089e3c6424788b311ae16340ed81d71db20c1c6f7444f808616642ca859b0b2e14046c595c70bba10342278d011a2e12c4089853f1c35011e4638f23097e3c6426c8def021e3694259859d0b36165c22d80d908ce228c3f18e1f1e0e14045d184ab0bba10346c58ab319ea0924076804707f9231e2f5859d0b2e135426d8dc51c1600ac1ec887910f61f8c4528e1f27d2119c7a281931c09000e151812f0006231c7b697a99e3a3e7626a8fb89edb17acbcd8e7b89963c8a702c0cb2b49000e2f5842100065e6c79184cb2f95000e78e80031ec5231e151812f0bd6231c78e8dc101b239ea463c2a3025e17acbcd8f6d1b4a5f1446342a3825e16642cb97a92f5e10a420e82a31b823ee47b18fb3112e22d446c83df0966163424781d71f3a138470242a380720a8a9f4cdc51bfe35ca151c12f05460f7a6ffc59d0b2e4fa2151c5990b2e138c26e82a31166123c6dd8fa31eba37fc7d981d7112e23642c642a38b32165c44a88d72f9a37146d88d870b1a102c0ec8d930546367abe6c8d7112a) (q (ReplayFast.packedGroup 6 0x30d61a38f029537312c61a82c719452a1654282c505862a6a542cc35059e2a12710c5e11c413c1610482c09e070e2cb2a4ef1805a0f62775c38d29653b5ea1a91e49d8f00ac757c5ed0bfa35e26e4c1cb01f604b2146c3531b920a3274cc0d90b9700ac03880911002202c9fc88830516172c1ec4e91805a135ca954e8b8a4205347f484fe8def02f4160455b817e1a1c23b93e087c30ffc37b958309fa0f842ad84590cea23ca740c09b2a2539ee11a94089cdb14fcbc64e6782b2199272ad529025138fe38493d886e30a5c3ab83709c430a4c9f34d45907a211c16d425d84ee1a842fe85e91bfe0ac441e88350fce211c12e861d065e351265fc023197d386e225804c9c1b09bca5d804527d5096615882589c074cd426d92fc9b7f1bfcb994d9982965a9c1894c738cc620eca4e4b6f835a0de40f04aa18b023c0a0f6c1ed14fe0b5460041ed85a20b4c55041cf839e3a445b78e0d1dd63edc0e78e91073e3e6c3d2879d0416084c08e81d9098207b47e2878109d23d225b7c2ff1c05073e0e4820b0426086410e81cf060a3afc18687ab0f3a1cdc7e28e0d1dd61e941d683a91f6e1e043b98c7318c60ce45f241cf9c1a3bac0e4824f0f4a0eac3ce820b04260eb41d78e0301fa3edc0f681d91b32399cb47829f053a3d847df87831b7e0f1c0398775005207dc5b78b69039e20026ccc1c907560ebc1a98d9883ef01cc0fb4e0d843208743ce820b04260eb43d583a9060e0c0475f81a30e6e24ba702c4d519f937fe1588ac69bdb090c0ce946c9b8f168cad74dc1867e09ba6d1c62f2a4536762ee862e9b170e4cad54d75ab2a06b4a1c886508b6209c078808b1a1d359e24b96509aaf1b3c17a4d358fb219c423c86b69a3702f4b624d178d8603fcb4441bd837a127c2b7435d86ba0bd2683c3a5029620b2682c70305d60c9a680c27904fa1c82676c7db077133ae1c997969997091cb174cc78fb638aa662c33f076d32f6b7396ea99431b547374c7b820e5e62614cf8f04412e8e216975d08692d962f885ed0be64f02534cab909ea3a7a4fcc3af0fb21a243d947f3875a05747c287e58dfe0c8a2d5d5b703d1096ea7c86b284b31f9412f41cf84b21f8203ac5ab039e3a046d1825b00ea39545348f2d0f4a0eac3ce83af054e3b5c1a98f330efe1dc461845ab84b629a40e4808b055a16ac13983011d5d16ae12d8e5514d23cb403a8ac7107a20d40e48f3b1e0a16ac785825b1caa29a47968075158e4fe4482863b0f5e5a0479387f313f22a362258dda8fe7096c72a8a691e5a01d4563884110125abc0458d571ace509a2d5c25b1caa29a47968075158e4fe448288410fe62024045863b1df25a0421b8f271bb6355c6b38f2084b729a479687a50f3a0ebc12d85ab05363b5c799877f0ee22f4a2d5c25b053a368c5348f2d03921e943ce820b04260ebc1398eaf05360c1476b8ded03d20754799877f0ee22da212dca6903921ebc3ce83ad0752096c16282c3058e095c62f85ab15192ace01481d50129096e5348f2d053a368c14d8ed71566096c7404ab387560eb41aa82ff1e2e3ccc68a8dec84b72acc14d8ed7075e0eacb478f0b14d23cb431c83c70392093c3d2879d075a3ccc3bf86c50ee2511412d8be4956729a479685ef1e6529a653483730416084c1d783a9053e0aac72a80751b462acc74082ff1bda07a40ea8b6107660bdc7574ab39b460dcc0e483ab0416084c1d683af06a630a41868eaf060a37b40f481d516bd29a61548ed693f31814316862f12031f4c35b48c7845e08cc52b43d7868255c201bc3d709f20004004803708b61eb410f879b041a085435c86a5118e0aac07882a91b8e07ac77880d903aa29a2463c03707ae002435287ad0f36116c35c84f90f46087c1068215118e0a7415393eb1de21e0c1b783bd03da31f465089f8918f00dc1eb87ad0f36116c35c821f0b3e08342d280f12cc90f5e01b89011b8e03644638f2500560f5c441880b18f50f5e4638f251202371c0158ba307ad240648082ab1fa9240601b88c71e4a17c448086a310fa242414e943d1cd924064638f250be22e8c1ea48c7806e116c3d6821f0f36167c10685a51202107c20e80f1118d24067b589011faa32ec7a380370872116c3d6879b0b4a1adc3518cbc920310a465d8f47006e10e4106821f006e116c0788dc70b4a036455148c78d6e599227bc25100e21f8201bcf8b006e3c945598ba309ee3dac683841b1cda371c20c8fd50be22cfc31d88c710fa383448483070cc63f743b88ef089ef00dc7928ba31566167c2d18b651b8e231c70683051fba3b1c2f9890119fa21fc48886e50e161c5c7dd84f70a89231e5d188c71fba17cc480942510f2220c43f80f5102a2444095812d0dca075477882fb06023a64763833509e52e8e5d18fdc96cb2acc15380371e4a3f7477885f31746109c7ea86391a360f6a559c0371e4a1eb43d1821f0f36083410a8027005600b46ba8dc71c1a0394183830505fe51b414e978f00d63f74778836d1cda4fac71f813f02762e8c1588b64806f1e6c2cf85a30f52109420b84231b8e3dac7ea83c700e618e401b800907be2acc0148e0d27be04fc1828fbb0e6e570a559cfdd19763d1c2f78901156638fc2ff8831118e38347108fa5020e3412559c5ef07be12cc303912f0c5a1c2c34b86e51b52197a01bc4231faa) (ReplayFast.packedGroup 6 0x3c9e79384cf096e4b72bcdc6cb2f355f3628f897a930f14944c34a29945225fabe5c7430e8227a2be4c3a1074e0c6c4e457c7946e08044f557c594321a4c4e4451b92f6146c4ff57c188ba19dc35357bd94522892bdcc0b112c9261e2918986af6f0b5416697b689cf0f2c1e884e6af6f0c6c4e257b5ae1627dabd8c69313855ebe33c8a1aaf5b0f341e89610af5308543d943218dfe0c82bd2c30d18f6213c41a96a8af4300a4159579b820e5e661a982e527b65272bc6cc3513ed5b96b72890aaefb0f2c273c13f09cd5d563eb948099ef242467b56e78f763fe2a74c3cb079e5d444b094e913ee26ac16882c3141a26fcaaa829f053a58d2a74d75112c25b9ca7484a2aea326ac16782c52e9f0c6c4df573b8fae0ee2b73c3cb07a20c1c27596e713fd53a618296e729d227faac4c7d52b115c5e2f88928ae2b197ca1b8928addf1e7c3ca8736ad5317fcb5456e787960f448dd935b2c87471c26293a8ab2339bc51954dfa9be566450854df8762590aa6dc3a5074e26e2a45cf4d003a0f2c0528ba288cf119c22c4dc18a2a5c526d1c471079a0f3cac84a3f82b628fa6bac4732c0d33161bc8d74947b5aac51e899c94935c04abe431b8636580c4fb4a47879a0f442cb859b0b3a28644be8a150a725842521c7a7057928fe1e683d10a7214324bbc983040225da515c3cf07a2278c1008a0493bb27747378a2e936f23dc37986f112cf257c7378966872708141dd438d847a0e3218dc96113ee0e4c18d4989931229043e28a4493131efc3e08a3e92ab0f2c1e8814109cd11861168e5e871b0e346624393815226043cc823d07220edc00c85df2796290a18dc9f70d2617942f1895501160e044c78a4908c25bbcb8b83930eb62624b5580372dce1a243ed8da3063647a415094df288526261c98a3d145626241a68da3148d26264db83cb07a2536c4c4805529250ef63eb838b2e750e4e00c85df0fa2522c6758393077a1e841048a439b820b0251eca3d14855cce1c58cecae2f27dc4aa808b131e2924b7797170d265ccc240974e948f26dc1698a46ae9f0f2c1e782ab08555cfe1e583d109c95cce3388a1107261e12b8bc69308c20e041d785e50bc60f2c1e8875d0eb65aac01b96e70d121f6c33895231b461aec27256efadde0a84b8b4da38bbe1f6c3388da2adcf089cb738b6f13db268416989ecadcf208c4718b7d13660b4c51f4a4992aa0a9ca44446187960f3c22d842b0ce2292451f84611431292622f8463143526d64c58e6f132925564c796e72e9e195c4aa89b7070219c44d089b506f21d0c524970b13652556ba786712dce0f3c1e5842d08b60e041c58954ae2f0f3c1e895e30ada08443d093ea92ab522416983c1148e25544f695a1147d5bbe1e783d12bc615b410296eb8f2a0ef25c3c379170d28f62bd8a3cadcf0e3cba7866d079e0f2c21686932912120218dc7db0d120e041d785e50032178c2ef95ab19da0814104820d2bc6502c3ad831aad5f19fc5be56abad5616042c38a36ad5726642bc8996ad135a242c4858714495a264c985831331591688c80d52115585e14782acac23056c286560f8dfa534aaf6c14109d9575e23c83cb079e19c421555cd848a5d52ae4c3792cc53d361e783d11e991a4e34983cd079e032422c55c587960f449d3d3a726aa130c9d955918d0e11420dcc1b92bc528a6294851f2b2228a437e8a20ab5f0f341e8814b029a275aac8c5150a3e534c510478781921e1aac2c2e70fc9275e4eb8e6f1441096e2ee862704b5560e37f83212a2a5472a2dc6d10951217e118945b10be0c4aabbc38b067e33b21abc8e110c20d5a7c6cf8d162555a63a593eaaa7f0cf419c8b1caa5311c402654a186ee5aaaa1acb7f193e50e463a5413859e3262a04c8631e3d4fa633895229a931a8ca1c455b9a92156a9eccc0d17ea0b5453a4d4980865cfc05e8d4910db578443682c09a930ebc02180692e7e02f4bab824127e20f3402693d12a8635241a080832c594f3e3d985651fd14f261a187e4a7735df423452ada55a2ab41678c9aa55b0b441698a98a5130b1c5414fe98d9a12ba2adc0430ab6019a7efd68f0865191e3238c1e9fbb0b345e54fd58ce25b627e3cfe316a13f1617383269a9318343848d488ab7010c2ad80689f7f1174601455b8ab630d4b6c455b8ab63e9e33894a08ab755042ad80e92c5e3e9a7ddc587045655b27d3cfa72db13ede30686fd1a910d7e328835f05313e9e23e855a9f4b1594276455b8ab6332cb6c455b80861f4c7d386b90d6e376c05f855b00d209047d24fa78d0e5c5a7d2c42101e13e6e5e98c2505963002323ca79059a2f3a322c6450c8e1eca7c7c52902960cd4b084f8b9fc629727c2cae9059a2932782cf05077919ae33585e6991f0e5c0f84c7da36203648514b878f76161c9e74b7998fa2e1c5bc837b191d2e1e1ba8b869edb08243cc93ea98ef5a3c1c18c769ed71bf4af64f618f4e1e6439d4e239c464ed2124c24901e132beba88caf05a60b4454f4caf959a0b3c6574f49ab8a3d248bc84cf23113d2626884d326053d1e18082ac96af2d5c5ad852915a53cce9e4960e9837585c60d4f2d97a20b3453e4f27a55a12e49594f25a332132c8c94f219e42471426791d29e43134426d93b89e2f174c1724f0b8ee21b14781c6e71b521982651c0d903aa024a625c6fd0a1d)))) (q (q (ReplayFast.packedGroup 6 0x1fd2090c0070026257c4bb814d0de2166c3ae84b302461f0c117817f1ea23a2c57d8817103617ac45d963309165b8c48b85fb07420ec41e086c7129e23bc3a288f50cf627f2003c96d12b61bc42cd80130eba12cc09183c10eca205c40e88bb125658cc27f848b006a0484065895f12ee0e843e1871d0e420a0c2f585fb11161b9c48b891f12321ff43f3805b1c5a001c33b88ef0e8a23da090c8bb2c66122c27f81230de21d74259824b0f860cec38e8721050617ac37389190fce0484716424b91f621640a6859b09e23d3400f8019003a0f2c1e8831b13ee0ea43e8838f132a02b62cf824b291a13b43c0833f0e9e536c0e280ad185206c4add476592da004c0a6895b02460f2c1e8898d11f61d944fb838f132a52342768329152126564b5805513651d9609183cb07a20cec3b2498d8246004c0a683cb07a2257c4bb8765891a1d924bbc0132bfa27da4b6c4f12789257e194833b299227da475d52d2e4906ae0d581b1131a532c7e182e10626262a445c5eb111623aa4adc3cb07a257b24abc23b01465c224a9c673086525361e583cf0cda10aa47dc225045a256a45cc3cf07a223ccb3387412f8d215e37989d88027004c3bdc13f07960f4427646c7879a1a4c59e89a68aab0ce47f144938fb652b221dc3cd07a21bc437989dc87c3166c2cc8a2c83ff0e841d3974e828f11ec0ff40138026051c5034289879a0f3c6ba41ff87960f3c51441df86763c7a0eec0b1015e5f120a3c3cb079e0774216847b08f2051a0eec0a72bae051ebda8a0d02430b544b040cf879e0f444bb40ad87620c6c4dd833f139e268412b9626802725ec508843b002602b418d89f70246161c3dd822b0b6e238443088e51036071c2cb83c1019e28ec4a989c7074e077408e812103be5f2c4f4837906b256540d6851b0d8a0a240a3838b0fea257c057896883bf048c2c387bb045616dc472892710b6206c0ef89db2c4e3e3c7c3827d1361077e1bf833f05ce0c220eec1230b0e1eec11585b711ca206c1e683d103ba05f457a814b0dd9077619e89b082f70de4a8240cf8246161c3dd822b0b6e238c41183cb079a0f3c1e8820109da578c2b6811d03560814107879f0f2a077c289837306f2279c1dd832915e902b609185870f7608ac2db88e310460f2c1e783d11fc60cec51d820113de5cbc27640138246161c3dd822b0b6e238c48e88e111960f043a081af11f605ec08f8121002627dc1d0837b1fc63fe43bd833b12ae077403780cf2831004e1c583b1063605ec08e8121023e161c3a081230f7608ac2db88e1119606bc2af88fb11ca22fc2cb84b307821554249885729b61b1c05581ff00ee02bc05880ad129a26e44e0801310be0f8445c967290af048c2c387bb045616dc47088612aee0cfc18482e105ce0d644f646c78456048c2c387bb0b6e23b42cb8d0713a5124e1d8831b0246161c3dd822b0b6e239440d88ed0b2e124c4ae824712be0edc683833f1371124e08f81230b0e1eec11585b711c221844728927103623b42cb83cd07a20e9c4b694151a0e05140a6816d0d8e124c45c885718f60d644b394810f2e1e542898a2113b125be1e683d113aa39bc50a4967879a0f444b3496d824625844afc1ff0156091c05381f3076e0144aa5455587620c6c4e683a703ba02dc0578a1d0b5e25ba0eec123045616dc4768597079a0f44a0a8d07029a56444ef417b835e048c2c387bb045616dc471882311da165c7608555063627dc1b9817b139a26544b780af059a341c522957713bd05ee09185870f7608ac2db88e5103605ec4e9814b066a05f20bdc7bb0b0e06bc091822b0b6e238c4118ec1063615543a089f706e6257c0ee88e510360f341e8830b1cde55dc4b6814d01aa05ea4b6ca31059a27124afc1230f7616dc472881b13362654091896d19da55dc1948fa912bd266e09187bb0b6e23a42cb83cd07a226544ae83a70cf226da4cac24702461eec2db88e510360f341e894810f2e0edc194833f02fa2bd40a2814b0a26276221dc3cb07a210ecaf6897088770f2c1e8843b2bda266a21dc23114221eec2d3859702460f2c1e683cf07a237a440b881b1176239472e85b708b613b40a089b52d560804af1856d0a6e2634107879f1322599c289843b09fe26526f4c3cd07a237a473793c58b4e048c2a694e89bd337a4194833513f63bac4c54de984620f2c1e884ed024604740a0817d0296262a363c6c70db21c72520c14b13a528ce10089f0945f02a42164a29814e10b2510c3cd07a239bc19f953513cd27161e683d1137239bc4e249b5879a0f4437886f31369261e1b4836b040a1e541dd49858d0237a24aac0a9191d1bb65168e6f13b5149eb4188e28a37048c3489537046225c2273d4e902470f2c1e8851502465eb4273851b09ca28a228dc4e70a2a048cbd6960f130d139e28a83cd07a2048c286820729a61e5c2e197ad2c1e0f2c4c28a410a4e1394bde4395872a27da091c4e70a2a048c28d9589140d146e091851b2f9e2802273ca010a2e048c28a84e68a370f4428a977c824714542f285e30bbe5f3428d86ed145e048cb1d89551466149c51041238a2a0f2c1e884e50a3626542f185df0bca1bb400f83cb07a228840a18123278a464c25a918e8a371454b9f851aaf9b5f3450044e789ce27fab03c3cd079e116c22e960713f95f3e507851913fd) (q (ReplayFast.packedGroup 6 0x1b74b4487430bca0d44091801f07960f341e894e9186a050c2a4851b1cde0d4c17a87bd24dd0786503800713fe283c0a287b70e8617941a88123003e00742f183cb079e0f4436e858303ea53bc0f0831b05ea0a6494a924b06a64cd43bc81e7127610b447494a883fb0cd44a541dd83ba5ebc4e041f58e8608dca5041e1879a0f4473781df800e048c0d7c54529d105eeba681fe828b004c50841218026284400381210b1227fa090c145000e06bc4bf8121045608a41138a2513ee5dd44b24121835e077c5238145000e284c0908379141e1edc3a181ad074607d44e1831b049619d433b867b0cfa0784433817b03fa20b20f0c007028a25441bc8a0f0f6e1d0c1e0893d0ef2507cae486d911e2242432f417b86f206b4414886703c205ecaca8071005203e414595cb0255092e1bc87b70e8606b41d1893f29f620a443a88670db607840bd8f1f2f420d620fac3790e8606b41d183cb079e1a0449f8903105224740f095c90116195c21941df828a001c34982891b46270c4b282cd144d06be0a2812106f2283c3db8743035a0e8c00382252b5e06bc4e181b11426077c14480af12c9077e09183cd079e0f44a0a8a2508de18f43c5845107c219d4a3c41b18b3a26120d7c0072b5e089450781230d260c6c509833b1c6e077c2ce8a2510e6080c68d97b8828b283c1bc86dd07960f4499a830729dd004e7a6800713fe004c04b8a05028a283c1d187472a9a07d423c81b10afe06bc3a385990746283450087bf0cee1bc4466893683eb07d40ff974d131d07fe00381230a9653a20fac09700260e8c5028747028a11e40d881af8b32283c1e683d11cde28fc4bd8a0d12c2274c3df8677016211820a4c46f13f905164fe809708de004a090ca0f000e0f341e88444812f0f2c1e786730855004e507812300261f3404b8a370f8253a4337812112d208d40a4845b0b7623944938145000e27dc0d7854e82930484337875d000e0f341e8814913ee362c0d78915040e15243d385128293537c4b441218cde04820a2ca0f146e1f040038123079a0f44b6b85450f4e39bc35994af13b504861e583cf014e58d204bc013012e281a05bc00713fd025e00389ff0cda025c1cd8784812f263c2bb866d03621d1c507812307960f3c09088e111c6218446588230ac2157c2448487012e0abc18d83752a0e13eca318e3706b61314039832f26860a2c9ed82e2812f15dc0918a0f0242238c41181f51b4619b41e583cf09ce025c4fb837509f638dc045832f2c6a27141648966812f08ac50787c103621d1c2cc83a3016e052404b40b78246283c09088ed045606c42cc80b7138227140588d0703fd02de50787c10746001c09183cd07a202bca148145016e25bc3408e170dd6144c59c8548816f048c09088ed04561f040d8859907461bcc6838e170d022ce44be409792c625744b38b39016e1a0472f8958802728344c48007012e288c51b8013142e1a4c14489c7059a25a2009c5970746048c1e683d108ba004c4cb822b035a53cc476824b063627dc4e38b39016e260c6998d070dd9092e16889b080270e5416a801312d1025e5038989141e001c091824b12c20a241c786770cf2284c4e081f50aee0c6c4b7832f2a16239434e8096871f001c1c789fe888b1bc437989d6871f26241258961071e11743a385990746283c09183cd07a207d42bb85b311c223cc37989d31cde28021c7c2890e8e16641d18a0f000e048c50981f50aee25bc37988f31c2e23844c885b308b6522a125c1b10e8e16641d18a0f000e048c11a84632ed2238412586f10aae0e3a125c24b141d0e3e47986770cf25ec4509424b8b325edc091976911da238411a83cd07a2092c22288f30dd6144c0a2882d015e02c41c744458cee19e41c7c96f0d262712125c1232ed2238437988f30cf226fc16a831a83ff2ce44b941dd8cee1a044e541ab879a0f4437886f30dd902ce37596d680270f2c1e780a712a5001e507877b03ba281c125800712f6116c1e683d11cde1f0409183cb13a6052c19a848d0885001e003894d0025001e1e683d1049639bc0ee8a07000e004c7a683cf071e1e2c0ff81ab01961f047a68123016639742d989830af6522c4b840b391c2227447289270f82048c4bd89d313fa052c19a86f31f7a3e1cb0584431a02009442e80b3088d07fe3e085972cca170c4b088e1046a25ec5068a0503fe274c4fe889d02961bcc33b80b10fea1114479438f8496077400984e513ee1f4427f848108ce0e3c3c04467879a0f3c1e8879f0f42119a2e1c1231cba39ec4ac44ff92ee139622d83cd07a2092c73781dd140e0ec44fd83d1079613b408e897b046e0f341e88e6f0f82048c5208e468917048c38e86f313a5110e1188e46849707741e583d10a9a13920eec00700261f3c50083cd07a214c4bd185c2835f090c6c541abac0e2832003c77b000e25ea090c7c10ec502b67a6845b08ba253451c40078026001c7a68a04800f004c0a6895b0de2166c09183cd079e25b4003812111f602b41d087c306763b6c0bf8e8b06e6205c40d885903ba1f3cb4687810e7e1d3c47a81ab0fea02ac221845913ca0dd44c841ab835e06aa056c8fb029a048c4fb838f015a205c0bf83292f2d02b64fb838f0fa20ea418d88fb029a166c2788f4d003e006400e83cb07a2216405681dd93325f244b581af03ba) (ReplayFast.packedGroup 6 0x2b44fb40b39e56001a056c2c3137d004e0038343141a0414009804793560b3c4b04013820a02cc1e68b3d000e00640348047003e543c344847f017a004c09189fd140e46f4489957d131e278c7f18375142238dc71a857b0159011e00c8069008d041600389f70fae0c6ca878649003d02ce09194e9000e150c2a08a0713fe0414003834502b25e34ac2967513c6263c1ba80b2820b001c2a089ff07a20d1400983cb032632f2059c01302465522009c0132ea22582009c0130652001c4d589d306560412009c0b30652001c2ef86ff00261f544bd95250a8618b439d40138026001c1e683d11cde02cc4bd8a011356281c120950d1b7e0564170950f18e20b9c4ff814705a228320a3c9e3046e048caaa8287028e2844acc95a90e9a116c2ab8a04828f08dc7f5837706ad0516b37957c80270ca400989f6824311ecacf4105aeda27da067c7cb0e6902ce06780b313ed033e1948007016f1f5c1c583b881670cdc4d540978bfe03fc418404788fa03ca00fc6ff0649004ebb68007812e007c0098047141a19b40034047803e57f452489f7059626fa003c0b3000e0f341e8847d008e1e9cb6b84e6808f011c00f40978166001c09181af079a0f4405b815b0a261e7c3cb801f012e53fc1e683d1016e056c28987970166120423380cf0027004c4f140cfac82007a05bc0b3000e048c2a794e88167007c0098b9d13c5007e50880cf141e05242ce87b70e8202dc36e857d1fae02cc3bb8933028a007c21f88f30de6051c4e940b3816602dc2be80ce8167041409080b3016e283c36e8fd7003e05240a2843f0f6e16741e683d10ef224cc47986f303fe39bc4e940b3816e283c36e80b31fae007c0a48145087e1edc2ce8a3f019e1d043bc817b126623cc378885682f702cc05b8a0f0dba3f5c00f8149028a10fc3db859d0ef224cc4798341147e004c50786eb0de255fc17389e6828b0f349b940b3816e283c36e87b7016605242ce801302460f3c1e889eb2f9210ec1008a370e821de449c8933124e22e4a6c868113920c6c19c89b2820b02cc50380b7141e1b740a383730032177c0a2831b13ee09c4a46801f0c7202dc00983cb079a0f449b09373275a53bc90d85f105f2093c2ff8105252905160a380b7141e1b741e583d10762051451f897525d60c14a774145816e283c36e8144828f02dc50786dd079a0f447378145816e004c1e88147275904863a080cf802628aa059c3cd07a202cc73785a703bd02ce0918a0f028a02dc50885830242239449380130166273c37994d906662682059c123141e051405b8a110b060484472892711d21f040a4859d002602cc1d286f303725364194832f06660c6c4fb817b11ee1d04067837f2ca905ee340899e81670f441e782010246283c0a280b71422160c09088e3123a05ec3e089db0e821ddc3bc865706e602cc18d837b131602a4b0b40b3800e283c3e08a11016e048c0a2858302421d0427388e90b4e05242ce83cd07a2536c4dc8681016623da0bdca0f02f602da0a4c0b7141e05ec0a48a071422004c5158123141e051405b85830242238c48e88e5124e1f040ee81490e821de41b984e7016e283c0038123079a0f3c1e896d70a8a1bac3cb87a71cde536422c89d306520cbc10483bb13ed07760a480b7028a004c5078123079e0f4450f89e514321edc10085970b06048450b88e511c2238c4748741117e249c465891d0eee1de41b981dd12de1bc424284fd03f654f20eec7b702460e94379871b11ee536434c8329065e286c67689f68293052405b8a0f079a0f3c1e881e70f16077411f823283cf02dc0a28013141e0f4450881470dba4e420f0c6db0db237820a2c007028a27fa0d5c3a7130905160f0814508b6004c50783cb079a0f3c125843903561b744f88a1f085a10ac2298451054a08443d096848357079c22d81e1028a092c21c81ab05120f440fe93ac8513004c00383cf07a228f4b448a3283fb116c0f081e7028a092c21c81ab024612f4ae28007079a0f3c1e881fd0a8906ae0098a0f07a207740d58a1114565d2c500424b879a0f4412584d509864db2125c3cd07a24dbc25e93728467004ca5a89e483fb1e2c4fe41e183c2079e22d83cb079e28ba0f0c14508b6283c1e583cd079e0f440f081e703fa1b744ce94170afe4d3c99e8485087228d43c58a1e83fb0f2c1e8936126a6154c4cb8589282d079e0098a0f079627c44f486dd0afa4d820f0c013141e0f2c1e683cf07a2080429b89f113ca1b7499f41dd879a0f3c1e884f10f1628fc4b78a1f132227444be4145941e0f2c1e7814502f64d120dcc6f303f906ae0bd8a0e828b283c0a2817b8dba28420a2c3cf07a24dfc25e8144828f28042428a2a828b0f2c1e783d126824dec261938c82431f042d9401f879e4e3200ec74f07124842009c00713fe004c00e801f028e0f341e8817b1cde559cba685e50bc60d440dc875b0b3e283c0a287b70e860e8c36e8121063627dc1d487dd2ba611bc0ee94fd0f661bac0d58329077d06ae245892511e6166450241218e860ec41bb8975024208cc117895882431b743db8123076a103c438857d124e06aca6c401f8242263a00ec1e10242283c0a28999000e264c0fa831b003a0d442f1829913ee1b7400f83cb07a2079c9229235098a452c61a814283cf048450781451332001c4c981f513ee))) (q (ReplayFast.packedGroup 6 0x3aac0b98b3284c303d422e84b304c201b6362806d1a75098622e84b31b0605cc4a7406d8be65094599887f066a5a8201dc21b0f021ea422e84ed162a0c8c26f83c5096616842d28eb31be23cdc742825301fa1b144ad803b1ab600d40b9812b101a204c3f0891f00da251c798975d1e1e01cc03c8da7054a396201dc0fd0f023acc26f823f1c6217fc01d830d09e6213c41a827304c1256e6f880291b4e2566153830892a70ac45a4495192a200b40138d4692a337c40128d5a929f2cec095494d8ce218c226fccbb1e121e0475a845d09663d542f984df09da37cc58a94251d0e21e443f80fd0d8a03d44888b331a760cd437244df8be624f465d845d0966137c7a0894d07b621fc48883072dc61dcc76e494d997600ac0138dad1abe064c053806a927f0c3463d462b8ce218aa49ec78104361174106966d0f02087c10d859f0b46083410a893d2b863afc49f879b041a1e04a3687a904360c94497494b889225060528ec8927f1e043cd87a90e6e44ba2bfc21f0436083410a857e927b1e043cd87a90e6d24ee3d1879b29fd24e66718585165524de0a084488f030c144aa83010f021122499c5a9155524ae0eb8e90924b2cdc20a49038bb655ba47dc45d09660f5443f89111106205436288df0dce071c3ae844891ef075c56f48f58af22d52479c02d1ca91fbe01687ee8893167c2d081e7089215ec2bc8b9a91d31cc40ca834e919b06440354495af2a003c24a48c78d8a20a2460c5a30b423a94b3d8fae91771c4c55b48b98dce174c9f948ab94d629942bc8a6690b321645cd48738f5a087c1068429084603c433882c11d9121c65bb85858a3e335a0f9c0a703e515fe75f8d6f02e6381a22ec79b0f4615fc22e877c8aff21c42bf88ab19a515fe2cf85a1015a15fc2bb857d177d15fe2d0859f015a2ee42c18bb288bb21c42cf85a1117211742bf8873015a16143368d1e90e716845c9457f8aee15f42bf8bbf0cda2eea22ec8b90b3e168422e857f0b0a336222ec8b910e621c42cf88bb08ba2e5245dc59f0b4216945d08577173d21ce46388bb2c52230426c8872918338747cc84d71181231e25f84bd1f3223062118f3691773ed47c084d508463c6a45cc871115619cc66948ab90e2167c2d088ab174a2e9a455c59f0b42161c2c08d08911759ec75e487390e6387425f84d51c0234446f848738996381a438c397041a085405481ee8f031e8c3cd878090cf0d04192455d8f2a1e7c2ae485d8f9a570242ccb7316fd215e5878ad506ee2b5a1c7c5e50e81092e19f824b2a6a0c8c3ca838e90a719ccb9a48318f9a19bcb3f86b6905f0b241678bce851b1b142f787710c761b9c48b93f901ea0a32416c1731a2d20a62f984d50ede3bd41ee4827904e343a40ec0a92ac5205e64593e31a61012e025882e8fbb08ec05287d18de207aa3dec0c92ead1e2e11c8c6103d11dee06380208eef0d04adf4765814a365222ac4f508aa01322e3c03501ba38cc2e347639a8a2b1a3abc6070c0a013c010475582f61c740e2474f803a12e40e2474d8e9a1dfa3a4d6c90d651d1e24f80208c4b181c31646238c4a17243114745804a377a003c00718ed19ae003866a84b7001c12d4741800e579239fc0071c411c7600387548547001c1514413800e104a2d5c0070b551c6e00397528de3001cadb46ed800e58da375c0072e591b6e00397768db3001cac346c7800e5e2a334c0070cd11a7600396bc8d27001ca58463f800e18fa09cc007027116c600385b08d1b001c4604681800e591a33ec0072c9119ee00395ce8c93001cb25463d800e58b2098c007026104d600381348bcf001c67f45e5800e1a322f1c00728d1026600380988bbf001ca8b45c3800e53e22c4c00727cd1586003947c8abf001c3a44557800e4f522a5c00727a5152600393d68043001c0104537800e179a28dc76f0cc113fe4a4876f100e202c488890f0dce13ee2e9894489cf2154455846889cb084cbd443c184560f0225dc22b2dcd0eee3e083ba828f132c0a344b98e9a1df21a2c7d5068912d62998f6a86bb04541ae448d8be638120abc157298508de11b88c68917167c4fc44898f9232c2243c0031bf512160018f1288cf000c6b4446180063e22222c0031d1910fe0018e608877000c6da442d80063e4a207c0031ead0f960018f7e87c3000c7cb43d180063e0a1e7c0072a210f362608f90879708ac8da43c18f7651ea1ddc335241d0ed61288d3687371c0c69743958be2196a1c9c0031dc50e3e10383ba871308f4ada435b82b65e421abc5231fd50d1629e85be86370da410296eb06d50be6003824105120184b2380992b790a2600380ef2a3e02ec04c42718456161cb92424b8f3e1e5c1bf839306d908fe30394d4846714044294201805a17cca4c41ff8a665d8a0fec0a72f1d07ee01a85ff04ea0f920f3cce3172a160466c41b9805a06e20efc7a70f321cca0eec6fb0c2506e6b5d83da835f46ec25d8dc12c8505ee00387530eae5e2a0a4d03b208a1b2c8414147899e12e49a741238996132425a9352815b15fc2c485851a45011e872931903ae45fa009cc1516a62fe47f18c18800f001c00983bd13ed004e023801313560b4405689f6820b02f460940b38fa6548a00cd57b04222502009d751002626ac00c8a0c815b001c3eb80b28033258400387d30032177c13795090166) (q (ReplayFast.packedGroup 6 0x117636d8736800b003c00280908893173c20344418d2e3ba2181c69f287909865d796fe84b304fc661421f808255aa10dc37b10ed08564778905287d08362ee862c83fb319c12b8c4283575b5428b8525164105c664a851f1625053e19c8b7a824f0f1c127807904b104062f991fc81db199c35b403b9532297c558401184ee004201bc2830b8d004669c89348003000401b400994ae295428e8a5a8003000401d84f8800304040b4803b00121e0422e84b30002049c0bb80ed162a053c7e4857f1d2603f43628d27122e03d4171830d2c3200420a7c10102d2167c2d1854d00761e043cd87a90e69049e080816900761e043cd859f0b461ea45d8810102d200ec3c0821f04361e6c2cf85a3041a08543d4873b2b863afa080c17100761e0410d879b0b3e168c10687a909f204040cf8bb100761e043cd859f0b461ea439d95c31add040601d800109f20404004878108ba12cc0938eb309da3cdc58a8e850d8a0c24693891f102604a40eb82a71b4d049e01d87a90f021e6c39a800908ba12cc2cf85a1029e06ac09381fd038e09842f587150dd216042c38d2084c31e8c3cd8dd908520c0a0fec1270356053c01d87810f361eb410f820d04c237640fe842508521104358946d05822502130c45d0076000400484b30bd61c5469381290dd21b0c362880d0ee61dbc07a826108522302093c1ab029e117401d87a90f021e6c39a800109f20024259859f041a08542d0808b03ae07ac09384410bd61c545db8d1d177911062208f98824f085401d84f9041a022c0f580010052075c0d587a90f021e6c39a80090f46086c2cf85a1082e108c3be8b3503463444093871508922f0a093c02903ae11742598f7d1fde3ed431c80ff1262049c40a889a889300ec004845d096617ac38a876f1a2e3eba0d5c03b000213e43c087a30f36083410a81ab1b3607ac0eb84411d72108c18144418b3e16945ca844912762e3a0d5c78100761eb43d1821f0f3608340fe842508521ac43be946d0582252a0a7d527007600043c08917123e1f8c4098441029e3ad40d58d9b03fa109420f8e271d72034c75b41ab8f02117425985a30b42075c0148127035603fc4458e7e8883247c40989170fc600ec000845d0966168c2d084411bb2075c0148127035603fc755967b1f691106a938f5503fa109420f8e4d1f32034c7be414f92321f9c48f8813122e03d422e803b0f521e043cd8735000200240a784b30f5a167c2d287150bd604a40eb81d904c207f4212842916621ac413d8ab70c3a1a847ca42618076000400487810f5a087c10d87a91b420bec1918d971a760c34008804105364fac13441018076110401d80090bda117425983db110620541e987810f36167c2d182150f52168427c80010e6a13b427781ab0a9a2c547558e7f0e2a336c40e810083571174259951882e300ec000803b0f021e6c3d48735023a05c458a820d043601443c0819f004a00ec004845d0966087c2cf85a3042a1534ae18e931d7e03f40958813123e3f243628d2682e3083410d80510f02067c076c03b0f0211743cd859f0b461ea439a854d09d100ee3c0845d043e086c2cf820d042a16842d2893d0076138c130819f09be05c4214841d084607ac07681ab0b2a18ac59a893b2cca3d646db855311ed16560d58215127a117401d84e3041a05c421481eb0846107426f82611976357c6b28d430b2a35aa0d5c93d08ba00ec27181710846107426f8df9035637f2315c215127a117401d84e3041a05c421481eb0846107426f8cbb0f0205cc75a8eb71b363ae42cac1d71a79137e106821b127a117401d84e30f0209840cf84dd0f461e6c7008ebd1ada05cc26f85950efa2caa2cac93d08ba00ec27184dd1c021e0475e82611ada05cc106821b033e087c10a8429084607ac6de80ed1f02075c06b8a4a89bf24f422e803b09c6137470087811d7a09846b681731f6a083410d819f0b3e08542d0875d0ede2cd43b38fae84c324f422e803b04c205c43c0879b041a51b443943038efa1122130c041225e150403441ab8aa600ec10684290846087c2cf85a10b4a03c447f4171927a117401d84e30f361e8c3be8955089105b644288af006100ee22e803b10a624da01dc78108ba13b458a803b04c20c0c26f8303005a086c3c087a9162a0c8c11f845d096605b47558e4d061a05c41ee8fef05520c220b8c0fd0b46168443c888301ea2054171812b0d7a05a4b8e84b082db00b410d87810f522c54191823f127a117425985a30b4217cca12887f122201b40b680f70962177435e88290dca3a94385862a82db1174259942510fe244444188150be600b428a87ad043e167c2d185950b421694599812d02d205b40b881d7039a07642a6870b0dca1ba416086c10d7e1da43b784bb154231340d58cfa80db509443c80f501fa01b2181c21b0f021ea458a8323047e11742598de71c3a378c6ee85f3061a0c0c24689591b110c0e36285a30b4221e443f80f5122213cc37280f70e16367425842618076086c3c0845d09da2c5449e859f0b4608340cf895104c238746f186c5060651ca130cb150f02098426fced51cfe17cc47d4261962a1174259859f0b46168413080f701fa12c46a88eab0d7a05cc2f994251caa21fc0e389111d5a2cd2130c4df04c21174259880d10f204aca1281731b05137e22e84b31aa2) (ReplayFast.packedGroup 6 0x4fc4aa939502d2108c2128017002a12cc26e81990a820674367862f0e9e180c9ff828506ba45b48e0912d04e617bc3b7896318020cbc5f2435d8d965bfc8bb428582aa0104317860327fe36741ef84dd09660f34142812903b20d7436596ff21a90d760aa804121be42e4878827306ba302c8648587061a2f92142c639101a203c45789090a36197c88785cd05090f3603981d700522d12093c15512b601ac4b384810d2e1abc020803d2816041c1ef813f12aa105c2118425002e00541e6895f024e13740cc819d26fe468c9be920121f21b3c960876f03ae1d3c1398b5c824f257c1e6815512b601ac4b384810d2e1abc020803d2816041c1ef813f12aa1aac20b8423084a00fc00b80151bb612cc49b855d0c5e367430181270706557c30e84b126f2468c9be90f9261658740eb8775177d049e31786030bea5e1414c8867055a1e6c18081270cfa4e12093d6d3024e481c857920923aa478489480290bde5262093c24f04e64b2496392b5244649441e281268abb04fc2ae495f879a05544ad806b12ce120434b86af008200f4a0581070d56105c2118425007e005c00a8ddb07be4dec90284dd0d9a24dc9c084b12abe257c6388627040a1c742b9495faf0a5b4c14c8273055a0c0496243cd92b601ac1ef813f02d2105c211842502aa00bc25983c9079a469c9c590fd01fe00a4095880d09ee48e414d930f1a2a4e321e6c95b00d60f7c4b384810d2e105c21184250966257c1e691010d96440a4afc95b00d60f7c09f896709021a5c20b8423096646ac8d686cb8bde1dbcb72851a879b0f24241815512b601ac4b384810d2e1abc020803d2816041c1ef813f02d2105c2118015005e12cc0eb8029025203fc40684f7079a48ec27481990a821b3cbc2896908030d9c14c43cd83ae0f7c259895b00d605a4094880f12120554017802901fe0f2440684f712ce120434b84170a3619843ba923d05364c52083c3df027e105c2118425007e005c00a802f09660eb410583ab0f4a31c44b4862f1b3a0ab42fa82f50602068c26e81071b5e3d9c7bc8f731bea257c7ad4107820e3a8c7398fd11c263eac6e786cb00520f32083c3c70392093c31c81071f623e8474781278d8a1002083c1c9049e08547688dd51d4e386473c8273020e00a409342158c720f1c2f786c304291576638834b040a13a42ae85730d9a12c24b4c62f2f0a18ac1d5829892cf11e4ae6863092cb17bc4b1c76f0a3636a437444df8e3a137a4b0c3ab02f613e204bc3c5012d05b607f81d7005205b4406812c92bf1dbc2f781d700521b224adc1550082005c23e95210e8218c4074895a92bb17bc27f495bac5e5b62478c5690961176612784948883557cb3d44018bde1dbc47888ef1212245c32d8441080112562f78639078e154c36188f10bb2225445a8494812f1b0c2f78073005218e404b49598c920084258809b08261044044495187521f6c31547dd827a1f724a7c4110add252e0788b1b0236192249dd25301fa45c20aac06707be21cc034813f0c0e1774120893b0c625dc46df8c710aba152c04d81550c9a0bd4184829b2a26105c34e493b90e6181c30085db00d2019c23e9509127619c405382f90d6e2c6c00d879512830bdc180959a927b161c2bc8b92837f06fc0ddc1bb004124ee03383df10e601a409f86010bb6090449d81a309ba19c423e86b70f2a029c17c8b1b2ece006c2b88414927711f4740854a90e701a41ef862f0c5a15043e988730f4e54ba439c0690c5e019c316847d0fa609044398cb701e121ce1ef8241042e31c2063c68710e6105c2398459018e019a343c6872a4124debc397630c5d19f6153829b246e43ec33e90fb00e20abc1589203126e087c839802301aa024487d82af0562480c49b821f20e6008c30380710cae0944143880104da13d4156802f26d20bec18383c524ea57ac8d24937a1f618ec9c1893720e6008c06a8d7f2d0124de2f486a1287a17a41589203055e18ec32b8251050e24142ad956f055a4da42fa938705f60f1447786c524e919f633e8ac69233008ca13467da7f224149c08a6d270d11de23b940c8263057408d40df8472018433e82210172037c09881ea91ff095c1998f3891f70824ac548f7875a056411048c182660f3a445c241017a0882439c8d52e81213e6068a75181623547df481d85461c8a125c2e706fe092a101c049008a088203bc0fd0d8a17cca128b3310f2220c43f80f5110a20544888d3b05ca569c46f96710dce052c0d69595044a1edc4328aa1040601dc20247f389b6237ca4a8aba8c17182cab484f483c7078c11041fd875e0eb40fe81c88fd71bf429d87368fc31f843f591c109aa463a3f5c4bd097e46623f0ce7d23991ece29487c11f0e50447c746918e860de434847ad88f20d12025c47d0ce2553a000c0010095191600086448f5300049e747a380023fa235dc0010d751e6e0008d568b8300042e0478180021fca3b4c0012d991d9e00097808e7b0004bac407b800201ea366c0010d991cee000975a8d9f0004aa346b1800247a20c6c0010319199e00087ea8c57000455a461d80021cf22e3c0010d9d169600095fa8227000408945a38002529a2d0c00129a1167e0008d0a8b2b00045404561800215822bfc00128c10426000810889f300043d942218002088209cc23b0271137e00086cd1bd5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x210c49d92d3259e434c1ae81d712ba0b145b4493b8f0a24ec4b490dd21b2435c3b789898b52338a4b4c0d912ba4ba495281d50ee22e6a4aec1d70126201c46c85910ede1dcc954493b8f0a4bc486f92ab25d613de0ed8d4e878b254c4398155007a256c017801d04860f7c2598ddb055a0e5c17d839912d224ec95e90df245a495c1e2802901b203f427b493b9276437485690d921761dbc1588c489277047401480d912ba4ae4914893b078a13da4aec1d70cfa03f44ae925492d34b4c8f192cf21a64b44912876f03ae0ac45b449539bb6055401f893710e600f44ad8017048604741ef841d055219c4318862d003e177418482f52abe12c427485410e5625a4035473d8a66144c3cb879f0f4e1eac35b873c909f4b5c0eb90d488bf213c20b841f10e6090c08e8ddb07be25540aa803d007e256c49b845f259e586c869445f96a2301c22f803d00c209242d6885315e2302c5fa8c110a3e3f8a427c873048604746ed83df12aa055400e803d12b6254c22f80cb014e092421886712e4e213a22fc06b1cda30d422f8a7492a7478c967895308520a7415392250f0a4a7c1ae82b103b22da24a9d2cf0862434c14f81d712a64892437c155002a107420b841f07be18bc31687d30d6e03b443785c308ba519c2a08b1b00d521ce020860710e526168b884e125ad260e9ef84dd22d925fe9cf8425223125ee1a2966492ef1a8c28d4967919214aa2b4c7ab0f3a1cda121c3df02aa007401e804112b615a44b3806b1cda599412188cd12e7117c3aa48cd8fb637b2121c9670ad20f7c00e806b1cda59940aa803d0082256c4bd89770486117e417845f12e520be4178c98848701ac121834d0fb618bca368601119a1adc2148c7c92fb18bc30086b692ef25dc03548ff8de623fa4bdc3df003a259c0358e6d1bb6055401f89370ad200f4020895b12e625ec5538aab0eaa14741a695f692f7117c62182c5181525de61a875492e72a8c60182c5187d25a671596d881db1a0c076496782aa0f7c00e80611bb600fc49b803d0082256c00a80a70b5a5b1458d96d90ce2258c31797850a9a570c30086030d6e1e544a08325125e45bc18382ff2b35258e33887d30d6e170c341843128ce105249bc3df03fe24dc31784dd0c06144a2b4c155007a01044ad8015003a376c4b480610ad244ac1ef8139096616b4b6289670e1646e4053909f2366214c4b98963236e0a7c154914322fe0ac43b981db16d1258e3b785ef1f36258c4bac2d1058e30f24b9c6970ce225948db49678c5e18c430186970ce232448db8967236115a60aa83df003a04e40308041007e00bc6ed84e309c224dc2488307060a029c58d973d0f36570cb7785710ad24b3c906827311e115a659a856903cd1e6e905879b27324e4c966910504e625c63b981db16b925a60aa803d008200fc00e8ddb07be01ac09f896892df1a3435b496980d6256c1ef84b32256257c34b8671236e259c49b91b112d245ac0d18273048a5b4c4b6c7d312d71adc3d3873692d30c0417b91b922fe45542f78f0a92cf12cc26e91b923661b2c8d7495f8c620d34764495ba816548416048f1980e302c28f8af0908739b4248806a8fd31b14a2244f7ad3213dc400479ba6d64c5c90583c5054e0c1c154829b05f6093c2ff9399220a46c49cb923f24f601c401485ef0c7603f436294968eab2a0c54c82c314e91d3e07f81d50cfb00a47f280928c3b55c46df86030c5d161600b80150c4e1d522b4c93d0b091576327841487af36fc317860307ad102631d8c72879b04fc184435da59e4a7c3ba92d0850b53b42b0412794ea117c60141079562330422f8ce2803b0554212842312b601ac4b384810d5e1aac34b8041007a502c08383df1bb6005c01f841706ba18bc301862b079a0074bc28127078e04fc00a802f050a01cc2ae838307320d7c204949124924a4c8e5855104a2190407e80290fd11576156830905320d9c2ae44098c7201cc1c1839906be52442a884091136221442189050cbe17bc90d8dff24950f36020801705ee4ffc3cd838306c60ab2142c01d07be376c0aa8017007e105c4ad806b12ce120435786ab0d2e010401e940b020e0d7431785f5024e0f1c2118425222e446485986390bde093ca1f8215120a442c47784dd0d8a24dc88890c32da60bdc13990d8803b256c035896709021abc0aa8697008200f4a05810707be376c00b803f082e1aac1ae862f0c56180cbc28127027e25542118425002a12cc142801d079a0e0c156836306ce0c242aec1970d9d0f3685b829910ce0ab485f879b06020ac4863855d21b900769ca8169079a44d400e829910ce0ab48a4879b06020ac48af91750abb0c341398bc486bb0d6c2a0855c803b474c1c1801d230e076c3b98b8d14d60b3c5ae4285824e05544ad806b12ce120434b86af008200f4a05810707be04fc9ca86ab02d2105c212803f002e376c2598285126e157431786030c560d741e697851b3a010401f8017002a13a425885512abe15a414c88670d9e065cb7f90df217617bc3b7881686bb367403583df027e259c2128041002e0d7485190932da609cc84b81970d9e23c4274435daf0a367420b8041002e00541ef80730c7213a425885512abe102414c889b110a210c482851b226e37fc8a54285824e05544ad806b12ce120434b86af008200f4a05810707be) (ReplayFast.packedGroup 6 0x1d6a50bc3f50a660f7a50ac54b004204240d14a13ab8627664ec862e942355040634a0f96862c5a506cc07180a145c605473b8e7a5e2439d41658e12059419282f71c7d281e99d9301230e040493049abab8626ac0268e3e940b2f94600832f184d280629a965c8d27090434949ff84c600824fec85715cd27ee58b96cb195527e6383832293ef1c1cabf4319842e0c6416049f1835a0f2a4f7d5ef281527b626d8b3293d7195429b49e9841608640cf49e791f656024f2d12f2c7d278e3e087b71a51277e4b991cc93bb1b3427544df89be13e22f3c0b90bcd05460a885870af22ed24edc7a70f321cda248c47b0921185e30b856093b31814bc3499f875613e42bfc57f133d275e3d582190a2126164c289d5a5be05d482849cf8f3e273a1c3c3870235190e5788c0b16a2190c60249d38db61cca4e8c5871709273e32a8706939b1f3435949cb8d9a531a0cac19b032a07aa3a4c7d30e91272613f8273203d271e1018268938b08ec0f543f18de60fc24e1c20911824ff24e0c3430e6926fe022826e8e8b00543a249bb80020fda4dcd6d317ea30447e38c0a936f2fd47278c0a936726cc52649b58d120ebc3e986db09f126ce1968a6e93630cb45f249ab8a2a57524afc95f277d269e26b87e093431f8426d94ee933f1d4c29b499d9b8e1c1429b499b98b23274b128b12933308c452849978fb25dea4cac6cd09d9264eb118e22898b131426d910e9323044ca63498fa13642ac26190a0931b1094079498b9316263426b84d92565263695884db25d5262ea00916509aa45c24bfc4db09b24d524b9c4d109a613349b047078e0e1c0c29b4009957a00224b4c64f09f1258e3df87c119bd257e26d84d926bd257621180ee82e305c464c495b8e521cbc27c4873850612c23e5c55f0f951c56439871526721c5c99547158e2a1c649974953847207a249dcadb0259063eafc81a2830b06140c78220926f04ec3c548fd8066233606e957890e74aac9538713254521be6dc8d9490db06b425d48438f961e7c06746458f9a568c359431d84aa07242e3831d0c8a14da3e5c7cb0efd20e697892e909b245d23f4cf3b2d2620e23cdc26f0de2155c1104745802e1c6a39ec79f0f2a1cd212fc0dd04ea097a2e4c0251f3d06e62688175158606e4441800d0ffe1d122d6c043009a21b22c8c01d0ab6031a0b3c167044113ce019805a89cf139c279425f8066009c02d87f70ffe4f74441825f0b9224a2258c5ed1af1110612380f086bb00cc2fe88fc84c306240cc822084870434010421d8c7607fe2f897230cbd05de38e855c82b3082c10e80f082ab5db46638630803b0d74194887307be07fc00e845b0486055400a844100d605642a0819904c205da220c3df1bb6090c0ff801d08b613740aa803f0e7a00f41ae832910e601842d696c50a9a007c5824243848601ac00e845b04860d74194887302aa24ecb00803d0c061b64258424383fe007422d81772e620d741948873127618744a886272dfd05de1ef845b1cda59940308154803b05dc00e81ff1bb6090c439835d02aa110401e895b002a0ca408e83df086213a443785db0c06105436c96512d1e0ab41c58b05119a0f7a0bbc01d03fe376c121887306ba0554220803f126e00f44ad8017002a0ca408e83df09661374218893b1086176c30184150db2159c2b281772b360e2c58286810346082c3158ec90fa65bfa0bbc431002a176c20a85650aa20ca430186d9023a255401e802f1bb60bec1cf87850c561e6c0bb85910fd201ac61a8ec904e61f4cb694591a41a16448f74441807e24dc00a8329023a107c05382a702b2254c184844106a9254e1ef806b186a0ca400a8159023a13a4466c5412dfd05662ab832502b2219e3cb87a70d6d204601488131012352a0acc811007e0564032485d8716128a408c01f064a180c31447e980c212c62d68b0483ff0aa41ef8155007e19c4318835d065221cc00f81ff0a821cac1dc8b0483ff19c431685dd07be376c0aa803f0c6207fc1ae832910e6007c00b841d0486047418484e92cf6557c17a435d90e6055400e803d12b612c42d68fd510e60d740aa84b1003a00f42d680a716360f7c4ad80150fd2176cbc289630c591fa64a087950f421adcb6c44b186ba01ac25886712ee112c61ae801d10ba18c43178601122a180c2fa97851b3a0f7c121811d02aa21cc01e895b1bb600fc49b806b2ac2204420f808b1cda05a400b84b309d212c42a8955f2d36219c1aa8973243a0c04466931f26124c6498e925b0ede0f1c31c85ef0fd123362c8927d248225fc146939c8b230764094880f11ae16443ba8773274921761ae834b00d520460cb834b0862005431797850c62180420a86b70f3a168c2b384e8842b093c10a45d9950e0b0c54e447f8f4a15ca1e2c7310c6211fc2a6435d90e60f7c0aa801d007a256c1e28429083e0d7426e80a7096601ac736854112be18bc46685f512e6478c95f92cf25a24b4c2ec92ca86bb0f14214887302aa00f44ad801d048624ec300829d054e02a4053806b186a20448f192cf244a4a7c1ae8ec90562076442e8b6890230f1400e815507be210c01f8243023a029c035881110e6055401e895b12e524ee317862d0fa6117e076845c878b0f7c1e2829b2d46117c00e895310e6055401e895b048612cc218878519e65a3c2a8965109ba)) (q (ReplayFast.packedGroup 6 0x776398815903ba10ba0b3c533093a07140b34b478b0e2dfa571cae3168e2c621afc4f90dee0d7a54dca9b2dd92f3e5a685af06922f3ca908bcc979f077c5e6c06917871d14b6c4bb9999230141688c9286cf0a641d584f906ce267a4adc811176507764ad81dd11aa05da5d9c91f2ce12b363cf87950e6516be1948b4d00a20c04318806b2e3a156c03496190c9200fc78a85af17660cfca42948108821ed43cb845b154251342888bb9159a2f0a5dccc6d1772338a5d9c069007e01acb8e86492c322d341a78d0517265b622d7c0b7060201ac15682f71766580c2d78bc58866190e321968e9787302c5ba8af0976702dc1808069007e586415682f7069e58fc68294e308652e26679843296cf2d9c5c444418c9211025afc1d50fe5190e0e18cf2816f2d3414f864316be02dc5d944bd897a4ea25c2cbb1148a0b445c24bbf85962f141968ae8977b2bcc5ed832d17ed2ede5db8c0097733f3c5954bb785962f4a0c0cb59137a004c2448180976b1d4c7af836896bf190c1a48b5e9767586403196d89763393c5224091ace20244402891a974b2ccc602436186c22a025c1c37b18e92dd6a9c8fcf17b92cf62c181ec80272a6c009411982320d5414a802095cf2dd45d583771705190e5af806b10ba2d343188b5f055201aca4087972bfa0a7c17b831b2e160c14b01833f2cd2091c1d48ba508462a845d3895509de190c5738ba123e22cf43b984d519992e9e2a796a315452e965af806b048e0ea458d85a300d12e7eb8f970695132a245cf4acda3e22e843b98b3c95172b3416382d315152e869db827724312b3656782c518a92a2656682c705a62a22566cc53058a2b325cfcf2d18452e7660e8c25183e51d457c4b938bca0b025afc29f00d62d34b0c8b5e8c271e7c3d086128aaf5c742ab96192e921c6a50cca192df92e3eafa867a970b2d9c1bd8c55058630925b3cb5905862d9a5b0cb59058e2d825b9d36509b24d725b5c2e706da1e7c7e24641a56e4b3496191e50c82489a5b4c2bf16bf239cb6c42bfacd60104b3480bd057d2d56b0c93fe84cb099429b47078e0e1b622dcc0bd2db106060c085b915f92d36025806a968b21349f28d30964719a4b2d4ae7a3f209dc9ab497f87160d3a0a8c5a702a125863e98960860717a4181482d898e20b2269c4d312fd1fce01687f28403136c10049e389b65d7a23bc47715cd1d4e3a98a6e929f1efc4f1488b8456517a063c0c7003907060e0894e8da70ebc44544b588f2512a1b2c6d306c9057e0af84b48b4309542d043a7804e2c8a0d8c3a703611e3e3df878e96870e946cc461f84fa187a59ed21304ee4ec259dc2c9169d2a7e19e8a9e93bf081cad544c98992277a4b9cb3b12e63c9259dd35526b613648c84b39a5f648c49ad9359051a499a59bc7db291d277e26789de950b2a145fc8a7705922f32599cc410586324a3aac755058a0b3c6194b318d561abc27248b79c8622dc63d4b21986e233c61d4b038aae0c8a507ca0f16052c5643c83da93cb2794317465d9b521972260c4c1134e4d4a587cc2b187a0de45b04a0f941e0cdc19e8caa96072fec610833b15ed2bfe82f8283266125e628a897895f7180c302854f0a9a1524289849b0ead2bd68f28275209d045608a82208f4714cc2a487a30a252b9e0e482751aa52b7e823827523b911f65188c0b10ee2fd2025c04b08f92b6e828827523cd284678895b1287d11763e9845c88ef09cc0e4404b8ce23e9c025801d14221f4c23b4ad5a0a20a0c9734abd96a230441bd8bf4956f2e2c1998b6a956b4a9c141904695475804b8e80690a9a168c66a8f7103891bb63768912954301a40218a1e950f2a845434a83a3ba09dc9534a8195062a02197cbe717aa0cbc5f8433186622c724d8c9b115f92a86161837b06ea30c2543c2c316be0ddc5b44a83ae520dec1ba8bf295032d745a68b4e94df0bbc1b5476385621d8a533d4d70b8529966718b95193250245ca9595190507f60fe8c0a94bf2e4428e8b988a1f15242874a5786ea321a4f5c5c313d529565fa8c3304ae3162524cc4704ae31aa523d4ef1342540c3f0447d88fa567a3d1c1130f4516e65778fe315a5053659582310b6a239440d817f0296053463745278f76149c2dc4a45993e2c4c3dd94651f9e316a3c1c7cd0f05290617585c2933f03a40718220933b267427c425b8fa6096a1e0c37907810bd6344970484db267c17a4203840609b209cc45b027128fe6bf943c947b136c26392f8947704cc0104a39822612ba47bc8f7010a1a02517c3ab145d1c262a68709289928de12a826b0b4307242d04a35914213d4b1f83f48c9f13e43d486cd1f4a193a50cca1916260ce45944a338bd60d7249ec57303cf079c49e8b9b0af63372518cc111816161c5a84a2f80d206fc1304a2d882615ba23fc21308fd05b6260816c9297083c044855686cb0d9408a82f48ccf544c4a5433198020cc463145e78cce179a515cb0318c62daca998c5c945330f45b08c392a662bfa513caf717f60cb45ef41678b46059a3b3c7672f0e14da512cb5b16960cbc5a74a23a28e493c26c92468aef15dc5dc4a21ae1a0c921aec27d06b9287eb008c90943b02142098414905b00944164a1ba77251fa234c43908d25eecad349238a52248a50cc33d066e3272320c64100f210e46aa80d29423284400e464f8c9e) (q (ReplayFast.packedGroup 6 0x27f40a983df084a0a1420b8adb2dde1cdc32a86fd05360a5c56f96a30eea21c42d1415390ae27f4002845d0c661f4c34b87370dfa054c25981fe800b5ccc50c800481b72bbc1648ae8800b5ccc30a804b000a413c971862f225e18148f292b704ea29f422d8275181e29d46058bf501b60b24467888c800b5e1462796d12b8612cc278862f225e284c15186051d3e083c10b81630a9258242858af90d5e001421284e1082e022414d811906110016a0588570d2e503c05089fd0be207fc1ea863b0c7221e44418ac10fc6202c67981670dd240ac914913b01aa00144954af9ab86152462796d110622be4270895503ce2b6a57cc0a108692b9e5ff82c917a129f6b99804b10624b3406e8a7914fa29345398a7f1fc61eec80c8a5d072e4a8c3ba87712cbd2a8e34495f515452b8e14989689583478413a904a954718f4550c01b0cf52a56344874093fb415413a91ea90af412413a91de835744bc30e41538356054a1fdc3fb09551cbe95492a1254a4aac365c4bf0d95168e42b89fd163a0dd4588433196f61cba0a6c331029a168a523c6510eb5080e2d082028c1b01343064127824e302a522c15b15725e1c13749eb8fa628a2105c20b0432069a3f5c7d30fd51be63cf86f913d528ae104953a94531bfc39b469589f218ac34a4a1f8cfe222a4fdc55316892286a51904c8c1b3a7c1fa88a10c1a0c924cfc99f15e1273e82791e525c2435c957827d1d8d26c65268a7d067629ca4cfcbd9066a303a4b4c6071c19259ea8e94ba91cf009c02c46e9a15a516486746e3ac622c9a0a1c87f0e26259a084c1090285173637485cd0dc516062c08ac08a1b50849e8850b0a1a183c33248d594d209a427a826b02c65e1a43acb2500aa2aaa3a6cf8d13f5160e31f84508aef2a045bc874d0c321cba056c0ad0b0615da397c72f18fe0de465941bbabb206ec1b444c9899225ca431c1d9214d212664e861919351cd639a8ae7194a0de463c484398222fd43f0c37717d11e8e64f8c990af2325a3b3ccd119ae15e4667474d95022de430c8b7a8e6b2b9c1bd837519111cce43195748e5f2dec5c5472983b607548c94013802601aa2bac4130ae91b5e3d5879d0e65192e3d389ce8027029c00945f9805a54aa08ad6fb0bf22c041618b188223044408a44c1948e1f8426c84c08bf30b44b6f42d790920b5a2d9c7ab0f3a1cd22d7c39103e10afe15f88e68b4b3e1457c43679ce20d9c5b943278c9625a20a9c153163d0bce179832689ff136427f456baaba1d9a1cccbe705962f1a1b3ce710f62135c9de4249869e25fca4041dd841211620e2c2fb0559060698c910703aa46ca0a6c33706562c32074cbbf17c102de88881d5238501a65b38b6105a22d62031d319220e4d1c8d9939f16be49f2009c14d00263bac1df83a9038a01acbb68e2b0946091c3cb837f1545004e0a68b4d00c6156c00980c72d922f32009d71d2c0201ac03181c5029a02dc5a6805103021cac22687252a4201a43248b550e3600fc3168f15086a26f422d80e90b4a0d9c15683990706004c2b581c904e62f842d18bbf152a16ba009c39900250606b8e960100c605345a681dd2db1004e4de851506e609245d88e4f0a66060400982c7145116961cb85a51fbe0ab22d7cbe116b22efc6628be68b4726c4198406d89b601b22b5c4f9133e52442b584328aaf50e45f34265852609922a3c3991085110637f863c83bb5b2438d406380d602dc0e281dd01d22d3423d80632db109261b983991c9e12245718fcf18bd018eb0c971d2c020ebc031871b05360a3c3d38ba683bb01ac5a6971d0ab6544c21a80690c920924a2687a7178507160ee814d2e32031c39c814d00d621740ee806900820054b8c80c7029a02dc5a681c5173e5c0c49785572db10716220806b038a1e9c23d8aa088830774b8c80c7029a02dc5a69619088239dc5cf8c0c888301ac03480bb04925c742209719143e1e9c0e2435f8eea076cbb241dd829a0d7c0ee845b029a02dc5a68051038a1e9ca908f610ab601acb00970101c6151c78a961916aa1c8c5cf892f2be22e722a3d60100d6156c78a8c908a0b30445f48c0b0d222d42226c5db0c590d7e42e806a838b2d345e64167860e0bfc32182ac829b02dc5a68051065216bc1a183490ab62f3c394872f02ce17e403596012e3a01a4324835f08b611ec074844d0f421ebcb8085a305ee141420b83df0a2a14cc26e856d0dae07145c98383137a05342448b8516ea2cd2282c397060a07c2226c5af169a0d245e6435f96360d7c17b8f4708620f7c3d084dd0ae21b5c31f8cf286bf056446a86f705ee3d1c1af86430861059e1828bcf0ab602dc0b384b300d658040ee85b30f5e11ec2a38433089a5c4c2b38505133d16ce03581dd01c603a4b008167096602dc2d78bcf1e8e0bdc39787290692156c1a1847b0a8e323c2d983992ed61d343d287a28b6712cc035847b08e6116cb00872f0e5214545a6832900a216ccb3489bd03022f141b9835f1c9e07245158257145116ce3a2806883bb02dc21a4167816e2d342d78bcf1e8e0bdc3948349068601ac0ee971d0c9210d4074830108e62f14b8e96010f5e1e8414785e50dae2ee4b51816683bb16bc5e7806b016e3d1c17b855b06025804b8e96190e3607742398bc4829b122428a85b311da21d429996a3170a29140a68f1f16b1) (ReplayFast.packedGroup 6 0x53c002854113162e92197c14f065e058447d80050a8214ec1f8940b174912b60258161166e1ba21f8c4ad061108e61648bd2829f05840a7813b02c206940a789e90472318447d93f107e10c964c784c5185a43da0a7c32f0f06053c3e6866d2a460c92100c30705f608023c1c14f02c22cdc33886b52cb6116c23c95712dfe3b9423ecabd08f916fea058162865f2cdc0b04297a08e0354865414f82c2053c0d5c857065d053e2df8307052e1ab43c282970d5a058459b80050a2a16fc09f8133152a06ac31787eb00960cc40a787828fd70a5c35681610d56001409f82ff0c0a180c6ce81c329ba34d4b6b45bf82c223ec2df477fa0b2035487045e3805a009c804455f8abe1dfa1f8c2392ace178c2a242978ce20a5a197c397126d0a5e21a8161166e022c15582a7053a20c41f89731000a510c28a87eb10ae0a5c0a78a81144a281419781ad09761cbcb78414f829e21c613f82732035215e09d809c8fd75a141b582ff18c10a5e0b08b3700961e0c54082968f072b7c54396bf058a2c3a1f8d5710e06180c334886686632fd46078bd918222d441f88c04829f0cc40a78333156e35dc631409d813a152ca6745e3827a178c0cf4203a856435a0b0c67102c105de26a876f040505860bb940702c105de338816108f205dc3c187a9aef20c92256c4ad197907fe0ff89b08f07058423c81610e5f1f644be46fb8a061ea237cc5c30d6d05de1df81618ce205843a4817689e33ddc978877325d1122e1b18a4686431bec37c416182ee122c00f83ad0fa61bfc19082eb0d8e170c19386b10ca205842ac80a10c79122e24583af07520c92100c4f104fe0802326c9b314e5122e245864d0536105602584148c9b19340bb86270f061aac35680050d761c7439782ac8f972a540b1472f82ee1f4ca078b888c9b122c58282a702ee1e0c35680050e4a189c35586bb0e3a106c2458561053a510c3e583090152510c0bb86ab0d5a001439289610d2e584c326872f15022ddc7bb8adb150e329a3e5c17700961aac35680050e4a25841aa82ff197a13b454247838ce21e0a321c2ad2d1e0bbc321478382ee012cbbc816309170ef40bb420184e6400c80b8201204d0dbe29989952bcd05de0bb97331431080e1b783dc82ef19c40bb86b508b63b94b9982030f96122a39fca731c9e29e2245c73f02ee1ad477280050a9a3a7c02582032e66116c2a797390d2e1e0c3f5848b15e2302c6078e1117b11faeb5182a28f970dcc4db4755ae661ba220ad44302c50a8e5398a791f1629fa0bbc1770536510c0a941778eaa080c39f87cb0a9a153c35586af055a11c43f580872d22194c20a817705463dc46b386050532563c28947eb8e7e10ca3e5c6970cf51d5621a873fae66012c374c163053a510a36dc41b25851a0e5398a5d06f629fa33dd04f25c6435c95180d506be4b7a326d2c724aa48ac96d979b255108562fe82148917122c86d461fa86e0f622acc217129514365ad83351695122e7f990cd004e42b42fe848a8963171c184448ba1b612c48664395846a08ac525436fa86e0e520bbc653010e05dc4ce42ed8b0e23d2150c5f10ab251fa101c6710a2a0012024c64d06d60bb41b78021041e08440274005800a0a8412a81c92cb65ce4245949b0406122c59b8049000a596ca3886b508b6012c0b195230f9a143455196fe89170014b2d97390096187c1df848b02c5187e02480052cb651c435a845b02a6548c3ed87cd14321436a2789b706e65674421415380965ccc0b14049800a5ce4b2d82a104aa0724024949b02a6080e3ec82450916080a0a9c049034a0014b2d94710d6a0a8412c95292bd1012600286b508f20014b2d94710542570c62788d50a1a1a2424c849b02a61444024867a82a71d2c0a993d085430a8451585bfa8162cdc192c04b02c50a860029407000a596ca3882a10b7e0c941038baf14310a86002965b28e2012c34b8ee52da24b844e7904f25c647942f4861f055e3b5c0b182a119d916feb99892e8a171f6423c85be8673157cad442858f5a0f7a002c00508f20a120b1c75502c50a1600282850fb225aa06dc0db06762b9a142c0050d0a34d20ffc1ff066e2a7a0ffca510672296a002c0050c0e0a140ff420b8d122e3a0ffd12f0009054e1329544800b00140d28153027e0f7a0a9c1ff0096054c12d80050fd60694515940b166e526c099845d027e04ec2f094c70416283417f830706e21f2c5408a85265e4bec26193208417142c2788ba504fe59da0ffc04b02a6096c00287eb1456502c59b81a5293604cc22e813f02761784a6381ff141a4abc96a8a8509864b920ffc50b05fe0c1c79383710f961cd456f4153800a069409f83df000a2cdc0a9820b0f4e1aacab896ff0a16413c8f2803303fd082e0028b37041606acb7f420b82a6142c00281a5027e04cc515940b166e082c02592af209e47949728a850066130c0ff92d50d5e272c0ad89d88a17272457a4297a53e4774823929d11fa4aa20a9c005034a04fc31786030c0a57a4661400582a60a5c00244f184e609fc80e42978fa60ef45148b0482a7001412d8153050b25b435587d32dde1cdc35886db15c609aa0ffd2af25c6059e46692cc82a7001422e83bd0e7e054c827804b23ca09d40b1d6b514e9054e00287d302a623c437e873682a700143e9845d0d061adc1de825b08ee)))) (q (q (ReplayFast.packedGroup 6 0x165c2cd859d19e923062118062911b0224bb148738846215a431d07f01aa442242ccb3b1691215e33880628ab31bfc2ac40118bda0042419c209042e23040d14831960e5b72008c0270021132628a84c88f4302a42d74441868611023c3c7870f41194e61a801282c3194c0b046d58b4e1b5203bc4db00ed207e497899a83c30f0c0f047eb8c0a285a39dc5b30e751f5612088f68f9b1bfc4e047cb88b625ea24ac4bf092900462fe80108f6b47d454147a187a626823c3c3d3134d160e194899288a7009c43942f18b06114c17880c284f70ee47b683b6815b32f4056827b224d1cfe7fa82830e7e218c876450d8a1a2b4a044c20f042e02220c0c77f03b6076484b4047808e06023bfd163254a075c86545598ab20c8a19acc2117be0cd457b47038bba1c0ca8e43cf879e17962f293ea87e31e5c1f84741a9e25d1c2c440af815e2d0a1cad01907291c6e0eb93308df343ac06b905e8a3f2e545c8851f15b118fe9e887870e8102ae061863f27c1011e055804680c7018c0098c3500c6004c1658341053e2da2378c2910e351b8e0d78bb88c27184c29b44ad9562327c16a8ce688c7084422b8a1c88b317b46d943f985220aea1f9c76b1375051e2a68f71028d0bce5458bd3184a0b3453f40c99c7e28d2062d757018a03241fb41ef94b20b1c527406383de018c138c3bd0c6107be03181ef05965c9c37b96d883df189403141cb85822304ab940ab83b2076c84f406380c65c2c031838b00c60d1c3398063039607cc10880a728d65964a408795083215cc0f3845b017a02ac3da82472eaa195c1d48329067e271c0f782f7060a1be42d18a4915b22e541388b9683df2bc46058bd92da22d4460483a5029650a20e5c2ab00c60d1c03183490ce6018c0e589810f2a0bcc0f796652aca1cd41fc83f3103e5a8c2a743f386522ab45588a53155e2aa430c8579095907be17981ef07f10bceb518c4e83df0ca432b8463046a26043da85bb0dc61e6411e833f2d46153c3f6841909025cdc9e581ef08b2047437883f305e5118e5568a53155e29d4138c6191cba14a43c741cb8ce6018c0e5873507f21dfc13884631d110fe61fc8aaa84e30ca43bf8463067e339c6728c69164e2e5c138814b00aa5c6a3bfc32914c62ab45588a53155e161c30c84ad867e598449141cb8cae19cc25683f903965b443bf82d310651dfe1698b2687f3302c1698cde8397018c19f86730cae12b419485970daa08d42dd88ed07f21b8c1828ff500aa034406a8bd91462341c87581cb21491b8e5938af10dc61e3c59443f995b22d445cb8b9907f22db2256c32914c62ab45588aab14a62abc5be8529095a29d239fc1d703b6461215dc3cf0575168e57f8ff50506168a37cd1fb2436475c89894e10fe5018e03180a70595018e0319553059513163ea89d287831dcc5cd42cba55a4f620ddc6a51559018e14f80628017002c1d3407d8e261b82031c2ab00c636e4154830505ee21bc1b4807d0ce60a6203ec2a900c636e417b8369060a21bc077845b0376145432b83290ce6106403e89b72aae2bfc3d0893c80fb0ca4165807d19320f045bf42c380d20dd426296f9058630ba262c2d107310bcead6844280c70aa417981bb0a2a0ca417b83051d92550c26286732cca3b24aa197430a2a323c03186f90e7e0d9a262d74308b619cc64784c106ce158439f84c516f22a040f682d314c11cfe39f8b79167a2dda39fc7ab0efe4164141873e8f57135c26a94008f17550c02685892e8a0aea179c2a905ee3b24aa184812cca0bcc33996a305321e0e3a985e500310bce82d931b05064f620ddd6d9055219cc19481bb1b7203bc4ab955708b61e842f28a6f08320a6423e857303ce2bfa0ddc2a90f1619cc18287ab03e20aa418282f703762b341b5878283770d3c179826303761e0a3d5c30509dd0bce52182f28f1719cc182949f2ae6560415489532e56527c17b83690f070a647a49742821b0af42c482bb0f4e1e841e7810d2d851dee324958085e7162415d821705e60f3a14cc85905322e0c1a8837910b11d0627a82692e0a011422c473594ea30342318c0a8df3564c7318ba28dd3161c56846d5929e1eec3e28d2a8187030c3bd466d8e261732217c42f14b90f061e08c74811302242a445a3a39212f60ea91148597327c62482cb19cd051ea41856e8247048c0a3429994ae327a01dc5a31502015401d4123824612f426a8298897b048c25e935a8b4309549e881c90a221e5c2b54561ab261b545da4147a74e051c9b084b7275913167019182895b18643c74477ad0e09ac4e383650b4110be53f837914e10fc63cf87a70f56267219cc34100250a6625f934c82c3021c1b18298829f187c32f409d813a1e2a056d3af26a246fc2619194800b19c40a787490ce2058459b804b000a1a240b14005829e00143138339009605840d580ad0e4a150c2a08b370fa61adc4b0845b065e0fc4099874102c50fc62a0853b13d21aec38e945b09810cbe025869716a626bc53b89ad182a3064ad08bea8403302c5f48c1128722d42056c14f000a1c940b085430a8214ec59b8627065e11dc1f886ab12c21aec38e945b0ac206ac100887116ee02b439a43f1895a053c19787d3281a515437c842f0402190a056c0ad04fe524a197c67102c22cdc197804b02661f2a197c16111f60cbca058373166e) (ReplayFast.packedGroup 6 0x1b5c0418241000e02643ce9405039e01b4b6781c9075a0ebc1d481fd1492148c5d24099817e0904041809b00c202f400380ad142a006c04c9486817f1394056c0a70482020ca43849c8137020c04d81330511026e0418007048203cc0d040838106012c1d783a92db1020e04d855b0136038c003808302b657a4b0887010d25020e04d80e30482001c0568157142a006c03683df10ba03c40c1818d05fe16c40418769017e24b41e7849a817f012c05f8123153503c600380ad0136038c42e824102ae28543bb8269017f0a4415f409b815a001c12081a7013602b400396f6815b01b41ef80ad01c60904025806301ca061c1108f4701061a0408983470322001c03686e2815b029c1208007060a5bca003c3990482029ca438159017e001c05383990482544c58d876b031602b4bb98268815b012c31880a70732090407880b901de064ca89818b00da151408883df05f22e8c25280ad10ba2a6a003c0a70732544c1208b1b0ed6001c05fc34d04d1001e1cc80a700da062c1ef95130a2a0be400397732a9a0cc412080be800f0e6417c806d014e03bc12080f10326156c05c8061163615142538ba3094a199cb6b879f0e0a15d4335800703890e66289819309420d342a1853b08b6062c28a806d0096159c1d7879d07560f7c03a85b3041a0e640e483af04e62a6c6f284db1da10e661cc8673097212a21cccc05150214144de80690732135426d848913e112a660284a90f0d159e28984a108e6038c072818900c201b4120804b044228bc2d8856707be0834226859e8acf0904250851301c601b40c485670b62062c1ef85ad0f022e3c3cc87cc8b5b11cc07282bf19e60a7c219459f943a10cc33997270cd6524435d45678a26038c0c9818909420d3429d806d0482012c2d8876907be130454d45138482029c0c5856687330e645f744a18316029c239806d08f6151425084e580962174b6c44a182b601b412083af2e1202f42d885ad0c260afc14886810226144c3cb879f0f4e167c37b44018106139432884008317062c30784a08d3b2d445cc8619172d183e108819d0482029c07544558826524208cc60f2dad04461208111017a19243a596692c420462088d66b00c216c4088826f27a2177430786930a250446b35806d048250b430981110faa1152349c06d048216c451c4613994250b22b3c0eb017602e4349454b9d3a507227fcdc31081127e41d8ac687e717bc416439f87e2144a036c39f00c21f74036439f8c260294036c0a700d90c7e5b2831f26ca17bc9b1431f8bd217ac9b3410b82160fca04dc09b0a9509865c88b6317322e5c5b689630c3223fa09ac8e7004e5ac208bc02707b651dc02b40bf85d20462036c0bf022e01b405e84a304d102fe08b80bf048204fc0d18135053e03c420c869c826b045c0369655017e04fc12081a30a960ab41488268817f01b408b85352b02064c0c480bf09fe0c22036c567055201b208cc31f0646183ca19406d8c26045c036811900c2090410b8134823301b408b824102320864b36411980da184c08c80bf031a13ba036c613017e01b4071843480db184c08c82610f4a0184a608117017e01b427695dd093e1a02036c0bf00ea1e943ce818900c2530429a84ed0efa0e7c0f38ec31c123f640368e94826b068c05c81348c27045c09f89e68b7323d460545678a7e124208cc2a91636083c08b8241027e068c29a80bf08e6046227fc39f09d9067ea76964e822f067c0c3811709431b4c24ec34704d3012cb6c4117833e064405f819d09d6045c34080830096018c7a3419f8482012c1a397092db106562f98ef4827b127c5c4411989da10cc042c117010a159c49240bf8232029412080bf02320654030813d0fa1065609e888f03290466053804b017e090442e81190b7203c208cc19f027e018405f8241082e09a43bb81a309d21a7408c829b079909a60cf80e3017e217402582410312127417d96d9075e0444134449d833e038c24e85410a2a105c23d842308b6214c05f885d0096253c1e683730536128432594b68943012c15f84a11b1e31447278849127a4b9a250d6ff136d12760c48e290b61126ea7b890313f1067e0cf8241017e26340ca419f848202fc71c8195834e138c0cf40bf832a02fc03087dc832b02fc05280bf027a5bd405f8db9032902fe09f80be88ff0ea46dc945d138d02fe05f84dd033a062c0538db905ee046c3bd43f38ea614da1b8c0991c710db62f784fe8683075c2c940bf848202fcab98e5301d502fe0c3804b09d20d2c1a383412ee20c0405f849709361244134885303ce0db205fc85309d21244030804b017e0db40f3847f093a127cb48895886db0eac77685771f9502fe274839f0922018412088bd04d2079c05f4269814e090432486810442020c44c8b1a817f012c2508113022e02f407180bf07e609a41b6837105324cc21b8c57726524cd445d931886db0db41b88612873f0e7cb3d88bd8482127c45e8680929f5c3c06348f5adc2337a3afc6990ebd08de11b88f48e7f08dc4a7822d15391ba63748ac8872b0e5480c8af68b471cfc2d1495797de2f1c1668a70929f08dc47a8b1692971eec2dd493d93a2329a49bc63b246d24ae8428275242d23f60158ff091ef006c24d850e87ab17b41ea48f5846a266246ad545137e0af2467c19d00251b7e36f8ad6919b)) (q (ReplayFast.packedGroup 6 0xcd619e83290a2a306c2948a6906690e56175870286732ad4140827f20c10cc65578aa70a3a2aaa195c6070f2653c216cc4cd03b204a20dcc631225e00120d1c33929a904360c99612819f00d4bc940c78082019a05fc6ff019d026e1d9827f0066353415880bf0f22211202bc0c7208a00ec92b827f034649bc1ef809b021a43240639045004600ec92b81b922c20c240b9829b24420354b4c961500ad06e69ef813f251e05e457841a38136043486480c7208a06e494d803b24ae03540d142c981ae5124b0a97928137031c822803b013507f6148839b04c9026e0178035006649cc8ed93d109ea1844a16809a834709fcabc419780163732063c1a70026031c94c803b24ae068c0c9928f0e321ce40cb8653195d031e08690c903724a6c0d1830724c6065c01d970f034e031c93785f1005609740fe968b10fa0cac91080130ca604cc3788ec884bb069c0c9806a8347065c08690c903724a6c01d92570612068c94c970f034e0a6c1c5801324e63b2491082af0e822b1ca86883d047e20d48ed82731e75068e01d8309032e06e494d810d2192495c2f4829b0716004c91082810d42001c5fe943d14f60b2424f419780961a5c0dc929b021a432401d81970612068c14d92210ab6031c93785f1287a2414bc793f91bfe476a0d1c03b032e0c2402581b925360434864925725320a6c910825d2f1e476a0cbc69703724a6c08690c90076495cb9981970026156c0c980c724de17c4015814f0c6611744fb96fe832f00ecb999299060e498c0dc803b24ae004c3a483b30502064c0cb8bfe821b029c0dc929b0076495c14e82a72442498c18483b3023a068c8ed810d04e60ac45e497332e163bac61a8ceb06360bcc4ab8b49072a1dd4a7341a383724a6c14e92210c760a9c931803b24ae0ecc1848331208a09fc16c81a3059a0374941842524de0d6e2f8971486632f8c02080a114750b6693192570766488413f81a301ba4a0c20d9277109a20f442382d90d2e1a843129298837306e415590c8837319c414f803b05520c240dc86530026001c764978f021906e601d92570552498c1d9829f0116411406a827f0346128c6dc9657169e076c94a41a394e63bac6758987085d065e38c928e807700ec15582bb032e012c46080ee832f00ec15590c9032e0c04931830522c2075442b8a632d460f7a0cbc2bb208a035c439928280770c14180803b22c2498c86481d525364a540f887851a9d04d60ba84d111e5042e30293ee80770c04931830522c2065c822929b06624a6414e92210c760d6c941842524de17c409a92730c0a182c0d1810b0c5e18b48ed855f06960d24398804b04ea00ec94781c7037104d69108135251e1cc4897863123b6510c13a839985622f2a09ac035004a05d42688ac3026a53ac43c8883001e4fe43ff828b058a5a7a1add29b053a488431d8197208a0c148b0802501ba1a8c1d5926f06b609d48ed860b07310eae2f8814e86b7065c82280dd06b50e669398469083e49da1adc0a714e90cc60cb90452536185414186a1066249bc1a6c4250d6a3032198d29b032e41141829161004a09de35085e908a6173c0a741978026065c003929b1d4e5e3c36791db04220cc494c82770d423034a05865302c50cc600980072f1e5dc41a385be8577069cbc7829f0316194c15d8162865701c441f8805121259f404a837919150c9e60887e1136d0be63a183791f750b5e1ec892911f90b1e72e85290e3d06ce10881b30ead0b0e025912f00d6001215fc46f19e50ae687983da8513410c81a8771208909863638acc84af00b42f986c884931a7c0a74241a6261dbc98a423b8532299443b943484635784bbf42218d8a03f449d4219802603ba0becaf117b2303c5188c0b029614a411888eb02f90856193869483fb276c34741c58096337a0d3c0070025019e009800700cd068e39686af0c6106463ba8662831b08441c3418b802e019a0c3c34700d501d603a91ff26e1060e1678aa482b314f429f834e82632994727943482472d3c2ab8c0082271dbc2e68da928050446053830110de1e1409180a70602001c19f847b15c211cc17b89ab08b60ca402580cb1e8e36e471c813102ca28845b5963f0a9a0fd43d381110dee044c5bb41319b7211ec02587df08e60ae4b6c8b8f04ca1b3409841238602029c0914157991a2e62091c2f7000e0d3cb01824708e611ec22d804b049257f40f987970f2a21bc7a38db91c7211fc05c864912820a1c6ae83870bb655644bc8511040247c44958ba104c21dc48588c4904ae31b2089c2c315022de42bb82c716410446982932d23024cac2e4905c819313d406440f380b6531476640f19c7236e411d85e71a7d038e2718432816f038cb0f80b681c7460487481d72651037e39987c6817f396c15882d7106d02b6052823b157e07a204dc7bd07f9020e998933523e64ccc9878083264502662e3848b09f1020e350821480eb17ec2ff921480db154c40b40618c725a02003c00702760184109800700ea1d92030c007014a01b400380610306037a030c06d0482001c03080750b5501b603680070276001c4378075872e001a036c0a5000f01b4120804b000e020c04c879d0432073ca02809b07be08343188075015a068cb87835b299a28340e483ad075e0ea40fe8a551666145c25b8c6506563aea04dc0070132) (q (ReplayFast.packedGroup 6 0x17ac03e42c58c0a0fea134c60d1571058e134816284f319c43a44229911619fc63a42278d7221cc35942198ce25ce210acfa5086506f61128227045229420cbc6f9263104c614c8130830306043bf90d903aa45c20c8c0bd1725053e003821881a7034c3e087c31931034e67087c9193902ae5568c45058a303204dc40d2aca10ac3a883df037a02aa02fc31700be474c04d91d101a60faa04dc14f06d6405404d82750669026e1b5901501a6466402f91d30be2026c85580d5032d026e04d80d32332017c8e985f107b221f4484829d054e452c8c4863b0322473204dc0d32332009c18b405f81a6053c031836b202a053c8bb805f055642ac06a829f0552452c8c4807101360cd202fd1d106d640548bb827f01a6466402f90ab01aa05862f6819680bf034c8cc836b202a47442f6917704fe2c2c441887b10961f9c21391b90d4a037416f86230676017a069c0d3084a108c85591d3239a058410a8c8f10a613dca00416184f205848d0427985ae053cb87416182c245dc069842323a6105c8d6863905ae0dac80a84252156008c8e6814f0c5a18943188603226e323c42982791a22470449897a51136227c40581f7231109e6b268a3082c3034c21182d7084a053c19497350c62323ca0083491579034e06983df05ae0dac8dc814f0c5a5484318860508a2567c3e540d387be0b5c1b590152372034c8e3814f083e42ac8e684e901ae16a431686250c6218141a2885312aa2aac0f396c72c0a10443a340d3a3720b5c0a783a70e561c94069970f2341034e1ad9177042a0b5c1b59015029e00d40b091ad05ba10e4855842907be474c8e684dd23820f8c449888701a60cd210ac2d706d640540a782790669058616b836b202a107c85580d7006a053c70c979305921fdc8a587e327ba0cd446896a91e7610dc18682af00ae058410a43a785ae053c318435b85ae053c77e43358c4a44da16bc2d7062f0dac80a42dd80e6008c06b83351cd10b5e16b90ab062e037416e4317a3a20b5c855842923a61a84053814f15590b7621291b885af474404580d505ae474c2118051029e46e40ddc0ef03750b5e35085e901aa008c0458051029e28448d6841701de2ab20a7c69706d6405433891d306b642ac01180d5029e474435a85e904b2466420b8a112359053e33891d306b642ac1b5901501aa0ee48cc85f1032e0ee41b59015233209d413f913722ee181c180918906b642ac33891d30be20dac80a80d500461a5c16b814f074e21e4441887d0ba6003c07a880b10962424049866106f20dec17282dd00ae0abc18b826a885f17c451f43b9a39a114c8dc836b202a0d6c85580d50ce2474c34b835f23120ee4a24844887730dac80a867123a610bc1ad90ab01aa1a5c1af83b92312114c21891b907be12cc40088af08ba11ac2d491c71a224704721889e88d7114c8dc835b06d6405485580d50d2e200c452846c88bb19c48e986971016243c3308803114a0dac80a835b215603542a8857908d610dc0268cf3226e1d8c8a54453885e0dac80a835b2156035433891d30d2e11c48e6804d06be44dc8c483b90ec6112614d914a885f0dac80a91a1006a0d6c85580d5004619c48e98697085e46e48e6835f082e0ee477091ac885f0dac80a91a1006a0d6c85580d5004619c48e98697239a0d7c1dc805b0ff6229c402890908da344c2c38660877309fca00435b86d640541ad84252372037402591cd077234448e3850b12650ee6338835b084a5cc4a2991cd06d640548dc80dd077246b48e9804b238215b42a98ac50eea0a9c8c4435b8ce2474c1dc91ad0c720dac80a869706b646621f5c25923310ee633891d306d6405434b841f233217c4013814f0c760a748a543b78e8a019a19cc3b70026001cbc7818b06710ede0098653000e058a1b5c1a72f1e062c329816306732a54165401d88e2007219ac8850fc600d421c844907d509de10b8323137d05460a896da83df161c2c0419391ee1e7c3d3865507e104ce9de825921150116022829d054e0c1417f8133059609dc1db85db040e27e2099c2ff060a064c022829d05560a9c0998eeb29120ef4675831b04f60ee43cc808b05e60ff4544833506720cf40f7833305a62c2219cc50d06f2255a19aca8900260cd438b836b067225a4438436b8a1a255c4368646866b2a24832827f0a1a255c2d28647066a1a4213bc3b904f60bfc3cb951c84b3009c13b4193860a0a9cb2a81338596011614e82ab054e0bfc1828ced04b204ccb9c836b0e924844054804503265e3c14c87b50e2a303a022c2ab02661ad421280a1054e0c1412c829d19da001451d80452a8a058a099c25905fe0a74099842f0c0e177caa2826b2a1a44ba217c3050ea90ad63e9873684b302a418282ff053a0aac00982b50fa61d2412d8259083e106c00297792b0609aa12cc7d300260c8439b961327be1a34002896904b201fcac142b5854e0c1417f829d055633b405082b5225e596c3228b03125e0ff41d6cc9f18220b3c55842b580260014212841f10ce1ad412c93df2a8224bc391979f2b86190212cc64b1605073e0e780a7075e0ea476441cf8f5e1e7415a83050f5e1e741d686710d6e10940e781c904aa00142b4855b0026275c69a8258875b072412a83ad075209749ef88e900090ff627892ab254a1dbc95443cf815210d21cdc5f30dcd) (ReplayFast.packedGroup 6 0x18e338834900c60aac211814f059501d603a8059060a017c17b915f0d8a01f48cb80790e160d2c0668013202501e618280590c6244bc02580792026061c19c407d860a0164180918700ea017c2c890130f0a01f48e5810b12aa1dcc2128b9b03b642a20cec3df06020c1435584250b2a13a415686510da20982085d1b7238a472cbd987731311033679096e880fb18c48978079a26a012c13a8a7501aa42a414e914928860e6203ac731119e0164182805f060201d403c86310d5a44bc8099197230e44d413a842523961e144aa8971215101e602c83051dfa19c48db830500b2233c398807500be0c0417b804b0ce2404c8cb91871a2244bc3c291cb0d1a1dcc0ce807880eb0c1402c805f0be601d41e987310c5e18c4897860100f2022c338843480f319c4854829d288624540b1407582161cc446786310d5a44bc809919f226a00d413a87e91b9a0ac406a9149053a42a202cc30500be17bc03c877100ea01f401580590c3e198202cc1a300ea0c1402f80790ee2016403e80cd060a1a843d841a38d2e0c1402f807500f21dc402c807d005617bc1ec887f12223ba437040cd8bde1b9ca8d8b3e80fb01d402c80cd060a017c2f790a509aa55441dc407580ea0334182807d2136105c03e8305019a068c851805f00f201643b885ef213e1a8c33090a51216132ca1741a3860a01f4066909b00be01d48528417213e1a8c3658d11214101f603a81a3082e0164066830500be01e43b885ef0602070c25986e7123e248448d880910d6242403e87712366011c28d809305aa0df20e1c3df03470c140e19195034601e4467900b01aa1a841af919283870c140d188cf20161cc4066805f00f21dc432b83010c62012c06a81f10f0a1ca453541a3819a0c1402f80790ee2195c18081a3038601d4066830500be01e43b886570602164420b87850ca6053c35a84ac834701d418281a32016105c1828079201e0364351835f2021068e0d183050602195c03c805f0ee203340e1c1f10f0a25cc39484ef1755068e03a8417019a0c1402f80790ee2195c18081f10f0a03bc0ce804701aa29aa0cec0d715610166066830500be01e43b885ef05ee174c2e886c50d8642548ab8663120a243448587e30ffa2204488819d0b9a2cfc385914f1a224564389915d0b2255048029151004600d41f6852101aa01620cec30500be0bdc36284b3033a0f7c8a7419d8ba60c1402f85ef00f21dc417b80cd0d8a42546b0866280fb1a8c33040758cae0334219830500be01e43b881c30d8a01d431c805f0bde0f7c25983110dcd01d6182805f00f2070c03a86c5019a1dc42f7909d201a035410e891f1012024c0ed91a680eb16442ad830500be070c36280790ee2004c0ce80750bde46a48cd91a50d4217ec03e871306dd01d631c83c70d8a094c2f794450cc617d4482890b03461f8c48880750dce1b8403e8519233a516489941c3819a0c1402f80790ee217bc17b909522a618e4331890d1216241c40489110fce070c8ae86a1061e174436191571a223cf48ac430f8bde087601c86e683871644802802303ee456a0bbc3530811033614e8177060a017c03c82f7019a12cc1ef87710bde070c10e840906a6453c26a915a843b462c26a91a68387451426a913e819b05dc182805f00f21dc42f780cd03861b1414686e7228244fc67b891a83870c1402f80790ee217bc17b914f2272454c8ad8c8b102e243448585510aa62204488915707ba0ee401386bd200a069cab0818b09de12ba066c177060a017c03c877105ee10940e1821d0cc244e48a99155120a4fe444280cd109a569c89082af087213d48a8421d8ee21b1414681210c7245020e1c6a303860a342129154838710948a14177860a017c17b841f083605dc8ad914f22aa135414e91390d4608720bbc3010cae1e1420d841f02ee0c1402f80790ee21b140e184c1053a1584053832b09aa46cc8a2863b061e0a2a195d18d12e644fc46783532016037454b41c38836070a0bbc3050966107c20d84ef060a017c17b81c322b6453c8aa829d119e44e480286a30c76009c0bb41c3860a017c03c87710bde1b1414686e712362424330829d0d46450a090c5ef0cba1b9a03cc12106020c1403c917d06d6017c17b914d0d8a107c8bc85e303850a2e35183aa80f30c14180812100be17bc31c829d227a01e41959179084a45fc351865f120a4fe4442828b2b4e0ac421c91250c1645ea195c301060a0dac2f1812120120d3414e913d00f218e4b8b83ab10f21a5c9fc828b055e0ac41959124869b46141a6825922f10d368c286a10506195c1a6412186d6048432b8f4682430c041829099201204848bc830500be0c0417b914d0d8a008c0e1c82923050486182805f06020bdc8a690090242426401180d5038645f48c1876f0cae1e140f8968f0d8a17bc20b917f01de1a8c54b8a6b0cc22b3c0d6890b2ef212d448886e91596540437341c38c723c44405890f128a460a090c3050602460c182830100be0bdc84c90090386195c3b781f10f0a03540f3812115610f16373951b12690ee62f784d50ede1b9a1d3c343003d0b0641982c086df5acc30d435b81fa1b1456e433581fa1b14bcc42378762058a0f2c7cf0971078e39f85a7046d073e0f281cf03c50c5e1b784ee81b70ec406d42dd8df6272a16bc9d70ad50b2600383c480fb))))) (q (q (q (ReplayFast.packedGroup 6 0x5f61ef8053009e1f4cbb7825b07e905b60eb8811121a05b2027c04f0c0a18bc1a193d102fa0d241188162821703fc2a540758052042a027c0751ba6013a0acc95f0fde4d7a08dc63b0515013e03a804f014e0a74a90862501230af47644075809e028414e836b060201d43988d9d0c5e44bc2e18d35082a1cc41a395ab04122bea03ac059060a01d425983df012101d618282f706020164029836b009e0a7403a80a70236109435584ef02b2510c5424159a25e0d0c4b4411b809e014c14e82f706020c1402c836b00ea1ea4027829d1b3a44bc2c4816280eb02a41a4833f068e06a4ad5831b04125514a5d8075030e1a5c22d842508361e142778c4f065e2ce4495802d2b1a24dc6bd4075830e1094048404f809e05f403a836b00a60c0417b830507be5a8c08d8163075e1a240c8819d2ef1046e1d48349067e0d1c3ed862f0c56180c0d7404f82fa013c03a830105ee0c143988d1107be3674317912f02b21a34301811b02c60d1cad582072899046e1c783190235013e1b580530602013c3c281c8809f0844107807506d6013c1a187270396014c0df8689195a3d1a0dfc73100a6084c0ce8900809f014c18087850422083c1b597851b3a18bc89785c30c06013c0df841329222cc42318430839706fc4b082f5009d07261098211041e1894318862d2a42013c2ca81bf08a90566142850b08f21f64a9885c502b2081c4f2416d83924c940b693128393198428d824102da4c9a0e1d0e921e243bc68886cb21cd053e07e814e8337445c3b89118830f1a1448a414fa23e424406a867c827b1dc43308da90b99044e994932d265e4c342f78112821700940168ff680eb053c18282f70602014c1b5810b02fa061c1948075038e070c3c28d9d0c5e44bc2e186030396033423886af03d20d1c0cd8a0113721e142198ff509da09d40b181c91e8e006409e864e83d3072c6ce97850f0a153471f834f12a23c1410a875b178a0da20e1c14f060a014c0be8187038607a423c872e83d3012c2a78c05154a0d1c1678c92838701d40a7830506020164029817d030e070c0f48503040a10d421984710d5e4fbc2a7834702c63d1c2e0856519e5081602981cb02f907a62a281cb88f210d20e1c32503aa28f4a724075860a014c0be818700ea11e43ec805312f901d61828301021605f40258075068e254c5bf8a63059e2d4203ac14f060a0bdc180805302fa061c02586150a9e153489796a31c7e01d20a7c30505ee0c04029836b021605f40c3804b0c2a367431785c30c06064419f8347029e06a40e1807596da2e6456c8b9500ea1eca0e1c0b713be25e20d7d4892b565cc4103845b12f2068e05b81a196da2e645a88ad907762e520c8d12f0322058c0e5834e8323367489789e502c6085c5c9418780960d243e9873102c63d1c14983af0d121b1c4ee86cd035e04920bec631069205f20c1c2752af105f631282cb041a06440b1414f847a07a2085c211040a0dac029830105ee0c14066810b0d5e1aacad5814f0e6218bc8978603281610047a3414f841e08140d0814f13ca0d3a0a7c205041e012c10982110c4e1c9cbb184df035e13ac092cc9303063012085c631089a084c108820f040a0dac18283490e621cb416b820d09de26440d78db92e8503360298434812325cc26984c909ae4eca046c1d903aa446203ec7710bde22e203cc5f301fa1b147284063a05a40cc3f9902880a721cc14f82ab00a6016418082f7029e215c03c86710692194c20e863100c641dc817906120820cd4847405380a6215a03ad78314c5014e0298051055601d4031c2ab0c2a0c04182887300f219c41a494890f421a7402385a30e69014e029805906020bdc18282ab053e01f485e921f245e075406a80fd144619f2029c0590556023403e805305ee024486281d501aa01d403140918ba600943628353223a52ac0ea807101aa13fa029c0530556023602c830105ee01f492f80fd21da03541ef84b30e3619f2029c05900a20bdc02982ab00fa43140ea80d512ba018e18280790b5e298a029c059004a03f41a982e510aa2144409883f293a014c031812d03b210a488a807d8846053c3388dd300f1018e214841d21fa136488140539012204c128802503aa01c4a55808d024a175402987f080b301f4031805880eb108c0a7405980fa0d241a58013068601d402c830506020bdc8e780cd02fa017c8e79013230e457c3858283021646ac048835112aa1e14540410ba39e404c141841f2152035420b810a8123473c80985eb0d8a0ed48a4829d2152008c06a807307be12cc04840f3806a03ca0bec5fb0bfa467c9e89134819b0c1402c82f700fa0d2c009901300ea0c048cb91cf00be461c8af86c5239617ac066407d80b20c1403e817d06d6404c03a91cf0d6a0a0c732830500b20c048c3805f23961e143b98c2482fb05f4182805900fa01d48e78301230e0bdc8af829d030e106c8d54187a2920d4c02f85eb0d8a0ed42fd85fd233e182c89a417d860a016403a807d239e0dac8098e13060242a414180d502160444854918700be472c3c281f10ee658e2085c6b501de399453d40cd8ee613541e2407d855601f402588c1029d01f642b887305560dac03a830500be0c0419483df0ce219ccb5182cb2ba60cfc1a3817d0b461a745cd91850ee6472203cc671059501d603a894d00ea) (ReplayFast.packedGroup 6 0x13c029805906020bdc03b93092632496c98f8f33011b18e409840778bd207649cf927d0d423c2a023c41f008d0066029830107be1e14259800f009e016417b809f083e04cc2f4869f011a00640eb90f10ede01da00cc2f700b20f7c2598053060204cc2f4869f011a0dac1828ff5004a065c99a90eb24ba0d7407e94e1003232fc983408d83b207540468f0b218504ce09981d903aa445a099d0ef03ae4cca098c76f0d8a048204fc00f00a610c4029800f009e1ad4352809e816f014c007804f0d6a027e053829d01560b2caa195d32cc9020e02c803703b24d8402c803703b2014c9af803700b20764027935d006e1dc402c803703b2014c027800f06021e149a3869f00ef1ad4673403780a6013c007836b00b20c0497b905926024c0c97f80250d3e00dc8f680dd146500de027830125fe003c97b805326021a7c98182f724b2016407e836b20b2009418f803725e6037400cd3d1009a0c2c21b84e6801f01641808019001e01dc041809f03aa4bf204fc019001e01dc029804f063e0c0417b92fd26c249a49af90f50ee2027a041c0530032003c03b935f05ee0c04029836b009e0064007807726c20c7c18292fd20d24d7493487710106027e20d934102ee0a7491940838f0a07c41418b5c80ef014c1b5804f001e01dc09993be80ef0f0c0078053009e006418f80590602136ca128879110621fc07a8815122201dc045841b013e094c07e86c511be34ec6c880792ce227b41cd8eef26624c3c99986f30e22089431c8b6f010623ba04fc053009e0dac17b92912526096481f407780b2003c029804f06d60c0417b830500ed020e41085f72ccd01dea12887d121221fc4888883102a21e407a84db00ee237c03c8ff5018a09649994077a52601f492e400f80a6013c00c831f08b60dac02c830105ee0c143c28077001e01d40f8843307fe020c26b83db1d22220c43f80fd01fe03ec40a891111b2015c094809f0ede0ee4bb085cd0b261b042b195b91cb9027e1e09260810701d43c2831f0106136404f930124da1dcc110409f8ede2e6a041c7852606353c9b3400f80ee014c0278019063e016417b841b0106003c02b80fd1d224d9c9a2877502ee0a7491a400f803201dc20d80830602014c3c2804f063e116c1b58059065213643b980b7026200b41ed976104ae21e4441887f0aa21f8c4428815122223646e4812d02521b9c2e68593001e03dc07c85d30d821afc29485a70f8239741c295ff11ca238442d8927113a232c18987210ac659e42038b9b0ece31b4223809f02ca27fc624413180b2014c1b5804f00320c7c03b841b010613643b980b705ee49ac932903724da18e435082832d02048448385d12d2d02de4f182210d8a0094373906d20ce41ac48d863912125a02041c053009e0c7c02c830105ee0c141948083016e4c043f992608107015c98180fd0f5617e203bc30100a60064027836b00b20bdc0e681d903ae0744041841b00ee4ce49818113a0ca02d612c933a80ef014c027831f06d6016418082f70652136405b906326024cdc9898ef724c23bec01283c31de2040403b825301fa1b14aed887902d602d41e287110e1a4f7407a882b0ec206c469d885b00ba0c5205bc301009e0dac17b80b7206a496412c925e816f0c0402780590d8a251c48f891b11022424a1292ff00c24bd2041c1d703b201d487090f121de231c8604019809e0dac029805906020bdc18283df084a105c25980191fea0314012808303b2075c87890ef2182438c2f5876f0d8a0d6c4a38175122e02dc4578d11175a439a041c05300b20bdc04181d5011a061c87e9117218617ac31c86c50dce35c448d408380b20dac18083051fea009402990eb261e4cd499985eb00771a8406a8a1080330064212808307be0c04b5180530f0a12cc027836b00b20bdc5cd80c90d3a1c2c089803b223203f4b22867c822717ac089819b0ee220445d99292822743ac4ad925c81934cc49de87712775020e1ef8301084a5a8c02987850966020c5cd836b00a6016417b87730eea053c01d408385ee0c0402c805306d6013c1ef84b30262020c00c84252d461e1420b845b060a0ca434e870b069603240ef84e9159a044c0b684c5092219541498ec882db147c24b81e681931a741ef80c90a7a11f41688b7e81070c04a4480828263418499b933924be00942f7876f0441020e02983a9009e0dac182834902220d1c19f801907be0c0421296a30f0a105c22d8059090218fcaf082f30342168c32396d10b0e02dc68881870105031606281d903ae43b2062c4bd266100661ef8301084a5a8c22d804f05ee0c1423c801906920cfc1a381910d1a299c68895c30345006600c868902c500660628479084a105c22d83df06025a8c0298785009e0dac17b83050652089cb2d87d3055a0a1c0b6816308fa0a4400c85a30e4604c452f8a6482db013c1ef83012d46014c3c282f706525ce4688856d055a0a1c0b1801903390326688851507be12cc0b681c2818b11e42388425082e116c029804f2cb65ce417b83df031a0644062817d009a0c04156828703520d3c4f780c883530c1418096a300a61e141b58329293e35742b9819d83ce08ea0c8c0530eb106365338608818b013c02982f71a221a343ac82f702fa01341ef8305018a141c29a81632816063454a418783aa066a062c0c502c5)) (q (ReplayFast.packedGroup 6 0x490c9ba8f4b273a27ec9c7401981aa09d400c8103019d00de02586310221006601a85ff04ea396a007c63900e64fccad88ab28007013c1b580530602003c0018019006e011c837908f20fe419484883df0d3e12cc3c2805920021ad4845877501522f0202cc05905ee015c07e80d90cf9011e02c82f7006e015c07e80190006003c027836b00a6009402393a326964e941ef84b3025a203c484805b2212218c33e405b883e01849bb404780b2009417b803700ae03f400c8003009e014c180804726ca4ce49e083df096604b440789092d2a19843ba93bc808f1a9402d805d0006003c027804680bb0f7c01b804f00a60c04b519695016d016e1808053009e003c0018019006e0dac18293670d3e011c0568f43001e014c02786b4808f014c35a8b96806f000c007805300b20c0417b80470bd6016c02e8025006e0f7c259878500c61dc4364822100ee01e434f8b9b016e5a8a03cd2791a2249ea03bc71302ea33a41a58b2a80c7003c1808053009e3ccc35a8003172e0c144aa403780c6006401b40638006016c031877100a60c043c280a91735018e00780cc80bb0dac00c805b00ba0c0482c800f05ee01640298003206e10d483484d9051a0a74031405d80b60dac180805d0ede1dc482f405d87be12cc02d80470bd6003c1b5830105ee017481a905b0d8a1a7c781405d87be12cc02d8047001e01e4688805d0e2601dc2e640798bd60dac17b81490dce01de48d8909009e0dac029960d0cc101762f5836b05ee40f483c86c50d3e1b9c48d89092875016e1b580530602016c02e90630ee6422202ec301060a5cdc023800305062d4202dc0190006003c1b5805306020c1402d934920da1e145cd80ad01ba2ac202dc0470bd6000c007804f06d6014c02c830105ee0f7c259878500ba016c821906320621b1411086e727f64fb202ec3df096617ac1b5805300b20bdc02d9043044200a414e8ffe80b71ad42f5802504424a049e38ce6808f0064001800f009e0dac029805906020bdc02393a126c64a5c99b908d07be03f401284b3025a203440780f5100a36441a9924d19460a7488d40478032003c027836b06020bdc2f7804720d6410483d906107be1b143b884b30dce246c48486a32875011e027801900b2011c25984d907be4d72023c059004a17bc001800f009e0c0417b8047263649fc3b88220808f016401285ef0032000c007804f00a60c0417b804704421dbc0644047804a17bc935925f0ee21e1436492851a224a2c94885a919c6230c5cd40198006003c027836b00a6016418082f7065200b45b2801909b65094441887f102a244446f8445008e497c82092971d3649fc09a87710dce173404686c10d7e1efc390869b165d011e00782f700b2006400194251106205446f844509b600b409680fb01f204a4a11887f122221e43f1804f00a62d941b580472502410c7509287026a05bc946805b23b208cc93896791dfe10f441588bf2c6613f435f86e4808f011c02c8019284a21f4484887f122201da023c0590032000ca128883102a237c029836b06020bdc81a825924c10066027805306d60c0400c81132671006602c82f700ae03f4001804f00a62d941e98e9102b2003c001804f00a62d941e9805905ee015c07e85f90032016417b805701fa00b4778887d121221ec3f3887901ea17e426883e106d60ca4023825920fd011e34f82490cc2173c2e986350c6e1db430d82e505c61bcca6c83a3165d0066027830506cd000e02780590602000c00c933903b24ef200cc00306520bdc180805900a60dac027800f0032020c21a808b063e136ca12887f10fa2444484804724be01f494b4047a84a21fc4888883102a21e407a84db01fa1b1469d8d91008e59c44f6839b266e41843db822502ea1dbc572882516dd000e19482f706020164029836b009e003c00c8083086a022c18f800300ba416c83f903920fa1dc426d94250d8a065202ecef110f2220c43f80f5102a244402e90632122011c821405d9de221f4484887f122221e407a802d0d3e017402b906501fa048202ec69f005a136c046876f0512040469d8d9116e208940a5817f10322dba001c05900a6013c0078019010600b418f8b0b10f2220c43f80f5102a244405a84db0262000c0ec8079013e014c17b929280b72c2c44187ff10f24f742fe827d006601745d484592ca602bc02d4003801e0064029804f063e020c18282f70602016421a80b50262136c585887f122221e407a808b029e498477b8a071b222dc43629671044a05ac0d6839b09763ccc0018b0b10f62294016813308ca11b42eb80b12d4d053e00c8259010504c602983010262096498e413180b2136c585887f1222220c40a887901ea014c17b807904b24a0205ac0190106014c00780b504b24e9205ac01901060c0402c80530262076405a41318032020c1808053026202d2099c27d1d5d04c602c82f700ae03f400c808300a6013c016831f277e2c2c43e890910f203d434f81218cc20de478b8248813f1a7c3b8808da8a20a8203bc4db00f9011e26d80788033003c027805906020f7c2598019018a013c029805906020bdc20f804700ee076499c925f266e3ccc046931080ef4a449de93892776032435186c50c720482023d31b03b24e6a00cc3df001e014c02c8301060a00640238077263a07649ce40778966) (q (ReplayFast.packedGroup 6 0x3c8a007c035012a00bc2ce8ef9112e23644568f230b3a3be444b88d9115a22d4247800f1a223e8a007c59d1df2225c46c88ad116a123c48885ef1f723e8c1ef84e11c16003c77782fb00063a5c76287172ce100d604a84b3006a00e40d483df1e4502162ce859b1ec900e601c8035012a00bc2f78f23030e00ac17e8fa3010a09746b9408580565f0c1ec8f6910f200043f181951e8900d6259809509aa12fc26c8085006a0f7c78c40858996135425983df1e3900d60178095011600d41ef80711e0e000421940358ede16742cc859707be37bc0d0858f11a61f8c44280351df23c3201ac10f033600d42ce859b1dfe0fbc79485ff1c5e189435586af02dd00be038802f1e5e00e4038802f1e5e105c7ba807300e200bc79780950b3a16642028897116a23642478fad010238540c88fd2805f01c404a85f3005600bc7e084cf036206747f08f7503763d3c04288a91f5906ee0388095099e166c2cb8abb10f221fc3f188c9032a14b46be8169002502162ce85990c0a112c1fa8cb9092e32d2017c0950be601c40178f4f03763eb40008f75089e0672000c50108960fdc46680850b7a00020ddc071012a130c24788b510fe12347e9402f80e202542ce85990b36165c7e9848d09aa21e443f87e311b206541f4858d1afa00bc0eb81a72d4a38520d8c4cf028506be2cd85970e2614ac46283d48353133c7ce41a183b60c1c76c41438b36165c0a141918b32165cbd3418d8b32165c24684d52e2101c60c6809500e2108c21d841d081e16642cb83df09663ecc2308897116a2364247858d07ca075c270848680e30644038818d0876121404a802b0be616642cb83db10fe118446c82a90b161dcc1c9419d9f66224467e41918322215c04a819d1d6210647918f0d1f66226c0d082a91db106760c88071012a16642cb819c83431dcc0ed81a083471c5c295419d8be600ac20c83db10f221fc44288d91f663da42c682a903b63b7a0c8c095031a01c414f82a91b26367c20c8dc51b621dcc2058ea9032101c60c6809500e2369479184cb09b23c740ce8dee834321ac1548ed907660df20cec48508323c340398fb31136202c48c819b84ba3562038c4cf09aa130c0c38fb908c237147d1802b08323da4038829f1cd501c62ce80712b4e226c4058c811232071c0868d72832f2aeca238e1e8287050c55d418d812a0a940c641918b32165c2c5418d8b32165c2138421085210fc207848508c2102c26a8897110a236443c858b284a1dcc24383070725061e26a84db1c1502560c38fed07c2108c79a81871fda0f8421384191fb6375c7bd807300563ecc44d880b012a07dc0eb8f01060e017a0c3c18d03220f840c681971ef6105c79a81871bae03540578e1b1c95061e0cb81871ef5065e1f08639032e3cd42128dd7080601cc44d88851016241448c96811b0216447f34197831a100c44288792e2e06462ad8d80831b3d4c0c68d81032e1f8c43c819b0b223cd40c8968b1bad066e0c68d81032e1f8c47c819b1c9617fc7f385e9016e50c20cdc18d018e36020cbc59d0b360fa40178066832306346c083e10b3a166c072804500be064443c87e307d200bca2b4191805a51fa0c6c59d0b3600d41f487e310f25c5c0c88dd7031a0f820c8c59d0b3600d41f487e310f2222444a83e100463be47bd947f032106562ce859b2f39064620b8f34831f0abc11b418d884a3cd20c3c41b07c106161cb80b483070004a5e417f809618c20bec3832c2d017606a8948809f404c0278ffe806f017401b410980ba0422078c05d01e1026602e809882ef017430b416f80ba0b720b6c05d062d05ae02e84b082cb01744e5415980ba06120a7c05d0f35000602e80008273017435d407b80ba01ea089c05d0d9d041602e862a8147303408280a314ea04e40898be8827304e42dc80a314ea08d439a8105181e304436a814f011605641ab894b2c7a3014b6896b71811056660785b911c21d0c53a82350e6a30342cb839102b2059429386992cce1bcc1c68bd882cb15e41c48c0882b31b7460281410f4104e6051873514ea04146078c0d182216e436a85970d3a28c45be88e111c624740898be907461d0c1bc96630ef21c343af411387023f72051c105181e303460885b90daa165c00396d115e2028c34e888b11ca238440d9603179619e409c837f04962f644cf885f02260b8408e80b4827330445f485050e1a599a051c007020a0e440518158820b303c60885b917ea0b2c00396d114323f8c34e8139020a058a09ccbf518222fa419381f5027230120a7cc0f182216e40a78bf506ee39045788007059505662518013060a21ba0a7c5b91822052434e80031dd505262c3822b16fa51bc5b740ad89ae02b209ac27f04e64082099c975176d04c613f8273200504b64248bf482431e7c2bf4113844a3ea2088c31305c202d2081c01b07f1040614f952281f7161c10d40f98a66184a07bc245031d033e02e800703321b3a055c0ab05a64a22066c8332815032607b89ec816f0dac06480cd204609cc05b40cd850202da064c27f016f000c77240b580060c22057c033030502b626a805e813f012c606408d8bd2020e011803a80fb116c0dd4079834e567a03bc5330c41018e147878280c306f4aef86de80bb0ebc1d4816280b718ec1d540598c0e259a029c3f10a1d013e0eb9088808f) (ReplayFast.packedGroup 6 0x38400286070fa6039413582f512d203040548293136a1c7414f803508650396009832901c2001437f813704160bfc02c40e192aa05041ef40cf9062289a064c6eb02710106001821f008207f49f540b3905e176453c40a5853e555a050c04b2a41026e05280f0812f0e0c17780b4810b026405a4071883601c404280958ce20a7419040858fa6000c39b4071810a1aac05080a9084a01c404d8731000a012c338825b02721c743e99733053a01141538969016a03e404b82e90129026e35581390026515c2c280ce812f098c2204095acf605b42608a84810b19c412d80a908f2116c05997392ed61d2419483490f2602dc23e4071800601c203dc5c304d901c6238804d084a012c0028ddb2b4a571c29d94711f6e001201cd3cd007101968088ffb20ea422c8409021012e41c2021c2db031e0b7a01ec8ab03de2b142bd8aca8073479c86c92e90ec648a201ad40f0ab900060008d06805f0004b33402d80021fd2008c2431605003e15b814e801b04143174001801e00346e2800f001a00446c380711ba20004017809509b25efc20b8db08023003400780111b7601c46e880950d163712008c00109c20f7c000400d800210940174001801e025400680010022369479184d9008a37ba008c001001a003c04a84d5030e01146e24001805a0044013818d001a01140168011004e06340178071012a00d401e803903222214457848f0836000473a403d805a004401380950be62c5201ac071012a382c0878e14805b00bc0078071012a369479780351e450046017800f00e202540088da51e5e3c8c0168035af7e106c786402d80223564791800f1b4a003404a84cb09b212fc78e8def006a3c62008c00d012a004401684d50986061c0d48d731f4600d6b52810d007e00f40e7402d80220034021802d008a382a016c0711fa600bc0168035022d010e0088071012a026c016810f1afa010c7e081bb0ab63d3a021c071012a00b4087800d00f63f840638e45023a010c7a781290109010e017800d0b32165c5468d85008607e42768a2d00ca14e4684407b812a00b408780710362065c7e08f4f008601940b48189033201ec06480208137004400680710136011470a409b812a17cc45688d92f55004604a800d005e003c0388dd11b8a350426a868b115a0634469802d0fc622142018db12f1e363404297211b5606bc5468dca801b0034053800f034e3502006c00d005e003c0388051002236947978f231bde038404d80e71e32039478e80711e5e0254791876f0bde042448f88db1159042637385cd0d8a1c5c74140e78d160252072c00701c9026e0068011005e003c6d28def01c2039c02880070966244c084401180a2001c017800f012a004404d814309aa130c0c38dc51f4603840724143804e00bc04a818d006a043c08bc41b1ed1043e2f9816e8137009c01780950352063401a809b08363d8a04dc027012a166c2cb8d03028621fc46488d90a561c2c456817f1f99004603880951c2a00447e0809b02f2000c767401180e200bc0078dd101c2014400380111f5a03964899612802302540388fd309aa009c2f98ed2801b032c04a811d01ca00440b9810f0be6061c13f89ed001a045a087c0e5012a043c02580711e5e3c8c78e84d903360654794419b81ca0044065804b0c4a38bc69287f70fc60214b878f0680230394087804b00e202540088f2f1e463ac478e84d9032a3ca4398817e832b166c2cb86a10506307c60b8531183906460ca8129a88e5092008c025012a04740c385f300e216641ed88790fc622bc0ca88b100023f047a78fad1d9e14041198e45059200447f04001812a17cc1ed887f11b200bc01a88ad1f463da47a280011f71039608e802f00e202540948187005a06340728d7d006a106c6b1418d812a17cc00780711ba237140b7c2b91159043e08e802f0b3a165c28a84c909de043c2398cee825300bc0078da501ca3562087c4751969026e267859b0b2e5ae4681403989b6166c2cb8d0302ea5ae201ad3c3080500be04a8071085a17bc007843b08c200bc01a8485115a236443f83db284a009c2438467034e011201ac00f087611840178071085a025420f97bf081d00be04a84d50996136424283d127be121a007c071012a003c216802f07ca11843b7818d090a00d42658d1107a100d6007809500e210b401783e508c21dbc0c68485006a121c270859d0b320c1c1c9878503b633c4686809b175500d626c876f0b2e0d0446c890b11b6247c27d8946805f1a2c230400f812a00bc2f78035001e00ac17e83db10fe23644568fa3006a003c04a802f021e00ac2f783db10fe236445688c910f21f8c0ce8f691c16166c2cb80391f720c140d18ec4821f02540178035001e00ac2f783db10fe236445688c910f21f8c0ce8f690072166c2cb8fb9021e14bc6b9410f8ab6069cbc78f45010a38f201cc0011e8a06540428d73018e38f2007c035005e02540078039021e105c7b4876f115a237446d8815123e05bc0eb8d111ec619b47b785911ac605d4094416f801e00e420b810f010237da087c00f006a00bc04a810f1eba123c45988d7115a3da2087c417007302540178039001e3c3401a802f00e202542ce859b1e461dbc45688d9121629b472b810f057e07942068cf9092e33c2087c8a3081a16742cb88cd092e33ba01ccf190d16)))) (q (q (ReplayFast.packedGroup 6 0xa9c1de80b500ae010c3e994550d6e50342a085c3020e093404b82eb07fa11dc02ec29910e1010e04a82b480831a1c2284015854e010c00a8041016a015e1ef841f084a029cb87863105e21f2a021c003008600542c8804108521094025973128a60a9c054973300be037402b92eb07fa4aac0ec8a6a80af017c13f817314fe1a0c52e8a4d266a161c0d295f914f1010e00a859100be010421484252116424400190570d46010cb989453054e02a4b9990650eea07641d98b8c8087415c848908b0c4a409c13982a70f0a41943ba8c248083109421482a7002a017c9cf800325a6164483f8173274a09fc98f83b30f0a1dd457e965518010056053804480131a2400a8009058220cc020823e802b00240188a2b225e502a004c689002a01fc004801300861f6c35787970ce200c402e904f25c64b3403392af004e0a2c31d805680cf002402186af0d1200c43cb87db002a01fc02e92cd0026550495b8067083e4b0a033d04f01ba1a5c2348057853a489a00ac0090026010c3ed86af0ce200c4157804b0d2e1fb40ff904f21ae4b8c96694a5244e0a6c33d400980861f6c3ec86af0f2e00c4344804b2a82015c00480151541002600987230012228402ec92f2bea18f202bc043006255043ec87970d1201fcb4e40438d1219c4a2a83b700621a5cbc2862f225e06e4b9986052886040c0668707084a207414d892f08f2570c33d403f874a0e841d18c568063000c4f580310c4e1a2446a96ef052626d2018c7d327d100a62a0853b298d006600c905700164bac21192f1084a164420b90df25de4b2401481d70c723204405890f2d010066975800b084a437c02e8423084a0f7c20b92c900164bac86f92f10c7212cc0128801100e2214a0d893125ba13749728175003100ae07f8030803304ac16c80fd25560bec02b400b8086425c8b8801922d6002c0159175082e45a40398639007e164480389191016243c4a2805e807f00648b5841722d245d48b9803f0bd2020c803402b80ce002e0219097003245ac8b2800b0576401c06a810d22e61ab43128043212e002c15d900722ca00648b5841922d201cc48c88030ff20354015912301c213ca005d16522ea002c0569173016e09640639006815b45948ba8043212e45c4057890d110202b459f40afa2ea002c8b8836b01c2189434b851b00bd002e8b291750be2010c84b836b200e0354005957880cf0064211916a808700648b58427008645948b89175003245ac20d91690c720dac8038d2d0ede017a021c019084a45aa00cc01922ca010c84b8067083e45a2033c01922ca0f7c00c9165015e45b402f91710086425c21491750ede116c033898301ce45bc2d480f7086e10e48b38605095618a428497b302ee338a07bc01922ca017c8b88043212e10a48ba80f7114a241c4bb40f780324594021909722e202bc4c1916f0b5210a41f39174815f02bc02f40e7a2e245bc2d480670032459422d804b2f3e164480381a510ea302a057d171096600648b280670086425c361842922ea18e42f7876f015e18b434b865b0c5e242c3858b2c815f019c0219097003245942fa860701ee093c89140678032459422d80e6808700648b2845b01ce010c80380190b224592021c01922ca010c20e80d722ea1a8c8b8835f28021a8c06b917106be458c01185ef0ede56cc07c40438116116c8b484310ce201cc48c88030ff2010c8b980d700a2189489180e100665e4a021c01922ca116c30a80428033006403386a522e5019e03391750576401c00c869701ba0aac14f90972276172c31282b12245019e35180198032425c033829d2275019e0339007057645d42f8863b0cbe24149fc80af22e60eac9fa82af0562087c89140af857645d431d85f108b6185412486b527ea069c00982af186a3b22033c02700ce046c8ba406780ce0066087900701ae04248b9802b0032459c08b913b053e45d450d80af086e392489141179d320abc15884f52245006608b91750252043c803810922e6045c8ba80d71d32006423482af224645a4303812f072a09aa094c29f2275045e04583d308b6195c21a410f81160f4c22d82bb0869042668c887d1212043c15d91750212458ca1d805e821f401c06b810d85060582084cd1910fa242418180f9853644ea07bc41f22e212548b440678556425a01fd1710116069c033806b2f1e00fc05b80f7191e214c51840e78086401c07380c7016d039e021900722e645ac35280e701f21ad4086841f0212425a086d17522d645a431c8e0f0ab6459a084c0d9155903e68b9916b0d4a10a484b80d90ce22ab2073c043034e401a021d17322d61a9402880dd00861ad4acf8aac808745cc8b580dd05061a94214841d212e45a403989191006211c02140e5867e33aa070c131200e09d489140c193fa09cc13f902480b338ac1df8480801f0ca400782790652124c50c400f81c20ca400782c2806b54fc57e833b1801003e0738013065203840028607073a00d407c805904c60304148800e81831f4c35886ff0c0e4fac13b831d01825cc202cc6ff01ca016207cc0e10d521aac1e740e780260ca40708005073a081c01a87e51482039637f87d30c0e1ac418e871d2e620264060c071072e0ab201ac7d3006a0ca400980e1000a181c13582f512d20a4c1cb816b0a6d00d6009832901c2001489780130652) (q (ReplayFast.packedGroup 6 0x11c976970f0c6211ec00383df00464f7c040802700ee23c2011c0cb034e108c20b92c7084a437402392ed0096415431680a100464ba423d8007001600ac02081d7004e05d45694047834e108c82a842521ba008c9748417258e4bc4239804b019618542f58085181e014c079802b2576138c023873b25b61f5c25f8bb8810b1854039c1a708460212015c07325d2002c41c81d7011e200444288af1a2200ac96d40859c764bb2041c2650ded0116071854e802b0054022407f845e052c5488110805f2384387802e80f3332c0b1401d803a18b2030c21711f60e7c2a6404789ba140402340418c0a01840f589c50081017618982e10309014e03c8739181d011e1fa83f70bba011a012c3f100a623dc24c838e8027000c00990a7223a01fc9ef91128027000c009911300fe4472009c013218a000c86d911d0d8a00947fe83df1a22031c259910d222a42d449f830d01ea22dc48b85530105009600990c5223a1b1407e800321b600940b983df1a2212cc88a910d025601744098553123e020e87f8947083a446a009c003223a01fc88982fb21da0474041865300260aec003819903e25e3c42982ad022602dc1b040838006447403f911305f643b486d8ffd004a05cc688910d098e03fc095880f10d2445406296ac80ff145439c90db0e2e303c05b827f018e3ff203ec5e10bba19942d0407b8652003c09d809c80f3588c2c1802680cf1e540904061841e0182032c00302a901860da81b28067000c019405f8d12235202ec4c7021500e61c5803880b719bc4e64051872e5a8a024c287040100fe1478162805300a400f403dab861534013403b8e9e4b6201cc003094500ce13181fc804f009c1b5904e804f00e4970803b255e012431291e5006609d401f92e302ce00f414e803d0db600fc97192270c76012401c92e10c4a3b5c01d92af0be2009c4268b4510824fe4440890525be0f6c2be8662807f012401c92e10c4a479401d92af007a0a9476b825f007d012601d92af004e00f434b8671053a4b8c02d9226807f109c966403da1ae00e4970803d25c619c401f92cd00764abc14f92270c4a3b5c74c403f80724b8401e92e30ce2435c0118051053e080c913862523ca5a6420c88012ab64b0a01ed0d700a2080c01d92af007a489c14d92a3007e024c0ed92de807f008c405888328fd00f6011803925c210bcb4c869710024fe43128dff23c900ee01c803d25c100e601f92e300724b3434f86150076029c35a8f42807700fc01c92cd0c2a014486b80d70d6a01f201cc039255e109486b803b25c900e601c803f807e0aac86b403f807e4b3406b808b0c2a014437a807c807f014421192af0556435c101810c807717ac011841708464b0c01d92e2807b00f401f92cd0c4a18c421191e525be4b8c97296ef0ede5dac13a8c10807f00f422d8625002a18c201ec00902a500e612c92e2803b5244082400d8d5e1aac211804904b63444006871d08e21fac0bd86eb0e621e7c23c801d00961a5c9ef8515082e109422d83df0a8214cc6479733007a0a6c17d855912d200fc46a8039016601745f6885914b900f61568099061100e603080b300ba2bc48298039007a24f41768238807300e42da864d177a2384058802c80bb030402e8135279a4ae403291e703f648a202ec03d059e24f2024c6ab0d5e00343cf8479003a4f7c20b862f2a82000c6888853008a0e0c0249490801b04e40064057955e2ac45558a990aaa298a024c56f18c2051a023c017298d00a6ae8815d06e1005602387d30006117c001801500261874023804b0316189c39280490fa601ec334802912dd012600a825d008e1f4c02480030d6e0aa40b54049808e005432997270f51005602387d3000600143389455281a219c35b8015056a170c688843112de0bec3214047877a01e416540458c62011400a862f2a825e1489783d70c02011c3388591055a5cc400183df027e069463088fb1a2210c422b85711dcd011e3018601002a1ab435782ad020a000c1ef83cd0f0a105c04c836306aa0d942b7404582fe005431895411b3a44bc4a685910c5e170c156860300060f7cb9996a30f0a34d4022845b0d5e105c082804727be051c04240478006180c34b8009008e1b64648892f0cf5011e3c282ad050e0a54a4881c1092e570c33d81ff141e272406d8122808b1e141568045008e021c21840478db23244497904f0fda479413a82a2808b10c4a26854d010e1522020c1dd0901005602083df002a011402383df084a029c09383451a6a18c2023c601014e049ca9087ad0c5d011634383df083e1094228954127c20b140af80c280871bdc0b140158006010400a83df096610a420f8425014e0a7402280a9054e02d402480430c6233b420a4043816a0124b9d80432a420242021c70b016a5cd434b86270fa603b429b94bf012e011c54089652631010600a8429084a01040538003008a0a7415380b52e6a010c024c6070c4a44bc3e980ed2e625de429b82eb146d010e05480a70b220f7c2598429084a010c06080570e1618c4aa08ced2e62012414c4057827a015c34b827080af04f43b881ec808721c494f4041814e01140218631084a10a43178601122a107caa08041225e029c05497350b22000c14e82a71a6a5cc4083804900ba0ff2021c0a7015210a4b9a859107be107c21283450006) (ReplayFast.packedGroup 6 0x161c07d80230f8a002c0d3874303ea0d64a83941f0f72029c03a82b28003008401187c50032007423d845b000e0dcc1c18001002200ac0128c0f1c8211cc56996d115e603ec5be86910cee00ba012c01100020dcc00c802108b6001c0128afc8057001c014caed004b39046074011871600645fa4001803a001c23d838b15c20e0c1b9802100461f1400c800b034e116c00882fb054e2f9c5778c01169e26944d18e390b0e2df40a481ad27920f2c4768bd700ea047c000847300de2fda008c45b004a008401480fb06520e2c00c81a7000e012c17d82a71c724f2400880e880530074003847b071600640d3845b05f60a9c5698e3927922d2c196847c804b006400e8b5d07060e2c1b980190042002c0d3845b000e0c1c17d82a715fa2fcc71c91f7279230640a68e4f0a2a13ba011c09f003300640129603003a008c010401985a200a43508615004a580c010801d08b6012c053812d193e2dfc00c82f902fa31d2014c2d1004a580c64f82d100520094b018c9d004a029c22d801d0042580c003847b15c211cc5a3802b0cae05f401b8c750042116ca1c8287000600441564037803a2dfa015c6a72f821e3433a956d2afa2e02014c021004a580c00e80070e161864014802b05a20cf456b858704fe069c0258631210d00ae012960305a20114168801d004a580c010861908b600a4385804b0912002c2948e5d058e1e3c3b8876f0cb2248c377863116fe3bcc9ae89f303c100a6012960305a2327a012c03902c5008e22d80070096339c5cb8b2719360cdc07d4021807211ec0158c98803f232c3c4401d834e1bb2009c1a70dda332c429847b08b6004c05b801d065211f200ec01300f25b2437b40139996004c0b1801980065b240524013800601e40d386ed1996214c23d845b000e029c0be8011055a0a1c0198b0505322ad4100401185360084aab400b80224f7c008842508f6069c00380030016091cbb684a31b7238e4075864905f60e1a005c1a7084a38e400180111a22008c20b842308f6001c065801d001600642f780290a9a00dc009801f0eba1e1414d8024806f5e14aa0839e8053000c00e804b0042214c0208012803b007401b402181425b2200ec04b0006069c239860d0022001c23d84251c721c240148625017e004c3858d1100460074025802105021a846064021a77a421c8e483f3275500760088d11082e10940d38db90ade0f7c04d847b03cd004e0088d11082e10940d38db90ade0f7c04d801d000612cc28a802308f6116c02580cb0016007c0a8893d0d42393c01d8012803f4b9c86c92c5011a414200ec021003a069c2128e39000611ec003804b10ba283c4de80cf003e5b240199556804311ec02580a10c4a1bdc4de8425034e36e400180111a2211cc23d82472eda07cc0c1978500c1007620b842500223444001802300421a8400c800b034e36e42b7842308f60072012d2230cc6243440489492176435403690d0803b012c065885d2e6a26f40be801d00260db497340218006004468883df0046109420b842308f6069c02580f1177600840c0800b0032213c6dc9735181a0e0c365856f003a2b52010c47b000e012c5a08021007232a2010c33718190076318872b00390046001842508e611ec0d38007009600440138025048e0164bb680eb0f2e570c62780b9017623dc0104025804a0044013847b000e1d340218170804b0094015c47b0096337c1688c0a804b0044013842508f6116c003802b004a14a41ef803d10a633a407d805102ad00f623d8423084a004401583df08b6001c021803c804b214c01580250022009c20b842308f6069c22d800707be011c02181930c922cac07d891302ad011e008802b07be1094211847b08b6001c01ec0510079010e0128425082e012c446970f0e7100ae0128011004e109420b842308f6069c003874d02e22c4c37e80270a4a324c0cf8089189657cc27087a3008500960088027084a108c23d81a7000e00ac012874d02e201142928c93033e36e471c809b1d96312c49e8483130901160038b12804b00ac0b183df08f602f40d38913084a38e4008842308e6116c0038293052200f41f88025009a144201ec027007a147c0cf80fb127100ae015816280872754005402b88f6071464c81a7084a02f407582231b7211ec48982870022105c5ca828f14ca320ca5c837501be3362008c039006e11cc0d3804b0c1a00440158625005100ae39c801188e609a42128417034e012c015824700b236e471c80eb0f2e1e5405c80bb064615ccb3d83df002213a2015c0071431008e0038023005600e450c402b8056008c19480430e7100ae015804300460ca421185468057010c01183292d924f7c01183292eda10940d38db9138a38e40158023084611ec00380450652001c0258069169e2b4caab832d16963cfc0414045809e2bc451881732395010e050804b00ca010631280428057008c19481a7009600ac03286252e1e18c40148037800e2c12015c0230846069c140827f2119008e001804b00461c2c015863100e500ae011870b084611ec025802b0006532431880a325d900ae011870b084a11ec0d3845b000e012cb68802b014626dc6dc839d2c56074c0b1402b8096008c3858631084a105c211847b034e001c97693b5008a00da011c0030846069c025804725da18944fe804b0846))) (q (ReplayFast.packedGroup 5 0x79c010801d0f7616dc00d88e10792278400f8a0280432a6453a833714a50076a098c0a8037001c34b801b059e26a45a88a1f17d1006e4f9822916fd005e0b1800700621a2406483ad0272189c03385150026002c03586712ef2116c038801700332a6455594f51525005eb608e250ede4f32009c007096a058a005c00702c612d4003800b0026150409287d302c61a24a8a8e670032005c358892d0e7a1b1c06382931386179200bc7d32a2a150429d868904de017c4df801702020f7c0b281390b0a05642604019867259d2009c0070016006429a812502b6058c00885150d12006c00983b72ce9006e0b18007007e0e0c9fb878b00be158408c401380262fd46078c11181607d45f44019800e058c00c96ff0672270c01995448027001c34b8057059e27cc4fa80131931006619c800b0a8a001c0b180110a2a001c0b186890d2e04fc0d588fb13725514abd8057050e299416789f313ea004e5bf8c75143e327a008c689225e016a005c0110016006c00b818b14760692008c00702c61a2400489968017058c00380310012004400996ff004e002cb6982cf0661002e9e8800a8027082c003401180622fd464e8c990022082c62c401180120c2c19993d1004e565c005ca4500fa57a41338b22800f0b2c003800b14ea0b345e5838100225c2c39a80e507160cfca59804904f500461de8c35000e002c60787bf17b229d41668bcb07022fa41d18af12e16267c116814b2da2302c39a95ff08865da4068811d11ca238442d802d00ba06b45a8400b800e0ef41698631155e02dc30c8255001600445478c3514a625fc4a194891555004619f800b800e0b4c055838115260efc6758eeb15562ac4531800b050e35245c3400b871609ea003c0071412282c64d8c0d01560e04642800b2a8600446738003077e3bac66f96652d5e2e5a008c00319d5002e5568007193630340558381190a0a1c0018a0b14120efc6758eeb19be339c5cb8379035a5654b57886501b2209a003c3b1059500060d380a701de214c00c801d16a2006460880011996006401081a708b6001c025800b01f6029c71c80110c4a54841d386f701d10046009800080170064005400180320004005c03917e9000600c8021181e0004011801d08b6001c1d8800b15fa00d472085291cba04cc54088e500c6206c42d82e700fe2f92005c3b1003200846078001003a11ec22d80070096002c540837b15a62d5c19d8e5d00d22394031881b10b60b9c03f8b4a80170ec400c8021181e007422d80070096390456980fb06522bac08a800b028a00a2005c45b0042001c00e8019181e39045698b7d11c6247441188e110c2) (q (ReplayFast.packedGroup 3 0xa5a002c00702c6002ca21800906720a6c002800d0029004625a8200801f058c003800b0d12566402d8009001a0ce4002400b800e058c007800b00220eb2005c00f225e1d7400980170016001c0078a1902c61bd422d801b003a2a645578a5301f614a453181b70031007600d80070dea116c00980170016003c50c81e300d6095400e804d003e009cb6882cf0e99007e50c80d302c614542dd88e510b6007c23e89b7036e210a00fc2cf1626207c02a94410f46414200ec00708e21bd200dc219000d005e00e8aaa801f001c0b187d327d2058c00380310a2a002c00981e30d12189c09c80c90e3a019c1d68017001e) (ReplayFast.packedGroup 1 0x8003000e5ccc001800702c6002ca218287051e003c00280b70dea116c008884314ea0ce414d829d00f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37151 : (runProg 6 (evenMask 217) (s37151,get4 s37151 0) p37151).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6437 := (m.poolC false [24, 51] [30] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h82 h86 h88 h90 h100 h102 h110 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s37151 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3372,(R Z6730 u122 122),(R u1 Z3 1)⟩,⟨(R u15 Z737 15),(R (R Z4568 u36 36) u100 100),Z7371,(R u15 Z737 15)⟩,⟨Z1885,(R Z5267 u84 84),Z1885,Z1885⟩,⟨(R u113 Z2621 113),Z6148,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3639,(R Z6870 u110 110),(R u65 Z227 65)⟩,⟨(R u24 Z988 24),Z4802,Z7616,(R u24 Z988 24)⟩,⟨(R Z2081 u100 100),Z5662,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u63 Z2826 63),Z6410,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z421 1),Z3799,Z7014,(R u1 Z421 1)⟩,⟨(R u90 (R u82 Z1325 82) 90),Z4963,Z7695,(R u90 (R u82 Z1325 82) 90)⟩,⟨Z2217,Z5838,Z2217,Z2217⟩,⟨(R u127 Z3056 127),(R Z6531 u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z591,Z4100,Z7123,Z591⟩,⟨(R u86 Z1528 86),Z5140,(R Z7808 u110 110),(R u86 Z1528 86)⟩,⟨Z2358,(R Z6027 u122 122),Z2358,Z2358⟩,⟨(R (R Z3226 u110 110) u122 122),Z6632,(R (R Z3226 u110 110) u122 122),(R (R Z3226 u110 110) u122 122)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3451,(R Z6775 u110 110),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u79 Z757 79),Z4652,(R Z7422 u122 122),(R u79 Z757 79)⟩,⟨(R u102 Z1960 102),(R Z5308 u84 84),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2671 u36 36),Z6242,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3688,Z6895,(R u102 (R u86 Z283 86) 102)⟩,⟨(R u86 Z1110 86),Z4858,Z7637,(R u86 Z1110 86)⟩,⟨Z2119,Z5731,Z2119,Z2119⟩,⟨(R u24 Z2872 24),Z6441,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z470,Z3849,Z7055,Z470⟩,⟨Z1389,(R (R Z5015 u36 36) u100 100),Z7718,Z1389⟩,⟨Z2252,Z5864,Z2252,Z2252⟩,⟨Z3096,(R Z6554 u110 110),Z3096,Z3096⟩⟩,⟨⟨Z613,(R Z4208 u84 84),(R Z7144 u122 122),Z613⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5168,Z7830,(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6060,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),(R Z6658 u110 110),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3524,Z6815,(R u65 Z117 65)⟩,⟨(R u79 Z789 79),Z4716,(R Z7470 u110 110),(R u79 Z789 79)⟩,⟨Z1990,(R (R Z5466 u36 36) u100 100),Z1990,Z1990⟩,⟨(R u49 Z2719 49),Z6284,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3722,Z6960,(R u79 Z340 79)⟩,⟨(R Z1180 u88 88),Z4894,Z7661,(R Z1180 u88 88)⟩,⟨Z2143,(R (R Z5767 u36 36) u100 100),Z2143,Z2143⟩,⟨(R u49 Z2917 49),Z6476,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u90 Z504 90),Z3881,Z7074,(R u90 Z504 90)⟩,⟨(R u90 Z1423 90),Z5051,(R Z7744 u110 110),(R u90 Z1423 90)⟩,⟨Z2284,Z5955,Z2284,Z2284⟩,⟨(R u63 Z3127 63),Z6580,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4340,(R Z7162 u122 122),(R u79 Z659 79)⟩,⟨Z1659,Z5191,(R Z7852 u122 122),Z1659⟩,⟨(R Z2502 u110 110),Z6083,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨(R u63 Z3270 63),Z6683,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z172,Z3589,Z6836,Z172⟩,⟨Z941,Z4757,Z7586,Z941⟩,⟨Z2040,Z5606,Z2040,Z2040⟩,⟨(R (R Z2777 u22 22) u38 38),Z6323,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z383,Z3758,Z6982,Z383⟩,⟨Z1235,Z4917,Z7679,Z1235⟩,⟨Z2171,(R (R Z5784 u36 36) u100 100),Z2171,Z2171⟩,⟨(R Z2987 u26 26),Z6506,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4012 u36 36) u100 100),(R Z7106 u122 122),(R u79 Z555 79)⟩,⟨Z1490,Z5091,(R (R Z7765 u110 110) u122 122),Z1490⟩,⟨Z2319,Z5998,Z2319,Z2319⟩,⟨Z3183,Z6610,Z3183,Z3183⟩⟩,⟨⟨Z695,(R (R Z4475 u36 36) u100 100),Z7335,Z695⟩,⟨Z1765,(R Z5244 u84 84),Z1765,Z1765⟩,⟨(R u113 Z2534 113),Z6112,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3317,Z6703,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3378,Z6737,(R u1 Z7 1)⟩,⟨(R u79 Z744 79),(R (R Z4577 u36 36) u100 100),(R Z7376 u122 122),(R u79 Z744 79)⟩,⟨(R Z1896 u38 38),(R (R (R Z5272 u36 36) u84 84) u100 100),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2632 113),(R Z6154 u110 110),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z244,Z3645,(R Z6879 u110 110),Z244⟩,⟨Z1037,Z4811,(R Z7622 u122 122),Z1037⟩,⟨Z2090,Z5692,Z2090,Z2090⟩,⟨(R u127 Z2841 127),Z6420,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3813,(R Z7021 u122 122),(R u65 Z434 65)⟩,⟨(R (R u90 Z1337 90) u122 122),Z4988,Z7705,(R (R u90 Z1337 90) u122 122)⟩,⟨Z2229,Z5843,Z2229,Z2229⟩,⟨(R u127 Z3063 127),Z6536,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z600,Z4120,(R Z7127 u122 122),Z600⟩,⟨(R u86 Z1535 86),Z5145,(R Z7812 u110 110),(R u86 Z1535 86)⟩,⟨Z2367,Z6032,Z2367,Z2367⟩,⟨(R u63 Z3233 63),(R Z6639 u110 110),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3458,Z6780,(R u1 Z40 1)⟩,⟨(R u15 Z761 15),Z4668,(R Z7430 u110 110),(R u15 Z761 15)⟩,⟨(R u102 Z1969 102),Z5431,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z2694 u100 100) u114 114),Z6250,(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3692,Z6899,(R u102 (R u86 Z293 86) 102)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R (R Z4863 u36 36) u100 100),Z7641,(R u86 (R u82 Z1120 82) 86)⟩,⟨Z2130,Z5747,Z2130,Z2130⟩,⟨Z2886,(R Z6447 u122 122),Z2886,Z2886⟩⟩,⟨⟨(R Z482 u26 26),Z3861,Z7060,(R Z482 u26 26)⟩,⟨Z1394,(R (R Z5019 u36 36) u100 100),(R Z7723 u110 110),Z1394⟩,⟨Z2261,Z5870,Z2261,Z2261⟩,⟨Z3107,Z6559,Z3107,Z3107⟩⟩,⟨⟨Z617,(R (R (R Z4213 u36 36) u84 84) u100 100),Z7149,Z617⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5176,(R Z7836 u122 122),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2465,Z6066,Z2465,Z2465⟩,⟨(R u127 Z3258 127),Z6664,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3547,Z6819,(R u65 Z128 65)⟩,⟨(R u79 Z793 79),Z4731,(R Z7484 u110 110),(R u79 Z793 79)⟩,⟨Z2003,(R (R Z5472 u36 36) u100 100),Z2003,Z2003⟩,⟨(R u113 Z2732 113),(R Z6290 u122 122),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3729,(R Z6970 u122 122),(R u79 Z346 79)⟩,⟨(R u24 Z1190 24),Z4899,(R Z7666 u122 122),(R u24 Z1190 24)⟩,⟨Z2147,(R (R Z5771 u36 36) u100 100),Z2147,Z2147⟩,⟨(R u49 Z2930 49),Z6482,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z517 15),Z3885,Z7080,(R u15 Z517 15)⟩,⟨(R u90 Z1433 90),(R Z5058 u84 84),Z7752,(R u90 Z1433 90)⟩,⟨Z2291,Z5966,Z2291,Z2291⟩,⟨(R u127 Z3151 127),Z6590,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z676,Z4356,(R Z7167 u110 110),Z676⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5211 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2509 49),Z6090,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3274 63),(R Z6688 u122 122),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u84 84) u100 100),Z3601,(R Z6844 u110 110),(R (R (R Z191 u66 66) u84 84) u100 100)⟩,⟨(R (R Z964 u81 81) u84 84),Z4765,(R Z7593 u110 110),(R (R Z964 u81 81) u84 84)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5614 u36 36) u100 100),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u86 Z2783 86),Z6332,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨Z397,Z3762,Z6987,Z397⟩,⟨(R u90 Z1264 90),(R Z4922 u84 84),(R Z7683 u110 110),(R u90 Z1264 90)⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z5788 u36 36) u100 100),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R Z2991 u26 26),Z6512,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z565,Z4032,Z7110,Z565⟩,⟨Z1494,Z5101,Z7771,Z1494⟩,⟨Z2340,Z6003,Z2340,Z2340⟩,⟨Z3189,(R Z6615 u110 110),Z3189,Z3189⟩⟩,⟨⟨Z718,Z4496,Z7340,Z718⟩,⟨(R Z1787 u36 36),(R (R (R Z5248 u36 36) u84 84) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2542 49),Z6126,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3321,(R Z6708 u122 122),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3417,(R Z6744 u110 110),(R u1 Z15 1)⟩,⟨(R u79 Z748 79),(R (R Z4588 u36 36) u100 100),(R Z7387 u122 122),(R u79 Z748 79)⟩,⟨(R u102 Z1906 102),(R (R (R Z5276 u36 36) u84 84) u100 100),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2636 113),Z6160,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3661,(R Z6883 u122 122),(R (R Z270 u22 22) u38 38)⟩,⟨(R u86 Z1052 86),Z4838,(R Z7627 u110 110),(R u86 Z1052 86)⟩,⟨Z2105,Z5707,Z2105,Z2105⟩,⟨(R u127 Z2850 127),Z6430,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3823,(R Z7027 u110 110),(R u65 Z446 65)⟩,⟨Z1345,Z5001,Z7709,Z1345⟩,⟨Z2240,Z5849,Z2240,Z2240⟩,⟨Z3082,Z6542,Z3082,Z3082⟩⟩,⟨⟨Z605,Z4160,Z7132,Z605⟩,⟨(R u86 Z1540 86),(R (R Z5151 u36 36) u100 100),(R Z7822 u122 122),(R u86 Z1540 86)⟩,⟨(R Z2373 u38 38),Z6042,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3242 63),Z6646,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3467,Z6791,(R u1 Z89 1)⟩,⟨(R u15 Z765 15),Z4684,Z7448,(R u15 Z765 15)⟩,⟨(R (R u102 Z1974 102) u110 110),Z5453,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R (R (R Z2699 u84 84) u100 100) u114 114),Z6256,(R (R (R Z2699 u84 84) u100 100) u114 114),(R (R (R Z2699 u84 84) u100 100) u114 114)⟩⟩,⟨⟨(R u15 Z309 15),Z3699,Z6927,(R u15 Z309 15)⟩,⟨(R u24 Z1130 24),(R (R Z4867 u36 36) u100 100),(R Z7648 u110 110),(R u24 Z1130 24)⟩,⟨Z2135,Z5751,Z2135,Z2135⟩,⟨Z2906,Z6455,Z2906,Z2906⟩⟩,⟨⟨Z486,Z3868,(R Z7064 u110 110),Z486⟩,⟨Z1402,Z5040,(R Z7727 u110 110),Z1402⟩,⟨Z2269,Z5891,Z2269,Z2269⟩,⟨Z3117,Z6564,Z3117,Z3117⟩⟩,⟨⟨(R u15 Z634 15),(R Z4236 u84 84),Z7153,(R u15 Z634 15)⟩,⟨Z1606,Z5182,(R Z7843 u110 110),Z1606⟩,⟨Z2470,Z6071,Z2470,Z2470⟩,⟨(R u127 Z3262 127),(R Z6670 u122 122),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨Z141,Z3557,(R Z6825 u110 110),Z141⟩,⟨(R u49 (R u1 Z830 1) 49),Z4740,Z7570,(R u49 (R u1 Z830 1) 49)⟩,⟨Z2024,Z5503,Z2024,Z2024⟩,⟨(R u113 Z2744 113),Z6306,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u24 Z359 24),Z3741,Z6974,(R u24 Z359 24)⟩,⟨(R u24 Z1200 24),Z4903,Z7671,(R u24 Z1200 24)⟩,⟨Z2151,(R (R Z5775 u36 36) u100 100),Z2151,Z2151⟩,⟨(R u113 Z2955 113),(R Z6490 u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z525 15),Z3946,Z7098,(R u15 Z525 15)⟩,⟨Z1447,(R (R (R Z5063 u36 36) u84 84) u100 100),Z7756,Z1447⟩,⟨Z2295,Z5980,Z2295,Z2295⟩,⟨(R u127 Z3162 127),Z6596,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z684,Z4428,(R Z7171 u122 122),Z684⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5220 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2515 49),Z6095,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3294 127),(R Z6694 u110 110),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3616,(R Z6852 u110 110),(R u1 Z200 1)⟩,⟨(R Z969 u81 81),(R Z4772 u84 84),Z7603,(R Z969 u81 81)⟩,⟨(R u102 Z2059 102),Z5645,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u102 (R u86 Z2795 86) 102),Z6340,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩⟩,⟨⟨(R Z403 u88 88),Z3769,(R Z6991 u122 122),(R Z403 u88 88)⟩,⟨(R u90 Z1271 90),(R (R (R Z4927 u36 36) u84 84) u100 100),(R Z7687 u122 122),(R u90 Z1271 90)⟩,⟨Z2189,Z5822,Z2189,Z2189⟩,⟨(R u63 Z3024 63),(R Z6520 u110 110),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z577,Z4052,(R Z7114 u110 110),Z577⟩,⟨Z1499,Z5127,Z7788,Z1499⟩,⟨(R Z2344 u110 110),(R Z6014 u110 110),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3195,Z6620,Z3195,Z3195⟩⟩,⟨⟨(R Z722 u110 110),Z4512,Z7348,(R Z722 u110 110)⟩,⟨Z1808,(R Z5256 u84 84),Z1808,Z1808⟩,⟨(R u49 Z2547 49),Z6132,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3325,Z6713,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3433,Z6767,(R u65 Z27 65)⟩,⟨(R u79 Z752 79),Z4636,(R Z7391 u122 122),(R u79 Z752 79)⟩,⟨(R u102 Z1953 102),(R Z5297 u84 84),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2665,(R Z6166 u122 122),Z2665,Z2665⟩⟩,⟨⟨(R u86 Z276 86),Z3668,Z6890,(R u86 Z276 86)⟩,⟨(R Z1075 u81 81),(R (R Z4849 u36 36) u100 100),(R Z7631 u122 122),(R Z1075 u81 81)⟩,⟨Z2112,(R (R Z5713 u36 36) u100 100),Z2112,Z2112⟩,⟨Z2860,(R Z6436 u110 110),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z452 65),Z3843,(R (R Z7033 u110 110) u122 122),(R u65 Z452 65)⟩,⟨Z1375,Z5009,(R Z7714 u110 110),Z1375⟩,⟨Z2245,Z5855,Z2245,Z2245⟩,⟨Z3091,Z6547,Z3091,Z3091⟩⟩,⟨⟨Z609,Z4176,(R Z7136 u122 122),Z609⟩,⟨(R u90 (R u86 Z1544 86) 90),(R (R Z5155 u36 36) u100 100),(R Z7826 u122 122),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6054,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3250 127),(R Z6652 u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3505,Z6811,(R u1 Z103 1)⟩,⟨(R u79 Z785 79),Z4700,(R Z7464 u110 110),(R u79 Z785 79)⟩,⟨Z1978,Z5460,Z1978,Z1978⟩,⟨(R u49 Z2706 49),Z6272,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3706,(R Z6931 u122 122),(R u79 Z328 79)⟩,⟨Z1168,Z4884,(R Z7656 u110 110),Z1168⟩,⟨Z2139,(R (R Z5763 u36 36) u100 100),Z2139,Z2139⟩,⟨(R Z2910 u88 88),Z6468,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z492,Z3876,Z7069,Z492⟩,⟨Z1412,Z5046,(R Z7731 u122 122),Z1412⟩,⟨Z2275,Z5922,Z2275,Z2275⟩,⟨(R Z3121 u122 122),Z6570,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u79 Z648 79),Z4320,(R Z7157 u122 122),(R u79 Z648 79)⟩,⟨(R Z1654 u88 88),Z5186,(R Z7848 u122 122),(R Z1654 u88 88)⟩,⟨Z2478,Z6078,Z2478,Z2478⟩,⟨(R u63 Z3266 63),(R Z6675 u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3572,Z6829,(R Z163 u36 36)⟩,⟨Z934,Z4748,Z7578,Z934⟩,⟨Z2029,(R (R Z5598 u36 36) u100 100),Z2029,Z2029⟩,⟨Z2755,Z6312,Z2755,Z2755⟩⟩,⟨⟨(R u24 Z369 24),Z3746,(R Z6978 u110 110),(R u24 Z369 24)⟩,⟨(R u24 (R Z1204 u22 22) 24),(R (R Z4911 u36 36) u100 100),Z7675,(R u24 (R Z1204 u22 22) 24)⟩,⟨Z2155,(R (R Z5779 u36 36) u100 100),Z2155,Z2155⟩,⟨Z2966,Z6495,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z544 79),Z3976,Z7102,(R u79 Z544 79)⟩,⟨Z1470,(R Z5070 u84 84),Z7761,Z1470⟩,⟨Z2304,Z5991,Z2304,Z2304⟩,⟨(R u127 Z3166 127),Z6604,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z690,Z4448,Z7330,Z690⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z5237 u36 36) u84 84) u100 100),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2524 49),(R Z6100 u122 122),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3298 127),(R (R Z6698 u110 110) u122 122),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3632,Z6864,(R u1 Z213 1)⟩,⟨Z978,(R Z4780 u84 84),Z7612,Z978⟩,⟨(R u102 Z2070 102),Z5656,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u63 Z2815 63),(R Z6346 u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z408 1),Z3793,Z7010,(R u1 Z408 1)⟩,⟨(R u90 Z1317 90),(R Z4934 u84 84),Z7691,(R u90 Z1317 90)⟩,⟨Z2204,Z5827,Z2204,Z2204⟩,⟨(R u127 Z3045 127),Z6526,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z585,Z4080,Z7118,Z585⟩,⟨Z1510,Z5135,Z7803,Z1510⟩,⟨Z2351,Z6020,Z2351,Z2351⟩,⟨Z3200,(R Z6626 u122 122),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z730 15),Z4544,Z7357,(R u15 Z730 15)⟩,⟨(R Z1814 u100 100),(R Z5261 u84 84),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2596 49),Z6140,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3352,Z6726,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3373,Z6732,(R u1 Z4 1)⟩,⟨(R u15 Z741 15),(R (R Z4571 u36 36) u100 100),Z7372,(R u15 Z741 15)⟩,⟨(R Z1892 u38 38),(R (R (R Z5269 u36 36) u84 84) u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2622 113),Z6150,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3641,(R Z6873 u122 122),(R u65 Z237 65)⟩,⟨(R u24 Z989 24),(R (R Z4803 u36 36) u100 100),(R Z7617 u122 122),(R u24 Z989 24)⟩,⟨Z2083,(R (R Z5668 u36 36) u100 100),Z2083,Z2083⟩,⟨(R u127 Z2834 127),Z6411,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z423 1),Z3808,(R Z7015 u122 122),(R u1 Z423 1)⟩,⟨(R u90 Z1326 90),Z4980,(R Z7696 u122 122),(R u90 Z1326 90)⟩,⟨Z2218,Z5839,Z2218,Z2218⟩,⟨(R u127 Z3057 127),(R Z6532 u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z593,Z4104,(R Z7124 u110 110),Z593⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5141,Z7809,(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2360,(R Z6028 u122 122),Z2360,Z2360⟩,⟨(R Z3227 u110 110),Z6635,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3452,Z6776,(R u1 Z36 1)⟩,⟨Z758,Z4656,Z7426,Z758⟩,⟨(R u102 Z1962 102),(R Z5310 u84 84),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R Z2672 u36 36),Z6244,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u86 Z287 86),Z3689,Z6896,(R u86 Z287 86)⟩,⟨(R u86 Z1111 86),(R (R Z4860 u36 36) u100 100),Z7638,(R u86 Z1111 86)⟩,⟨Z2121,Z5735,Z2121,Z2121⟩,⟨(R u24 Z2875 24),Z6442,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z472,Z3854,Z7056,Z472⟩,⟨Z1390,(R (R Z5016 u36 36) u100 100),(R Z7719 u110 110),Z1390⟩,⟨Z2254,Z5865,Z2254,Z2254⟩,⟨Z3097,(R Z6555 u110 110),Z3097,Z3097⟩⟩,⟨⟨Z614,(R Z4209 u84 84),Z7146,Z614⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5170,(R Z7831 u122 122),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6062,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3255 127),(R Z6659 u110 110),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3525,Z6816,(R u65 Z118 65)⟩,⟨(R u79 Z790 79),Z4720,Z7472,(R u79 Z790 79)⟩,⟨Z1996,(R (R Z5469 u36 36) u100 100),Z1996,Z1996⟩,⟨Z2724,Z6286,Z2724,Z2724⟩⟩,⟨⟨(R u79 Z341 79),Z3724,(R Z6967 u110 110),(R u79 Z341 79)⟩,⟨(R u24 Z1187 24),Z4895,Z7662,(R u24 Z1187 24)⟩,⟨Z2144,(R (R Z5768 u36 36) u100 100),Z2144,Z2144⟩,⟨(R u49 Z2920 49),(R Z6478 u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z507 u66 66),Z3882,Z7075,(R Z507 u66 66)⟩,⟨(R u90 Z1424 90),Z5052,Z7746,(R u90 Z1424 90)⟩,⟨Z2287,Z5956,Z2287,Z2287⟩,⟨(R u63 Z3128 63),Z6584,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4344,(R Z7163 u110 110),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5192,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2503 u110 110),Z6084,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨(R u63 Z3271 63),Z6684,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z3591,Z6837,(R (R Z188 u66 66) u84 84)⟩,⟨Z960,(R (R Z4758 u36 36) u100 100),(R Z7587 u122 122),Z960⟩,⟨Z2050,Z5607,Z2050,Z2050⟩,⟨(R (R Z2778 u22 22) u38 38),Z6326,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z386,Z3759,Z6984,Z386⟩,⟨(R Z1259 u26 26),Z4918,Z7680,(R Z1259 u26 26)⟩,⟨Z2177,(R (R Z5785 u36 36) u100 100),Z2177,Z2177⟩,⟨(R Z2988 u26 26),Z6507,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z556 79),Z4020,Z7107,(R u79 Z556 79)⟩,⟨Z1491,(R (R Z5092 u36 36) u100 100),Z7766,Z1491⟩,⟨Z2321,Z5999,Z2321,Z2321⟩,⟨Z3184,Z6611,Z3184,Z3184⟩⟩,⟨⟨Z702,(R (R Z4476 u36 36) u100 100),Z7336,Z702⟩,⟨Z1782,(R Z5245 u84 84),Z1782,Z1782⟩,⟨(R u113 Z2535 113),Z6120,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3318,Z6704,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3380,Z6738,(R u1 Z8 1)⟩,⟨(R u79 Z745 79),(R (R Z4579 u36 36) u100 100),Z7378,(R u79 Z745 79)⟩,⟨Z1897,(R (R (R Z5273 u36 36) u84 84) u100 100),Z1897,Z1897⟩,⟨(R u113 Z2633 113),(R Z6155 u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z247,Z3647,(R (R Z6880 u110 110) u122 122),Z247⟩,⟨(R Z1046 u22 22),Z4812,Z7624,(R Z1046 u22 22)⟩,⟨Z2095,Z5701,Z2095,Z2095⟩,⟨(R u127 Z2846 127),Z6422,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3814,(R Z7023 u110 110),(R u65 Z437 65)⟩,⟨Z1341,Z4989,Z7706,Z1341⟩,⟨Z2236,Z5845,Z2236,Z2236⟩,⟨Z3071,Z6538,Z3071,Z3071⟩⟩,⟨⟨Z601,Z4140,Z7129,Z601⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5146,(R Z7813 u110 110),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R Z2369 u38 38),Z6038,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3235 63),(R Z6640 u110 110),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3460,Z6781,(R u1 Z42 1)⟩,⟨(R u15 Z762 15),Z4672,Z7432,(R u15 Z762 15)⟩,⟨(R (R u102 Z1971 102) u110 110),Z5443,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R (R Z2695 u84 84) u114 114),Z6252,(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩⟩,⟨⟨Z300,Z3694,(R Z6900 u122 122),Z300⟩,⟨(R u86 (R u82 Z1121 82) 86),(R (R Z4864 u36 36) u100 100),(R Z7642 u122 122),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2131,Z5748,Z2131,Z2131⟩,⟨Z2891,(R Z6448 u122 122),Z2891,Z2891⟩⟩,⟨⟨(R Z483 u26 26),Z3863,Z7061,(R Z483 u26 26)⟩,⟨Z1399,(R (R Z5020 u36 36) u100 100),Z7724,Z1399⟩,⟨(R Z2263 u36 36),Z5872,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3114,Z6560,Z3114,Z3114⟩⟩,⟨⟨Z618,(R (R (R Z4216 u36 36) u84 84) u100 100),Z7150,Z618⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5177,(R Z7837 u110 110),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2466,Z6067,Z2466,Z2466⟩,⟨(R u127 Z3259 127),Z6666,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3551,Z6821,(R u65 Z129 65)⟩,⟨(R u79 Z794 79),Z4733,(R (R Z7485 u110 110) u122 122),(R u79 Z794 79)⟩,⟨Z2004,Z5491,Z2004,Z2004⟩,⟨(R u113 Z2738 113),(R Z6291 u122 122),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z353,Z3733,Z6971,Z353⟩,⟨(R u24 Z1191 24),Z4900,Z7667,(R u24 Z1191 24)⟩,⟨Z2148,(R (R Z5772 u36 36) u100 100),Z2148,Z2148⟩,⟨(R u49 Z2932 49),Z6484,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z518 15),Z3886,(R Z7081 u122 122),(R u15 Z518 15)⟩,⟨(R u90 Z1436 90),(R Z5060 u84 84),(R Z7753 u122 122),(R u90 Z1436 90)⟩,⟨(R Z2292 u100 100),Z5968,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨(R u127 Z3152 127),Z6592,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z677,Z4360,(R Z7168 u110 110),Z677⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5212 u36 36) u84 84) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2510 49),Z6091,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3291 127),(R Z6690 u110 110),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u84 84) u100 100),Z3604,Z6845,(R (R (R Z193 u66 66) u84 84) u100 100)⟩,⟨(R (R Z965 u81 81) u84 84),Z4767,Z7594,(R (R Z965 u81 81) u84 84)⟩,⟨(R Z2054 u38 38),(R (R Z5615 u36 36) u100 100),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u102 (R u86 Z2789 86) 102),(R Z6335 u110 110),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩⟩,⟨⟨(R Z400 u88 88),Z3763,(R Z6988 u110 110),(R Z400 u88 88)⟩,⟨(R u90 Z1265 90),(R Z4924 u84 84),(R (R Z7684 u110 110) u122 122),(R u90 Z1265 90)⟩,⟨(R Z2186 u122 122),Z5817,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3018,Z6514,Z3018,Z3018⟩⟩,⟨⟨Z567,Z4036,Z7111,Z567⟩,⟨Z1495,Z5116,Z7777,Z1495⟩,⟨Z2341,Z6004,Z2341,Z2341⟩,⟨Z3191,(R Z6616 u110 110),Z3191,Z3191⟩⟩,⟨⟨(R Z719 u110 110),Z4500,Z7341,(R Z719 u110 110)⟩,⟨(R Z1788 u36 36),(R Z5251 u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2543 49),Z6128,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3322,(R Z6710 u122 122),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3418,Z6746,(R u1 Z18 1)⟩,⟨(R u79 Z749 79),Z4624,(R Z7388 u110 110),(R u79 Z749 79)⟩,⟨Z1911,(R Z5293 u84 84),Z1911,Z1911⟩,⟨Z2645,Z6162,Z2645,Z2645⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3663,Z6885,(R (R Z271 u22 22) u38 38)⟩,⟨(R u86 Z1053 86),(R (R Z4839 u36 36) u100 100),(R Z7628 u110 110),(R u86 Z1053 86)⟩,⟨Z2107,(R (R Z5710 u36 36) u100 100),Z2107,Z2107⟩,⟨(R u127 Z2852 127),Z6432,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3829,Z7028,(R u65 Z447 65)⟩,⟨Z1364,(R (R Z5002 u36 36) u100 100),Z7710,Z1364⟩,⟨Z2241,Z5851,Z2241,Z2241⟩,⟨Z3085,Z6543,Z3085,Z3085⟩⟩,⟨⟨Z606,Z4164,(R Z7133 u110 110),Z606⟩,⟨(R u86 Z1541 86),(R (R Z5152 u36 36) u100 100),(R Z7823 u110 110),(R u86 Z1541 86)⟩,⟨(R Z2374 u38 38),Z6043,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u63 Z3247 63),Z6647,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3498,(R Z6792 u122 122),(R u1 Z91 1)⟩,⟨(R u15 Z766 15),Z4688,(R Z7449 u110 110),(R u15 Z766 15)⟩,⟨(R (R u102 Z1975 102) u110 110),(R (R Z5454 u36 36) u100 100),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2700,Z6260,Z2700,Z2700⟩⟩,⟨⟨(R u15 Z315 15),Z3701,(R Z6928 u110 110),(R u15 Z315 15)⟩,⟨(R u24 Z1132 24),Z4877,(R Z7651 u122 122),(R u24 Z1132 24)⟩,⟨Z2136,Z5752,Z2136,Z2136⟩,⟨(R Z2907 u88 88),Z6456,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u90 Z488 90),Z3873,Z7065,(R u90 Z488 90)⟩,⟨Z1403,Z5041,(R Z7728 u110 110),Z1403⟩,⟨Z2271,Z5914,Z2271,Z2271⟩,⟨(R Z3118 u122 122),(R Z6566 u122 122),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4240 u84 84),(R Z7154 u110 110),(R u79 Z645 79)⟩,⟨(R u24 Z1617 24),Z5183,(R (R Z7845 u110 110) u122 122),(R u24 Z1617 24)⟩,⟨Z2475,Z6074,Z2475,Z2475⟩,⟨(R u127 Z3263 127),(R Z6671 u122 122),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨Z146,Z3559,Z6826,Z146⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4741 u36 36) u100 100),(R Z7574 u110 110),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2025,Z5506,Z2025,Z2025⟩,⟨(R u113 Z2745 113),Z6308,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z364,Z3742,Z6975,Z364⟩,⟨(R u24 Z1201 24),(R Z4904 u84 84),(R Z7672 u122 122),(R u24 Z1201 24)⟩,⟨Z2152,(R (R Z5776 u36 36) u100 100),Z2152,Z2152⟩,⟨(R u113 Z2956 113),(R Z6491 u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3954,Z7099,(R u15 Z531 15)⟩,⟨Z1452,(R Z5066 u84 84),(R Z7758 u122 122),Z1452⟩,⟨Z2300,Z5982,Z2300,Z2300⟩,⟨(R u127 Z3163 127),(R Z6599 u122 122),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z686,(R (R Z4432 u36 36) u100 100),(R Z7172 u122 122),Z686⟩,⟨Z1712,(R Z5221 u84 84),Z1712,Z1712⟩,⟨(R u49 Z2518 49),Z6096,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3295 127),(R Z6695 u110 110),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3618,Z6858,(R u1 Z201 1)⟩,⟨(R u24 Z975 24),(R Z4773 u84 84),(R Z7604 u122 122),(R u24 Z975 24)⟩,⟨(R u102 Z2060 102),Z5652,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u102 (R u86 Z2799 86) 102),Z6342,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R Z404 u88 88),Z3771,Z6995,(R Z404 u88 88)⟩,⟨Z1277,(R Z4929 u84 84),Z7688,Z1277⟩,⟨Z2191,Z5823,Z2191,Z2191⟩,⟨(R u63 Z3025 63),Z6522,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z579,Z4064,Z7115,Z579⟩,⟨Z1500,(R (R Z5128 u36 36) u100 100),(R (R Z7793 u110 110) u122 122),Z1500⟩,⟨(R Z2345 u110 110),(R Z6015 u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3196,Z6622,Z3196,Z3196⟩⟩,⟨⟨(R Z723 u110 110),(R (R Z4513 u36 36) u100 100),(R Z7349 u110 110),(R Z723 u110 110)⟩,⟨Z1809,(R Z5257 u84 84),Z1809,Z1809⟩,⟨(R u49 Z2549 49),Z6136,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3326,Z6719,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3434,Z6768,(R u65 Z28 65)⟩,⟨(R u79 Z753 79),Z4640,(R (R Z7394 u110 110) u122 122),(R u79 Z753 79)⟩,⟨(R u102 Z1954 102),(R Z5299 u84 84),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R Z2668 u36 36),(R Z6167 u122 122),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u102 Z277 102),Z3670,Z6891,(R u102 Z277 102)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z4852,(R Z7632 u122 122),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2113,(R (R Z5714 u36 36) u100 100),Z2113,Z2113⟩,⟨Z2862,Z6437,Z2862,Z2862⟩⟩,⟨⟨Z455,Z3845,Z7034,Z455⟩,⟨Z1376,Z5010,Z7715,Z1376⟩,⟨Z2246,Z5856,Z2246,Z2246⟩,⟨Z3092,Z6548,Z3092,Z3092⟩⟩,⟨⟨Z610,Z4184,Z7137,Z610⟩,⟨(R u90 Z1545 90),(R (R Z5156 u36 36) u100 100),(R Z7827 u110 110),(R u90 Z1545 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6056,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3251 127),Z6654,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3517,Z6812,(R u1 Z104 1)⟩,⟨(R u79 Z786 79),Z4704,Z7466,(R u79 Z786 79)⟩,⟨Z1983,Z5462,Z1983,Z1983⟩,⟨(R u49 Z2707 49),Z6276,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3716,Z6934,(R u79 Z331 79)⟩,⟨(R Z1176 u88 88),Z4889,Z7658,(R Z1176 u88 88)⟩,⟨Z2140,(R (R Z5764 u36 36) u100 100),Z2140,Z2140⟩,⟨(R Z2911 u88 88),Z6470,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u90 Z497 90),Z3878,Z7070,(R u90 Z497 90)⟩,⟨Z1413,Z5047,(R Z7732 u122 122),Z1413⟩,⟨Z2278,Z5930,Z2278,Z2278⟩,⟨Z3122,Z6572,Z3122,Z3122⟩⟩,⟨⟨(R u79 Z656 79),Z4324,Z7158,(R u79 Z656 79)⟩,⟨Z1655,Z5187,(R Z7849 u110 110),Z1655⟩,⟨Z2479,Z6079,Z2479,Z2479⟩,⟨(R u63 Z3267 63),(R Z6676 u110 110),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3575,Z6832,(R Z164 u36 36)⟩,⟨Z935,Z4749,Z7581,Z935⟩,⟨Z2030,Z5602,Z2030,Z2030⟩,⟨(R Z2774 u38 38),Z6314,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u24 Z370 24),Z3747,Z6979,(R u24 Z370 24)⟩,⟨(R u24 (R Z1205 u22 22) 24),Z4913,Z7676,(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2156,(R (R Z5781 u36 36) u100 100),Z2156,Z2156⟩,⟨Z2976,Z6496,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z545 79),Z3980,(R Z7103 u110 110),(R u79 Z545 79)⟩,⟨Z1471,(R Z5071 u84 84),(R Z7762 u122 122),Z1471⟩,⟨Z2312,Z5992,Z2312,Z2312⟩,⟨Z3175,Z6606,Z3175,Z3175⟩⟩,⟨⟨Z691,Z4452,(R Z7331 u122 122),Z691⟩,⟨(R Z1736 u36 36),(R Z5239 u84 84),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2530 113),Z6106,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3299 127),(R (R Z6699 u110 110) u122 122),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3633,Z6866,(R u65 Z221 65)⟩,⟨Z979,(R Z4781 u84 84),Z7613,Z979⟩,⟨(R u102 Z2071 102),Z5659,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u63 Z2820 63),(R Z6347 u122 122),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z411 1),Z3794,Z7011,(R u1 Z411 1)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R Z4935 u84 84),Z7692,(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2210,Z5828,Z2210,Z2210⟩,⟨(R u127 Z3049 127),Z6527,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z587,(R (R Z4084 u36 36) u100 100),Z7119,Z587⟩,⟨Z1516,Z5136,(R Z7804 u110 110),Z1516⟩,⟨Z2352,Z6022,Z2352,Z2352⟩,⟨Z3201,(R Z6627 u122 122),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z731 15),Z4548,(R Z7358 u110 110),(R u15 Z731 15)⟩,⟨(R Z1815 u100 100),(R Z5264 u84 84),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2597 49),Z6143,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3353,(R Z6727 u110 110),Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3375,Z6735,(R u1 Z5 1)⟩,⟨(R u79 Z742 79),(R (R Z4572 u36 36) u100 100),(R Z7373 u110 110),(R u79 Z742 79)⟩,⟨(R Z1893 u38 38),(R (R (R Z5270 u36 36) u84 84) u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2623 113),Z6151,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3642,Z6876,(R u65 Z238 65)⟩,⟨Z990,Z4806,Z7620,Z990⟩,⟨Z2084,(R (R Z5669 u36 36) u100 100),Z2084,Z2084⟩,⟨(R u127 Z2837 127),Z6412,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z424 1),Z3810,Z7017,(R u1 Z424 1)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z4981 u36 36) u100 100),Z7700,(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2219,Z5841,Z2219,Z2219⟩,⟨(R u127 Z3061 127),Z6534,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z595,Z4108,Z7125,Z595⟩,⟨(R u90 Z1533 90),Z5143,Z7810,(R u90 Z1533 90)⟩,⟨Z2361,Z6030,Z2361,Z2361⟩,⟨(R (R Z3228 u110 110) u122 122),Z6636,(R (R Z3228 u110 110) u122 122),(R (R Z3228 u110 110) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3454,Z6777,(R u1 Z37 1)⟩,⟨(R u15 Z759 15),Z4660,Z7427,(R u15 Z759 15)⟩,⟨(R u102 Z1963 102),(R Z5311 u84 84),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R Z2673 u36 36),Z6246,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u102 Z288 102),Z3690,(R Z6897 u110 110),(R u102 Z288 102)⟩,⟨(R u86 Z1112 86),(R (R Z4861 u36 36) u100 100),(R Z7639 u110 110),(R u86 Z1112 86)⟩,⟨Z2122,Z5737,Z2122,Z2122⟩,⟨(R u24 Z2878 24),Z6444,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R Z480 u26 26),Z3858,Z7057,(R Z480 u26 26)⟩,⟨Z1392,(R (R Z5017 u36 36) u100 100),Z7721,Z1392⟩,⟨Z2255,Z5867,Z2255,Z2255⟩,⟨Z3105,(R Z6556 u110 110),Z3105,Z3105⟩⟩,⟨⟨Z615,(R Z4211 u84 84),Z7147,Z615⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5173,(R Z7832 u122 122),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6063,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3256 127),(R Z6660 u110 110),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3545,(R Z6817 u122 122),(R u65 Z126 65)⟩,⟨(R u79 Z791 79),Z4724,(R Z7478 u122 122),(R u79 Z791 79)⟩,⟨Z2001,(R (R Z5470 u36 36) u100 100),Z2001,Z2001⟩,⟨(R u113 Z2727 113),Z6287,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3726,Z6968,(R u79 Z343 79)⟩,⟨(R u24 Z1188 24),Z4897,(R Z7663 u110 110),(R u24 Z1188 24)⟩,⟨Z2145,(R (R Z5769 u36 36) u100 100),Z2145,Z2145⟩,⟨(R u49 Z2921 49),(R Z6479 u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z512,Z3883,(R Z7078 u110 110),Z512⟩,⟨Z1430,Z5053,(R Z7747 u122 122),Z1430⟩,⟨(R Z2289 u100 100),Z5958,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u63 Z3138 63),(R Z6587 u110 110),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z669,Z4348,Z7165,Z669⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5209 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2504 u110 110),(R Z6087 u110 110),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨(R u63 Z3272 63),(R Z6686 u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3595,(R Z6838 u122 122),(R (R Z189 u66 66) u100 100)⟩,⟨Z961,Z4763,Z7589,Z961⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5611 u36 36) u100 100),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6328,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨Z392,Z3760,Z6985,Z392⟩,⟨(R Z1260 u26 26),Z4919,(R Z7681 u122 122),(R Z1260 u26 26)⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z5786 u36 36) u100 100),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R Z2989 u26 26),Z6508,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z557 79),Z4024,Z7108,(R u79 Z557 79)⟩,⟨Z1492,Z5095,(R Z7767 u122 122),Z1492⟩,⟨Z2338,Z6000,Z2338,Z2338⟩,⟨Z3185,Z6612,Z3185,Z3185⟩⟩,⟨⟨Z708,Z4484,Z7338,Z708⟩,⟨Z1783,(R Z5246 u84 84),Z1783,Z1783⟩,⟨(R u113 Z2537 113),Z6122,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3319,(R Z6706 u122 122),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3412,Z6740,(R u1 Z9 1)⟩,⟨(R u79 Z746 79),(R (R Z4580 u36 36) u100 100),(R Z7379 u110 110),(R u79 Z746 79)⟩,⟨(R u102 Z1899 102),(R (R (R Z5274 u36 36) u84 84) u100 100),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2634 113),(R Z6156 u110 110),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3649,Z6881,(R Z268 u22 22)⟩,⟨(R Z1048 u22 22),Z4827,Z7625,(R Z1048 u22 22)⟩,⟨Z2096,Z5704,Z2096,Z2096⟩,⟨(R u127 Z2847 127),Z6423,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3816,Z7024,(R u65 Z440 65)⟩,⟨Z1343,Z4990,Z7707,Z1343⟩,⟨Z2237,Z5846,Z2237,Z2237⟩,⟨Z3073,Z6539,Z3073,Z3073⟩⟩,⟨⟨Z602,Z4144,Z7130,Z602⟩,⟨(R u90 Z1538 90),Z5147,(R (R Z7814 u110 110) u122 122),(R u90 Z1538 90)⟩,⟨(R Z2370 u38 38),Z6039,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3238 63),Z6642,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3463,Z6783,(R u1 Z44 1)⟩,⟨(R u15 Z763 15),Z4676,(R Z7433 u122 122),(R u15 Z763 15)⟩,⟨(R (R u102 Z1972 102) u110 110),Z5447,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R (R (R Z2696 u84 84) u100 100) u114 114),Z6254,(R (R (R Z2696 u84 84) u100 100) u114 114),(R (R (R Z2696 u84 84) u100 100) u114 114)⟩⟩,⟨⟨(R u15 Z305 15),Z3696,Z6920,(R u15 Z305 15)⟩,⟨(R (R u86 Z1126 86) u88 88),(R (R Z4865 u36 36) u100 100),Z7646,(R (R u86 Z1126 86) u88 88)⟩,⟨Z2133,Z5749,Z2133,Z2133⟩,⟨Z2897,Z6450,Z2897,Z2897⟩⟩,⟨⟨(R Z484 u26 26),Z3864,Z7062,(R Z484 u26 26)⟩,⟨Z1400,Z5032,Z7725,Z1400⟩,⟨(R Z2264 u36 36),Z5882,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3115,Z6562,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z621 15),(R Z4225 u84 84),(R Z7151 u122 122),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5178,(R (R Z7839 u110 110) u122 122),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2467,Z6068,Z2467,Z2467⟩,⟨(R u127 Z3260 127),Z6667,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3553,Z6822,(R u65 Z130 65)⟩,⟨Z810,(R Z4734 u84 84),Z7486,Z810⟩,⟨Z2006,Z5499,Z2006,Z2006⟩,⟨(R u113 Z2739 113),(R Z6292 u122 122),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z354,Z3735,Z6972,Z354⟩,⟨(R u24 Z1192 24),Z4901,Z7668,(R u24 Z1192 24)⟩,⟨Z2149,(R (R Z5773 u36 36) u100 100),Z2149,Z2149⟩,⟨(R u113 Z2952 113),Z6486,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z519 15),Z3914,Z7096,(R u15 Z519 15)⟩,⟨Z1439,(R Z5061 u84 84),Z7754,Z1439⟩,⟨(R Z2293 u100 100),Z5970,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨(R u127 Z3153 127),Z6594,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z678,Z4364,(R (R Z7169 u110 110) u122 122),Z678⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5215 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2511 49),Z6092,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3292 127),(R Z6691 u110 110),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z194,Z3613,Z6846,Z194⟩,⟨(R (R Z966 u81 81) u84 84),(R Z4769 u84 84),Z7595,(R (R Z966 u81 81) u84 84)⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R Z5616 u36 36) u100 100),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u102 Z2793 102),(R Z6336 u110 110),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z401,Z3764,Z6989,Z401⟩,⟨(R u90 Z1267 90),(R Z4925 u84 84),Z7685,(R u90 Z1267 90)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5818,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u63 Z3019 63),(R Z6518 u110 110),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z568,Z4040,Z7112,Z568⟩,⟨Z1496,(R (R Z5117 u36 36) u100 100),(R Z7783 u110 110),Z1496⟩,⟨(R Z2342 u110 110),Z6008,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3192,Z6618,Z3192,Z3192⟩⟩,⟨⟨(R Z720 u110 110),Z4504,Z7343,(R Z720 u110 110)⟩,⟨(R Z1789 u36 36),(R Z5253 u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2544 49),Z6130,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3323,(R Z6711 u122 122),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3420,(R Z6747 u122 122),(R u65 Z24 65)⟩,⟨(R u79 Z750 79),Z4628,Z7389,(R u79 Z750 79)⟩,⟨Z1923,(R Z5294 u84 84),Z1923,Z1923⟩,⟨Z2647,Z6163,Z2647,Z2647⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3665,Z6888,(R (R Z272 u22 22) u38 38)⟩,⟨(R u86 Z1057 86),Z4846,(R (R Z7629 u110 110) u122 122),(R u86 Z1057 86)⟩,⟨Z2108,(R (R Z5711 u36 36) u100 100),Z2108,Z2108⟩,⟨Z2855,(R Z6434 u110 110),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z449 65),Z3830,(R Z7031 u110 110),(R u65 Z449 65)⟩,⟨Z1366,Z5007,(R Z7711 u122 122),Z1366⟩,⟨Z2242,Z5852,Z2242,Z2242⟩,⟨Z3086,Z6544,Z3086,Z3086⟩⟩,⟨⟨Z607,Z4168,Z7134,Z607⟩,⟨Z1542,(R (R Z5153 u36 36) u100 100),Z7824,Z1542⟩,⟨Z2401,Z6044,Z2401,Z2401⟩,⟨(R u127 Z3248 127),Z6648,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3500,Z6807,(R u1 Z92 1)⟩,⟨(R u15 Z767 15),Z4692,(R Z7452 u122 122),(R u15 Z767 15)⟩,⟨(R (R u102 Z1976 102) u110 110),Z5457,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u49 Z2701 49),Z6264,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3703,Z6929,(R u15 Z318 15)⟩,⟨(R u24 Z1133 24),Z4880,Z7652,(R u24 Z1133 24)⟩,⟨Z2137,(R (R Z5761 u36 36) u100 100),Z2137,Z2137⟩,⟨(R Z2908 u88 88),Z6460,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z489,Z3874,Z7066,Z489⟩,⟨Z1404,Z5042,(R (R Z7729 u110 110) u122 122),Z1404⟩,⟨Z2272,Z5915,Z2272,Z2272⟩,⟨(R Z3119 u122 122),(R Z6567 u122 122),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4244 u84 84),Z7155,(R u79 Z646 79)⟩,⟨Z1629,Z5184,Z7846,Z1629⟩,⟨Z2476,Z6075,Z2476,Z2476⟩,⟨Z3264,(R Z6672 u122 122),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z158,Z3560,Z6827,Z158⟩,⟨Z917,Z4745,Z7576,Z917⟩,⟨Z2027,Z5507,Z2027,Z2027⟩,⟨Z2750,Z6310,Z2750,Z2750⟩⟩,⟨⟨(R u24 Z365 24),Z3743,Z6976,(R u24 Z365 24)⟩,⟨(R u24 Z1202 24),Z4909,Z7673,(R u24 Z1202 24)⟩,⟨Z2153,(R (R Z5777 u36 36) u100 100),Z2153,Z2153⟩,⟨(R u113 Z2958 113),(R Z6492 u122 122),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z539 79),Z3962,Z7100,(R u79 Z539 79)⟩,⟨Z1465,(R Z5068 u84 84),(R Z7759 u110 110),Z1465⟩,⟨Z2302,Z5986,Z2302,Z2302⟩,⟨(R u127 Z3164 127),(R Z6600 u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z688,Z4440,Z7324,Z688⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5235 u84 84),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2519 49),(R Z6098 u122 122),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3296 127),(R Z6696 u110 110),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3619,(R Z6859 u110 110),(R u1 Z206 1)⟩,⟨(R u24 Z976 24),(R (R (R Z4774 u36 36) u84 84) u100 100),Z7607,(R u24 Z976 24)⟩,⟨Z2065,(R (R Z5653 u36 36) u100 100),Z2065,Z2065⟩,⟨Z2806,Z6343,Z2806,Z2806⟩⟩,⟨⟨(R Z405 u88 88),Z3773,(R Z6997 u110 110),(R Z405 u88 88)⟩,⟨(R Z1287 u81 81),(R Z4932 u84 84),Z7689,(R Z1287 u81 81)⟩,⟨Z2197,Z5824,Z2197,Z2197⟩,⟨(R u63 Z3036 63),Z6524,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z580,Z4072,Z7116,Z580⟩,⟨Z1503,Z5131,Z7801,Z1503⟩,⟨Z2347,(R Z6016 u110 110),Z2347,Z2347⟩,⟨Z3197,Z6623,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4515 u36 36) u100 100),Z7350,(R u15 Z727 15)⟩,⟨(R Z1812 u100 100),(R (R (R Z5258 u36 36) u84 84) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2594,Z6138,Z2594,Z2594⟩,⟨Z3327,Z6720,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3437,Z6769,(R u65 Z30 65)⟩,⟨(R u79 Z754 79),Z4644,Z7416,(R u79 Z754 79)⟩,⟨(R u102 Z1956 102),(R Z5300 u84 84),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2669,(R Z6168 u122 122),Z2669,Z2669⟩⟩,⟨⟨(R u86 Z281 86),Z3680,Z6893,(R u86 Z281 86)⟩,⟨(R u86 (R u82 Z1108 82) 86),Z4855,Z7633,(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2115,(R (R Z5715 u36 36) u100 100),Z2115,Z2115⟩,⟨(R u24 Z2866 24),Z6438,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨Z459,Z3847,(R Z7035 u122 122),Z459⟩,⟨Z1382,Z5011,Z7716,Z1382⟩,⟨Z2248,Z5859,Z2248,Z2248⟩,⟨Z3094,Z6551,Z3094,Z3094⟩⟩,⟨⟨Z611,Z4188,Z7142,Z611⟩,⟨(R u86 Z1546 86),Z5166,(R Z7828 u110 110),(R u86 Z1546 86)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6058,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3252 127),Z6655,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3519,Z6813,(R u65 Z115 65)⟩,⟨(R u79 Z787 79),Z4708,(R Z7467 u122 122),(R u79 Z787 79)⟩,⟨Z1984,Z5463,Z1984,Z1984⟩,⟨(R u49 Z2712 49),(R Z6279 u110 110),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3718,Z6943,(R u79 Z334 79)⟩,⟨(R Z1177 u88 88),Z4890,(R Z7659 u122 122),(R Z1177 u88 88)⟩,⟨Z2141,(R (R Z5765 u36 36) u100 100),Z2141,Z2141⟩,⟨Z2912,Z6472,Z2912,Z2912⟩⟩,⟨⟨Z498,Z3879,Z7071,Z498⟩,⟨Z1414,Z5049,(R Z7737 u110 110),Z1414⟩,⟨Z2280,Z5942,Z2280,Z2280⟩,⟨(R Z3123 u122 122),Z6574,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u79 Z657 79),Z4328,(R Z7159 u110 110),(R u79 Z657 79)⟩,⟨(R Z1656 u88 88),Z5188,(R (R Z7850 u110 110) u122 122),(R Z1656 u88 88)⟩,⟨Z2498,Z6080,Z2498,Z2498⟩,⟨(R u63 Z3268 63),Z6680,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3578,Z6834,(R Z165 u36 36)⟩,⟨Z939,(R Z4751 u84 84),(R Z7584 u110 110),Z939⟩,⟨Z2038,Z5604,Z2038,Z2038⟩,⟨(R Z2775 u22 22),Z6316,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u24 Z372 24),Z3749,Z6980,(R u24 Z372 24)⟩,⟨(R u24 (R Z1206 u22 22) 24),Z4915,(R Z7677 u122 122),(R u24 (R Z1206 u22 22) 24)⟩,⟨Z2164,(R (R Z5782 u36 36) u100 100),Z2164,Z2164⟩,⟨Z2977,Z6500,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z550 79),Z3992,Z7104,(R u79 Z550 79)⟩,⟨Z1479,(R Z5072 u84 84),(R Z7763 u110 110),Z1479⟩,⟨Z2315,Z5994,Z2315,Z2315⟩,⟨Z3177,Z6607,Z3177,Z3177⟩⟩,⟨⟨Z693,Z4456,Z7332,Z693⟩,⟨(R Z1737 u38 38),(R Z5241 u84 84),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2531 113),Z6108,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3300 127),(R (R Z6700 u110 110) u122 122),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3635,Z6867,(R u65 Z225 65)⟩,⟨Z980,(R Z4782 u84 84),(R Z7614 u110 110),Z980⟩,⟨(R u102 Z2072 102),Z5660,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u63 Z2823 63),(R Z6348 u122 122),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u1 Z414 1),Z3795,(R Z7012 u110 110),(R u1 Z414 1)⟩,⟨(R u90 Z1320 90),(R Z4936 u84 84),(R Z7693 u110 110),(R u90 Z1320 90)⟩,⟨Z2212,Z5833,Z2212,Z2212⟩,⟨(R u127 Z3050 127),Z6528,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z588,Z4092,Z7120,Z588⟩,⟨(R (R Z1526 u22 22) u26 26),Z5137,Z7806,(R (R Z1526 u22 22) u26 26)⟩,⟨Z2354,Z6023,Z2354,Z2354⟩,⟨(R (R Z3224 u110 110) u122 122),(R Z6628 u122 122),(R (R Z3224 u110 110) u122 122),(R (R Z3224 u110 110) u122 122)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4560 u36 36) u100 100),(R Z7361 u122 122),(R u15 Z732 15)⟩,⟨Z1817,(R Z5265 u84 84),Z1817,Z1817⟩,⟨(R u49 Z2598 49),Z6144,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3357,Z6728,Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3376,Z6736,(R u1 Z6 1)⟩,⟨(R u79 Z743 79),(R (R Z4576 u36 36) u100 100),Z7375,(R u79 Z743 79)⟩,⟨(R Z1894 u38 38),(R (R (R Z5271 u36 36) u84 84) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2624 113),Z6152,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3644,(R Z6878 u110 110),(R u65 Z239 65)⟩,⟨Z1023,Z4809,Z7621,Z1023⟩,⟨Z2089,(R (R Z5671 u36 36) u100 100),Z2089,Z2089⟩,⟨(R u127 Z2840 127),Z6416,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3811,(R Z7018 u110 110),(R u1 Z426 1)⟩,⟨(R u90 (R u82 Z1331 82) 90),Z4987,(R Z7701 u110 110),(R u90 (R u82 Z1331 82) 90)⟩,⟨Z2224,Z5842,Z2224,Z2224⟩,⟨(R u127 Z3062 127),Z6535,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z599,Z4116,Z7126,Z599⟩,⟨(R u86 Z1534 86),Z5144,(R Z7811 u122 122),(R u86 Z1534 86)⟩,⟨Z2364,Z6031,Z2364,Z2364⟩,⟨(R (R Z3229 u110 110) u122 122),(R Z6638 u110 110),(R (R Z3229 u110 110) u122 122),(R (R Z3229 u110 110) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3456,(R Z6778 u122 122),(R u1 Z39 1)⟩,⟨(R u15 Z760 15),Z4664,Z7429,(R u15 Z760 15)⟩,⟨(R u102 Z1966 102),(R Z5312 u84 84),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2678,Z6248,Z2678,Z2678⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3691,Z6898,(R u102 (R u86 Z289 86) 102)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R (R Z4862 u36 36) u100 100),Z7640,(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2125,Z5746,Z2125,Z2125⟩,⟨Z2880,(R Z6446 u122 122),Z2880,Z2880⟩⟩,⟨⟨Z481,Z3860,Z7058,Z481⟩,⟨Z1393,(R (R Z5018 u36 36) u100 100),(R Z7722 u122 122),Z1393⟩,⟨Z2258,Z5869,Z2258,Z2258⟩,⟨Z3106,Z6558,Z3106,Z3106⟩⟩,⟨⟨Z616,(R Z4212 u84 84),(R Z7148 u110 110),Z616⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5174,(R Z7833 u110 110),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2454,Z6064,Z2454,Z2454⟩,⟨(R u127 Z3257 127),Z6663,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3546,Z6818,(R u65 Z127 65)⟩,⟨(R u79 Z792 79),Z4728,(R Z7483 u110 110),(R u79 Z792 79)⟩,⟨Z2002,(R (R Z5471 u36 36) u100 100),Z2002,Z2002⟩,⟨(R u113 Z2731 113),Z6288,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3727,Z6969,(R u79 Z344 79)⟩,⟨(R u24 Z1189 24),Z4898,Z7665,(R u24 Z1189 24)⟩,⟨Z2146,(R (R Z5770 u36 36) u100 100),Z2146,Z2146⟩,⟨(R u49 Z2926 49),(R Z6480 u110 110),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z513 15),Z3884,Z7079,(R u15 Z513 15)⟩,⟨(R u90 Z1432 90),Z5055,(R Z7750 u110 110),(R u90 Z1432 90)⟩,⟨(R Z2290 u100 100),Z5960,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R u63 Z3140 63),(R Z6588 u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z671,Z4352,(R Z7166 u122 122),Z671⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5210 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2505,(R Z6088 u110 110),Z2505,Z2505⟩,⟨(R u63 Z3273 63),(R Z6687 u122 122),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),Z3596,Z6840,(R (R (R Z190 u66 66) u84 84) u100 100)⟩,⟨Z962,Z4764,Z7592,Z962⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5613 u36 36) u100 100),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u102 Z2782 102),Z6330,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨Z394,Z3761,Z6986,Z394⟩,⟨(R u90 Z1262 90),Z4920,(R Z7682 u110 110),(R u90 Z1262 90)⟩,⟨(R Z2184 u110 110),(R (R Z5787 u36 36) u100 100),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R Z2990 u26 26),Z6510,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z562,Z4028,Z7109,Z562⟩,⟨Z1493,Z5099,(R Z7768 u122 122),Z1493⟩,⟨Z2339,Z6002,Z2339,Z2339⟩,⟨Z3188,(R Z6614 u110 110),Z3188,Z3188⟩⟩,⟨⟨Z714,Z4492,(R Z7339 u110 110),Z714⟩,⟨(R Z1786 u36 36),(R Z5247 u84 84),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6124,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3320,(R Z6707 u122 122),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3415,Z6741,(R u1 Z12 1)⟩,⟨(R u79 Z747 79),(R (R Z4584 u36 36) u100 100),Z7381,(R u79 Z747 79)⟩,⟨(R u102 Z1900 102),(R (R (R Z5275 u36 36) u84 84) u100 100),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2635 113),Z6158,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3651,(R Z6882 u122 122),(R Z269 u38 38)⟩,⟨(R u86 Z1051 86),(R (R Z4828 u36 36) u100 100),(R Z7626 u122 122),(R u86 Z1051 86)⟩,⟨Z2104,Z5706,Z2104,Z2104⟩,⟨(R u127 Z2849 127),Z6426,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3817,(R Z7026 u122 122),(R u65 Z441 65)⟩,⟨Z1344,Z4991,(R Z7708 u110 110),Z1344⟩,⟨Z2238,Z5848,Z2238,Z2238⟩,⟨Z3075,Z6540,Z3075,Z3075⟩⟩,⟨⟨Z604,(R (R Z4152 u36 36) u100 100),Z7131,Z604⟩,⟨(R u90 Z1539 90),(R (R Z5149 u36 36) u100 100),Z7821,(R u90 Z1539 90)⟩,⟨(R Z2372 u38 38),Z6040,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3241 63),Z6644,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨Z88,Z3465,Z6790,Z88⟩,⟨(R u15 Z764 15),Z4680,Z7441,(R u15 Z764 15)⟩,⟨(R u102 Z1973 102),Z5451,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R (R (R Z2697 u84 84) u100 100) u114 114),Z6255,(R (R (R Z2697 u84 84) u100 100) u114 114),(R (R (R Z2697 u84 84) u100 100) u114 114)⟩⟩,⟨⟨(R u15 Z308 15),Z3697,Z6924,(R u15 Z308 15)⟩,⟨Z1129,(R (R Z4866 u36 36) u100 100),Z7647,Z1129⟩,⟨Z2134,Z5750,Z2134,Z2134⟩,⟨Z2902,Z6454,Z2902,Z2902⟩⟩,⟨⟨(R Z485 u26 26),Z3866,Z7063,(R Z485 u26 26)⟩,⟨Z1401,Z5034,(R Z7726 u122 122),Z1401⟩,⟨(R Z2267 u36 36),Z5890,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3116,Z6563,Z3116,Z3116⟩⟩,⟨⟨(R u15 Z622 15),(R Z4227 u84 84),Z7152,(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5179,(R Z7841 u122 122),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2469,Z6070,Z2469,Z2469⟩,⟨(R u127 Z3261 127),Z6668,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z139,Z3555,Z6824,Z139⟩,⟨(R u49 (R u1 Z827 1) 49),Z4736,(R Z7487 u122 122),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2016,Z5502,Z2016,Z2016⟩,⟨(R u113 Z2743 113),Z6304,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u24 Z356 24),Z3737,Z6973,(R u24 Z356 24)⟩,⟨(R u24 Z1199 24),Z4902,(R Z7669 u110 110),(R u24 Z1199 24)⟩,⟨Z2150,(R (R Z5774 u36 36) u100 100),Z2150,Z2150⟩,⟨(R u113 Z2953 113),Z6487,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z3934 u36 36) u100 100),Z7097,(R u15 Z524 15)⟩,⟨(R Z1445 u84 84),(R Z5062 u84 84),(R Z7755 u110 110),(R Z1445 u84 84)⟩,⟨(R Z2294 u100 100),Z5978,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨(R u127 Z3154 127),Z6595,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z682,Z4424,Z7170,Z682⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5218 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2514 49),Z6094,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3293 127),(R Z6692 u110 110),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3615,(R Z6847 u122 122),(R u1 Z195 1)⟩,⟨(R (R Z967 u81 81) u84 84),(R Z4771 u84 84),(R Z7596 u122 122),(R (R Z967 u81 81) u84 84)⟩,⟨(R u102 Z2058 102),Z5642,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u86 Z2794 86),Z6338,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R Z402 u88 88),Z3765,Z6990,(R Z402 u88 88)⟩,⟨(R u90 Z1268 90),(R Z4926 u84 84),(R Z7686 u122 122),(R u90 Z1268 90)⟩,⟨(R (R Z2188 u110 110) u122 122),Z5819,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u63 Z3023 63),(R Z6519 u110 110),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z576,Z4044,Z7113,Z576⟩,⟨Z1497,Z5126,(R Z7786 u122 122),Z1497⟩,⟨(R Z2343 u110 110),Z6012,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3194,Z6619,Z3194,Z3194⟩⟩,⟨⟨(R Z721 u110 110),Z4508,Z7346,(R Z721 u110 110)⟩,⟨Z1791,(R Z5255 u84 84),Z1791,Z1791⟩,⟨(R u49 Z2546 49),Z6131,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3324,(R Z6712 u122 122),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3432,Z6766,(R u65 Z25 65)⟩,⟨(R u79 Z751 79),Z4632,Z7390,(R u79 Z751 79)⟩,⟨(R u102 Z1951 102),(R Z5295 u84 84),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2652,Z6164,Z2652,Z2652⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3666,Z6889,(R (R Z273 u22 22) u38 38)⟩,⟨(R u86 Z1058 86),Z4848,Z7630,(R u86 Z1058 86)⟩,⟨Z2110,(R (R Z5712 u36 36) u100 100),Z2110,Z2110⟩,⟨Z2859,(R Z6435 u110 110),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z450 65),Z3842,(R Z7032 u110 110),(R u65 Z450 65)⟩,⟨Z1369,Z5008,Z7713,Z1369⟩,⟨Z2243,Z5853,Z2243,Z2243⟩,⟨Z3087,Z6546,Z3087,Z3087⟩⟩,⟨⟨Z608,Z4172,Z7135,Z608⟩,⟨(R u90 (R u86 Z1543 86) 90),(R (R Z5154 u36 36) u100 100),Z7825,(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6052,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3249 127),(R Z6651 u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3501,Z6808,(R u1 Z100 1)⟩,⟨(R u15 Z768 15),Z4696,Z7463,(R u15 Z768 15)⟩,⟨Z1977,Z5458,Z1977,Z1977⟩,⟨(R u49 Z2705 49),Z6268,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3704,Z6930,(R u15 Z320 15)⟩,⟨Z1167,Z4881,Z7655,Z1167⟩,⟨Z2138,(R (R Z5762 u36 36) u100 100),Z2138,Z2138⟩,⟨(R Z2909 u88 88),Z6464,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u90 Z491 90),Z3875,(R Z7067 u122 122),(R u90 Z491 90)⟩,⟨Z1411,Z5043,Z7730,Z1411⟩,⟨Z2274,Z5918,Z2274,Z2274⟩,⟨(R Z3120 u122 122),(R Z6568 u122 122),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4252 u84 84),Z7156,(R u79 Z647 79)⟩,⟨(R Z1653 u88 88),Z5185,(R Z7847 u122 122),(R Z1653 u88 88)⟩,⟨Z2477,Z6076,Z2477,Z2477⟩,⟨(R u63 Z3265 63),(R Z6674 u110 110),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z162,Z3561,(R Z6828 u122 122),Z162⟩,⟨Z922,Z4747,(R Z7577 u122 122),Z922⟩,⟨Z2028,Z5587,Z2028,Z2028⟩,⟨Z2753,Z6311,Z2753,Z2753⟩⟩,⟨⟨Z366,Z3745,Z6977,Z366⟩,⟨(R u24 (R Z1203 u22 22) 24),Z4910,(R Z7674 u110 110),(R u24 (R Z1203 u22 22) 24)⟩,⟨Z2154,(R (R Z5778 u36 36) u100 100),Z2154,Z2154⟩,⟨(R Z2961 u122 122),Z6494,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u79 Z543 79),Z3966,Z7101,(R u79 Z543 79)⟩,⟨Z1469,(R Z5069 u84 84),Z7760,Z1469⟩,⟨Z2303,Z5990,Z2303,Z2303⟩,⟨(R u127 Z3165 127),Z6603,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z689,Z4444,(R Z7328 u110 110),Z689⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5236 u84 84),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2520 49),(R Z6099 u122 122),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3297 127),(R (R Z6697 u110 110) u122 122),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3620,Z6860,(R u1 Z207 1)⟩,⟨(R u24 Z977 24),(R Z4777 u84 84),(R Z7611 u122 122),(R u24 Z977 24)⟩,⟨Z2066,Z5655,Z2066,Z2066⟩,⟨(R u63 Z2814 63),Z6344,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z406,Z3774,(R Z7000 u122 122),Z406⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z4933 u84 84),Z7690,(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2198,Z5826,Z2198,Z2198⟩,⟨(R u63 Z3037 63),Z6525,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z581,Z4076,(R Z7117 u122 122),Z581⟩,⟨Z1504,Z5134,(R Z7802 u122 122),Z1504⟩,⟨Z2349,Z6018,Z2349,Z2349⟩,⟨Z3198,Z6624,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4516 u36 36) u100 100),Z7356,(R u15 Z728 15)⟩,⟨(R Z1813 u100 100),(R Z5260 u84 84),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2595 49),Z6139,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3351,Z6721,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3439,Z6774,(R u65 Z32 65)⟩,⟨(R u79 Z755 79),Z4648,Z7420,(R u79 Z755 79)⟩,⟨(R u102 Z1957 102),(R Z5307 u84 84),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2670 u36 36),Z6234,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u102 Z282 102),Z3686,Z6894,(R u102 Z282 102)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z4857,Z7636,(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2116,(R (R Z5716 u36 36) u100 100),Z2116,Z2116⟩,⟨Z2871,Z6440,Z2871,Z2871⟩⟩,⟨⟨Z460,Z3848,(R Z7036 u122 122),Z460⟩,⟨Z1388,(R (R Z5014 u36 36) u100 100),(R Z7717 u122 122),Z1388⟩,⟨Z2249,Z5863,Z2249,Z2249⟩,⟨Z3095,Z6552,Z3095,Z3095⟩⟩,⟨⟨Z612,(R Z4196 u84 84),Z7143,Z612⟩,⟨Z1553,Z5167,(R (R Z7829 u110 110) u122 122),Z1553⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6059,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3253 127),Z6656,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3521,(R Z6814 u110 110),(R u65 Z116 65)⟩,⟨(R u79 Z788 79),Z4712,Z7469,(R u79 Z788 79)⟩,⟨Z1989,(R (R Z5465 u36 36) u100 100),Z1989,Z1989⟩,⟨(R u49 Z2717 49),(R Z6280 u110 110),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3719,Z6944,(R u79 Z335 79)⟩,⟨(R Z1179 u88 88),Z4892,Z7660,(R Z1179 u88 88)⟩,⟨Z2142,(R (R Z5766 u36 36) u100 100),Z2142,Z2142⟩,⟨(R u49 Z2914 49),Z6474,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u90 Z501 90),Z3880,Z7072,(R u90 Z501 90)⟩,⟨(R u90 Z1421 90),Z5050,(R Z7740 u122 122),(R u90 Z1421 90)⟩,⟨Z2281,Z5954,Z2281,Z2281⟩,⟨Z3124,Z6576,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4332 u36 36) u100 100),Z7160,(R u79 Z658 79)⟩,⟨(R Z1657 u88 88),Z5189,(R (R Z7851 u110 110) u122 122),(R Z1657 u88 88)⟩,⟨(R Z2501 u110 110),Z6082,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨(R u63 Z3269 63),Z6682,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3579,(R Z6835 u110 110),(R Z167 u36 36)⟩,⟨Z940,Z4756,Z7585,Z940⟩,⟨Z2039,Z5605,Z2039,Z2039⟩,⟨(R (R Z2776 u22 22) u38 38),Z6322,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨Z380,Z3756,(R Z6981 u122 122),Z380⟩,⟨(R u24 (R Z1208 u22 22) 24),Z4916,(R Z7678 u110 110),(R u24 (R Z1208 u22 22) 24)⟩,⟨Z2166,(R (R Z5783 u36 36) u100 100),Z2166,Z2166⟩,⟨Z2986,Z6503,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z551 79),Z4000,Z7105,(R u79 Z551 79)⟩,⟨Z1482,Z5090,(R Z7764 u110 110),Z1482⟩,⟨Z2318,Z5996,Z2318,Z2318⟩,⟨Z3182,Z6608,Z3182,Z3182⟩⟩,⟨⟨Z694,Z4464,Z7333,Z694⟩,⟨(R (R (R Z1762 u66 66) u100 100) u114 114),(R Z5243 u84 84),(R (R (R Z1762 u66 66) u100 100) u114 114),(R (R (R Z1762 u66 66) u100 100) u114 114)⟩,⟨(R u113 Z2532 113),Z6110,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3316,Z6702,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3637,(R Z6868 u122 122),(R u65 Z226 65)⟩,⟨(R u24 Z987 24),(R Z4783 u84 84),Z7615,(R u24 Z987 24)⟩,⟨Z2076,Z5661,Z2076,Z2076⟩,⟨(R u63 Z2824 63),Z6404,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z415 1),Z3797,Z7013,(R u1 Z415 1)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z4955,Z7694,(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2214,Z5835,Z2214,Z2214⟩,⟨(R u127 Z3051 127),(R Z6530 u122 122),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z590,Z4096,Z7121,Z590⟩,⟨(R u90 Z1527 90),(R (R Z5138 u36 36) u100 100),(R Z7807 u122 122),(R u90 Z1527 90)⟩,⟨Z2355,(R Z6026 u122 122),Z2355,Z2355⟩,⟨(R Z3225 u122 122),Z6631,(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4564 u36 36) u100 100),Z7365,(R u15 Z735 15)⟩,⟨Z1871,(R Z5266 u84 84),Z1871,Z1871⟩,⟨(R u49 Z2610 49),Z6147,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3359,Z6729,Z3359,Z3359⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37151 ok37151)
