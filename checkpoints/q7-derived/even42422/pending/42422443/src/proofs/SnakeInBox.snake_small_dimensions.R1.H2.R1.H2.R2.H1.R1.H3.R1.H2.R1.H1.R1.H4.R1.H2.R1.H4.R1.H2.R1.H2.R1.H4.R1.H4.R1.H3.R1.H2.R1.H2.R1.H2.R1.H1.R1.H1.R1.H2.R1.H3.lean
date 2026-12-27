import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s39219 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2056431) (lf 8560262109091584475156) (lf 57349)) (node (lf 103914386186389) (lf 927848737299611694) (lf 103914386186389) (lf 103914386186389)) (node (lf 1597507) (lf 119858042454056) (lf 1597507) (lf 1597507)) (node (lf 106994141370981130044981282) (lf 1004417076045676564) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9740061028098951421958) (lf 3391773) (lf 14496235576) (lf 9740061028098951421958)) (node (lf 1368103) (lf 7084306408210998558736) (lf 1368103) (lf 1368103)) (node (lf 129756332327052) (lf 123156980039726) (lf 129756332327052) (lf 129756332327052)) (node (lf 16040960235) (lf 1004411580500721714) (lf 16040960235) (lf 16040960235))) (node (node (lf 13892706443) (lf 3195211) (lf 103360267518008) (lf 13892706443)) (node (lf 130304812884139) (lf 1135001672419213336) (lf 130304812884139) (lf 130304812884139)) (node (lf 51132995625029) (lf 9298113881832055013440) (lf 51132995625029) (lf 51132995625029)) (node (lf 141303419347153) (lf 115455097012306) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 5838675991) (lf 3457393) (lf 5838675991) (lf 5838675991)) (node (lf 94905178124558541550600218) (lf 7084387479601361141788) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101272277) (lf 860280996443275272) (lf 15101272277) (lf 15101272277)) (node (lf 17248985321) (lf 6567806579146423091212) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 1597575) (lf 2105597) (lf 891803990382542886) (lf 1597575)) (node (lf 221207) (lf 12885426211) (lf 221207) (lf 221207)) (node (lf 14295801989) (lf 95669054717996) (lf 14295801989) (lf 14295801989)) (node (lf 7852630117) (lf 1004418176765280294) (lf 7852630117) (lf 7852630117))) (node (node (lf 5033385995) (lf 3244331) (lf 111063828348996) (lf 5033385995)) (node (lf 1035927981531660455) (lf 116557896908816) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8191291231262545068174) (lf 9298023804341949300790) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13429734148749317144620) (lf 909830485197799484) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 88520417976457) (lf 3277139) (lf 1099008059235991608) (lf 88520417976457)) (node (lf 1071961176664260774) (lf 12482723864) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311307530437) (lf 131955623329876) (lf 119311307530437) (lf 119311307530437)) (node (lf 16443662547) (lf 7231754255613330292744) (lf 16443662547) (lf 16443662547))) (node (node (lf 48929945329673) (lf 3416479) (lf 48929945329673) (lf 48929945329673)) (node (lf 68723839311931) (lf 119857237147676) (lf 68723839311931) (lf 68723839311931)) (node (lf 1126021967331868826) (lf 1004413776705437704) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16980599019) (lf 945832893065134092) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 10000375941) (lf 3293443) (lf 114360618450986) (lf 10000375941)) (node (lf 1826967) (lf 963883583041880142) (lf 1826967) (lf 1826967)) (node (lf 1035941177349128326) (lf 7822284272944942678060) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 6912794663) (lf 12819333180) (lf 6912794663) (lf 6912794663))) (node (node (lf 9887652990688889487364) (lf 3359031) (lf 118760812511306) (lf 9887652990688889487364)) (node (lf 32438747504683) (lf 774704900767711256) (lf 32438747504683) (lf 32438747504683)) (node (lf 132505178595473) (lf 105565599039546) (lf 132505178595473) (lf 132505178595473)) (node (lf 15906676909) (lf 1004418178778546244) (lf 15906676909) (lf 15906676909))) (node (node (lf 10134659219) (lf 3293533) (lf 945859282015502396) (lf 10134659219)) (node (lf 1089973376620322962) (lf 1008919572671741976) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1761367) (lf 8043744299713359953998) (lf 1761367) (lf 1761367)) (node (lf 16980549875) (lf 103363220307976) (lf 16980549875) (lf 16980549875))) (node (node (lf 6107127827) (lf 1080971122617221136) (lf 6107127827) (lf 6107127827)) (node (lf 103916399599773) (lf 9298167905236374257692) (lf 103916399599773) (lf 103916399599773)) (node (lf 12839492372788973043740) (lf 12818939916) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 114852675792889672658419772) (lf 97866467393556) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 11208351879) (lf 3440913) (lf 11945836594) (lf 11208351879)) (node (lf 12953329821) (lf 774698303697911824) (lf 12953329821) (lf 12953329821)) (node (lf 8634058124478159274122) (lf 8855392013067104190508) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13282160193960349040680) (lf 14497079384) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 95118293049477) (lf 3506497) (lf 14496268376) (lf 95118293049477)) (node (lf 1053944579064430763) (lf 927833887449874456) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 120410819158163) (lf 9298167921729048674362) (lf 120410819158163) (lf 120410819158163)) (node (lf 16040911023) (lf 945866978798223434) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182981046451145187346) (lf 3178857) (lf 9003074065242245660740) (lf 10182981046451145187346)) (node (lf 135801968418983) (lf 7822176177757792567324) (lf 135801968418983) (lf 135801968418983)) (node (lf 8191327264458147414166) (lf 8265123247394833252438) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986896983) (lf 846751502910849032) (lf 7986896983) (lf 7986896983))) (node (node (lf 33537051025429) (lf 11274838056) (lf 33537051025429) (lf 33537051025429)) (node (lf 516151) (lf 9297978760649094119464) (lf 516151) (lf 516151)) (node (lf 106390194929471084095471648) (lf 1062926485121916940) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1056891) (lf 972858889278521364) (lf 1056891) (lf 1056891))))) (node (node (node (node (lf 548869) (lf 2023647) (lf 11140530214) (lf 548869)) (node (lf 103914654638221) (lf 1008913530592428078) (lf 103914654638221) (lf 103914654638221)) (node (lf 680003) (lf 8265069178910537269288) (lf 680003) (lf 680003)) (node (lf 1876163) (lf 1004421474092253204) (lf 1876163) (lf 1876163))) (node (node (lf 756683911430455428) (lf 3359007) (lf 16375513144) (lf 756683911430455428)) (node (lf 88859811084653856798556166) (lf 9297915697060171284496) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 61028197556295) (lf 9298113871936450363438) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943819) (lf 1099000916571226162) (lf 16040943819) (lf 16040943819))) (node (node (lf 1187857) (lf 3342667) (lf 945863679390810168) (lf 1187857)) (node (lf 15906218125) (lf 1008901980485435416) (lf 15906218125) (lf 15906218125)) (node (lf 46734814781461) (lf 8855446067257749012544) (lf 46734814781461) (lf 46734814781461)) (node (lf 1085498367919587536) (lf 118753631895640) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14429642899) (lf 3178869) (lf 14429642899) (lf 14429642899)) (node (lf 138001394393259) (lf 8855274910680699322396) (lf 138001394393259) (lf 138001394393259)) (node (lf 67626206978123) (lf 9127583752) (lf 67626206978123) (lf 67626206978123)) (node (lf 1153056760913527000) (lf 103363488743436) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 873778601320824964) (lf 2105585) (lf 8560136018197622521894) (lf 873778601320824964)) (node (lf 516111) (lf 13826023502) (lf 516111) (lf 516111)) (node (lf 47834057990151) (lf 7084369473998944649260) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443580645) (lf 11409285162) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476770955) (lf 3457325) (lf 13154091076) (lf 11476770955)) (node (lf 1384489) (lf 131951059927056) (lf 1384489) (lf 1384489)) (node (lf 1712209) (lf 123157516910646) (lf 1712209) (lf 1712209)) (node (lf 16175177963) (lf 103360469106748) (lf 16175177963) (lf 16175177963))) (node (node (lf 720655664502898824) (lf 3178841) (lf 7969885255928744820796) (lf 720655664502898824)) (node (lf 1466419) (lf 927847081589604376) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 131955757547606) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846315731) (lf 81372987424776) (lf 16846315731) (lf 16846315731))) (node (node (lf 48932092846089) (lf 3383707) (lf 48932092846089) (lf 48932092846089)) (node (lf 35738221912093) (lf 7822347314543632957468) (lf 35738221912093) (lf 35738221912093)) (node (lf 68725987057755) (lf 972852292678778888) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315707) (lf 7674692288364302270476) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 13221666949) (lf 3178761) (lf 127554758180906) (lf 13221666949)) (node (lf 1318945) (lf 1135020368882270286) (lf 1318945) (lf 1318945)) (node (lf 12175328519692063694914) (lf 113261241024556) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 15638257831) (lf 13289119814) (lf 15638257831) (lf 15638257831))) (node (node (lf 86321394720907) (lf 3309881) (lf 134153975529546) (lf 86321394720907)) (node (lf 90068884532266470469812234) (lf 864776894657298456) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 132506252353681) (lf 8855301948771138011194) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584211047) (lf 1044942872669577284) (lf 7584211047) (lf 7584211047))) (node (node (lf 12013723795) (lf 3408225) (lf 1044938474623041596) (lf 12013723795)) (node (lf 1466517) (lf 1135023662652096536) (lf 1466517) (lf 1466517)) (node (lf 47834326425623) (lf 9298140911126400680014) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980549875) (lf 114358336749576) (lf 16980549875) (lf 16980549875))) (node (node (lf 10537361555) (lf 13087506460) (lf 10537361555) (lf 10537361555)) (node (lf 12953559197) (lf 7084324435803647606824) (lf 12953559197) (lf 12953559197)) (node (lf 778331) (lf 846753702135431180) (lf 778331) (lf 778331)) (node (lf 114852675792886373586534460) (lf 108861583835156) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 13356032135) (lf 3178773) (lf 115460666966066) (lf 13356032135)) (node (lf 15101075617) (lf 9663873040) (lf 15101075617) (lf 15101075617)) (node (lf 15906463941) (lf 9298140892434703007788) (lf 15906463941) (lf 15906463941)) (node (lf 16175145191) (lf 1826908) (lf 16175145191) (lf 16175145191))) (node (node (lf 6346382602072256233604) (lf 3195205) (lf 15570108508) (lf 6346382602072256233604)) (node (lf 1417261) (lf 1080956277062172696) (lf 1417261) (lf 1417261)) (node (lf 133605092909203) (lf 117660629778496) (lf 133605092909203) (lf 133605092909203)) (node (lf 62129722695761) (lf 1062960569982378058) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10537312403) (lf 3309929) (lf 8707836094666878156880) (lf 10537312403)) (node (lf 1107989974220062870) (lf 8043555121041219354652) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1777753) (lf 9298167937122211463254) (lf 1777753) (lf 1777753)) (node (lf 2023667) (lf 891787499184635912) (lf 2023667) (lf 2023667))) (node (node (lf 33537319477269) (lf 954855485616971816) (lf 33537319477269) (lf 33537319477269)) (node (lf 1564855) (lf 8264979106917989695528) (lf 1564855) (lf 1564855)) (node (lf 1153045214564909264) (lf 12819005460) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 1007735) (lf 7674692292762348781588) (lf 1007735) (lf 1007735))))) (node (node (node (node (lf 286739) (lf 9445859000902036996286) (lf 114360350015526) (lf 286739)) (node (lf 846764701413228692) (lf 13087719478) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1728707) (lf 9298113868637915480104) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 1062930883168428052) (lf 1990891) (lf 1990891))) (node (node (lf 92368641532038) (lf 3162407) (lf 114361826410556) (lf 92368641532038)) (node (lf 127005338443943) (lf 95667175669776) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912858300615) (lf 7084387493895012302902) (lf 114912858300615) (lf 114912858300615)) (node (lf 15772246187) (lf 122609505796152) (lf 15772246187) (lf 15772246187))) (node (node (lf 10035172900632860393480) (lf 3178833) (lf 114355383959608) (lf 10035172900632860393480)) (node (lf 11142328850567594852390) (lf 12214255640) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 51133264076821) (lf 117661569302606) (lf 51133264076821) (lf 51133264076821)) (node (lf 1990771) (lf 129749620613212) (lf 1990771) (lf 1990771))) (node (node (lf 963870385950048390) (lf 3309941) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 7010609527555859234970) (lf 7822284264148849655836) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 104576584825608357357895706) (lf 1004406080123928584) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140753999036632) (lf 114358605185036) (lf 140753999036632) (lf 140753999036632)))) (node (node (node (lf 4630585349) (lf 17248952513) (lf 7969930279830390702118) (lf 4630585349)) (node (lf 1319055) (lf 14362894422) (lf 1319055) (lf 1319055)) (node (lf 12027736546106338197510) (lf 8264961094718503436332) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906676933) (lf 945860936517435434) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624369291) (lf 3457327) (lf 114362497499206) (lf 13624369291)) (node (lf 57728185999369) (lf 8043735258429244735504) (lf 57728185999369) (lf 57728185999369)) (node (lf 62128917192721) (lf 8265096208204882935862) (lf 62128917192721) (lf 62128917192721)) (node (lf 15906726061) (lf 891820491177246788) (lf 15906726061) (lf 15906726061))) (node (node (lf 936836693155233928) (lf 3359067) (lf 8560199080687033729084) (lf 936836693155233928)) (node (lf 12550856883) (lf 1135012667535654936) (lf 12550856883) (lf 12550856883)) (node (lf 134704738771093) (lf 138553095848026) (lf 134704738771093) (lf 134704738771093)) (node (lf 2007157) (lf 8707529810309797806088) (lf 2007157) (lf 2007157))) (node (node (lf 84628054252196339615170568) (lf 878287698908119056) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11658900734477227884572) (lf 8043735265026314502172) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 68725718605853) (lf 1062924286098661384) (lf 68725718605853) (lf 68725718605853)) (node (lf 9298289549712696230074) (lf 936825694481678348) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1543577607) (lf 3326217) (lf 846770192461004842) (lf 1543577607)) (node (lf 6509830173) (lf 1008923977362178134) (lf 6509830173) (lf 6509830173)) (node (lf 99740291233317385788735498) (lf 123156845821996) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577781927) (lf 13556768842) (lf 16577781927) (lf 16577781927))) (node (node (lf 10537246859) (lf 3506491) (lf 127557308317776) (lf 10537246859)) (node (lf 102815948431499) (lf 1008892084880637976) (lf 102815948431499) (lf 102815948431499)) (node (lf 102158438020456222141603906) (lf 131953878499386) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7449731119) (lf 936857586962661446) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161436819) (lf 3514795) (lf 9003056046445689634876) (lf 14161436819)) (node (lf 2007229) (lf 1135026961187029016) (lf 2007229) (lf 2007229)) (node (lf 119311441748167) (lf 8265105231896812109908) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072821) (lf 127552476479496) (lf 2072821) (lf 2072821))) (node (node (lf 12550627475) (lf 1008913529384468508) (lf 12550627475) (lf 12550627475)) (node (lf 139101174472861) (lf 95668786282536) (lf 139101174472861) (lf 139101174472861)) (node (lf 1827035) (lf 909804096918732812) (lf 1827035) (lf 1827035)) (node (lf 141304224653501) (lf 118757188632596) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 22541129293831) (lf 3293461) (lf 129754318340146) (lf 22541129293831)) (node (lf 417827) (lf 1134986279256260624) (lf 417827) (lf 417827)) (node (lf 14027366541) (lf 7084387489496965791790) (lf 14027366541) (lf 14027366541)) (node (lf 15638241449) (lf 15838576703) (lf 15638241449) (lf 15638241449))) (node (node (lf 3154255887) (lf 3342661) (lf 134155988795496) (lf 3154255887)) (node (lf 59927477723149) (lf 837764092583575576) (lf 59927477723149) (lf 59927477723149)) (node (lf 8929188018558074372242) (lf 138551351017536) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13577380161132323242064) (lf 1004418179583852624) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 117108525670533) (lf 3244397) (lf 8707836095766389784658) (lf 117108525670533)) (node (lf 35737953443865) (lf 7084333436405832597532) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332287332377) (lf 9298240000213807661152) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577880279) (lf 81373255860236) (lf 16577880279) (lf 16577880279))) (node (node (lf 51131384569869) (lf 11543273516) (lf 51131384569869) (lf 51131384569869)) (node (lf 11806492703664705601592) (lf 7600923341861002149928) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9445746397715736690848) (lf 846758100181942292) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 909407) (lf 7969876226739257507860) (lf 909407) (lf 909407))))) (node (node (node (node (lf 1204357) (lf 8658067521) (lf 127554489745446) (lf 1204357)) (node (lf 270363) (lf 13087752250) (lf 270363) (lf 270363)) (node (lf 1459221259480481796) (lf 8855446054063609479208) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1876069) (lf 14966636582) (lf 1876069) (lf 1876069))) (node (node (lf 2885787659) (lf 3309863) (lf 127555966140476) (lf 2885787659)) (node (lf 100617059360903) (lf 105562780467216) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405532717255) (lf 7600923349557583544374) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727060930661) (lf 134155384815672) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10035389081661512712200) (lf 3293521) (lf 1044953867785797688) (lf 10035389081661512712200)) (node (lf 96218744414351) (lf 1008906378532012056) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672045637) (lf 138552290541646) (lf 64327672045637) (lf 64327672045637)) (node (lf 7852679219) (lf 1099008066416705644) (lf 7852679219) (lf 7852679219))) (node (node (lf 31337759301641) (lf 3187075) (lf 31337759301641) (lf 31337759301641)) (node (lf 9224227823600260169882) (lf 9298023790048298139676) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138003407855771) (lf 891817738707189768) (lf 138003407855771) (lf 138003407855771)) (node (lf 8389615707) (lf 127552744914956) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 9463472261) (lf 3195139) (lf 11408965674) (lf 9463472261)) (node (lf 1269903) (lf 16107044931) (lf 1269903) (lf 1269903)) (node (lf 118211393151111) (lf 8264979109117012951084) (lf 118211393151111) (lf 118211393151111)) (node (lf 1876165) (lf 12819251250) (lf 1876165) (lf 1876165))) (node (node (lf 15944059559947) (lf 3227955) (lf 127556637229126) (lf 15944059559947)) (node (lf 128104447402121) (lf 8265105194513416765456) (lf 128104447402121) (lf 128104447402121)) (node (lf 15101206735) (lf 8855419040162426601526) (lf 15101206735) (lf 15101206735)) (node (lf 139104396091565) (lf 936856487451033668) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3422724115) (lf 3539291) (lf 8560226102284798001212) (lf 3422724115)) (node (lf 16308986035) (lf 14630469656) (lf 16308986035) (lf 16308986035)) (node (lf 1098997070630109332) (lf 8043735292514105196622) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1675407238955417684) (lf 93467615510536) (lf 1675407238955417684) (lf 1675407238955417684))) (node (node (lf 1946378259) (lf 13087408144) (lf 1946378259) (lf 1946378259)) (node (lf 139101174472891) (lf 8265123215508996046876) (lf 139101174472891) (lf 139101174472891)) (node (lf 68725718556701) (lf 1004384090159480844) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727329366077) (lf 7969741118750436147220) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 9597689991) (lf 3293453) (lf 7748524317148222898218) (lf 9597689991)) (node (lf 4362346513) (lf 1135030264486920288) (lf 4362346513) (lf 4362346513)) (node (lf 15772377291) (lf 8265069181109560524844) (lf 15772377291) (lf 15772377291)) (node (lf 62129454243881) (lf 14966980688) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 9731940485) (lf 3375425) (lf 14093615186) (lf 9731940485)) (node (lf 129205167055019) (lf 819747494782369816) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410953392339) (lf 8265096210403906191418) (lf 120410953392339) (lf 120410953392339)) (node (lf 16175194287) (lf 1062958370959122502) (lf 16175194287) (lf 16175194287))) (node (node (lf 15944596496389) (lf 3228003) (lf 1044942872669552708) (lf 15944596496389)) (node (lf 1499191) (lf 6715371533333206204444) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 8855419056655101018196) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664461525) (lf 882780298319167496) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14698373275) (lf 878297596123529256) (lf 14698373275) (lf 14698373275)) (node (lf 139100905906333) (lf 7600878305864728363048) (lf 139100905906333) (lf 139100905906333)) (node (lf 53332555800657) (lf 1004418175020449804) (lf 53332555800657) (lf 53332555800657)) (node (lf 1153060609606975676) (lf 134150351650836) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 79790579942186610048679940) (lf 3424537) (lf 13288128568) (lf 79790579942186610048679940)) (node (lf 1876137) (lf 7822122127965194256400) (lf 1876137) (lf 1876137)) (node (lf 114362766885004) (lf 113261375242286) (lf 114362766885004) (lf 114362766885004)) (node (lf 7315742795) (lf 16375513183) (lf 7315742795) (lf 7315742795))) (node (node (lf 9731956871) (lf 3260743) (lf 7969930286427460468786) (lf 9731956871)) (node (lf 1351139265865949196) (lf 954857684640038936) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 51133264076883) (lf 7896161332227578953792) (lf 51133264076883) (lf 51133264076883)) (node (lf 132507192107217) (lf 1062972121565462608) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1237015) (lf 3285391) (lf 9003074085033454960744) (lf 1237015)) (node (lf 1531963) (lf 6863008536317934354460) (lf 1531963) (lf 1531963)) (node (lf 1549291054346960920) (lf 1004379691844468744) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 16577650871) (lf 6272640659568023879692) (lf 16577650871) (lf 16577650871))) (node (node (lf 85837127663781805736280076) (lf 1008913530458210348) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 106115624304800) (lf 9298023796645367906344) (lf 106115624304800) (lf 106115624304800)) (node (lf 827427) (lf 1004411578487455764) (lf 827427) (lf 827427)) (node (lf 2105583) (lf 936830092528189460) (lf 2105583) (lf 2105583)))))) (node (node (node (node (node (lf 90117) (lf 2056415) (lf 8707836061681529323540) (lf 90117)) (node (lf 103914386186381) (lf 954870335063883822) (lf 103914386186381) (lf 103914386186381)) (node (lf 565315) (lf 123156577386536) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 945837291984273428) (lf 1892581) (lf 1892581))) (node (node (lf 9740061028098951421956) (lf 3440925) (lf 753720) (lf 9740061028098951421956)) (node (lf 30239724216359) (lf 92368640737296) (lf 30239724216359) (lf 30239724216359)) (node (lf 1695823) (lf 131953073193006) (lf 1695823) (lf 1695823)) (node (lf 16846266603) (lf 1004418177570586674) (lf 16846266603) (lf 16846266603))) (node (node (lf 11745222791) (lf 3244363) (lf 1044938474622779448) (lf 11745222791)) (node (lf 130303739125901) (lf 819750793317302296) (lf 130303739125901) (lf 130303739125901)) (node (lf 64327672045651) (lf 8265105220901695832128) (lf 64327672045651) (lf 64327672045651)) (node (lf 141303419314385) (lf 1062964968028889170) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3691175955) (lf 3482023) (lf 3691175955) (lf 3691175955)) (node (lf 94905178124557991190806554) (lf 102265050841116) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123159866687700) (lf 1004396184519131144) (lf 123159866687700) (lf 123159866687700)) (node (lf 17248985305) (lf 765688906225369100) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 1204363) (lf 17249050865) (lf 972868784883171366) (lf 1204363)) (node (lf 221199) (lf 12885450816) (lf 221199) (lf 221199)) (node (lf 1026937276495052932) (lf 7822203208151649861676) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315693637) (lf 1062940778773078054) (lf 7315693637) (lf 7315693637))) (node (node (lf 5033517067) (lf 3309867) (lf 114362363281476) (lf 5033517067)) (node (lf 1035923583082487942) (lf 117657408552976) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8781650092566125297806) (lf 113261912113206) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13429788193594314407980) (lf 1004413780195098684) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 114908697043081) (lf 3342675) (lf 882808887232200764) (lf 114908697043081)) (node (lf 1071961176664260750) (lf 1008908577555300376) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704738771155) (lf 138552693194836) (lf 134704738771155) (lf 134704738771155)) (node (lf 16443662515) (lf 7969624018563054534664) (lf 16443662515) (lf 16443662515))) (node (node (lf 48932092846101) (lf 3473789) (lf 48932092846101) (lf 48932092846101)) (node (lf 33539064438813) (lf 123155772080156) (lf 33539064438813) (lf 33539064438813)) (node (lf 1126021967331803290) (lf 936853734980976648) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 16980599003) (lf 972854491232010252) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1155205) (lf 3318163) (lf 115460130095146) (lf 1155205)) (node (lf 1564815) (lf 981897981551394894) (lf 1564815) (lf 1564815)) (node (lf 1035945575395639430) (lf 8265006130714777223212) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040927463) (lf 13154902084) (lf 16040927463) (lf 16040927463))) (node (node (lf 9887652997286160605194) (lf 3424567) (lf 13556744266) (lf 9887652997286160605194)) (node (lf 25841543503883) (lf 783712100156669976) (lf 25841543503883) (lf 25841543503883)) (node (lf 16175079633) (lf 7600923351756606799930) (lf 16175079633) (lf 16175079633)) (node (lf 16980484269) (lf 972885278027612228) (lf 16980484269) (lf 16980484269))) (node (node (lf 10403094675) (lf 3342685) (lf 8560235109484052758588) (lf 10403094675)) (node (lf 1548467) (lf 981901273039798296) (lf 1548467) (lf 1548467)) (node (lf 48934106587207) (lf 8265105228598277226574) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443662549) (lf 107761266884616) (lf 16443662549) (lf 16443662549))) (node (node (lf 3959644171) (lf 1135014318145765392) (lf 3959644171) (lf 3959644171)) (node (lf 139100906021037) (lf 9298239962830412316700) (lf 139100906021037) (lf 139100906021037)) (node (lf 12839492374438441811996) (lf 9396019212) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 114852675792889672658288700) (lf 9932570644) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13355835527) (lf 3457297) (lf 103366038880306) (lf 13355835527)) (node (lf 15100813469) (lf 783705503086870544) (lf 15100813469) (lf 15100813469)) (node (lf 14027415749) (lf 9298113870836938735660) (lf 14027415749) (lf 14027415749)) (node (lf 1621353597059760168) (lf 14496292952) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 10537246853) (lf 3522881) (lf 127557845188696) (lf 10537246853)) (node (lf 1053937981860438154) (lf 954855485616750616) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 133604958691475) (lf 9298239979323086733370) (lf 133604958691475) (lf 133604958691475)) (node (lf 16040714415) (lf 972888576562495562) (lf 16040714415) (lf 16040714415))) (node (node (lf 10182981044251920580612) (lf 3211625) (lf 7969930297422576746566) (lf 10182981044251920580612)) (node (lf 855784546461073558) (lf 9297915703657241051164) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9076798002144061571222) (lf 8855419057754612645974) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986896951) (lf 8707709954294892953608) (lf 7986896951) (lf 7986896951))) (node (node (lf 51129237069845) (lf 13087604776) (lf 51129237069845) (lf 51129237069845)) (node (lf 516143) (lf 7084387486198430908456) (lf 516143) (lf 516143)) (node (lf 106390194929471083827036192) (lf 747678908379611156) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1056887) (lf 81370034929684) (lf 1056887) (lf 1056887))))) (node (node (node (node (lf 90119) (lf 2023615) (lf 103365233573926) (lf 90119)) (node (lf 103914386137229) (lf 1080971124630487086) (lf 103914386137229) (lf 103914386137229)) (node (lf 1614019) (lf 7896161319033439420456) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 81370236551188) (lf 1925351) (lf 1925351))) (node (node (lf 79174032212100) (lf 3473695) (lf 107764756545596) (lf 79174032212100)) (node (lf 88859811120682653817520134) (lf 94567664025616) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 43435743043599) (lf 8265105211006091182126) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943787) (lf 122608700391480) (lf 16040943787) (lf 16040943787))) (node (node (lf 9346855575561) (lf 3359055) (lf 972885277557686328) (lf 9346855575561)) (node (lf 130304812884109) (lf 1135002771930857496) (lf 130304812884109) (lf 130304812884109)) (node (lf 64327135158293) (lf 9298167925027583557696) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153054011731837136) (lf 1044953867785855064) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 12282159239) (lf 3195253) (lf 12282159239) (lf 12282159239)) (node (lf 102816351084699) (lf 9297996768450533867548) (lf 102816351084699) (lf 102816351084699)) (node (lf 51133398212635) (lf 860285394489851912) (lf 51133398212635) (lf 51133398212635)) (node (lf 140753999134952) (lf 107761535320076) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 1089541) (lf 2105569) (lf 8707709970787567370278) (lf 1089541)) (node (lf 86441664369572614215221262) (lf 14227767331) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 56630687883271) (lf 100067101294636) (lf 56630687883271) (lf 56630687883271)) (node (lf 15638241477) (lf 105014769418282) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624254603) (lf 3359023) (lf 127556503011396) (lf 13624254603)) (node (lf 31338833174537) (lf 138548129792016) (lf 31338833174537) (lf 31338833174537)) (node (lf 62128917192783) (lf 131953610063926) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057873069) (lf 1044940129527726140) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7674566190327676371080) (lf 3211609) (lf 891816086486958140) (lf 7674566190327676371080)) (node (lf 63225878470707) (lf 963875879145439256) (lf 63225878470707) (lf 63225878470707)) (node (lf 134704470319253) (lf 138552827412566) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846315699) (lf 6936642379230459625480) (lf 16846315699) (lf 16846315699))) (node (node (lf 84626873552489231146975240) (lf 3506559) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723839311917) (lf 8043708243428550230044) (lf 68723839311917) (lf 68723839311917)) (node (lf 53332555816989) (lf 74772965220360) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846250203) (lf 846753701934104588) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1613957) (lf 3211529) (lf 129753781469226) (lf 1613957)) (node (lf 2214830105) (lf 963886881576763476) (lf 2214830105) (lf 2214830105)) (node (lf 12175256455500754599946) (lf 116559775957036) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911047) (lf 13288333382) (lf 16040911047) (lf 16040911047))) (node (node (lf 95117487743115) (lf 3359035) (lf 115462680232016) (lf 95117487743115)) (node (lf 102816082665643) (lf 10469212184) (lf 102816082665643) (lf 102816082665643)) (node (lf 1080987069898670224) (lf 9298023806540972556346) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7584211023) (lf 1062957271447494724) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161207443) (lf 3440993) (lf 1062952873400959036) (lf 14161207443)) (node (lf 2007219) (lf 1080981565829988376) (lf 2007219) (lf 2007219)) (node (lf 103366625961301253300994070) (lf 8855446074954330406990) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443662549) (lf 115457848393736) (lf 16443662549) (lf 16443662549))) (node (node (lf 10537361547) (lf 927848736091652124) (lf 10537361547) (lf 10537361547)) (node (lf 16980123837) (lf 94569274638376) (lf 16980123837) (lf 16980123837)) (node (lf 778327) (lf 882782499154460684) (lf 778327) (lf 778327)) (node (lf 139105067245805) (lf 111060607123476) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 7305658333200028598407) (lf 3195157) (lf 118759201898546) (lf 7305658333200028598407)) (node (lf 1008911880453062800) (lf 954842291477086224) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 13624713357) (lf 8855446056262632734764) (lf 13624713357) (lf 13624713357)) (node (lf 132506789404841) (lf 15570821224) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1171471) (lf 3227973) (lf 15838576732) (lf 1171471)) (node (lf 33538124898317) (lf 1134999473395925016) (lf 33538124898317) (lf 33538124898317)) (node (lf 133605361344659) (lf 119859653066816) (lf 133605361344659) (lf 133605361344659)) (node (lf 111225898279995991999184976) (lf 1062972121162809418) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 117108525670547) (lf 3342697) (lf 9002983999846767853648) (lf 117108525670547)) (node (lf 35737953558569) (lf 8264916049926136627228) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332287348821) (lf 8855446081551400173658) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023655) (lf 9002956938666584981512) (lf 2023655) (lf 2023655))) (node (node (lf 33537050976269) (lf 878297596391964716) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564847) (lf 8855274917277769089064) (lf 1564847) (lf 1564847)) (node (lf 1013431976446263456) (lf 9932890132) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 1007727) (lf 7969840197942238478356) (lf 1007727) (lf 1007727))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2105473) (lf 115459861659686) (lf 77978150488493595035746308)) (node (lf 846764701413228684) (lf 927848737836482614) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1613893) (lf 8265105207707556298792) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 1062972117538930708) (lf 1925315) (lf 1925315))) (node (node (lf 92368641532036) (lf 3211559) (lf 115461338054716) (lf 92368641532036)) (node (lf 100616656707719) (lf 100065222246416) (lf 100616656707719) (lf 100616656707719)) (node (lf 131405666967755) (lf 102266795671606) (lf 131405666967755) (lf 131405666967755)) (node (lf 9224444023324234301610) (lf 122609640030264) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10035389073414974177288) (lf 3211601) (lf 115454895603768) (lf 10035389073414974177288)) (node (lf 11142328850567594852366) (lf 927841584031383576) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327403610181) (lf 119860592590926) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986913395) (lf 1062977068226936936) (lf 7986913395) (lf 7986913395))) (node (node (lf 13745439023113) (lf 3342709) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227824150620029098) (lf 8043645193033766928412) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 104576584825607806998102042) (lf 882810539452432392) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 140753864818904) (lf 115458116829196) (lf 140753864818904) (lf 140753864818904)))) (node (node (node (lf 1409392645) (lf 17248821441) (lf 9002956955159259398182) (lf 1409392645)) (node (lf 1564833) (lf 14631329882) (lf 1564833) (lf 1564833)) (node (lf 12027736550504384708614) (lf 7084387488397454164012) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1941733) (lf 93464864456746) (lf 1941733) (lf 1941733))) (node (node (lf 13624500363) (lf 3506479) (lf 115462009143366) (lf 13624500363)) (node (lf 10920940896786378440712) (lf 8265096187314162008080) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1513271053890756686) (lf 8855392018564662329398) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16175177957) (lf 891820484734795844) (lf 16175177957) (lf 16175177957))) (node (node (lf 936836693155217544) (lf 3391835) (lf 7748569363040101335100) (lf 936836693155217544)) (node (lf 12282388627) (lf 13825064984) (lf 12282388627) (lf 12282388627)) (node (lf 134704470204565) (lf 131956428636256) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329415253) (lf 9002677715489687502856) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 84628054252200188107210760) (lf 878297594512916496) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12953559227) (lf 8265096193911231774748) (lf 12953559227) (lf 12953559227)) (node (lf 68725987057749) (lf 1062972116733624328) (lf 68725987057749) (lf 68725987057749)) (node (lf 2072701) (lf 91269397528596) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2617319431) (lf 3178765) (lf 972870983906426922) (lf 2617319431)) (node (lf 2214797329) (lf 1008926176385433690) (lf 2214797329) (lf 2214797329)) (node (lf 14698537163) (lf 131952938975276) (lf 14698537163) (lf 14698537163)) (node (lf 15503777959) (lf 13959299135) (lf 15503777959) (lf 15503777959))) (node (node (lf 11610988683) (lf 3522875) (lf 129756331606096) (lf 11610988683)) (node (lf 129205167038635) (lf 1080949679992307736) (lf 129205167038635) (lf 129205167038635)) (node (lf 102157552558725185994768402) (lf 138550948364346) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175194347) (lf 1004418178912763974) (lf 16175194347) (lf 16175194347))) (node (node (lf 7748434236364146507923) (lf 3539297) (lf 7969939303522319876164) (lf 7748434236364146507923)) (node (lf 16443220117) (lf 1080987063388209176) (lf 16443220117) (lf 16443220117)) (node (lf 135804250415315) (lf 8855401042256591503444) (lf 135804250415315) (lf 135804250415315)) (node (lf 16443547861) (lf 129751499767816) (lf 16443547861) (lf 16443547861))) (node (node (lf 14698111123) (lf 1135014318951071772) (lf 14698111123) (lf 14698111123)) (node (lf 12684992669) (lf 6863008542915004121128) (lf 12684992669) (lf 12684992669)) (node (lf 1827031) (lf 936825694683004940) (lf 1827031) (lf 1827031)) (node (lf 139104664527037) (lf 9932865556) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13745036271621) (lf 3326229) (lf 134152364916786) (lf 13745036271621)) (node (lf 1417385) (lf 6862891436130552741904) (lf 1417385) (lf 1417385)) (node (lf 15906513037) (lf 105564793733166) (lf 15906513037) (lf 15906513037)) (node (lf 16175145129) (lf 15839256684) (lf 16175145129) (lf 16175145129))) (node (node (lf 5301739535) (lf 3162439) (lf 134156257230956) (lf 5301739535)) (node (lf 1351112876580225036) (lf 864785690750451736) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 8929206032956583854226) (lf 8265069192104676802624) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13577380161132323209296) (lf 972891875097378896) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 14295474325) (lf 3260781) (lf 1062968266563747928) (lf 14295474325)) (node (lf 1405158271937331240) (lf 7600842270470639566876) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1549291054346977364) (lf 1564767) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16577880247) (lf 666609714423037964) (lf 16577880247) (lf 16577880247))) (node (node (lf 85835946946058649289785356) (lf 13087637548) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 96718788228421268288241696) (lf 7822284270745919422504) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 843877) (lf 882786897200971796) (lf 843877) (lf 843877)) (node (lf 115457138689183988937637950) (lf 882786896999645204) (lf 115457138689183988937637950) (lf 115457138689183988937637950))))) (node (node (node (node (lf 1597573) (lf 8657969249) (lf 129753513033766) (lf 1597573)) (node (lf 270359) (lf 927848738104918074) (lf 270359) (lf 270359)) (node (lf 11953940565910645915652) (lf 9298167911833444024360) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315726437) (lf 1004406082137194534) (lf 7315726437) (lf 7315726437))) (node (node (lf 5033271307) (lf 3326247) (lf 129754989428796) (lf 5033271307)) (node (lf 127005875364007) (lf 7822284257551779889168) (lf 127005875364007) (lf 127005875364007)) (node (lf 113813078204559) (lf 7822284278442500816950) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129722662957) (lf 882808887433527356) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 79724190736521) (lf 3162451) (lf 127550328897592) (lf 79724190736521)) (node (lf 131403384971431) (lf 1080963973643681816) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132995510293) (lf 117661971955796) (lf 51132995510293) (lf 51132995510293)) (node (lf 7718199347) (lf 5460866824533992112136) (lf 7718199347) (lf 7718199347))) (node (node (lf 48929945346057) (lf 3219847) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548349) (lf 113260167282716) (lf 1548349) (lf 1548349)) (node (lf 138003407790235) (lf 1004411577682149384) (lf 138003407790235) (lf 138003407790235)) (node (lf 8389615675) (lf 129751768203276) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 10000343173) (lf 3219847) (lf 103365502009386) (lf 10000343173)) (node (lf 1564827) (lf 16107724912) (lf 1564827) (lf 1564827)) (node (lf 127007486173319) (lf 8855274919476792344620) (lf 127007486173319) (lf 127007486173319)) (node (lf 1892455) (lf 1564728) (lf 1892455) (lf 1892455))) (node (node (lf 15944059559941) (lf 3277107) (lf 129755660517446) (lf 15944059559941)) (node (lf 15637749897) (lf 8265123208911926280208) (lf 15637749897) (lf 15637749897)) (node (lf 16174948559) (lf 9298140897932261146678) (lf 16174948559) (lf 16174948559)) (node (lf 16175177901) (lf 936856481008582724) (lf 16175177901) (lf 16175177901))) (node (node (lf 5570207763) (lf 3178845) (lf 8707800054874742849596) (lf 5570207763)) (node (lf 16308920467) (lf 15033171992) (lf 16308920467) (lf 16308920467)) (node (lf 9002984002601856041108) (lf 8265096221399022469198) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1675403390463279188) (lf 765686707202113544) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 3959660571) (lf 927848735286345744) (lf 3959660571) (lf 3959660571)) (node (lf 12685107373) (lf 8855419025868775440412) (lf 12685107373) (lf 12685107373)) (node (lf 12839492374438441861204) (lf 747674510333100044) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 68727329235005) (lf 9002758786880050085908) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 10134560903) (lf 3326221) (lf 7969885246033140170794) (lf 10134560903)) (node (lf 6509830161) (lf 1135039060579942512) (lf 6509830161) (lf 6509830161)) (node (lf 14698504331) (lf 7896161321232462676012) (lf 14698504331) (lf 14698504331)) (node (lf 62129454227497) (lf 14094426194) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 95118293082253) (lf 3408193) (lf 127557442535506) (lf 95118293082253)) (node (lf 129204361715851) (lf 837761893560287256) (lf 129204361715851) (lf 129204361715851)) (node (lf 133605092925651) (lf 9298113878533520130106) (lf 133605092925651) (lf 133605092925651)) (node (lf 16040943823) (lf 1099000917913403462) (lf 16040943823) (lf 16040943823))) (node (node (lf 46731190542357) (lf 3260771) (lf 1062957271447470148) (lf 46731190542357)) (node (lf 31339772796967) (lf 6862945485923151052828) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116164807) (lf 9298140914424935563348) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980549861) (lf 972852292208754696) (lf 16980549861) (lf 16980549861))) (node (node (lf 8043618171440365453450) (lf 878301994170105896) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9298023808194401632412) (lf 7822239234749645635624) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 53332555800609) (lf 972854491702034444) (lf 53332555800609) (lf 53332555800609)) (node (lf 1153060609606910140) (lf 846758097833099284) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 9739988966106397196292) (lf 3490073) (lf 13556596792) (lf 9739988966106397196292)) (node (lf 1417349) (lf 8264843985735028801552) (lf 1417349) (lf 1417349)) (node (lf 1062963874826322060) (lf 116559910174766) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 7315742763) (lf 122607492333618) (lf 7315742763) (lf 7315742763))) (node (node (lf 11745239183) (lf 3293511) (lf 8560262125584258891826) (lf 11745239183)) (node (lf 12684992683) (lf 963864884028997656) (lf 12684992683) (lf 12684992683)) (node (lf 48933972369477) (lf 8043735284817523802176) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507192074449) (lf 1099000918584492112) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1677910035) (lf 3375473) (lf 1677910035) (lf 1677910035)) (node (lf 33539064487979) (lf 7084369465202851627036) (lf 33539064487979) (lf 33539064487979)) (node (lf 123709622509781) (lf 666607518017028104) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577896681) (lf 91268860657676) (lf 16577896681) (lf 16577896681))) (node (node (lf 85837127663780156267462668) (lf 878301994572759086) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 140750441922748) (lf 113260972589096) (lf 140750441922748) (lf 140750441922748)) (node (lf 876647) (lf 909808494965243924) (lf 876647) (lf 876647)) (node (lf 2105567) (lf 7969939277134040809492) (lf 2105567) (lf 2105567)))))) (node (node (node (node (node (lf 155653) (lf 2056383) (lf 9002983966861419020308) (lf 155653)) (node (lf 88521223348365) (lf 963877534318641198) (lf 88521223348365) (lf 88521223348365)) (node (lf 581699) (lf 131952670539816) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 1004418175557320724) (lf 1925349) (lf 1925349))) (node (node (lf 92918464454791) (lf 3490077) (lf 15570108472) (lf 92918464454791)) (node (lf 88858040197222780681601030) (lf 7822176171160722800656) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535523139655) (lf 138550143057966) (lf 44535523139655) (lf 44535523139655)) (node (lf 15906726091) (lf 97862910967858) (lf 15906726091) (lf 15906726091))) (node (node (lf 13892706439) (lf 3260747) (lf 1062952873400696888) (lf 13892706439)) (node (lf 12684992653) (lf 864786790262095896) (lf 12684992653) (lf 12684992653)) (node (lf 51132995624981) (lf 8265123235300205346880) (lf 51132995624981) (lf 51132995624981)) (node (lf 9445818464107210014928) (lf 1062972121699680338) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 5838921751) (lf 3506545) (lf 5838921751) (lf 5838921751)) (node (lf 103916399648939) (lf 7822257242551085383708) (lf 103916399648939) (lf 103916399648939)) (node (lf 1794139) (lf 9127321608) (lf 1794139) (lf 1794139)) (node (lf 16443580633) (lf 97865930522636) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 1597579) (lf 17249050849) (lf 7969840207837843128358) (lf 1597579)) (node (lf 778267) (lf 13087801408) (lf 778267) (lf 778267)) (node (lf 1630279) (lf 8264925065921484406828) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 1099000915765919782) (lf 7852564549) (lf 7852564549))) (node (node (lf 9597722763) (lf 3326251) (lf 115461874925636) (lf 9597722763)) (node (lf 1035927981128999046) (lf 119856431841296) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8781650092566125265038) (lf 116560447045686) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13429788191944845590572) (lf 1004417078730031164) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 114909770817677) (lf 3424599) (lf 8707746011679214305340) (lf 114909770817677)) (node (lf 1071961176664227982) (lf 1135009369000722456) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311307530389) (lf 119861129461846) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577880275) (lf 630578720796672008) (lf 16577880275) (lf 16577880275))) (node (node (lf 31338296188937) (lf 3539325) (lf 31338296188937) (lf 31338296188937)) (node (lf 68723570860077) (lf 131951865233436) (lf 68723570860077) (lf 68723570860077)) (node (lf 9224371956382669815962) (lf 1004417075240370184) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980598971) (lf 76971988418572) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13221601413) (lf 3326211) (lf 118758665027626) (lf 13221601413)) (node (lf 1826959) (lf 1008919579315667022) (lf 1826959) (lf 1826959)) (node (lf 8486466157489704943750) (lf 8855301941074556616748) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577798375) (lf 13154115652) (lf 16577798375) (lf 16577798375))) (node (node (lf 9887652997285959254020) (lf 3178809) (lf 127556905664586) (lf 9887652997285959254020)) (node (lf 58827026571307) (lf 819740897712504856) (lf 58827026571307) (lf 58827026571307)) (node (lf 15101206673) (lf 7822284280641524072506) (lf 15101206673) (lf 15101206673)) (node (lf 9298240007368016167084) (lf 107758515617860) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12013707411) (lf 3318163) (lf 972880879779774524) (lf 12013707411)) (node (lf 12685041813) (lf 1008922871206674456) (lf 12685041813) (lf 12685041813)) (node (lf 48934106587159) (lf 9298122896727891165262) (lf 48934106587159) (lf 48934106587159)) (node (lf 2007283) (lf 108860778528776) (lf 2007283) (lf 2007283))) (node (node (lf 6107127819) (lf 1597464) (lf 6107127819) (lf 6107127819)) (node (lf 139100906021021) (lf 6715389554328785485864) (lf 139100906021021) (lf 139100906021021)) (node (lf 1826911) (lf 801717705861644300) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672121417788) (lf 103364025614356) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 11208417415) (lf 3490065) (lf 107764085456946) (lf 11208417415)) (node (lf 12953329809) (lf 837748699420622864) (lf 12953329809) (lf 12953329809)) (node (lf 15906513099) (lf 8265105209906579554348) (lf 15906513099) (lf 15906513099)) (node (lf 1621357445551800360) (lf 1564764) (lf 1621357445551800360) (lf 1621357445551800360))) (node (node (lf 11610988677) (lf 3547567) (lf 129756868477016) (lf 11610988677)) (node (lf 1053944578930204810) (lf 963862685005709336) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 133605361377491) (lf 113262583201856) (lf 133605361377491) (lf 133605361377491)) (node (lf 8855513644349823500462) (lf 111057050501194) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10182981046450943836164) (lf 3228009) (lf 8560262136579375169606) (lf 10182981046450943836164)) (node (lf 1107989974220161190) (lf 94568469331996) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9076798002144061472918) (lf 9298140915524447191126) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986798647) (lf 7748515291257270468616) (lf 7986798647) (lf 7986798647))) (node (node (lf 33537051025421) (lf 927848736896958504) (lf 33537051025421) (lf 33537051025421)) (node (lf 1581247) (lf 102265856147496) (lf 1581247) (lf 1581247)) (node (lf 141302345441489) (lf 860280997248581652) (lf 141302345441489) (lf 141302345441489)) (node (lf 1056879) (lf 1062930883168108564) (lf 1056879) (lf 1056879))))) (node (node (node (node (lf 155655) (lf 1958111) (lf 107763280150566) (lf 155655)) (node (lf 6936696433977169445004) (lf 1135014320159031342) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1630403) (lf 8265096200508301541416) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 1044940126843371540) (lf 1990887) (lf 1990887))) (node (node (lf 756683911430455428) (lf 3490079) (lf 108864268189756) (lf 756683911430455428)) (node (lf 100617059377319) (lf 7822194185559232315408) (lf 100617059377319) (lf 100617059377319)) (node (lf 100949364644900102929465358) (lf 8265123225404600696878) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846250187) (lf 122608834625592) (lf 16846250187) (lf 16846250187))) (node (node (lf 44531361898509) (lf 3457359) (lf 1044942872669356088) (lf 44531361898509)) (node (lf 1062952877763674252) (lf 837769590141796376) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 51133264076869) (lf 9298239982621621616704) (lf 51133264076869) (lf 51133264076869)) (node (lf 1153054011731804368) (lf 1062968266563772504) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 14429642887) (lf 3228021) (lf 14429642887) (lf 14429642887)) (node (lf 138001260109995) (lf 105563585773596) (lf 138001260109995) (lf 138001260109995)) (node (lf 104576584825608357357961290) (lf 1004400582565707784) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140753999134936) (lf 108861046964236) (lf 140753999134936) (lf 140753999134936)))) (node (node (node (lf 872488965) (lf 2105537) (lf 7748515307749944885286) (lf 872488965)) (node (lf 1319067) (lf 14227767363) (lf 1319067) (lf 1319067)) (node (lf 12027736550504854511682) (lf 7600878308063751618604) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1908965) (lf 122606955462698) (lf 1908965) (lf 1908965))) (node (node (lf 11476787339) (lf 3408175) (lf 129755526299716) (lf 11476787339)) (node (lf 57728185999399) (lf 7822347307946563190800) (lf 57728185999399) (lf 57728185999399)) (node (lf 53331750412305) (lf 138550679928886) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980484331) (lf 1062972120223285308) (lf 16980484331) (lf 16980484331))) (node (node (lf 936828446616682632) (lf 3227993) (lf 8560181066288524214332) (lf 936828446616682632)) (node (lf 11289920813158002606098) (lf 1008911876090232856) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 134704738771141) (lf 123159932829786) (lf 134704738771141) (lf 134704738771141)) (node (lf 16309182643) (lf 7231790284410349322248) (lf 16309182643) (lf 16309182643))) (node (node (lf 84628054144109948558278664) (lf 1597475) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 68723839311901) (lf 8265069172313467502620) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725718605909) (lf 74773166784520) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846250171) (lf 8560136003903971360780) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1105927) (lf 3260681) (lf 134151828045866) (lf 1105927)) (node (lf 2214830097) (lf 1135023667417153620) (lf 2214830097) (lf 2214830097)) (node (lf 12175328513094792527882) (lf 117659287601196) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040911015) (lf 14966898758) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731940491) (lf 3391803) (lf 118761215164496) (lf 9731940491)) (node (lf 96218878664843) (lf 954848888546885656) (lf 96218878664843) (lf 96218878664843)) (node (lf 1728595) (lf 116560715481146) (lf 1728595) (lf 1728595)) (node (lf 7584210991) (lf 1099000917779185732) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013756563) (lf 3473761) (lf 1098981670956793916) (lf 12013756563)) (node (lf 16443138197) (lf 1008926169741606936) (lf 16443138197) (lf 16443138197)) (node (lf 103367511432038939215151126) (lf 9298167932724164952142) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549861) (lf 118756383326216) (lf 16980549861) (lf 16980549861))) (node (node (lf 12550643867) (lf 963877533110681628) (lf 12550643867) (lf 12550643867)) (node (lf 106115557073053) (lf 8264916056523206393896) (lf 106115557073053) (lf 106115557073053)) (node (lf 778319) (lf 891789698409218060) (lf 778319) (lf 778319)) (node (lf 139105067180221) (lf 114359142055956) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1122313) (lf 3227925) (lf 11946131506) (lf 1122313)) (node (lf 319523) (lf 1008885487810838544) (lf 319523) (lf 319523)) (node (lf 15906463885) (lf 9298167914032467279916) (lf 15906463885) (lf 15906463885)) (node (lf 15638257833) (lf 15570108511) (lf 15638257833) (lf 15638257833))) (node (node (lf 1140973579) (lf 3260741) (lf 16375513180) (lf 1140973579)) (node (lf 59927477723179) (lf 783720896249823256) (lf 59927477723179) (lf 59927477723179)) (node (lf 8929206034056162730178) (lf 123158187999296) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13577380161132323242088) (lf 1099000918181838922) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14295408787) (lf 3178861) (lf 9003074071839315427408) (lf 14295408787)) (node (lf 35737953558553) (lf 8855211860285916020764) (lf 35737953558553) (lf 35737953558553)) (node (lf 48934106603545) (lf 9298167939321234718810) (lf 48934106603545) (lf 48934106603545)) (node (lf 2023639) (lf 8560262102494514708488) (lf 2023639) (lf 2023639))) (node (node (lf 51129237020685) (lf 878301994438541356) (lf 51129237020685) (lf 51129237020685)) (node (lf 1581121) (lf 9297996775047603634216) (lf 1581121) (lf 1581121)) (node (lf 1153045214564909216) (lf 801722103908155412) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 1007711) (lf 846758099980615700) (lf 1007711) (lf 1007711))))) (node (node (node (node (lf 1106053) (lf 8658067569) (lf 118758396592166) (lf 1106053)) (node (lf 846763051944411276) (lf 981891933365026870) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1459221260487139394) (lf 8855401018067335692328) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1990851) (lf 1099000914557960212) (lf 1990851) (lf 1990851))) (node (node (lf 1138699) (lf 3227943) (lf 118759872987196) (lf 1138699)) (node (lf 127005875314855) (lf 7822239221555506102288) (lf 127005875314855) (lf 127005875314855)) (node (lf 131405666967751) (lf 9297996782744185028662) (lf 131405666967751) (lf 131405666967751)) (node (lf 1941613) (lf 127556167467064) (lf 1941613) (lf 1941613))) (node (node (lf 10035389081661512728588) (lf 3244369) (lf 1098993765584617528) (lf 10035389081661512728588)) (node (lf 11142328850567594819598) (lf 954863182198259736) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48933972254741) (lf 123159127523406) (lf 48933972254741) (lf 48933972254741)) (node (lf 8255348851) (lf 1062977062656868447) (lf 8255348851) (lf 8255348851))) (node (node (lf 31337759301653) (lf 3252619) (lf 31337759301653) (lf 31337759301653)) (node (lf 9224227824150620029082) (lf 8265006121918684200988) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003407855819) (lf 882780300131205128) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056315) (lf 118756651761676) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630618117) (lf 3162371) (lf 8560262118987189125158) (lf 4630618117)) (node (lf 1826977) (lf 15033983072) (lf 1826977) (lf 1826977)) (node (lf 98531217821735768159698950) (lf 102266124582956) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443547845) (lf 1044940128319766570) (lf 16443547845) (lf 16443547845))) (node (node (lf 7453250302387237781643) (lf 3162419) (lf 118760544075846) (lf 7453250302387237781643)) (node (lf 11342766217) (lf 8855391997673941401616) (lf 11342766217) (lf 11342766217)) (node (lf 1513262256791076880) (lf 9298113876334496874550) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 132507057823917) (lf 1004411581708681284) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1204243) (lf 3473755) (lf 7969930291925018607676) (lf 1204243)) (node (lf 16308953267) (lf 14227767320) (lf 16308953267) (lf 16308953267)) (node (lf 1098997070630109380) (lf 138553498501216) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 13724936101522781798484) (lf 91268592222216) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 84628054252200188107194376) (lf 878301992559493136) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 106115557187757) (lf 8855392004271011168284) (lf 106115557187757) (lf 106115557187757)) (node (lf 53332555767837) (lf 1099000913752653832) (lf 53332555767837) (lf 53332555767837)) (node (lf 70926889558109) (lf 7231871355800711905300) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 4764803079) (lf 3244301) (lf 1062942977796014122) (lf 4764803079)) (node (lf 4362346521) (lf 1135026965952036954) (lf 4362346521) (lf 4362346521)) (node (lf 15772278987) (lf 138550008840236) (lf 15772278987) (lf 15772278987)) (node (lf 9076870068535266164902) (lf 13960208464) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 86321394720901) (lf 3309885) (lf 134154378182736) (lf 86321394720901)) (node (lf 129204227498123) (lf 1134992876326060056) (lf 129204227498123) (lf 129204227498123)) (node (lf 102158438002440724053245970) (lf 8265069188806141919290) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194343) (lf 108858027245638) (lf 16175194343) (lf 16175194343))) (node (node (lf 1220629) (lf 3162467) (lf 8707809066472044118084) (lf 1220629)) (node (lf 2007189) (lf 1135030259721961496) (lf 2007189) (lf 2007189)) (node (lf 119311441748119) (lf 9298122900026426048596) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007269) (lf 134149546344456) (lf 2007269) (lf 2007269))) (node (node (lf 12550627467) (lf 774711497837576227) (lf 12550627467) (lf 12550627467)) (node (lf 16980091053) (lf 7084369471799921393704) (lf 16980091053) (lf 16980091053)) (node (lf 1827023) (lf 1004417075508805644) (lf 1827023) (lf 1827023)) (node (lf 1153060609606975724) (lf 127553281785876) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 22541129293829) (lf 3375385) (lf 12616958008) (lf 22541129293829)) (node (lf 15369347241) (lf 7084252365015470014480) (lf 15369347241) (lf 15369347241)) (node (lf 15906414733) (lf 8855301942174068244526) (lf 15906414733) (lf 15906414733)) (node (lf 1080992019110461608) (lf 15838576735) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 5301985295) (lf 3211591) (lf 972875381952938034) (lf 5301985295)) (node (lf 1351139265865949226) (lf 11543085080) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 8929206034056095482002) (lf 8855365002464456196160) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13577380161132188991568) (lf 114355585384528) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 14295408773) (lf 3309933) (lf 9003056061838852423768) (lf 14295408773)) (node (lf 1405154423445192728) (lf 7822203199355556839452) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 12691792317210438565912) (lf 122609103093823) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 16577781975) (lf 7674512144379207122956) (lf 16577781975) (lf 16577781975))) (node (node (lf 85837127537679366701088780) (lf 954857684640038947) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11806492703664705601568) (lf 8265006128515753967656) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 876645) (lf 1004410478975811604) (lf 876645) (lf 876645)) (node (lf 2105595) (lf 8707745989688981749780) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 1138823) (lf 8657969217) (lf 134151559610406) (lf 1138823)) (node (lf 270351) (lf 1008913531397734458) (lf 270351) (lf 270351)) (node (lf 11953940565910645915652) (lf 9298239969427482083368) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852597349) (lf 882796792805621798) (lf 7852597349) (lf 7852597349))) (node (node (lf 5033287691) (lf 3424553) (lf 134153036005436) (lf 5033287691)) (node (lf 127005875298439) (lf 8265006115321614434320) (lf 127005875298439) (lf 127005875298439)) (node (lf 131405532684431) (lf 8265006136212335362102) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727060930605) (lf 1004410481660166204) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 114908697059469) (lf 3195219) (lf 129749620588600) (lf 114908697059469)) (node (lf 131403384971407) (lf 1135007169977434136) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327672045589) (lf 119860995244116) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577896691) (lf 76974940848136) (lf 16577896691) (lf 16577896691))) (node (node (lf 31338296188949) (lf 3375485) (lf 31338296188949) (lf 31338296188949)) (node (lf 35738222026797) (lf 116558702215196) (lf 35738222026797) (lf 35738222026797)) (node (lf 1126021967331868874) (lf 909832137216704520) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 8255135803) (lf 134149814779916) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 1122437) (lf 3227907) (lf 107763548586026) (lf 1122437)) (node (lf 1826971) (lf 16913031292) (lf 1826971) (lf 1826971)) (node (lf 1035945575865442498) (lf 9297996777246626889772) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7047274567) (lf 1826872) (lf 7047274567) (lf 7047274567))) (node (node (lf 24740957921293) (lf 3309875) (lf 134153707094086) (lf 24740957921293)) (node (lf 127554691580040) (lf 9298140877041540218896) (lf 127554691580040) (lf 127554691580040)) (node (lf 14027448465) (lf 8855446061760190873654) (lf 14027448465) (lf 14027448465)) (node (lf 16980484325) (lf 1004417079266902084) (lf 16980484325) (lf 16980484325))) (node (node (lf 5570256915) (lf 3244381) (lf 9002947960054632546364) (lf 5570256915)) (node (lf 133602945163411) (lf 16107044888) (lf 133602945163411) (lf 133602945163411)) (node (lf 1098995421161226388) (lf 8855392031758801862734) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13724936101522781798484) (lf 97865662087176) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 6107144219) (lf 981891930814890000) (lf 6107144219) (lf 6107144219)) (node (lf 12685107357) (lf 9298140883638609985564) (lf 12685107357) (lf 12685107357)) (node (lf 12839366271999406669852) (lf 765688908842614796) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 68726792364093) (lf 93468420816916) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 11208302727) (lf 3375377) (lf 9002902914162754109482) (lf 11208302727)) (node (lf 6510092321) (lf 702640708586242064) (lf 6510092321) (lf 6510092321)) (node (lf 129207314800843) (lf 8043735273822407524396) (lf 129207314800843) (lf 129207314800843)) (node (lf 1621357445551800420) (lf 14093639762) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 10537279629) (lf 3440961) (lf 129756465823826) (lf 10537279629)) (node (lf 129205167022219) (lf 864783491727163416) (lf 129205167022219) (lf 129205167022219)) (node (lf 118211795902611) (lf 8265105217603160948794) (lf 118211795902611) (lf 118211795902611)) (node (lf 16040943791) (lf 936859779543466058) (lf 16040943791) (lf 16040943791))) (node (node (lf 10182728842672787832836) (lf 3309923) (lf 8707908145663846449220) (lf 10182728842672787832836)) (node (lf 93696104730989123407855638) (lf 7084306414808068325404) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 118211661586583) (lf 8855446078252865290324) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549845) (lf 74772965163016) (lf 16980549845) (lf 16980549845))) (node (node (lf 1286173) (lf 878304193193394216) (lf 1286173) (lf 1286173)) (node (lf 532543) (lf 8264961092519480180776) (lf 532543) (lf 532543)) (node (lf 106389051217826615441096736) (lf 76972190040076) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 1139548161054703804) (lf 882786895388934164) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 9740061023700435124228) (lf 3522841) (lf 13959299128) (lf 9740061023700435124228)) (node (lf 1876141) (lf 6715371526736136437776) (lf 1876141) (lf 1876141)) (node (lf 129756332376204) (lf 117659421818926) (lf 129756332376204) (lf 129756332376204)) (node (lf 7449960523) (lf 1004406082942500914) (lf 7449960523) (lf 7449960523))) (node (node (lf 13892722831) (lf 3342663) (lf 8707836078174203740210) (lf 13892722831)) (node (lf 11611234445) (lf 1008900880973791256) (lf 11611234445) (lf 11611234445)) (node (lf 64327403610195) (lf 8265096213702441074752) (lf 64327403610195) (lf 64327403610195)) (node (lf 141303419347177) (lf 972892974609006674) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1677910023) (lf 3408241) (lf 1677910023) (lf 1677910023)) (node (lf 94902964506261946789871642) (lf 7822239228152575868956) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 14564384981) (lf 1004384089891045384) (lf 14564384981) (lf 14564384981)) (node (lf 16577896665) (lf 7969741114352389636108) (lf 16577896665) (lf 16577896665))) (node (node (lf 85837127663781805736230924) (lf 878304193596047406) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1153027620231151776) (lf 116559507521576) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 942183) (lf 1004413777510744084) (lf 942183) (lf 942183)) (node (lf 2105535) (lf 945837291782946836) (lf 2105535) (lf 2105535)))))) (node (node (node (node (node (lf 286725) (lf 2023663) (lf 97867675353126) (lf 286725)) (node (lf 103914654638229) (lf 981891932828155950) (lf 103914654638229) (lf 103914654638229)) (node (lf 614467) (lf 138549740404776) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 972858889748545556) (lf 1990885) (lf 1990885))) (node (node (lf 92918464454789) (lf 3522845) (lf 15838576696) (lf 92918464454789)) (node (lf 88859811120685952419553314) (lf 8264898028930557345808) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 44535523139599) (lf 8265096203806836424750) (lf 44535523139599) (lf 44535523139599)) (node (lf 15906726059) (lf 1044940128856637490) (lf 15906726059) (lf 15906726059))) (node (node (lf 13892968591) (lf 3293515) (lf 1098981670956531768) (lf 13892968591)) (node (lf 15906349229) (lf 11677319192) (lf 15906349229) (lf 15906349229)) (node (lf 64327135158341) (lf 9298140903429819285568) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153054011731837160) (lf 1099000918718709842) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12282159251) (lf 3539313) (lf 12282159251) (lf 12282159251)) (node (lf 103916399583387) (lf 8264979100320919928860) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398278219) (lf 12818907144) (lf 51133398278219) (lf 51133398278219)) (node (lf 17248887001) (lf 9395699724) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 1597587) (lf 17249050817) (lf 846767995585265702) (lf 1597587)) (node (lf 188431) (lf 954868679756480547) (lf 188431) (lf 188431)) (node (lf 56630687948871) (lf 6863008545114027376684) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906709733) (lf 12819185706) (lf 15906709733) (lf 15906709733))) (node (node (lf 10403029131) (lf 3391789) (lf 118760409858116) (lf 10403029131)) (node (lf 1035927981531652230) (lf 123154966773776) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8781650092016033906830) (lf 117659958689846) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13429788193594314358828) (lf 1004418178241675324) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 114909770817673) (lf 3490135) (lf 7453376421863937851452) (lf 114909770817673)) (node (lf 8781505959233624260750) (lf 12885426200) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704470319301) (lf 123159664394326) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880243) (lf 6272559592575707807752) (lf 16577880243) (lf 16577880243))) (node (node (lf 48930482233353) (lf 3359103) (lf 48930482233353) (lf 48930482233353)) (node (lf 68723570860061) (lf 138548935098396) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555817045) (lf 1004418174752014344) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846315739) (lf 1062926485121597452) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1220741) (lf 3350935) (lf 11409260586) (lf 1220741)) (node (lf 8191210140627507527822) (lf 1080977173353726030) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663051) (lf 9298023798844391161900) (lf 1663051) (lf 1663051)) (node (lf 15638257863) (lf 14966882372) (lf 15638257863) (lf 15638257863))) (node (node (lf 9887652997286160605188) (lf 3277113) (lf 129755928952906) (lf 9887652997286160605188)) (node (lf 90068884478223274941366282) (lf 837755296490422296) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16174948497) (lf 8265006138411358617658) (lf 16174948497) (lf 16174948497)) (node (lf 1957999) (lf 1044942878508122180) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 3375457) (lf 9002983988851651575868) (lf 14161191059)) (node (lf 16443220147) (lf 1080980466318344216) (lf 16443220147) (lf 16443220147)) (node (lf 65426781003847) (lf 8265123242996786741326) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664576213) (lf 111059801817096) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 6107389979) (lf 117660831105048) (lf 6107389979) (lf 6107389979)) (node (lf 12953559213) (lf 6862963506918730334248) (lf 12953559213) (lf 12953559213)) (node (lf 794719) (lf 122604942196748) (lf 794719) (lf 794719)) (node (lf 114852565098911132447113276) (lf 107762072190996) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13355901063) (lf 3522833) (lf 114361155321906) (lf 13355901063)) (node (lf 15100813457) (lf 864770297587499024) (lf 15100813457) (lf 15100813457)) (node (lf 14027415693) (lf 8265123224305089069100) (lf 14027415693) (lf 14027415693)) (node (lf 1621357445551783976) (lf 778332) (lf 1621357445551783976) (lf 1621357445551783976))) (node (node (lf 11611119757) (lf 3178821) (lf 134154915053656) (lf 11611119757)) (node (lf 1053944579064422538) (lf 1008898681950502936) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 120410953375891) (lf 116561118134336) (lf 120410953375891) (lf 120410953375891)) (node (lf 1974385) (lf 1044946171204460618) (lf 1974385) (lf 1974385))) (node (node (lf 10182981046451145187332) (lf 3260777) (lf 8707836089169320017990) (lf 10182981046451145187332)) (node (lf 1107989974220161174) (lf 7822194192156302082076) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9076798001593970114710) (lf 8855446079352376918102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986667575) (lf 9002893888271801679880) (lf 7986667575) (lf 7986667575))) (node (node (lf 51129237069837) (lf 954855485616750627) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564859) (lf 7822257249148155150376) (lf 1564859) (lf 1564859)) (node (lf 123709622460577) (lf 1004396185324437524) (lf 123709622460577) (lf 123709622460577)) (node (lf 1056863) (lf 1098959680723943444) (lf 1056863) (lf 1056863))))) (node (node (node (node (lf 155659) (lf 1958079) (lf 108862791794726) (lf 155659)) (node (lf 720662262378037388) (lf 878304194132918326) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1663171) (lf 8855392010868080934952) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 1044916484390510612) (lf 1892547) (lf 1892547))) (node (node (lf 92368171745412) (lf 3522847) (lf 111063291478076) (lf 92368171745412)) (node (lf 96218610196615) (lf 8264916043329066860560) (lf 96218610196615) (lf 96218610196615)) (node (lf 100949364644900102929432590) (lf 9298167915131978907694) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846250155) (lf 122609103093816) (lf 16846250155) (lf 16846250155))) (node (node (lf 44531361882121) (lf 3490127) (lf 1098986069003108408) (lf 44531361882121)) (node (lf 1433647) (lf 864791188308672536) (lf 1433647) (lf 1433647)) (node (lf 64327672078421) (lf 116562057658446) (lf 64327672078421) (lf 64327672078421)) (node (lf 1153054011597586640) (lf 127550328922204) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 14429905047) (lf 3277173) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109979) (lf 7600923335263932383260) (lf 138001260109979) (lf 138001260109979)) (node (lf 104576584825608357357961242) (lf 860290892048072712) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 135256306680024) (lf 111060070252556) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 1409359877) (lf 17248952545) (lf 9002893904764476096550) (lf 1409359877)) (node (lf 1319063) (lf 14228676692) (lf 1319063) (lf 1319063)) (node (lf 12027664488512300269574) (lf 7822239236948668891180) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16443613413) (lf 882798991828877354) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476885643) (lf 3440943) (lf 134153572876356) (lf 11476885643)) (node (lf 57727112241161) (lf 8265069165716397735952) (lf 57727112241161) (lf 57727112241161)) (node (lf 62127843434513) (lf 8265069186607118663734) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104127639725) (lf 1099000917242314812) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 936836693155233932) (lf 3277145) (lf 909830484996472892) (lf 936836693155233932)) (node (lf 11289920815357025861650) (lf 1080969471201902616) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 119311307415701) (lf 131956025983066) (lf 119311307415701) (lf 119311307415701)) (node (lf 9224480056519836713138) (lf 7748299118475156291592) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84628054252200188107210772) (lf 131954482479139) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 68723570745373) (lf 8855364982673246896156) (lf 68723570745373) (lf 68723570745373)) (node (lf 51133398294557) (lf 1044940126038065160) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846119099) (lf 7969930265536739541004) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1006706695) (lf 3293449) (lf 7674647268860702900266) (lf 1006706695)) (node (lf 4362346525) (lf 981902379597906006) (lf 4362346525) (lf 4362346525)) (node (lf 12175328519691862294538) (lf 119858310889516) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577781959) (lf 13557555274) (lf 16577781959) (lf 16577781959))) (node (node (lf 95118293049483) (lf 3473723) (lf 13959397456) (lf 95118293049483)) (node (lf 129204361732267) (lf 981870486713761816) (lf 129204361732267) (lf 129204361732267)) (node (lf 50033618231379) (lf 123157785346106) (lf 50033618231379) (lf 50033618231379)) (node (lf 7449927727) (lf 909835982755938374) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161240211) (lf 3490145) (lf 8707908141265799938108) (lf 14161240211)) (node (lf 1548437) (lf 1080983764853276696) (lf 1548437) (lf 1548437)) (node (lf 103367511432038939215052822) (lf 8043744303011894837332) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980549845) (lf 9127559176) (lf 16980549845) (lf 16980549845))) (node (node (lf 14698127515) (lf 981891931620196380) (lf 14698127515) (lf 14698127515)) (node (lf 139101174472877) (lf 9297933724652820332584) (lf 139101174472877) (lf 139101174472877)) (node (lf 1843423) (lf 1004411577950584844) (lf 1843423) (lf 1843423)) (node (lf 141304224719085) (lf 115458653700116) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13745036271623) (lf 3277077) (lf 127555295051826) (lf 13745036271623)) (node (lf 352291) (lf 1080943082922508304) (lf 352291) (lf 352291)) (node (lf 15906513093) (lf 7084369475098456277038) (lf 15906513093) (lf 15906513093)) (node (lf 16175145189) (lf 15571083368) (lf 16175145189) (lf 16175145189))) (node (node (lf 1140973575) (lf 3293509) (lf 129757942218856) (lf 1140973575)) (node (lf 59926403964941) (lf 819749693805658136) (lf 59926403964941) (lf 59926403964941)) (node (lf 8043744303020015894674) (lf 131954281152576) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13577312605488510992464) (lf 945870277333106768) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10537312389) (lf 3195245) (lf 8560262143176444936274) (lf 10537312389)) (node (lf 31339772715033) (lf 9297933718055750565916) (lf 31339772715033) (lf 31339772715033)) (node (lf 53332287348761) (lf 9298239996915272777818) (lf 53332287348761) (lf 53332287348761)) (node (lf 2023607) (lf 8707836055084459556872) (lf 2023607) (lf 2023607))) (node (node (lf 51131384569877) (lf 11543085091) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806208975238779568160) (lf 105564391079976) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1153045214564843680) (lf 1004400583371014164) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 974959) (lf 7748515297854340235284) (lf 974959) (lf 974959))))) (node (node (node (node (lf 1138821) (lf 8658067553) (lf 11140825126) (lf 1138821)) (node (lf 846764701413179532) (lf 1008913531129298998) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1459212463387459588) (lf 8855419032465845207080) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1089999768121016514) (lf 12819152934) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 1812045835) (lf 3260711) (lf 12617220156) (lf 1812045835)) (node (lf 127004935774343) (lf 102264245534736) (lf 127004935774343) (lf 127004935774343)) (node (lf 114912858267791) (lf 105565330604086) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727060930667) (lf 129757338239032) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10035389081661512728584) (lf 3260753) (lf 118753430536248) (lf 10035389081661512728584)) (node (lf 91277957943849737030778894) (lf 963870381587218456) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 64327403610133) (lf 131955220676686) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852679251) (lf 1099005865245966440) (lf 7852679251) (lf 7852679251))) (node (node (lf 48929945346069) (lf 3449251) (lf 48929945346069) (lf 48929945346069)) (node (lf 9224227824150619963546) (lf 8855301932278463594524) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 120410684874907) (lf 1004410478170505224) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615731) (lf 9395994636) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 4630683653) (lf 3187075) (lf 97867943788586) (lf 4630683653)) (node (lf 1269911) (lf 16107044899) (lf 1269911) (lf 1269911)) (node (lf 127008023109831) (lf 7822257251347178405932) (lf 127008023109831) (lf 127008023109831)) (node (lf 2007269) (lf 1062942977796333610) (lf 2007269) (lf 2007269))) (node (node (lf 1155085) (lf 3195187) (lf 13288308806) (lf 1155085)) (node (lf 15637749927) (lf 9298113855443775946768) (lf 15637749927) (lf 15637749927)) (node (lf 1513271052884099088) (lf 8265105215404137693238) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16980517101) (lf 909834883244310596) (lf 16980517101) (lf 16980517101))) (node (node (lf 1812111379) (lf 3490139) (lf 936852082760745020) (lf 1812111379)) (node (lf 12550824083) (lf 14362001432) (lf 12550824083) (lf 12550824083)) (node (lf 972894631594852500) (lf 138554572243056) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1675407238955417700) (lf 7969741112153366380552) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 1269787) (lf 878304191582781456) (lf 1269787) (lf 1269787)) (node (lf 106115557187741) (lf 9298113862040845713436) (lf 106115557187741) (lf 106115557187741)) (node (lf 68725987057693) (lf 666609717040283660) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329366109) (lf 7748380189865518874644) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 4765048839) (lf 3260685) (lf 7305793452179133595690) (lf 4765048839)) (node (lf 6509830169) (lf 1080987068958376032) (lf 6509830169) (lf 6509830169)) (node (lf 13893197963) (lf 7822347323339725979692) (lf 13893197963) (lf 13893197963)) (node (lf 1908841) (lf 13959422032) (lf 1908841) (lf 1908841))) (node (node (lf 95117487743109) (lf 3350935) (lf 118761349382226) (lf 95117487743109)) (node (lf 102816082649227) (lf 774711497837576216) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438020455122562727954) (lf 7896161328929044070458) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16175194319) (lf 1044943978019749958) (lf 16175194319) (lf 16175194319))) (node (node (lf 15944596496403) (lf 3195235) (lf 8707836088069808390212) (lf 15944596496403)) (node (lf 134153036513428) (lf 6346436651858344083484) (lf 134153036513428) (lf 134153036513428)) (node (lf 135804250415303) (lf 8265123246295321624660) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007253) (lf 846751500763332616) (lf 2007253) (lf 2007253))) (node (node (lf 14698111115) (lf 774711499381112872) (lf 14698111115) (lf 14698111115)) (node (lf 16980091037) (lf 100066832859176) (lf 16980091037) (lf 16980091037)) (node (lf 1843297) (lf 945832893937762316) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345131196) (lf 129752305074196) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 22541666230281) (lf 3408153) (lf 13153894456) (lf 22541666230281)) (node (lf 1384581) (lf 85771570872336) (lf 1384581) (lf 1384581)) (node (lf 129756332376260) (lf 9298023799943902789678) (lf 129756332376260) (lf 129756332376260)) (node (lf 1925227) (lf 16376127604) (lf 1925227) (lf 1925227))) (node (node (lf 9731956875) (lf 3227975) (lf 7969840214434912895026) (lf 9731956875)) (node (lf 11068532865973856059404) (lf 927836086473162776) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1744981) (lf 9298086860234290741312) (lf 1744981) (lf 1744981)) (node (lf 132507192107241) (lf 1062963868517261392) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 954848892909928580) (lf 3342701) (lf 9003074076237361938520) (lf 954848892909928580)) (node (lf 1405158271937216536) (lf 8855220867485170778140) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 1549287205854937112) (lf 630578720997998600) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 16577781943) (lf 7969660049559096819724) (lf 16577781943) (lf 16577781943))) (node (node (lf 85837127663781805736280084) (lf 954857684640227372) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806492703664705568800) (lf 8855301938875533361192) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 942181) (lf 891794096455729172) (lf 942181) (lf 942181)) (node (lf 2105591) (lf 7969930269934786052116) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 1204359) (lf 8657838145) (lf 882796790993584166) (lf 1204359)) (node (lf 778273) (lf 1080971125435793466) (lf 778273) (lf 778273)) (node (lf 15369674949) (lf 7084333445201925619756) (lf 15369674949) (lf 15369674949)) (node (lf 7047258181) (lf 1004410480183771174) (lf 7047258181) (lf 7047258181))) (node (node (lf 2885902347) (lf 3162411) (lf 108864805060676) (lf 2885902347)) (node (lf 819750800968704134) (lf 113259361976336) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8781650092566125297862) (lf 8855301946572114755638) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13429788193594314408036) (lf 1004411581171810364) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 114908697059465) (lf 3227987) (lf 1062977062656868408) (lf 114908697059465)) (node (lf 855780147877691534) (lf 864793387331960856) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135043605) (lf 123159530176596) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846332147) (lf 630578718380752904) (lf 16846332147) (lf 16846332147))) (node (node (lf 31337759285257) (lf 3391869) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738222026781) (lf 117658213859356) (lf 35738222026781) (lf 35738222026781)) (node (lf 999919527894007962) (lf 909801897895477256) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 16980599027) (lf 846753699786588172) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 13221568645) (lf 3285391) (lf 111062083518506) (lf 13221568645)) (node (lf 1237135) (lf 954876383787122766) (lf 1237135) (lf 1237135)) (node (lf 963883583311200390) (lf 105564659515436) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7047274535) (lf 12616982588) (lf 7047274535) (lf 7047274535))) (node (node (lf 9887580933094851559428) (lf 3326259) (lf 114362765934666) (lf 9887580933094851559428)) (node (lf 1400875) (lf 756690501989793816) (lf 1400875) (lf 1400875)) (node (lf 123709085573265) (lf 9298167919530025418806) (lf 123709085573265) (lf 123709085573265)) (node (lf 139104127590573) (lf 945863680263340100) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5570453523) (lf 3277149) (lf 7969939299124273365052) (lf 5570453523)) (node (lf 133603213598867) (lf 16912449560) (lf 133603213598867) (lf 133603213598867)) (node (lf 1098997070629994644) (lf 9298113889528636407886) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1675407238955302996) (lf 9127264264) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 3959644179) (lf 1008913528579162128) (lf 3959644179) (lf 3959644179)) (node (lf 16980091067) (lf 8855446047466539712540) (lf 16980091067) (lf 16980091067)) (node (lf 12839492374438441861148) (lf 9395757068) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 114852675792889672658419804) (lf 765693304271880212) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 13355786375) (lf 3408145) (lf 7969930282029413957674) (lf 13355786375)) (node (lf 10805813393) (lf 756683904919994384) (lf 10805813393) (lf 10805813393)) (node (lf 129206509461643) (lf 8265096202707324796972) (lf 129206509461643) (lf 129206509461643)) (node (lf 13282160193960349040680) (lf 14496235583) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 11611021453) (lf 3473729) (lf 134154512400466) (lf 11611021453)) (node (lf 837765199746654346) (lf 11274616856) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 133605361361107) (lf 8855419042361449857082) (lf 133605361361107) (lf 133605361361107)) (node (lf 16040911055) (lf 1004417079669555274) (lf 16040911055) (lf 16040911055))) (node (node (lf 83418980732527781374738436) (lf 3342691) (lf 9003056050843736145988) (lf 83418980732527781374738436)) (node (lf 93696104730989123407757334) (lf 92369446043676) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061571270) (lf 9298167936022699835476) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023543) (lf 1062924286098341896) (lf 2023543) (lf 2023543))) (node (node (lf 15944730714125) (lf 11274616867) (lf 15944730714125) (lf 15944730714125)) (node (lf 516155) (lf 8855256902879259574312) (lf 516155) (lf 516155)) (node (lf 106390194929471084095537184) (lf 1044912086343999500) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1153060609204256956) (lf 945837291111645204) (lf 1153060609204256956) (lf 1153060609204256956)))) (node (node (node (lf 9740061028098481635332) (lf 3375389) (lf 14093533240) (lf 9740061028098481635332)) (node (lf 125355869667460) (lf 6862945479326081286160) (lf 125355869667460) (lf 125355869667460)) (node (lf 129755929673868) (lf 119858445107246) (lf 129755929673868) (lf 129755929673868)) (node (lf 7181262891) (lf 1004410480989077554) (lf 7181262891) (lf 7181262891))) (node (node (lf 11745222795) (lf 3162443) (lf 972880879511109688) (lf 11745222795)) (node (lf 15906218155) (lf 1080958476085461016) (lf 15906218155) (lf 15906218155)) (node (lf 48933972369429) (lf 8855392024062220468288) (lf 48933972369429) (lf 48933972369429)) (node (lf 132507057856721) (lf 1004421478253002834) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3691192343) (lf 3441009) (lf 3691192343) (lf 3691192343)) (node (lf 94905178124558541550665754) (lf 9297978754052024352796) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101272279) (lf 1004393985495842824) (lf 15101272279) (lf 15101272279)) (node (lf 16577798361) (lf 93467883945996) (lf 16577798361) (lf 16577798361))) (node (node (lf 86322065875085) (lf 13087653934) (lf 86322065875085) (lf 86322065875085)) (node (lf 140750441922720) (lf 117659019165736) (lf 140750441922720) (lf 140750441922720)) (node (lf 942187) (lf 936830092729516052) (lf 942187) (lf 942187)) (node (lf 2056439) (lf 8707809040083765051412) (lf 2056439) (lf 2056439)))))))
set_option maxRecDepth 524288 in
private def p39219 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdac562502d8f461f627dbcb27192e0dbc5f744f1882213c27dacfb51f6e147c8164fb58a16141c7da52bd875216d495352bb87d603ec8e452b98c0609fa95bc649247e005415252b5849e0e7c959c1bb03ed4ac60eb80f7048d221e4728886a54f09749535025838e1e74267858e9f731e941c945e38b8e178a211c03f08453df67dc902503d63df2957c6d50da6185a956c5c704a216d42ef51958c724652955c7f70ffe1f52819c403006e058c92f841a89e31cb4278502f90461ae43eb4fbb9f7640cc284902ea55342bc7ec850921bd13c60a884f0a54f171c40f85df24264642952c40f0d22185a951c043061209fa950c60f00420a921cac3e707294a7e01e805d0111229633d80990c020b1c4af88d711494a760a384f2a537006c0108088a533017415252978ba2174c27652958ca21934408432d84e20cb2949c411028e13c2948c7a50729481e4119206a51f1044278528d96220dac593528b8c7a0154331807f251325a4427c945109d4a1e41092272492185c34087d6a50b0da40c5808ea50710343238440a38b192415048aba38a22aa940c0f106290e5e1f38396a4ff0f9c3d28396a4fb0734109527b8d2202cc172527984be036c097432587d60c9293bc3e504c20fe27bfcf7f1f120bb47cd52758c3e198a939c32124e31b8436e8616a4df150c2bb44178806105a7bbcf77035206847b94f779f46067c7bb43ff90660ffa936c61f083549ae1b382a6a0a73cfc0878f869f7f3f0c79f81a121013cee79d8fbf0342414a934c7ff0fea1e42933c8150f8546ce203867f2366498a932c0350839498e13780a305911076311841c91df25144774871928a21c2930c40303da4784902925f91e221ce46b8872a32b012c13f48a18c1618343d848958ca64652431c833098a17ba0c1c4b104b6206c2e386cd07c603c41bc8947129a26a44c188891156269c431898124b60c5408a81170de21bcc15f863f00a60264016867b0c360b2445188a1128a26544208959112a004c300828b03061d8c11587f3036e1e541cb525d906609a41fe525b8d9a0f8c0788312a4b303ec09743d187a2495e41383fc87eb205c1ee825d07560fd292ac6cd0d3a1bc2929c81907e549462e3881b09621782927c26507f949362018623083147f604c91fca37b18848de524b8e32145c09c8163065a04cc4345249a44e2084408524784ce488a45ac1a10a2e058a099c999116904b609982310259491607e812aa487054427a435d87c20d72920c84b11d148fe316827ea41f0f74907523d80621062827c26f04e2413a91dc56b0ade2d2219ec02923320cf41b352398c5a48de17e9235808609fa919c3dd1036484490c923191b248be4d488aaa45b08cc121812a83eb171c2f081f524572524440c9a1110148a68e2890aa44f1e843cf8616a44b0994911c0fb0261488634486e4a43f0f9441683fea43b0f941ff521b8d9a1bca90cc6cd05060c52251c5d5020e128a90bc7a709be168290ac5c704ba483c2f0921391c2253e4a8894ea4230f841b5920f84ba0fda906c041028200a2905c79d038e0dfa904c3e70f5a481e36988108bdb173c2f642178e9e1f6210ac215045a085a8fcc60123f21a92902c51f02720592901c64100ae10ca900c0af0c1e182c17381d10051212e4cd884a8f271b64385478f8f261fdc3c751ff8f6e1a928fec02d021e03028fdc83711cd47e64b6899912a947de3db851d0e7947d6084808a90df19e4350483f91da20fc4378164a3e703a40ff8205048d47c61c38246a3df10648f6c6a523d723ac4b8c99512e147a6104812101d1479e3dc873ca3cb20fc4c7873ca3c71de40c7836691ff23fc4cc88e6a3c3189401b851f0839477e285813b02c947763bc818f0ac5476e128822b0bbe22244d48946a3b3102438b813b09ad475e4bc886ea3ab23fc4cc8852a3a71dec3c08810a3a307b406351cf8976473636b870aa39708c41178325100e0da28e4c6d906491c3e3d185a0812702a407440918126005404845f18b9e17c2353c77f0f0e2042351c6a70bea1a8a384c7090ff21c3a8e3c6790d4947063d68392800f001c00291c68283050c0a08246a36f22d44cc89889123198c8e0889089471b8c251432387d60c8a3efc5d50dc6129a3eec7dd0fea1f7a004c009000646da8e3c7190659226e2ea84a2908f211c44d48fb928a23ea8e2c9a912f5470e4c488f3933223fa41bc83711e547064cc8960913f266444f51bf91ea24028dec7b90d49248641f8920a377002400091b98c7a10c24b1c663107720ec4b148bb907e22ea47ac83b11e946de33c844ca36b240c4ca891e9127224c4cd88b6a367113442188a2a36323fc4cc896ca35f205437949079336224a18fc3eb063d210e4218906a35b14bc8d351ab933222428d4c891133223128d3c40b084522e645c91a5932a22828d1c63f0cc5468608c919f929a46764c18862a33706240c68028a333062c0c3802887fb0f941fe519781e2045a8cac0690549464e2e884bb08a6128a114c22904461e6c1c087c5119626a44ce519187ba0fd28c7c085010e00a28c6c22f046e084a8c5c61d0e69462611882390425461e3fe87f5039a0e528c2d09b0dd242628c1d0710dd241ba881d1030dd244128c0c06100ca091a7fec4fb0a1a3ff28bfc4030a2a105a8bec2f105da3dfa8bdc25d07e5) (ReplayFast.packedGroup 6 0x14fa991c25126454ce622b80b4a617114c25151cb8f36472c36682c1133b25ec91788cb26160c4a114c79b0f8a08a44ce922f06254cde229933583b21ebc2d1533382b607da998c0df025d21f60d6887d12711bd61c082bf06451bbe37a87e50ddd4cbe127932d903a4642995c86511c14ca607d8322a64f464417c88a911bd4c9640f91908eb31af43ac87d4a6474944990d22b03f14c7e40f9191263b484c2f0531b81e6123298cc9790de54c5e965873ea62b037c240531391c6261a988c267098a17ba43bc88110ed4c3e840851320ed4c3698185e290f721ec470530b84460e02984c799260f133c2c753058bc24c0e4a78984a603242c42e52ff8db20c8a97ec6e306454bee368831489fb13f495452f9924223b297bc7990b1d4bd62ef92f38f8a4bc64af8948a5df4944976d19f022d0ffe1f283fea5d723bc44652e9830206ba973c845128d4b36130921ca563016402d8246a50b210444651a189624684928528184561fca939c1150de2219e4338986a4db1b5c2524089807203a400e8088a4c31894966525581e6045a929c8170b6e177a925c5071f8d48f678e8f5305de3ce290ac9790de1484636c832091a7234c4a9520791960dfa902c2bf070147fe7a986231e8547f63e186210f89060e1f38182a3e701048f948a584de229219ec3e90679476e2e391daa3df100c8f751f787d24a128f4c3eb24e54746138924a83eb09440fa48b5805e22d28e5c81524a946e601991d0a36718848fb51978c4247fa8bfc3dd242945ee2e892b0a04b172481249ab806249b24d4c7a1240d269e05191b293430f8c94048638b9e218a4cfc3dd24a51076201841c9337100c91e4999806e49824cbc2ef23f9265611991ca931f10148dc4983903e48424c0c03923d1254601b9204842f208410b43f787ba0fda189c3e306250b2613782c8858f09bc1634451880e11424a2c259232d17862e385e0885b10142164433880a10ca1afc3e106bd0a2e136828a850f09b4143428984da0a22142c26d05090c561f18314889b101c226431787c60c5a188c3e306210cbe138832e926f0f748bd43f387ba0fca1f8c3dd07e10fbe1ee83ee8833100c20c48e5806e45fa20ac4030829135620484d4885f10142174431880a10c221ac4050869134620484d089a7102426945918b921642246c5cd091916362e4858c9113239444448e391ca238a469c8e511a521f6472887c90cf2394433422b92a208aa442c9511109243e4a8890e91af254449b486592a2219243dc95110f5004e46b801290b7235c42d485191ae214245fc8d7117d21064a28840928325144a04919928a246242cc94510b125e64c18980921b260c48648b1930622c2454c983115124964cb892492bf26844cf4933934224ca466c9a11199229e4d088a692b726a44ad484593522112498c9a91261242e4d4890a919726a446548c1935223024aec979131d24fe4bc893e925f25e449748c792f2231a49ec995127924564ca8914920726544814855932a2152495c99b1255244e4cd891292ab26644aa4835933220d248dc99912351fce4d587f292b7269c3f9460192b618024acc9590c01255e4ab860092ab2554300488f92be1802446c95d0c0108ae446822a9117222c1154889911e08aa422c8890455004e422801290832104009483d907a004a41cc839002520d641a8012a5cb1184248848087070f7c1c1437d87be0df21bfc3df06fd0e061ef83808b2717242c9458f8b92163a2a6c5cb0a99152e2e5854a8a9f172c2a7448f8b9a123a225c4070895113e203844e8893101c22444d78812135a2efc5c70bbd17762e385dc9ffb14547fe515384ba454a95bc2b7256d3ee61f38fb88847102c211470f8ba21c3a94fc2b5253d0ffe13483fea5230f9c948529d88224a72928c25b24a1483e40f920ea4c719fc93152438e5a490a8f0c40323c14b8e13185eca4170f7c9055203880a480a90bc5d1242d47261f591c8a5c318ac8d651c187ce4702190c3eb06410c9e1f58326894f1754253459d8ba21672230c40f08c112862ea84a0893f175424f44a58baa12921b2c3e906c90da61f4836889db1044276439987ce0e621c9c3e707250e461f3839089eb104427a44ef882213ba221c40d0885159e2e985668acb174c2b245638ba6158a1b1c3e906c50d9e1f48366888b10342224441881a110221ec40d087910fe206843e89e71044279455f8ba6157a2b0c5d30ac10fee1f283fa87f30f941fc51938dae464a2d2c5d10b4916862e885a08b3f17442cf45a38ba2168a2f5c5cf0bd517a62e785e88bdf173c2f752c3881a4b0a951c63325454a5e208929687a309841e851dd8ba647728f1c3e923c54b7e0d792dd929621e64cb8878a5b700dc20d52d982ca4b5e92f841a913b265c44e492792a2249a461c99711854b5684387b921114b4e36c8706a5a301dc79f52cf839a0832966c73b08364b2e47789909f7704e48194fb59f6a3eea964c26107f94b1e4388990a58b1944324878aa58701a43298444a583040c07f8028a57f48ac956441b8806106a95ac01b0c1209fa946c60f00420a8a8a9c5c7103e177a7fdcfd3212e07ac7cb4ff1903e15c42da815b255a48ac95a44fd9fe213f428b85131fdd3fc67fd850b0a0e3fc27fdcffb0a3e454a7dbcfb7251a2b7c1b68bd6a51b0dc49464ac586e2)) (q (ReplayFast.packedGroup 6 0x536640e936184b24d8254fd4d9153e34542578aa6953f12c42558a9ea9b32aa468b84ad1a65535e306844109d2159a393c72b0e4d53563cd87c4a81f00a4960940ea9a70c8c19282cf0522185aa68c7f70ac9533e118889aa99b20d44348162a77703d49dd54cb8fee201c38354c981ba531e12f8212a98b014c018807f2482105aa61c1d90f5e1682a60c8210e9e1e32a1dc817287552fe415878ca97b03dc07c8028a97720ac97154b9904a17baa5bd32b07ed52d62be9404a96706ec1bfc79b06fd505613494148787209436183c30fb552c640b85a90bc152be41585eca95b0f341fe53d384b612b49e954ab8ece06141af5395875e0b049ca54a98b6e07e2a53c26507f152962628d3495ef12ac57b54a3a33200a41998366a943099490f520d815248327f2cf5f03423f92a4fc5b10b5e357aa4ec4ab17494c8612881bd0b564c842ef4b6f83da2d7a5b4cb6918d216ac5b74b698b5216dc5b4549b8d3a1f22a4cc18f0acd4de612b9378a92f16a456a54958f324bcaa49c3c924ed52460a7814b048d523e01f808ea91b13642af548b842649f40e582e4a913099490e5487802e00740474cdf8f361e6466f548584ca520e418921ca9030f2c92b547f87ce0734123547d839a0e5aa3dc1cf08b2168aa3cc0e308421202a3bc5b30ae24a9aa3ad377287e00a2a39c81b0d3a1e642d487c4a8e30a3419353e385c61b6c9f1546f81ba04b2a36c6e3020e129299cc1cb02024ce21aec18506b951ae1038140a8d30e04a329190a64b0b041ce879d038e4c94a33c38128cb233446d5463815251829fbd3f70831518634382e2a8bf48c418953c3878a4f0aa2ec25d2649516e12c925b103a516691788d907ed515e3ce9416a78b256c9e2545581e609342569453a73e51468cf8114a7a3206c12d93d0a89f040c14c8324a7934f2408a544d807203a2a25c4d90ac54b9e2e3856f03024b9c2f1544980a60a2aa18c6e32861511e34782e4a88b1e643e25419a83207daa21c03b01152436486894ca883039c1e0927ca87f07240b5820ea87b063c2b2543b8bbe4bc43e1543989ea14f2114c2c104514bce40b92f2a86f4b04192542ba85613643ff85a0a86b1044207859ea86720041925431820e0c92a0bc2c124b6505c1c0542f8582496aa16c1cd04210d763b3835ca85713642cf856308b6466aa14c4a324f64bf2a13c45b03ae168aa10c453284121de43b81f2a84b2054126869d284702f49395301a602045aa10c7f50ff2507e2d1941d8472226aa04d21d0fee1fe4a04541b910e07e2a0cc88511a1505e46688aca82b20cc2f75413910e1f0aa08c04101d1503e1668322a81b06f42c7540b8472168a4abc83b12ad501e1468321063e201ca035409851a0c94a03c23f06d1501626c91dca807194c0348442a80313642215399876a4e629ffc2cb25fb041c97e53fd81824fee42d88f091470b24029884111454fe63f587c4a7ef198c9fac83b11d14fce06e9244a7e31eb41698396a7730f9c9dc53ef80764ac401453eda5e2177a9f5c45308f14fa611c8130a7cf0ea49eb53e590f223741fb53e38d22226a99ec7a326794f8629991a6a63f097498f535385c60b7c3489352a7bf1814171454b8ade06042f1854b27bb24944a553db926625229ecc077022d4f5e8c881f927ab221447053d381e604529e8c6cb01e649ca9cec82526894e669ce82cb07fa08b41189398a79f07240e5918ea72706ec9c952198d9a486445586f0a79b07240e58028a7970a0415e5393874e4e4a92bc26524ad4f268ce888aa78f0a041b453c592f61bc29e1c1cd24fd4ece36680f1128e2534917919d12f2496c9d98114a7831a949dfc85b12ed4ef63b88810a7771b4424653b98f520e54393c72710214ede130883107f94ed63688312a7670bbc37853b191c2253c2f153af908622329d6c03501894eae02f808aa7531eb41cb53a789b216843ff8562a74b0eb440c9190a74709349cf86cf874e1b3a9d0c0f102294e7e2db88170bc14e7616587f50ff20e5c11c9358a73725344bc919d128e48bc07886cd243626841578116a7334d649cbc801072d4e560dd93938f360e029c8c68705c14e3e31a91a6a71b20bc9a2538b90324e1a9c4c8310e194e1e8c893858f8a4e0e4af88daa703464c22981050202167c27080288deb03ac11186f4a6ff216c447537d8f464dee0e7933ca61b4c3437853798bc64b740d9537781c605c41075375817a4db29abc81d26ad4dce4129310a6e30c7c19286dd05c9218643c8860a6df467c2f1536d81e20b0408a925b26d748bc42e5369a3320da29b3c5b70d694c8e3d785a48d6b094425880bd24a24c8c4a68223233a0452185c30b0259035e35a86168197035c06580288d9f1e6c0dd83df0b6e205c12885c7128e2524465888112be0e041bf81f703f21f143e191fd013219ec38c81390d4225b444f813312aa0b1c19687650d9e256a9b2c4b1263d4d8e4179310a6371b2c98d5361a3224cac08a433f8f520cfa9afc0f902610cfe0e8833f07314d763669356a6b703ec9acc2cb06454d5e9979355a6261bc29a9c1d90b45221e44389a4a6a3071c3ce8380a69f114c2cf534d85c60e62979d2f30bc14d2e32482a2a6934cac8c85347830206ca9a2c2630bdd4d0e0e785a2a68308e4095533f837a16c43cc8590a67b114c2d1533b8fa6) (q (ReplayFast.packedGroup 6 0x174047496792ba259aa89d51312d156262e985d12b09561e3909296ab0b051c27752438822490aac1c05f087d4b8e41292e2ab032edc5d8c5a9176155fe3d781d9072d55f61d683a7163d4e1e40c8799270d55ee261938caaf30efc948549da93a2e6aa4bcacf292e2b42abbc527084555d64148790aae7179c09384caaae34fd4330556f8c3e55b61568662a68308b49a0556b90564c42144c057051155a62ff84d6aacf0594ab2d1d710ad558e400859caac320a43c488070e09557e0f591deaabb1e8c2ce555b81360302aacc409027a025c41a55578eda160aaaac09b2aa1554e31e80550861554633c844c9b2718f46c94ed19da207ac4c8887123bd553e3d287d6aa9b18fca24554b8c7a198a491c9232a9321cc0b155478eb61f5aa4cc7792931550e16881d5072154c69d2952d908a23629ebc24f27ad54ae09f871b09ad1fcea9687f2aa53068403f5509801e0cbaa80c67b0d4953764b488ef082946ee4ae8972911f0cbc45f888e987b0eb461e4e318b0e135a423c84711e12b660cf8ad89c5717f41964de5a37625d435242c3a9ba0d0c16183492a52543c7218de91cb6390476891bb132136060cf903285870d2c73b8e43058639ca581c2fd29e90b0ea948dc11c1a1cc4a8787fd10164a8c1a482c31bca38c471580370a3e04eca808163033e2c0c6c05501a3ae23b48f042c39c760c2495184030e621ff44058de91cb600dc28f871702760b0c581c2bb0f150b0e6f4800904da0fa41f58d8700a6067c0b1950910d2540441a8aef05862c0aa94d4dd0c4a390aa6ec34b1ced48ce33d86a0a3cf213c03f51bf8a12396a8ddc8ef23c101e6029819f00f13b46285871723cd3b1e2a7842509493ae6283873a9d63142420d4eab8cf6465a72ac09b0b0e113a6c9c0551b25392631e8e178dd219826d7d2890cc1364e24284309b17026c22640099c2e550c6c58daf1b1600240188ec71c2d00267558d930d2a551c70b9529101e090c3fe82332a96002423584670bde3ae4252870502622a7a004ce172a52393c7248d931b16002472a84711c8500262428009237e46ea755d5431c2d364e6c58d931c2e550c6d7cd87005a37026c9ce171d5600c47634d8b9b5e364c6c58eab9c8611d47394d8b9b26362c1548daf2a8e385ca9495431cd639247218d8708e211ac02a8eab1caa393c4b084852a55364e6c58daf2a8e364c7358e731c2e550c1548eb112d2213c7688e431b0e38ec025863900aa01fc0cf81a91bd246b47304ed19c2e54a47244eb19c2e0aa4a948e491d5718f430d86629b4718f43304d9d80ba510a6c9cd8b1b5e551c7358e4308d211bc70b95430552364c6e08e172a52361ca98807d109220dc7248e551c9e12144c74d939c2e550c1218233025254a46c9846f1b39364e6c980551d61367640795470ffa385c38695431b0e015470b95291da2090c40784a50ffa08cc2f78a9e9b1736bc6c54d99a37e11326c5cd8b07ce0fac70b83e90542182c14f801d05ce389a6c5cd8b2a95363e07a92329b17368c70b8eab05d20fac1f483e70542182c14f801d05ce5454a6e95472a52090c11981292a920c1caa68d991b26362c6c7846f08d23672aa6c3e7046608ec7218e391c823704237837b04263994a9881f114e555263fe880b061a0d443c54da39c2e3aaca8a9547101e1ff418483050e0e55226cec37b1b46367424289a6aa9338e472184710ffa20143ed83e71caa39cc7208e650dd20dec3de8ce29b5f385caa18d872a965524aa58e170826551c6d7899b11d220eca9494ef1c91552eaa38e6aaa930ac471d55479c2e0fa41f582b723895516390928eaa4b18a429691a6a57314e48d34f178062106c920807c9e270ac476bc8e9107649d24abc71912ad3aae1f483eb053e00547554ec7aa86361a755c3e907d64ae41504e95802a09fa743c3e707d20fac71ac2e12a4a0b7a6d7d5451d8e188c7898daf1c6a383617f95029b5f551476386251e2e54a476b95431b5e00c42fb8e951b5e0f9c1f483e506960d441aa8e871d5638341bd819f02722c7c586832f06d622f4427953caa8b187c7215543856a5372aa0c7192a7f257439d4fbb8a3e3eeaa9ec05500fd54561f383e907d60a7c150801f2a2954ee02a819f00fd54e604c80c0aa6f1a4405982e6aa6b255c33155338cfe1132a98c10f1ca954563068340916b04e4a8a92c71169545630e951491f3248447c552f8c3a4a2aa96c5cd01ea08aaa8ac7192a2954ae41b898eaa530fa41f595278ca601a415355258c1600741535523a7aa07daa90c1a900fd547e31e842caa3b1544a8dc05f08855466051867f089d545e04d80c4aa2b145c39d551391de1062a88c475041d543e1f383e92a1b05443968340a5c30124970550b92e21a92a84c3e707d60f9458f8b0505822bcaa7ac3e707d653d2a83c19f251554160258639234d540e1f383eb272154061b694fca9ff1c6409c94ff065a04cc4c4873aa9ff0dbca7ec163258e1ceaa7dc37b192a2fb41b58ccaa9f3026406253e180924f82a7bc62b234d53d605482dea9e718f4a78c055086553be31e9274a9db154494954eb8aa2191c22154e98e3604fc26a54e78c6a14b421153e18c6a4f82a72c049234d538e38c873aa9c318ac21154df8e424a72a6ec3e907d6017414f526d898249b2a6dc3df0f36256a460c8c111b1) (ReplayFast.packedGroup 6 0x4ba0fdc1bd283651120dac1fb043207f20d8c1b5043606c2b60c22103ed59be2208103063d5376b5880692cdd49d6a6e9274ad7f33bc655836d16795af60e8918ead7701941524bdf95d22fdc1b68bdead53029cb5456b9807e022a60cc05b0acd303e5748c0f0ae23062b5bc4c51a655ad63d9873cad6715bc69456b180d20a8a920d24101055a8607f96a0ad5f014cb4856a584725a9418f56ad80ce156422156ab89b214d2ad8c0152b615aa610180e8a76309749d8567f802e59fab53c7f9100e1d54338878aad4b0e1c0579370ad470e1c17256a181520c7ab4fc23f02514ec640f93b1126d5a76944807cad371604265569980aa5a42b4bc02301d15a56a4884f4818f0a341b440c3818e000c061569180625a42b49c05f25055a4603e968fa482266ab46c0fb2d17097c06e8128ad1307341ca568781f60c7a375c94d12f21baab42c96911de5952b41cbc9179e0e845e3568184be04c2b3fc01d011559f61168239025159ee12f820cacf300dc28f96778e324982b3ac05f088159ce60e83ab17ed59c638c8139065d59be371962caae355c420c566d892a58b2423c847083159ae5fc83af16b959a612f8128abfb04e4afe5667815e0b8aaa3c8010ff2551a447c409111d569e28595a6a7ef187c9fb4d818c3e3602b32c581295d534e93894d2a5cf095c97348a585de229219ec615067947be31191eeacc7187439d55cf8a02573aaf9c5052be51cd631087349d6300dc7584079855601e2b30c61b1c2d597e01a84189da3188476854958b525252a4dc81529354f4625793d0a9530944a54535d903a4d728e5c3a523955976289964eac5f190cb1756018b565802718c5051c614b6e30f92daaadf18fcab7555f8066557aacdc0350835392630d8e489acb566c6b2565b8c46471aa4fc5ab293d4d9e1d79366a6cb096c9b2565385de594a149c18b052558fe1d4932ea7e712f49f9554d855e5532abbc6352aed52ce1d394b2a9db1494a7643c38f4a0f0a9d2c24f27494e7e128939ea4cb100c93249ab880626aa431c26510c524de40f8936ac2f00f4b1f54df8972585aa31c30328c514ae29594deacb31604a5d526d81fa49b2b2bc22d047204bab2ac61f1335594e04c867b058d594628a841aac9f189420d564da6e20b7ab25c45702021282a1ec779287959263218645102152b613094acac8f18b415e43c187825916165957eac8702a40528322ac8334b455284ad1a2558fe15d923eac7b073c2d0563b84c617aab1cc80710021cbc95756338f4e58cab1bc067087d58d611b822f041d58ce0e784e50b41535e00f818929ad58c63448460ac5f1a043138616ac5b192c220562b80c6091a149c29306d158a669a96279a4615c459f5231a4622682b12c25f01f2091ab11c5d501fa091ab10c255035d271e4e38616ac3f093c12c825514b9573e2c395cf0b82587649e891eac370f3c92b56198db6185ab0bc4532c2b50842f7822d0462168cb09c80111354f9e128881f27cd45fe40f917eac231a7440a86f0ac1f03cc25786cb091d583613488330bd9582e05482e4ac131fe440087d4ac0f20843c4533184ca4cc29f9c25f27e558163ab878eac0306f4b00560384a207dab00c25103f157fe4a988e3241d541e30e94ff2a0d57f638c832cabf7173c2e88d2d174216dc6984e31827638c2afcc56d1a4d560668d856f1a3d34f6ac08bb2956b34f46ae84ad156955a62c395691ca954ee24285871a253bfe28885051dfd3936017953a9c33174c2ea8e4d25863862afbc20b282157d6285873aabe707bc3dd95a6abe3212c43555ef91d625c434f55edabda202432b87fb0f2157b63fd88090cae1e2c2e785d32bd71d5c2c155e981be0232af3c0a905c523f642888fc92cf34e42d98d488cbf1cec4b3865ea343096c8d04eeb9dd6161c7824d6f9ade2f0a447c13f0e36223a39ac7b70e6957961a48e88abc723c442d95389adf35bc2d58d70abc31214ae455cdab9a23a2aefc68705c9577612e881f07ee484c8a9553faa7e23b294bc5d30ba2148494b55db8032469aaecc87503654dbe25680f304b64dbc08b40118b0e101c72a890510862484446801109ad575e02495d58c62469aae9c035018a216c4788418aba31a1c36255cf8b0e54aaae6c83b0cb920fe41f8416ab97349c2558d28ab93015c3208430ab4f1c5cad391deab8f17442ea84850b0e2eaa41ec83d12065552a85c67b2a162632ae2c8ff0839570e33c891f1242240c476844f00061072ae0c623082956fe33c858708914a5e27792970032181c8d355bd8c6a14b4a7251e5a3ca23b2addc4ab1ab156e629084229d570bbc75555b78c2213d2adac5cf0ba22edc6ad85ab1abd56ce2e885d52a9302cc3488460a503475c2a4c8ed082d122e01b954923c112262a485470916122494055b1803a03a2ad7c5cf0ba6160aad6d3830f8156ae2e985d1248556a60b195a7a58e1cf2a4bc36706d20cd45a8c2950c2d2d36a4b95a7169a16dc5a855a78b5616c45aa55a591ca5526aa488f0a76b03d49da55a3a48614f2ad0c6b70995567eac785e0ab3b1adc383559b8ba617442d485b31a9d35962e985d11aaa169c6b25599a4be057a2bac5752b2f24ac474545f81ea1b44a2f5595903a1b2c12c84af2b274c641fb5591903612c4928958fa6061bcaac6c85510794c6698c88deab17)))) (q (q (ReplayFast.packedGroup 6 0xd7635b84732f3211b405b86bd0d861fe4a4486810d2a203c400880727d25cd42d194972ed21b9430b848301fa0df425096231ac61d24ba982490cae0e6c1a1878d0e5e15a42a8835d26e61b1c49b97d5169e517249bd3732fc224dc5a7c8dd103e1b1cbe78b4f16d95f8636397cf1a652d3e9908b4eafab5f3cbea57df903a0fdabeec81d0de15f6e65584ab1945492e9258fceafb34c0c37757d784aa06b2beaccbd06da2d4a956c2c106214a1e2558ce486fb5f5496e435d8c861af4bcc86810ff2201c3a8878d06fa4a1c2b486570d2a200436392ad0afa085c1cd8cef10361bb461f8c9718e62e346608ce92c5e06ec160835ca55b15a432b869519de206c3768b8d19ce4ab44c252878ea2203c4068807077e5f54943437da6e633b21aec6c712fe25ec1ae922f11960c441ad837cafab0efc19c9738a61b206c9864c3984ba2ebe40f85e3242651725b6c25d16da2eba5c3cc39170e0e745b557d3903a1bb2be8c1a11fb5358e3fc880719731d443c54b4f9ac632e45a7836d06b92dde22984a096db517446d88a717122ddc5b682c1264a0bdc5dd80b726824cf2be7c81d0dda5f36989932c98730ea41cf8c38ad970334b654b51831e5b0cb7a8b50ae733ee4b9c9290af9708bc11f812aaf935e3c12a824f15a1338667083a1075a2e1a670cce1073e2f02443c79b03761f122c7c799037a16c42c747c5910e1f12be3c0df03f9234e9cf88d327255f1602b828aaf8705cc10a53338b724ccabe0c22f0bd929ce1d083ad14e529d612a824b14e95efe1dd8396af7b16a45c957bb84ba178a18bc2bf062d5ee635f8616ad93257c3df5547ad9200a2817c801205e1ae4aa392aeaf6f054427957b5aee2159abd9c3c707f55ec6400880707765d9619897650729551e1ea9546ad8f015cb6357af8072022a956c94f25595eb60a38534af5748741178368af530cd439757a787a605a41065757aeae2cea9f6c5b727d95e961dd83312a855b26407880d02925b22b5ec1d52d795e8e40e83f2af430ad41b45799881a5e62bcfcb95198e0e9c685579d828e05dabcdc3a117055e6620797292f2f03f4250579581f201aabafc801100e138cbaf57938c465abab4cc6232d315e4626e8562af1f0974128825715915e3614994a2af1716ac2da8d1caf1316bc682578784ce17c2bc2c25f01b604a2bc1c64b08795a7e117969eaf0303e40c5806aaeef180cbbb4cc99a1a2e5c1d38cc8a4172e049058b928e8f20043fc87470fad5dfe5cc85ab1a0d329e0c0817f194d40be1ea8749205d5bb6b8096ecae6b08bcb9a577d965a092c5ca577b81be04b2bbcc30d072a0b9abbbc6050dc95dd63119690aee7200440386150e5e138c01457298c1e5ca2badc0a7014a091ab68c80f101a0c6c18e96d0a3e3203c406975b2dd647c2bb8c06308815dbe34582e2aedb1f541a887daaed70d0c1cc57698c86193415e53e9845a4fa2bb3c3312af25d9611b8366aec7008c0bb571982b616e440b85712e315cc61179730adc715c42da96e2aec30f2c92e575f8e8e1cbabaec1bd0455476e2d581bd23b55b6e2db96db29515d6e34582e0aeb300740819370aeaf12ac59957558086024aba9c7492e355d461de9750ae7f0f5cb9f575186725a22ba7c7490e5d5d362b88af4ae970d2c3c557498c8619d2ba3c25b095a178aba2c60d0c221b92ba1c3c924b95b060ad8255075a16e44cf88dd11c221e444296c0ae8308bc2b1573f81ba53240e581c9231e59f2b9ed23504fe00f4096573b86ce0d940c582a2accf0e4cb338394ae730754171573790021fe4b975735847e04c2b99c5b716c950fe06e812d025e595ca1f820f007652f2b98c23f025d5cbe35b87d48e1f08dc387572d8b025cae3ab94beae53184c372488f84e2223ab93c0fd01ba12f4097572589be114c2ce48bd909e22f2b91c6810d895c860e683bd2e3f0cc41ca571d8d16579ab8dc8010ff21f62b8cc24b0bbe252c4a4887911025b06b6081aea83352cc1d381bb283158663ab878ca5bb1b7cb0c4fff86720e522eec5b502b6177496e81ac9feb3ffc27d8ff4ae2f1d14a5f571589be58f2b89c1cd2af15c461469708ae0f15f4b83570f851a5b0ab86c04102ed5c2e14682bcae130cd41b256f18ff2201cb78570789b65c162b1855f031a1102b81cc3f06da30aab80c411081a157ab7fc4110e5a185ab7ec56f18995026a0496fb851a2652b7ccc5109563122b7bc3cb07f527e64fc8616adeb0cd41b356f38072023ab78c7450f150d763b381851002201c49288c306b94b7e2b8825702b64b7c95656ef89525052b76d19b0ac90d762a6835d099a0ca439756e98d665ba2110c5650442157ab75c0ad05c55ba62638708910f221c0fb53eda7da5352b73c3ad16d55b960ad81b4ab1b563406256e3a5be1772b70c33123c54ede1e493b6adbf5a849b856dd84ae094c54356dba456177ab6cc05f09415b5e11685a0adab201c3fc878a8443062427941f5844207d241cc07d109620e298ec81f263a24dab69c81b0bc521de1258877035d5b46b5282469aa715bc6a94da380aa5a746d156cf99de0db465556cd82820642b65c0d923311bae40d86eb0bc55b260a68246ad8f190421a56c583b2074427956c3831e0da2a22c57f0f21506e00f808a851319041444933849e0eb44cf421b9266236a0fec267098a) (q (ReplayFast.packedGroup 6 0x1f52c45c25b0962178ac44c55d00ce110a041c76d0ac902060418001010151f61de947cb10f0114a7b58858c161844279801f0881620e87390ed0a1a42bac40c68508c161fe3278810b0fb20cca564c798d961b3463c587b88fa575423c5879a10661de84387b7211161d6a0183250dc65e0ac39c4b928d961c601492c100ba0c92c37c2592ffd61b6207840b08fd018e031843eb0d709648c8586993e627fc50c91cb1479619ea5b8114b0cb12e4251534984b24d240885863881e102c30986090d8a11dac30d84d093d607e39084ecafeb428c867851b1f995fcec0f97f52fe5617e36597feb0bb4d2408c585b93e600a2c2cc60d2ee15ff6bfe90a921da147c7e958578a364292c2ac79b0431614e301860b0d896146046805900be1292c27c4af29b1613622180631135612e85490d90a123f4ac24c3d90d861f72bd3c2310472036cb3d97a702de52f2c23c6830d89611640087f50e0d610e3ae87dcb083039c10a55eda30a4242a34c75127770f543ee48cd90021fd438543818cde19a49134219873a0b0440e86cd04320c4c10e822328d10866456922f119a23641c0821926594d569da93bb121e22ca737d5ed1cdd0fc640e935507e1059e339816190521c32002c167000a0582c1fc6470ce92d6e1d08b5ab07b07b40f88fc4b0770f1c92e4b1986e20dac58c579f96ba2fe41d38be297870e845e14ce199c25e7a686c81b102e34325c9c5b50b4e2e4ac1ccd6b1ae216c45df58379a6a33b41d68ba2aca300bcb28565f8c3e597a03cc02f00f160d6311965e9da300cc768532584ba4c92bf7c2d12fdd29d61298a74ae231e8c2d156f7904e5bdab7ac7732de95c3e3b99710a9af1dbcb8747718ee2535ab2ec0312cb95c563d39714aea31ea4ba858338f464d0ab61c7792d855ac632996b0a8f71eaca3d44898b9a1222a15d435285548661f19218a70350d49c0574590021fe4bf187510fad0d761ae83d510021fe4ba287da9833017c60c57458d860d761ae9744b063492c625573fae7e5b4aa6ec64d29b95f8e37b97e2afcb34cc69785ab17490d761ae98272fc960be34f982da3d61052c15c2670bdd578e01a95e3083160a600c801f011d609e01e9812b04b017c04758238c8618ac33a582195f2317c2b78c5ab03f5fcc28985151fb12bee2b5857115f5227644e88dcb03b190c3724d539aa63572c0dccfd172216ac67d5819846e1682c0bc5bb302b24f447557ef83aa5efab3bc1ed02ca003c05f4fe78c4a00dc28f8fe6a55300d4b3b524bafde492c95458138c6609fabfed7fd1fb214647e357fd8a3a146c85757e5afca5ff46b186fb0259604613384bf2489603e07d8128b01b1934150580b85965efabe9d7d32fbd354e6a98b47169715ac5a54d538ae2354ac04cc9d06de2cb264fcc9f06de2cba982c81b260a1bc25accbd3073e2d62beed7dd2fbd304e2b68c12b00f3cfc84282af20115ff6bfe9744b00b190cc01c62d0ce95be6b7c8c52adc709440ad96e2ae4f2fec60184ab18092e1e5c39726afa74c4cbe9580197de2f2c1d48b5eafff5f7499657fd86ba5f8c6b157fb8a32106ababd75716795f7698997dcaa67028ca9957f998822d9c1cf8c36a62f14649304fe7a62e10627eecfdd1fce141c7ef511582761424819510f806259da884c50724c13dae32682a29ecf43cc28f8fd69ecb00c49304f338a4a5e72797cf2f0a3e142488a4f2fa21e142c8844f2d9eca3cb479785071e653d967b2851f0a123daa7b2cf670a163d92bfbc6e91ea55fd6873851f1fa15fce85790a70a2e3f1abf8c1a11fa55fbe954850b0a3e4292bf6c95d2fd71c5c39e57e99a42343c2558d1eafcb5f94ba257e79f6e4202bf2c35d25455f8e32197e18c4e19d2beacb270ae2339aacfcd270ada2cea3adc75b0e924aba811c81b2b3d3d6e8119119055e3d6abe4c7512c0d3fc650c89c5146a28bc5128ff113915ede18d976e86bb0d74ba257998cf240fa920c99b00624902bbec0370a3e4982bb6c72d2f6d4f0633d82ef01324f040605727ae4e2e52bb4c75d0fa95d4e3398d62a417482c5c68c3f07463302ba7d03b05de426a8bec2eb22fa412a4bfd7c912fd5d1640087f92ed95cfe40d958ea633207498c932e921b24349dd5727998e0e8c621520ba4160ea41cf8c34a4172d941ce8b82969f09dc01448cf919e22c49da497faf1e5df2445c979111525eea4884ee86fb0b049da435d90021fe4361835d01f65d141be80250ea2358c3ec82b9077e4dc21becb4f06ba5d14093808500da03ec25486bd0d861adc9b987f929121a5440086c7100e49c4b8887490fb25cfc1cd83bf1ac61e3432b82b92d0e4dc4b688023284e05e40c8857d0aaa0df419485692e4e33bc377897f12f621e4465920b2e9e5e3c1258b2cae9f1bac67e8b2d02b606b2b93d7c92e4d5d161ae80fb169e11cc25486b726e61fe4a448801025209246b187510fb20e6c3fc88070f1a195c34a86c70ad25c9c67786eb19d95c9e2b497cf175e34cab01c1bd0b56580a943c3bf0fb12d3e6b18b4f0d86585a5b6cced250e33ba5a7c35d01f61b0c09680cd1ac61d44b8d83bf056e4dc249bc5ab254d0d761ae86b704be0f5c06e94c92e4e072c0e4967d2e52463a1aec6b706ba5d14b94962f1ac50d761ae86c3097a24dc096435d8d860d7449bd6171ac50df640088072e9d) (ReplayFast.packedGroup 6 0x34b248cd901122f17242e3857f1a59244e2e485c71a59051e00b9762800735040a380030dd239e42e685c7122e244c27b85211e0263ccc88891c9227051c30c8912922f000c3748e790c3217342e384b3122e24fcc7b84f71227012c8d341479cf2000c0a38ec51cf2000c0a387b70dd2187430c85cd0b8e12cc48b8913123224fc4b7896931ee1a8c34f851d05d217ec6f98661008e0aa413f4d419cf2000c0a386e90c3a17342e38e630966245c4898919125e25bc4b4865d0cce17ec15486a105d2465473689158a1e3b1224dc0490a52469a0a3c6e90c3a635cc8398fd1222244c41b88e92a3e478420a924d13361464283802b006a63e477284150a0e1464c748f010156103c20a8519133647847058dad028e017c01440039cf224540018ecb09361464788449b8c3a3b2cc7e8f0d0952105447388371236547cc798ed932063c0a001c915093635040018e44925b010c074400388da39442e685c71cf21874001841511d2244c25986e711da24fc47388f30c321724254990f0892114433b892d0d8a38cc3d985ba8007187425485190a3e141c7728e0b1e02643c001951f1daa53b430686112a3a24b46d68e33133612d647f8450800717342e480028937245425484791a82245473c861d096a358420a88e7106e547c7258e791b861874c78810f1b12187420a88e7123663cc72e8d730935358648a8e448937017c2e485c50b96171c2a8951d2b061834229849b1ac213d4a48801931d912d6722861d0b9a171c28c851f1bba382c01a841911ce23a441b89132a3e367c25a8ed50076017c8fa4da98a323c226a0ce63122a39e430e98fd1c89245630c8e790b92171c48a8e7508ea11a46a08ddb1e123b8cc7189051202248449f8913322636a421184f70b7a63cc0f68efd0a52381a6a0c6191cf2350427b9919122223ccc8f98e31bba1474767591f89ee3b9428e94e51bf5646630c8d4109ee108c73c8d9f0a3a3b3cc89991e9d9f53946db4d9f9bba644c6d64d418c3239e42548d4108463b3cc79891d123e244c4818dc33226638c6cf4ecf9b86108c2e5992131c63b846cf9913122220dca7999191d9d64862118905120224fc48999131b5a108c2e485c70b7a07b4c8fd4e51af5644e2e685c7322535062e485c70a5e14846a0891f31e6375c7808ee11c06638cc8ec1ed120a646e49f85bc9a8317342e485cb0b8e240c49e991b1bba37446db85bd089611440f780951b7a372418094612bbe128c99a8d470af63502c8dc93d120617242e398e31dca637c6fd59198aa2346a496c5cd0b92582caf393350946344a494c045234d245673a8e790b92171c23a8469122a13dc7368929125a23cc48d893d31e6370cc718ee51dc216f429481ed1bf5245630c8e790b9a171c48a850f1bba3b94c718901122612d408784231b59245630c85cd0b8e39b4494892d11e6245425a8dc331c6043c2118d9eb22f20ac2f459158d0a185ac89c10f0969643e184990eb223244c259590f8c3a370cc84c03531c623fc20c58f99bae63e46e68d770c1a6422228c5cd0b92028c33f8450b21b172c2e38cdd18ca0e946b4590b904a17a2c84d51d1bb56366c7298d931ed641e2e685c731ca12ccc82c913120163ee4148704b1eb007c0bb4e6d8b96171c2b946198c72391473c86191cda18ccc7a803731f61464c7e841511ce641448d98f2b1f7181c30c8f111c16635cc7e891112263c2441b88e92a3e105476a850729da3c02c7ac6330c3263d4c7d8419320b12a447388e9106e244ca8f98d71e063b6478699038aa2640423b845331fd635e2e685c731ad63ee2e585c70a2663ec20d59018b92172c69258ff8b9a172c68848f791da1052001c8f7106e240c473844b00061062c7ec5cb0b8e144c20a98fbab2e15cac71c5cd0b92638ac7ccdd71b6e3734a768dda9cdb18b473658f78b92171cc7558f58a0e106c97c98f38b92172c38b84d0b1e317342e384b5315a1052b0ec5c90b961c5c28198f12c3a1342c78c5c90b8e1edc28185bab1df02ac01458ed84ce022ac73c5c90b96141c38b98e7083963ae3db85bab1d3146476a58e7a5f21342c72c5cd0b9219e4224551f8b9a172ca8f58e38136112ac70c1ed31ba58742de58df83da16f2c6ec5c90b9604ec26958db88966366479893ab1af1ba425958d5906e53cac69c5c70b9a3452c68c055085d259648a8964813f227c04f82c9037e20d2c67c71b0659633641383fab1970bfca3058c98cf2113a789c63f1e254f76b6993dd0a9d4d962db83ad26c94c7612e931cb18f1d043a692dcb18b0fa43b78810b1871d7c403835f05020c9206bc6ab01ad630636c8166b16b01a4c5a58bf87ae1f72c5ec66f0cd2185ac5dc76d0f1562e63fc84a4a303460415358b783da569ac5ac653088162ce3ba856487130e24a2358b196be01dc56558af803a03fc15291c88e4b1ca43928810b15b245447558ab89861c3238ec71f0e3a2042c54c24d075e02f40fc57258f4e5c923dfc7990b5a1efac53c259314b0eac8c85423849a508ac51c16b02e24b02c50c16902de4b02c4fc8290f25627612c839d23214bee07a92fab1370eb4b0158998ed61da430b58978fd61f02bdcc6cd13411abe35797b8b12b1b2c25786f0b11f0964c4758938eda15f43c4589184b201dcc47d4b7022d21ee43d97deb117206cc45588d9042))) (q (ReplayFast.packedGroup 6 0x62b425b598f8eaa1e3acc6c72509e5662e2558bfaa5e716dc12892f2b31320843c587910e9e160acc3c64f0eda546acc2c3510619660e34086831021660636086b10c2d338e93886170d0e0c8a664c3d304292f0e340868726512e266648bc317120eb46714bc3873e2f0acbfc2310ff20c8acbec5711acd65ee39084f2af231db4bc85979900e1fe43c8445f8202117acbbc7410e9a185acbac82d325d553e413954eb2e70b8c16f868f07294ff6932803527f965c60f580c2b2df1db42b15279905249e2cb1c68732c5653e308994eb2db00dc20c596b856a09facb4c719065d659e30f863f2ae1659606f9234a28f033c0a3500585fa579a7f5cfeb200a0d3c8a34feb86aa0d447f555a5806e04e428a81a32b4954263fb88070e190b261bd95090591658eaef82e1015a0c9222fc45f1135658634383030d894b0eb58889525fa478c961595f806e146c96c595da1aa433428990a2b2b703ec1925959807a022acabc6b70e15655634383032c1563fe38c98fea5af4b5c002517d873645f47bf595397962a2c03b8af49daf3b5cb2a5951a1e63e74177904cb29f0b3c8f4594d8696478aab6c63f2ad9652e0d4953caa43014c1559520b29318dc13f5947892262d2ca2c66f3131650e47e953caebb0a948e28061064546c64388004891b03cc12783dd0b9a5f7caca88e12eba237c4bc88e1121e219440e8259312a1b2c079861b091a045433c80bd01721a948d898c8b0bb09641d480bd30b965061cf932eb27f0db4bee41f983760e9c0fc41fb8b6207eac9ec757234d64ee28c959aa77b174c9de564587660feaa7ec7270681535625797fe8ecb03ecbe34763919616dc3cd81bb27260e9ca6d94d523fa52a43b187651149138638b813b29f9074e0e984e10b3d087638d92ea82330eecb2241138226087408c593987c205fc4445937846e0e52c27c819037a16c49eb53db81e6613a980c0f32602583a2c8c5e127b61642a33c39f265e06eca3348ad914e22b2c9ac82d07f564ce41883fa9fff1ea47ff43cf879e6332becc4b12fb24942c98c7510f1d64be3b78790ab1f1b3440d988b0962563a9d9c81b311612c49d95375849a4dd27eecf2f1fb964b6bb69498b25706c49f2c25527c964a61e980dab19f04fcc6759278cda19c430b56cdad9a091a9fdd3fb017d649623c9881090145e6311861f0c4a45e28bac61f0c4a45d2c91d43d2d625b0ac90c6732ae9647e3b78366b2330ccc1b1591590020e52c89d3cd041964469578706b21f16043c754cd84da014c0cf94ccb20f1244b495157806607ac0625155807a0aec0474ff59fea400c8ab850922e13fd67fa851509fe4552536c25504b229b2357c6af0fad39b63a88e6cb2070dac1419008b07b60f47b881ef1f11640620a92cb2cc563fe31f835b055a198c4b091ab02660a2c006832cb1fb011c91f58f185fe604ac77c26f013220d2c76c1632be201faab2d56502c563a62e985d523e9635e9fe899aa9e7150ca7958978a0e566c96597ea87e3206434e989707e15d8e38b84d6858f227c163574190621c1ab0ad6b1020e62d2a1dc5b704a250eab09c1cf283f098c10850258b5a4092a06c5af2819504e117921ca8171d4c3a1861681b7097c06d8212a4f34abc3864e63af4e49e2001ce6300054c8e1a391e2a3eb191c21e4f0d83ae584a77ec03931dd3a6e41687909be33aa474d851b1be124761a8834b072918666cf86190b45000ec69891d000612a4a10491dac2a244a48bc2670bd5090e23597ca8007171c00182431239000e00189169233114ca0f491784863bf222ecd9f0c2e11742d1471f8e3e1c84b1e491583b21ebc1ca44e5934a238c8c84243a9be640425484e50462000c489857f0be1000e48a84a908a6127c21b840d09ca090c2e280030e3a1db440887ab123211dc3178616922b139411f8003100e1b7c36d849d0ace1044390891489cb245c254941d122e13948fa855109323c328fac4a916ed3c2e2dc94132665245e48b84e4923318d430b49158eaa185a272c4e5095217a44894619881e18bcc8a44e58952507430c80030952139439088072e024b7230cc63700051396403940b0ac61264a8e40038952246427285e9000612a448c91f509ca5d8c3fb93232e8239e42e689151a1d000e254891923ea1394bb187f726465d0400186191cf217348d38015009217ac117856525063c2c6875323a646512abb1c5cd0b963444ba0c4e52c2b537c8fa4f0b9e16145c707561383a600a248ad6130a262452b09cda91d8539b6410878c89cb17342e38d1523ea246430c84a91cda104477e84e525ba584c21b8d9f0c2e1174a0f5613a5ba127c252845d047e62cc30b4e6da3ea114c2548e6d23e9547611b823f2c261692a0ec4531135502e2b0855f047e201c252524584be49129c2c5eb0eda5d021f9d38507e54c8e11785eaa3eb244c731c9190952645a719c76d297d246671985c90b8e34b4731891909523b3c71991f50b96171c2a88d26a3eb398c48c8f0d895239b277ec5cb0b8e349a767c49f09422004a054e6d8b3a167c400941c9cc717342e38e331a2939760ec93229c9720ac2f74e338afe640448c84a92c2a15fcc7f4d9f8f4e1eac30b4d73aa364fa248cc5cb0b9a24642298d110afe17342e3891908a634526b0c8232e5d3506236812c92df03f4252491d8b92) (q (ReplayFast.packedGroup 6 0x26cca4a92a701ea0e6c4dd99a52ec9284e4da8411081e39745098a0713b216a44e98907140212ac4c99153129a25e4b0889eb84e627aa509c0f50d9a10442078e5d13266644198823708520a044e98a430b52454c9538947073648bc1c882bf062126d64fd80f101ea26d44e98a12936f264c4e199df136d50b63b78368a7af205c2ef43b7876e4b229d9ca25076664d2959c0312d1d26f63d28825078a5c4c13181cd0fb20d3410849b7881e10444de8e5d136d4a86a4c8a1093bb4a344ee833108511fce1f187f2a42712a4205840f08f211dc06e9212a4c7672c514521381ce668c4e19863286a29628bbca31099e67028bad08920fe141c83b51678ffe1f62483d167120e28028b8c2552fbd44fe205840f08f244fc23b516f8d961b344dd99af1365459e36586d11415459625886f0a27f009400d939d26e61b0c074512986ba656a87ec3cb0fb143eeaff97baa1ef26e425684b11452672c51d4feb881a103c7f5505b87be0f8c4fe4ffd84b64eca7f9c25b25d93fbe40b98a724265d1a758d00130d1296e1de942c949f172c2e48a4e94af12e425049d3881a103c4e94a51874e4aca520c40d0822284ca4c8a40940b103420889fb293228123f9c6d10fe5292e0738cc8939b5b244a44287850e264e2b497011325271e36594d4932715a44c98a5b14a252ec2b4840b0822295c52d89cd0c26183c3048615138e009c205801b0822292c0bb815b1ffa3fcc27c8fee94b715a452d8eb0a003103420784a909565e5c5144ff5903e206452c45f58e3617d27f5c0fd094d3df6acb84169d73103420784a9095612c4ceb4a53903a1bca2d2c5a514a53ac64e2856d145d397ea91986a932728c42b789c4920f1b3452348bb849e06f40fb47c38f3220643e148b9a8ca52ca45bc0bd27ad17e611e88108913189438c98cf117e264c75c44298ede0d92162c35b0bf2633a143d9d508520ba4b0b878f210210a417492b505526754b0b840d058a679c244835b050e633c8b285f9916e241cbe24489b3aa10a417492b5056a4052143d9dd0c3e18fc1ad8286858b104486b428784da10a417492b5055200943098401081a1c6cc6788b71176241c30097c5050e0b1418782e320b510a6cee99e30912675421496170576397a214c4290bf2104487190d721ce141c38b99008bf30d4439884292bd2026c01a80b733aa1004206841106960d542fc8feb227e44a487b813b0a123ac413888e711e204cc41a8873319e015c0b283591efa0ad495045f986aa10a4af4809b1172216c47885f92b3522e6af491571fa117e61aa99e88853675430f84290576438a2fac13f06f60cbc45c9262885357a401a809b0852122472f92b48853187c2fc85f508021034208917522de45941aa834b200243ec28484289cbf182430786bb0ce91226af4809b006a1004205840d082212242fa85f90c4a188c8bb916722e20d541a58ff5085243f2244d0e50cf257a404d803533aa10648f788e711e223ac41b88f310b625c422698c9018203144378799037a04241268815253667542068411056a42d486b8e5f202a122490155e9b3ca0084cea8f95256a006caf459edafda25cacf5c1cd072167a62088fd133ba142486b59e7869641aacf2c27313e5678e20790c0b3c3214c4798e54b3bf205c8ed4183830612c49cd4429827e105c47388f3123620d4226842929d1677620590a6adb7205cb6d59db8b625462cecc2b7054964de198836506c61ffcc9b59d794525e5c4dc59218ede6482c6ad8d511cd67567a699d521ce0d547e89081033e2712ceac41121ae102c85387310a0e14d4517568fad1e01face9c7ff0fea1e32be2c6412f8967461a899cf86aa0852ce6c7ff0fad50d625484ad286a28a2a4ac5b70b525252ce5c4bb286b103420799a884530e9411449d3897a5e5a25fc4bf2f2d273e4e7943513a567262c195570acd671e1ae9328935f26bcce2d4a1144966fe12993d8a907009430986d932666664a4183b3046266fa9bcc1810ade4de2ce1c0270042009400d985ab383103c2088a191cba28cac36c22d07f926be4d789b8a92b26c4cd389bc935f2894a4989aea8ab15f4b8049af944a009400d89af143e03a2a1ad9c314b1296e205841114af1d5c29a4a1f905a5eca4d7c9c9338261b4cd789af07fe1aec0138021004a006c51e985b145228d450dc0bd28a926bece0840f081611e4254986d0d2a66bc30486130d8a4e641e382e9049a4974a1a89af1436296450e89cf074e425a50dd9c51436292452183a7292926be2008a5b135e287c9d18a56a86b103c20894350b3a08b43fa83fcb38b1b2c98285b7338716ac52a59c1879661b435b840f081611e4cd7925d099566fe1728322b37b1b2c98659bb8d9e4e7a4e7c9cf0b6216dc52949cf93a216a44e759b9909201facdbc2cb06195c063b69700b36b1604c8559b38eda15fcb8059b1881e1044aae59af8dc610342078107094d66b611b822f042166ae206840f0dae129acd4c6d7093d669e0e79434b34b200425359a3aaf6039c23998628fbf041c3ef58978c4a625acd0c76f06ce08bc90f599f8c0618343349910b33b1dbc1b292c52e75666e0e4816904211ca639484ecb3330f1cc995615ac2a0c8accbcb8d19e2234c6604933a8ca24cab16d4312c5a0c92ccac8110b2a6632cc9c62f19c56646198991eb15b) (ReplayFast.packedGroup 6 0x1034200828708225264010801b011e13240d2840b082241fc83b8f3f211200c438b9108897f1004143876f081a1044a4c8a3b0c2a12fc264d5eb0b0213242d289c4897f26e40d2899304b212fc40f920f11c2253c87b85e2897f12fc4e28a350b02169651781a5132644fcabd8a3d2d82272225fc4c314691006512882d135e1004946941328591006512840f08026682207c67314751006512882d0ede5d2a18bc76f0861070e25384ca834b27140d281c313c60dc4ce241c3834a070c18b936314750dce262977a862f0694a508a2506da070c25f882b0b9e0c5c0138021004a006c3738a1914221004b9489ff318a1e5410c83728387264c0d283170c12103c2d282572002070ca508a2506da283c43a827313d9070e0d281c33389103e0d294a1144a0dc44f18609034a103c3b78317146a40043f184312e1609ccc3447e3834a182418b94a1144a095451a865704e6264c80096d3129a25e440e80250c260b94a0399c3175e1bcc1ce86cd13f918260d294a10c12103c512837113c6264ccea840d082252642c187570ede28ec30ac8290ce61e2a304c609136a2892304d4a1034916960d28a1706da6712207c0210036023c139801b0042023c0d294a1144a0db418b80250c260b9430486150fc60ae4ce18a3b2d0e27fca508a25081e104444b8a1d142e0864a1687950f3a08dc2d2489784aa264c50c900110eb0e745d747e3804a006c010808f004e0a1c43a87e330b6225c51d47e3a8aa009430982e5294228943f19989100e4ca244bc0250c260b94a508a251422501c7588a1d1412615452c4875881a104495085828fc75154cd899890ede283c4f689fb142e4c9450a4615834a131c00d8021011e19cc0d2831710521824a508167100e1e2c30a80dd0eae3fc230ac40b081e11e2304d56b034910c64108cb883870db41b889da834b069495a81a5143e28941b889e2834b0c5c01281a5135e0db40e18a10880300940e1c28d285a08fc1399370834b264c010801b01160c5c206841120b61824a4c81a5143226e44ff8a310386094c07885cb03022114444887510ba24e40d68401146a43dc08b440182aa264ccea840b082216045178f2d02b61d444e48a3d334e409451941bf928a4dac4d041a593fe06fc1408199034a1034208860929320c5c82d8a19137228c407885cb080228ec0e1822b11664bec931440181e21b3418a88b30456070e0e381bb1466669c4e441bf83320694304840d082252641ac8025062e184c173905b1326008400d808b33aa009c4dc806f00e628644ff8a310b960af432b86730f0a06fc51d958f146a160451781c305820dce139985a8387102c206841120b2415c283905c837f03c44d682a91326100432b86730f0a28ec366958f146a160430a97c50c82226444b88fb118e10c41b984af14a6261411581bf0386210230aca2f004e102c00d8411062a3ed445981770456669c0e38a328c1326e44ff8317136a2894508882d0042183c15380270c2a0d04012861305ce006c50c94932f66272407489f3058202f47c0835b1ef10c5e9d9836d142218243b788b127660dc41ee8411081e3974206999106625d9c0bc8237047e10a44f1828d062e1f8c7fa8935094e26ec48389b0926b664411b8331004a184c49a49b19326290c52291db13951f8eab59991047e10342078a57137512fe206840f097d0c5e30493b306e222c44f183172ad626e218bc37933820cc4214828d0502664411b81790ede5d9c1ee837913261f8c4e189b3137e16a436889b722a626c44a383bd245e0c5c1c847e38ede5d9c1988429051a664411b81790822103c72e840d2932293c12a87e314b2241c4e089d0920f009430983bd072264a417147e38ede5d9c7fa82550822103c72e89930fc65eec2ef85a92426273a3f1c33108520a34cc8823712a6238c13980250c260b8c1c8839b28b918269d98371120e274c208840d29324ecc1b8837913ba28c4198842905021dbcbb389930fc63fd43049747128e48bc97d8a0d1fde27aa304c76f2ece3fd419884290502185430486130c1e282452c92fb245e2364c53827313f11f8e4ff876f2e5a0cc42148281332208dc0bc97670822103c72e80250c264bec457922f124a23643f1986b07360e4413982e28fc7264c3f188190a9a29542678a4c93a70094206840f33220cc411b823f085228a4a4a84a693830f740de9530916322c49d989b586da2842458d3b306da09541b888b1120f0cc4214828d13c522c64da876f120e5d9c458490781d60094309840d081e03c40798a0133220cc44e948b1936a1dbc20684112932088c075840f1cba284c45888293356241c4e085d713b203d44f299210ce657ac3c549d99052264c50389d9140a16a433991530f16251c3ab89312612280a4e0c82913824c4450449c181d666ac07a8a28920f26cc07a89ba916326d407580250c2610342078a0b120e26cc4e0916f33220cc445889d3846e129c49ac8012f624d32483c9b513a6241c4ff88b190321dbc1118411081e397407a8a4514862904cc883312e5a08dc2148a3f050216b426792f7126a24e445888e30622464415f839b0721284e0128a0d138603d4cc88331149208dc7f58428941726d401294351426282ccc8833101ea08dc2148a471fd73faca4ac8012f625edc1cc54358ede03ac4c9840d081e))))) (q (q (q (ReplayFast.packedGroup 6 0x3fa2457c8af2eca0d9c3fa89aea4e31aa43598616a4db1b0ca3452638ba20d743a888210f461f5440892498d5a1af472b5227895a12bc6ae52138eaa1d1430b46b990461ae252bc1670ce65bc4517489787a6225a35cc6b914ae1c2a906c037082d47c638c86210f7219ec39e8989113e04cc16444e1833e13828f4c6250a321edc8f2841c8fcb0b0407888b311c20c4c3f2989ca3b702f4a2951b990a653e28cdc76d0f19466612d8114a32f206c379518f9056226c24f82310be215fc2215177910262a2467c2c1119e4e528b7c6270d892beec108afb15fa15b4632406780ce58aa0ecc1d90f5e0eecb8f513f817a4d8287ec8270eba43f2884ceb1041d43ee059869105c543de0828028a0bb089c0d9505b87524c7a06ac0d52cf51c3e26c870f28954166258825b25dd0006000800d02c5415e09d84d6a05f1924323806b00514096b6a8706a00315ec2f6822f28953fee3908527251d3fd632486290f02474c38e868f0c2d199633385f30cc93fc601795289fd7192cc3f4fe9839e4e0422980e308f1006e00d927899c7006c6714fb58036664a7d0c01b32ed3e0600d99809ef3006cccf4f2f803650da796c01b32893c3600d994e9dfb006cc934ef78036502a30cc01b0c313bd600d8efc8d5f006c357445d803611726cfc01b1b3d3bce00d99109ddf006c7864edd8036644a75dc01b30e13ae600d98a29d63006c9e64e6380365e9a1c0c01b0701395e00d98989bff006cc504dd380364da2686c01b318d32e600d98bc81af006c06b4baf8036551a3adc01b0eb52d4600d96ca969f006ca4b4a6d80362d4252cc01b169d295e00d902e94ab006cb5e4a5380364f3a527c01b2f19293600d92dc9493006ca1f4a47803658e2522c01b2c5d290e00d940e9483006ca5e4a3f8036534a51ec01b294528ee00d9474946b006c9064a33803649c2518c01b27dd032e00d80ca945f006c9574a29803647a2512c01b2491287600d92269433006c8cc4a178036466a50ac01b231d00a600d80288c2f006c30b47c7a7061f1a509c7b70d45215e8dc87b710ae216c4ae89770e7a17fc8cb4a119d5646ec39a48ab9156486a507c57d0f192836400870c8bf308ec2fc49c584a22712505c2512db517762b885dc804302140104a098d9a294a503c035082d28161d6984e94071e8c3ea49bfada226fa4ddc769137525164158944940315f4bc849ff903e5eea4fec625327527ee12e8a6c93f30964bef49f3830e64624f6c57f270927ae40f8d0c88bf1b6c22f49e5800637fa4f1c0031cad27760018eba93b7000c77a49d98006374a4e9c0031ded27460018edc939f000c77749cb80063bca4e4c01b2581271e0199676910f0e9c44349c5902e4fb22eec24b0bb9270e1259332937f1a2c8f849bb8c1a5c1a19ec773067926e63b497168d3f188c34f49b7838e515a4dac0fd113526ce2549956936351442f049af845e0ff24d6d06706f641024cec819314d264e079988e930716dc98f496b84ba12ac98249458b0217a249ac259138d241e1b8989091f712a423e47e18dba0c9a3e4c263041d1f1e3e487e10f8d234616086cd133a1bb2458c24b296616dc4689419129e068c9eb48af8ffe1fdc1d9986d0729225e00d8e62908f1894018835b108e5f1243dc64905724a6243ac55128051f8e01b862529fd1efe1ca83910d1e579a3c1c25d09561b2c012477d8afa020a368c77d0f062042330c0df2329184e2fd95ee8c1f1be4380871c80af187c02b95130cc212ac4c791fb0831182669a8ba30b6234b22d2c51b0a12444a208c037082113263b586548823566420d440f80361ea43d698bc881b16bc2dc85b51ad9102ec1e8ffa88033ea489b81ed1fd10a1e128824f049a2a720d2c19f03463d32012c81d2b25008614797948037006c0d2956b1469006e01289f30042006c04587e304e613220d2c02513e6103450f8a24804f095443d9620804b009417492b4804b0ba40128613081626bc1718a25050e100401381a51326006c20889b913fe524c7fe80e9139228d405e99b30b023e847c18a2f058245da205c027034a10344e282552fbe237446d887912be009c40e8287034a264c2058411146a66cc2c08a31145e0604b108f2f02b61cc43a889c9147a669c34e87bf146510360138eb90c11100614380272942289440e8109055206944c9840b081a41dc83c840100da0aec84294ef138a25a4368992b11de4b6a200c1a5081a41e42059077082241fc79f803100aa01f442888f112d653bc84287852112141cb2740278b4a09cc44b85a51476185440380271372131c0b34027880228442d28897081e28ec41498bb1462009401380210036616c43a81a50212183c5128819314e237404588c3279652aa44bc7570da228ba307c40f0b4a1004010860f0036520c153808b057921d62d28a3d14765d4c414959d081f103c2d246d1834a102c208907720fe14242838fc306aa42222d2ca3b0b4a278c01084010c1e0a9443a81a5081a28444dc926d257628a44ff80f50da20a0c18a88af245e230c46c94ab130628c4cd98a3490eb2894a4289b88b4b006c0108109011a16943f1c1a51e7d18260d28993097d169620084c9147620a4a448a250042183c15292bb13c62844c8189fe897f207c87d4401947612fc200929b034a3cfc264c9b913c601dc4e24401897e) (ReplayFast.packedGroup 6 0x63a410c84f70a4a3b4c6e7841b11da25741a797eb0f763a7a6e7d8e9006a00c46e78d9b2c2e382615d8d7581be02426b2c64933b135760d1903291f3150c5d888f929d135663fd8219101258626a8c8030ff65cba6a7cdb50f6e36ca6a4c6490ce934e669a8589167d341e0b98abc99f707b4caf4cd9ab6e1182643c21909ee1054476895d11e221cc38c89510e7a07743d98abc959f07b45674c5d806e4b5a41fc037107d2ec62a1920297571a1c3e983010d892af62e785d10c1257ec2d585a9174d2ac6c64800f2ec5259e9468ba68f3b465412285cf046a175423a846f025e1aec54f8e588b2733842c4c56f1a55133e002887312ed086610c8751099d151e9138d3a876f3c4cb2a4219899e200c3fd85d30ba217543ea8219310211a401184ef076e151c78385011d99151e2818c5c876f1fec40184cf0faa086423285d508da111c34a86b7048a173c11a85d1076e355c69c8d5912ce04bc55843b7876e1fec40184cf0faa1adc3618219088e175423684650a8e09142e782350b5634ec62f8593244e16222c9c2450b9e08d46ea80bd0b1304bc55945478d2a09142e782350baa2ecc5d48bb512ce04bc53c44cf876e133c5d895b4899f173c2e8840d099e169c2d68bc0899f17442e7840d177a16cc5dc4219876e173c2e88219099e151c2c4840d0b6a1adc6b545898ba22e822a3c5a70b5a16bc5e086b7177d133e10c85cf0ba2133c2d785b51a59133e10c84cf076e173c2a384ab1745151e2e785d10baa2eb42d38baa899f164c2a395890b12147426745899c2a3bec28d85888b27140c2808efb0b1311bc76645479e0e3bc428c846f1d81086634a83b710061fec2e785d10baa2ec4ada87d90d6e0e6c2a3821917662ea45da84ab0d964ad41e5981a84330edc5d895b50d6e1a542e882190b5609449778d59103617442e98d4f0b1226144a785e30ade2d0a2c4c5d10baa34e4365881b0de1086634a83b7176256d440187fb0fb2173c35b8d5d0d86317c2e88d570b1217542e78d3b0d960e6c406824507960efc67e8cd904324d5ca338c87090a0afc70c454790061fec1db8bb12b6a1f6435b86c3101a09142e785d30b8a17442ea8d75157a317c1e583bf176634ec6ab8d511aba33f466c81bd0d9658fc40e879d28ce238446c8219057e235c4ad8c870b26151c70c4bb1876e173c2e88cfb17622eca67dc5cf0ba216dc2d88d56957b1744bc583b71739259e36584ab10364c6c914916489f303cc365869d24e5133e7518d64876f341c6a495872b5e0edc77f8e0909f238121dbc3b7046a0f241eb823d1a0e083c06e84cf0b9e174c2e885d512ce3a946ab8d4f19f62d0c69c8abd0ade3fba4b3c3b7046a0f241eb823d1a0e083c06e839b0b9e174c6af8d011aaa259c91d8c389d4b35241db8241046a20241a38367077a0f2411e8d07041e03741cd85cf0ba617142ea85a9156633f466c8d3b1aa232c45a2825307ba2064c3581c701e60614a964d49ab5e3522751ce150a06146470292971be935962878e089a931fec404878c9a0f0edc3fd880906a656bc3c64c6987ba03cc4ce82592a59317628c8ec0899f0edc2e784cf18ba31a42d683d307ae31b2634cc5d076e173c2e883d318cd317626783b70ba20f4c1eb8c68899f0edc2e884cf07a63172267c3b7099e341c1e98c629a0f0f5c1db44cf876e173c2d483d318bd0ede11a823d0ba2084c0738ebd099e0edc6348c630b523172634c5b30b4e31a21dbc23d046a084c75e83b7099e359405b94c90ba2175475185b30b4e15ac6a48abd04b603cc6838ea70bc5341e40f94931a0d3a8e11e82350426084475e83b7099e359475194c91d4a16a455b85d51a7e03cc11e8235042602dc3fd923b259234044ff8ea7929a46748cc4ea58ff617446ad83ab259a33ea751d5890ba23a9c752847108ce11cc74e8ea31d5a14042c395c31ab654ac3db8e7d069a3aba267c3b7047a08d410980e70b9e174498484cf25823a9423884671d3a4b7475144cf8b9e174c2e88c6518ce133c62f52c19d7a4c2496088030b9e0eac1d293330b0e16b49928cd92b6651f2999c7fb0b9e17449a65309876e3af411a823d0422562410980e70b9e3a9c778936308e2119c2398ec11dd61ef46af851906aa3c1a1dbcebd046a08f410895890426039ca6487fb0b9e259c9848ea726c64ccc62f83b71abd4d8e3fd85cf0ba2319c6b683ab269b4b3468253338b9e16b469a53099d7a08f4a6489670b9e4c2468f53258b9e08f411a821301ce317c3fd8ea3076f0e941d58cd9076e33f2984c9672582173c2e885d50b5a5902960c5cf0ba617446b48d6d099e357a4b3c5d512ce169c2d48d3f095a2ada4b3c5d10baa2af42568966957b2ac42d98abc9d7b08d411e82112b12084c05b94c910061fec2e785d50fb61a54239846d0d6e11d49608a9f1d794bbe2e885d52b7634e275ec5d10baa3b7c75e8ef10b0e140469c8d5927a22ac2960c23d046a084c40187fb0fb611d42368473042256242e785d125823b7c75e8ef125bb161c2808d56a58308f4a6488030ff61f6c35b85cf0baa2a7a95dc7b72b4d386619382811c314ad612e97fea55f1d3c95552a189e61c843cf87d8a537201c3fc86df0db64a66909878ca51b5e6c5c64ac7aafa2b1c1d08ac8a4f30a34b87827704f227cc7f4ca331e5d26be0e793810842)) (q (ReplayFast.packedGroup 6 0x38560ea8e1383a200a2046c62b1c0a00fc6f78463097a129c082808c9c0b1b5cba44e018bd617a411794d0898313048e6490d921a4e7a6fec39d187137e636692ac913b040407b84ca85670acc44e920e9bdf25bcc284de7980a2a0c601896f331522be19883b3115d376616b81d5272e0c8a6eac627307d373e41285ec9b8f019403082469b73146c96d4da580aa0ac46d24db5806607b48ef4db38a5a54126d3c61d234536960cf802f00fd368630e98fe9b3700f4ca449518a3e254492f964e9b2f5374b0a96b09b2307fc1234d8d8f4a0ee43ec4d83815e091a6bfc76f0f1535f63cd83a7287535e62618944833b131c35d931480cf06740334d59833a3fd26a8c19d1fd5183e0ce860e8da306743684d4f833a660a683c19d332932ee0ce998c991b0674b6646a7833a1a9a643c19d29f925ee0ce897a98270674bad4725833a1c9238ec19d0e39302e0ce918097570674c624b2b833a5892567c19d2c911c9e0ce8726957b0674a354a73833a51fa51ac19d146929760ce9490946306745184a49833a4ee2512c19d256128460ce91f2935306744d44997833a4a5243dc19d144920460ce91d2901b06749044141833a0502404c19d1021091e0ce82469007097c52447fb833a1c94b4a47f3965a15ac59547b58f6a1fcc606856f18151fce2b88c128f6b2b8c572856b15cd1e7672b878c8e2b06743e587cf0d5a4a5430b419d833a39a2389c03524c117561d6931c8ba7183430386748ba3567c2e7c56b0ae22cda2e2cce90ade2c9a298c71906b657f48db9662882f04ecc7643fd9ffe185a196c6251f750916354870a84832a645398aaa847b18bc5d54235a9ce1e4210cd1b1132106767378219048a173c11a823d0ba217546ac819d0a5a14bc1968531048211d4234846f041e04ac1fe84170b8a2d346a88a9f1dbe37542c38ace882f0ff411e8d59043206742978235048211d4107846f08d214c419698e91b3636846bc84171b490ff66ac8219033a14bc120846f08d214c46fe83fd1c01171611e8d59043206742978235048211d4107846f08d214c4c74819f1d1a3a3c6e38e91082f07b4ae34241865a356410c819d0a5e090420b85c51b65105e2988d5904320674296852f065a090438987170ba613dc20b8735132221643ce87151bfa56cc23584631bce36e44cb8e008f3b14c438b8219033a0cb427b8da12b6611ac6c18a111af11c560cf8e8f2b6611ac2318e2d1b8e265c74847139d323a8c70a45d384820cb46ac8219033a14bc2968d4f0b8a1edc74c819f1c291716709819f1d2d09066ac8219033a14b43fd88030faa14c411a852f0a42173c11e85d10baa2d3410780dd08e211ac59f82410f6e3bacb208ef88a63356410c819d0a5e0cb4290852d10061fec7028e931b4e067c29885c50faa2cfa2e2cd590432067429785211c0a3a4c1968da7033e08d4122823d08ea11bc1078dd902563bc40f6810f14b914c66ac8219033a14bc2908e051d260cb46d3819f0a5a3c1c11a85cf047a17443d987b7169a5444782432d833a0aec3ce832c882f356410c819d0a5a1fec40186950faa17442c38d3087fb161c0ce823508ea11bc12285cf0ba217540979640865b356410c819d0a5e14b43fd88030faa585c5258abc8483067423584711ab2086429698e90b9e17442ea8edb1df63bb42c384852c82351c06e85b72b8d07ee479891b2ad1067610c819d02e6356429881fb1d9a3a2c40182410ff6173c11a823d101217441968349069e0da470f8e7f07fa1f6474e839506b61eec6708cbb0b562dfa0fdc1fb055208640ce8047082e48fa0fdc19d03f60864b0b8417a4da341a0fdce3d1ab208640ce85311b9e13dc0fd8db5065a00c4712841711ce46acbe2835b2bc907ee0ce81fb065b192410c8d590a4a14c44068803048a0904404862d008e0adc1a4923f06ce1cbc8e28617059e0c8a0fdc625043235640ce852509ee07ec6bf8e21133623b44ae834f2fd61eec70d41fb9c7a08646ac819d0a4a373c0fd87bb0c4a086427b8349065a369c6c697eb06b6262409998ce865b189410c84f71336211c47697ed1d0507ee71e819d1b9e0d241a78e7d108e36420cecdcf0432396429e95ab1c8e35f46cb8c871b2e00dc12088092b560d9c43d821909ee06747448e2506b607ec20e8f192c2e0c1c1ab41fb8272174c2e888e7235604ccbe2832d05521c44c1484f4833b090440495ab06ce21ec6ac821909ee174c2e8862523c223b44ae819d026a13d4388873a833b086427b91e111da257447888730c4a00dc2b4880d048a173c2e285d10baa122c0b28195033a07b40f181ef0e761cfc19287150e261ed43db8a0b03f632343f98d469b2f56ac10c84f71c2a37bc3128e1913fa365c6dc4d7d9c8e086472c853d2b5635f46fc8e151bde1c6498b4df9ab5637e4643ce991cf618946434df9ab56086427b85cf0ba617446fc8135027213d46c68e890e22067c31291e125ae23b40ee895d2d6a2d326fccdf91d3d3a8e0cf8db49d3f086427b8d8d1d123a060cf848a9bf3086427b8df91beb1c646fa4df9843213dc6da819f1bf137d6312953f23c1365eb0b830506ad35f66cb8037006235f26cbcdf5005e365a72cc7851ab137e694081629b9f35643c298e91d6a086427b8edb0c4a373c29e8df92b5647847408e19aa8223b26e7c6251ab2) (q (ReplayFast.packedGroup 6 0x1fcc2b8856d1a054dc612b8a66a00720bcc554f778e4a14f27b7cfa12da93cc63d68616956749ec23f4aad955a12ac5594f23a0063cc40d18f6e9e373ddc78d81a31e453c7e52e928e99ff00bca834cb39eee3c7a5a3ccff168e0db4659536b8eee1dcc30b53699b3e4d8e77785a2a69b1d5c211468d8d1a2022999d96306414cc634386168ee35dcc3b885828323008c0c84387870e02bcaef53258c0e574423c83bf24f517162e28ceca62f1f343e88808a00b40143029234a62b1cac3d8530989761102977c3af16614b7636e8a332ea20b92643cc8706ad4b5e1ae9722a453353c362835d245111ee87d847aa40310fcb3a85592402091a964ca15148202d2960ca55072d4aee018861f1b454ac668f978b17394ab64149213252f395c3c55295817a2e32946c3970f5a0ff2942d2090ffe10c2940c0a90f7e0b7a053c0a701d1449e2028407224d49ce11c82311bfe083292fc6332ba148a687c86c4a00706a40cf9002a1ff3d5cbe890fea44f0a04004872706c2353c30b52098ea247de41087d6a3e70b641fec27907f9477e1528eb11432091a8e9c01f1d7546de31198ad133546c62be9402a34708e41188210a3031ffc3fa878aa16746048598b8ca3030eac1d48ba6a2d745ac1d583a9176d45b6118999aa2d734041d78b90882314540d09651082223c400688511fe145a65d283a919dd459602f98b52c59458eb3583a907562d8a89ac8010f0a1f62889c6270d0e1b141f5831b0c9243e672b887aa1af18f481950c18e3a185a859c3af19e1417e2ac843ea067187cab85031897610f2524c6f714913fde90996d49feb55d43c7862f1cad292633586270dfa292430b4feb866e00a27ddc14500513ebe263973d0c5a5ba278cc7b70f7a4272783c623305a1a82778c0592db13bb650e87d49d9b12a47664edf87ce0cdc60980289db743ac8638f9b03f64372769ca170acd3a8e77785a09d3f0d7443d4e99816a00a26bac88f2c2d2dbe6ba8a8a911f0aec048888f09520aeca47805b00b22dbc76993311d0750b47db4e099b3e16725bfc82d1f6d223e5bf82bb111e3bb47698b6f291e382402c8ea3003a00fc23e8edb0c1619142308dd3298654dc18683c71f6d2dfe15d888f1dda5a4c5bf8ed316de523c7048edf00b23a8c00e804d29c213dc290847d1de2182c23085970b2a3a7cbbc839b1d32068c8088f9121aa3a0c8334e9f88fa007430584610b0a0d0c86681a3219e3a7c8484ab195625432782c7f7100e1c2a77fc01f2f5d39fe0d18e7e9ddb0aec7764efb878e529a776c307291e016c5b78ed3285a3bb43c383fb1f6d3bb631586bb0cea1834a709693291e016c3be8ed3285a007c2348b7f02aa1d5c1ab853924864cd41a04e9f83de0014436893d0b821ef43dd916c9aeb3bb46244b6f96de0aa474f8d752c2d3bc6a70862b0cea20a4756c2451d593a7e7788b7f29c23b7c7c39087211200cc3108e9f0a42420c77592bb20fd3a7e5b782a9111e41f4b0b8b7f02aa420452590831dd63a7c77cc5d917453a7609c8e9c9de35a4c5b782a9111e2dfc2348ef12c2e0bfc83c8f87006641f483d8f871dd640e424294f923aa54ca778c2e92c2d38062bd8e009ddb12b46284eeba10607b47c34b6f9dd611ac5bf81552c2e0aec525908316de3e1a775d6930576223c83e8bfb20f2121483d4edf8eae538276dd48f003a11a4231846b29c218ac33a88290e1658c451792172cae0242769c05d0572523a269cfe30a52444a007c8f31236632400784d29d9b19cc760c945153d2dfe15d8b7e9d7b202c3fe878c9d6b1db4b824eaf880a10248594e59a0f24024843826d0c823962756cef70f3939668448e5921053a9e67284af19dd2dfe0488b7f2c2d389685a90150c823892748c35d07b50916369824496ff223c06f9657291e0164be3933129c2200cb49805b1d4e0174756852f0a6614a49368b7f06920d8cce98fb70b423a448414b7f9f2a439c8709081202a0d3c1a4909506c641ac3dd81f106b62dfa756d42d1f6e3f0a753c77d29c13a465a68e910c113a96523870a9d474724c11832497ff2ffc601856f15bd3a7e48b80909d3b54e4c7788529d33458c89a9031080a0d44182834f060e0bec1a1826d0c8245ac7d78ff722d2417c87c80990066188433d81390e324a1274bcfb720e93a4e09d81eb0066559c0614e919c3216222cdc59b1d1f1a3423045998b3217e2746d2af10f53a2e54184ad17f50ace1b5828305653a265558d19095a34d2447c88f01213a0e0198e7f86b6474273ecd9f0b45284e31087b733da284a71ec7b71c7939ee004826d1ce6393c7328e770c02396a737c7a303b51fee6cf87fa9cd30f9c20788089cb341ec300907e83f704ec0f6803303f621a40b24e478e2e38c271ec1ed1c5b00ccad3488fa91e00fc02e801f098e608c797862b0cea191431d860d0c16538409384710212118c237801d09ee46541748757243e223c173830d069e47dc7db90832112421c7e18f870c42215a447d21f0eae5a4c02d877d003e0de41f383bb33224cd4512830d09ea0e2c7db888e9c4b439486b90c1202a438471290e6911f4224843906120f641fc3108679111d3896136860095634cd492146018c4219e420385870e2e2564300890312422ac2710c0332aca556a70fceef08b602d270dc45b0b3d38662db85a91741) (ReplayFast.packedGroup 6 0x4c6a1c7c72b071d0e1e18083868313062450049978502265a72fc24d1cbd1236257848ca99b00bca664f0b84963c2aba5c62532015d1e01898d6938317244e0573d8d9a64fa1f8c3ab07e1027e137809e92d71b2c4b548b7875222da333c2b10ccd5cce8f1829b2dfd3f7e27d85151fbd286650c8366ae5f239c20d54dd90521bdca6e57298dee1bf43249598ae135c2430b56fd86da32c2b65cd0116920db465a529999522cec1b68cec97c33e843c6414d829a091a5edc371158e2f8258ac0090556361a263d5fd18064c745f7416782ce131a447cbdb15c521beaad93bf10dd130633488291e5a4a620cec37106d62c520b3d6fd2d9613040ce81668983059c447882909815b9e5af8c07075a2fba731c8290f152fe61e98e632f092d7680582ad21312d6e5ae8b5a97db2fe45984be186e25b9c5924b6397c22baa5aed79f075a0e7c5f64b5b96c62d6c5ae571fa7d20e5aad6c33707214e4e19c839287e720641f949339a6a2e8c67689332725267e40c95ad133d4e4e5d19393199d5c5e50b8562ae1713642cf570792ce0eb4b82c39f19a552f651794bcae03021c50a8a1714ba159ab6dcbef18e60a0c64b5529870254a2263c4c72db55bf635d8166add3297465d56e7873e54fa4e6c817139a1782b6dd77b02cd5b66c5a86472d8610f29afd2832d264d7ab68c335145d5b36093811f048d5b2e26396c990523fdc3864d039a0620227bcc8291ef15926b248af2938b0e9c4e25641ac82310a74ac2a11d2a0a7ab60cc51097e30fab5ec6d930195ad672b946b0f962022b51cdc705455a5662a8c512e663ebab47d2a302592b065608af2ad0f15a4a1e962495df0dc41b58aeeacf712a4401567798965d34628566b874e30ca61ec39f187959461b884beac932c041d08af0ac835b9c636563982d205bc0144ac196020eb45605631a45e4beab17cc55075a2d92b15cc3f06e22bd2b12caf52dfa3142ad7c723145d2f1675895ae95af2f2456b836d1789585661f8c3918a13fde36986d51fed57fe14082a1132f00244cb4faf987e57746284c4f98aa30fc5b28a05189d059e0b38faea03f33141d18b909eb3407c1578f589b3340ec848900b211a36648474e19a12e18263048e19174e16ac69855fd980e300c2db8b5eabf73bbc2cf41fb8a0a07eaafbc237016a28629fdc03527f6281a1c7c38f029a0d02650c5b717392fe65fc836f194157be5a89990a5eb205c97a522d81ba097c91697cb268204ac6b7cb2b1add544e06e934127a1197630f95130cb957aea848790abd33ecc806977d20392d0e5a18b450b522d2200dc8292a12006c317878a97bb2b9c5fa836d17b92f6e5f9836d17b5579e0a08176abcb0a0c97d4b5196a25f2aaf0c18f2dea185aae3c61f2b9a1052addc03f304956de72b8e68ab6b40e483e900920f6366483c4bbd8b4e2ef29efc015003a4f7c13f439987b60cc41cc4235846a1e2aad9d0b3039a439aad7ce1507b53e0e7c182ed1f3d56ae0588eef08c1138601784e0890b121425b99052a6553f6a7e90e09b3319fc6cc559f8c4614643db982e9b33028c2428d992bc154b6941843d002a15f48d34b8b8d1e0b825c0d52d17162e041d28b98ab330fa430b936b0e4e5ceaac9cbef1872300aac4cbef097e300aac3d181329a0d2c3b7999d2bd61e42abecbef180637f45f2557190523de4a6587070f16417e3699212a0ab019c82f82469d2b180c74a5051a0a20bc41759054a0a344141779050aad30b8416f8605002e09faab3d039210e0bb483a556586860d9aaa3cf87210e0bc483a4f7fa2fa5d3c7bf4b8b873a0eac5c5553f958e2b52a98cf8b05d640f2a96c3a9075e0e8c66550e7a1ce33c41d28cc0aa53208c3eb50e787560e746694a579f320bc48774167898e059c3398a572da941ae873906b2fe637d2a91d03d1f160bbc8564daf9b5e0202a88c61f0c3642b2807c63b0c7e18f4220900eaa0f40e484382ef1f0d53f6bf88f4ea9230484a48497bad36132c2bf897aa9d3051cafb497b88ca179cb88897aa9c31a1444d54dd8e4e32e278dd36b06cd32ce78d8cb2a9ab5dac1ed54d3815e5a8aa68c5212a09122e28f848a9eef1c747bb54bd8d26185aa51c0af05c9525e3139452a92b18b491a54918236050450a4f3187321ea4798548f8156129a3fdc7fb101135be07b8a3a977735bc2db85a91775521640387f90f19520e3d487ad1df94e061f38809101a4e02a3fc16d0051134e2699117a22e06847ae54758f520e62a28c7ff28a151ae72b8788a8d3208cace54578b6e5ef252bc755098e295aa1ad43507b551562628916a8a7353c36254518d264daaa1fc0cd142d50eea86853ca86f208c38350218c7e18f4810543586860e640ea81d114b150660e8824702920e620c8c01d0321504e8f19402a81f1c94947540b88ae226a812c829204928363fa8a0ca80f20b45d553ef80ce110a9f6cdc7053d4f4612f820e9d0f3a1c11896eb0c16302a9e7d36b10114f36909878aa7970fac190832300c24e129dec0610549474e00e91d2a773183494753b390422eaa8d6c04923594e5e2a8978294fb29f452f53958db20fac4148e57101129f61b68a7c97c30db45f05385932e0a9254aca9b14d60db454a53838d064e063d48616a3a700548e94d03a77a1dd430b4cf9b176160a3f9c7f3166a33e42b78cfc8fe7)))) (q (q (ReplayFast.packedGroup 6 0x562c1b19829290e5b548c092851d76386c7db839317111986048808d0cc237baae3d86d210937be0468091024237bc0918e4a9bdf023404880df011a0244090921f011a52540488167011a5bcc02d805f024600e4ac580dd2546366ca1696d51f6e37bc83b900920f23f0c83e9085210e5d5ca4e864102b61ba4ae35881860a0bf43d4587f8d86610ac38c6e921d52f665ee8bdf09562f62a28c6e91fad080e1048203048d4b664039450829b00dc96c414982920532c36c6e9210d61a636a8654b0c720acc97584f90161ff43c543cd879a08526a9c62f1a9e1f2c3624b4b9696354ac10cc110ae22baabb5cfc70a023f3aba7c86731295b36410878aab932ca459784ab165956ee84090770a2a3f0a346c6890d192ece5da8a7909622ecaac0d581166954e6526896e90af147442b54adaed600dc01a8f70a7bf3bdcb6a53cfae6652629c5cbab27091d363a6887aa6ff20b4a56534d87d21dbc6a74ff98fd64e2a7d8c821252d3a6672b8e6c96eb20843ec4b638462129a58ec3e9279d2b367588e98942744dc7d881eb1ff121561b8836b16390b9e5be8b91159a2ed498d8b74811b572404641fd95be300c5af8c0711622f92047cb6317d90236173885503fa56ec046803f29ce023cac5805b285a284c7db934c94274654a8284f705d253447db9087210a422483e907f21061ba4509438b9bd259e471c41fd807a07f4ac5838b011d0a6e167829a8bf34bf493d87de83fb02440849829290e0b9c2b488552e9e421c71d8f8720ee188c01a8403007a023cac58a4100be016ca16900920f209b4320848109525b340fe84bd27be0ba413e95390f0a1e1c3bf9805211217e41c7859b20c241ec38c867926fe556aa9cd00920ee00d4311984f08325b6c47884bf10b6345464095392ab64d529efc03d247e366cb6a982132b64f7ca83585b87aa4a12c2ac76f14792bbe123831928592b5e5778ad6b09f00f475d96f12ef14d36a68950509ee118c72c42e785ce56ec046878f331e4d325c4d08720fa42145c49074962f2c5c0ce42e785ce5726a508090a2ab401c8068fb30fc64072173d74f05ce6154cbc4e838c16181433a42e7b0b62154c2782e7007a4554ac5838b80b63a0a173c091024e0424c1494872e9e421c71d8f8720ee00d4c319079306a239c478803d22aa585c316883710b6562c75d8a2505d219d4aad95392012182c83d90392b920b9c17d848307163a72c31c05f22a9616e0488109290e21543c7985b1f6e1dbc01e834b143115ae5ff87f306e22cec59a856b166d616e8438f8720ee00d4311841906aa0d446cd88f11f8641d4174885b32e16156ba4875529096146c8f8fb6b09f21542404b178fe61ed458c837106d615ac58b4aef95de30a41b78af2b07b16dc5c64b4bb07a2d2c5a9583d8ada65f2c17c5b50b662e9a6f3c4a91bcd2e263748b88b05b4cd41ed58259f9a147486a5821987e12fc0fe8c508f131ffc3fa87889d3b3a74a9b57f189b6185abf6d54908fd5fae25297c7900e20043978a4cad8b42747e2851f2115568e947924a9d3b2454aa44e93a12a0bc47ca44df89be38225eccae117b20db45f84be98b6e2b3244bc3a117d1223e3d496c5072121560488109304e0ba450f803d05fe023cac5804d00be016ca1688550eae0d541a595051f6e3e1c83c90391f8641dc8308035080a3a7242ac03d011e017cc1383070c66024408482e92e9e2154046846f08461e3cb6a990f112e25bc27b95b90a5e102ca4e97ea90ab00f4ac5808f00b650b4c1382ff0122287c174888f06923edc084908920ee215428c908290ab3e1c81c908920ee418404c8625006a538c06088551319223e01e958b011e016ca16982705fe0c1c3198a1f01220424c1482e92e9e0d5cad197c70cea18341a0957f2eda492c749819d911e067464d836f16693a4e7c38fc320ea3a4c83f57c7b04e00f4ac5808f00b650b402f8a1f2daa13247db97c72fa342247e1851f20ed568ec13830706ae00f4ac5808f00b650b402f82ff0c66287cc14974f0efa5f4433a860d068255fcad157eb9f223f348488e9321955f4627b96d509925f1e7db8f8721123f0c83b8f8100661c4493057bd86e22cd2bddc63108455276a4e8ba2af0f20ac2c097868e77538c39d871720d15ec61d68cc08b4b41dc2d28fc2af4f620cbd390a70a324382987d30f21114aa67c3908920ee4aa483056b590425ad2bd3c5130a1e42a2bcfcb85176e0e845c8579ba02242c483388f921955e46119820c9f6b1d147da578d8862614abc5c6070d8958beb178c3eaef72934252577994660c92bb5cf8b00663f1abb3c59508f15d96a278a42910f092c0ad85b9110d5d8e851906721aa25447e655e3a0ee3e1c84290390c3e578a14dc29b0c2d5d6e25e89b4aeab41fc7c3907b210607ec7e15753a6d6374aba7c16701215d3633c8f06ab9b187cae6841aae7b026c81f5393845e08325ddc5d7177539a64148e688e2b1af438a4c698b9a31a289fc3a9227d138628584e0935f12ec4d749c1849e270298dc2552e793a1e18c8e86a5af059c96b4951806e2542906c51b24191f8e28f87e29e1b18147864a6d8ef229b258acb151c751ea63d49392a4a70bf4baa500584a2494a70dc2fd200902360468d749bb30bfc92f41d783ae386a6c6c0ff1bb1209e4138d8c94032094c15472b895e) (q (ReplayFast.packedGroup 6 0x3d320d2d081034a3f4257bcc3f06e25a524cdcafd15ee2bfa057c1752c4a59dc3b687570f1a20a4057899b292a18b433a864731665a7c577d9531e7d02be0ba96770eae58943b6878d10523a0c4168ebd0c920634b5d86752d0e5b64b70818f0c564bf4a1482e5015e2bbc25e8a1b04d52d762528b17820a4d2a574d05320f9266e3b696c30f1a20b456b417582ea2d74574878f331e1d4458b95d1232a3d3484090e30562429c30f8ed7133618f480a834b258642d258bd195246a0d5458b4ae996ba2ba48ca8175292a63f458b4aebad8610f4b1b864f06d12afe0cf8abe93373c4c4cd4ae19eb62bac5708f3694af1b8c52b4b5da32a05d47a690810dce429c5ae90e305625a143324b5d82ea19a42608611292a63f49388b179fa23e5485390e505e242541a8834320d52bae15682ab1ed92b8615882ab2069297e0b395b12611295e0838326943705cc29f47c795ce297c55f8aeb14362b823dac6492eb915ae0558e8e82eb05d43da856b0eae0d443e395750eda1dbcc998b168f8f15ac1a88755246a1d140ba88290ef6130440687c71efe1fcc1f595688f8f19a4938456b8ad605d23dac175105238ec8ca856b0eae1d143aa835132920fc41aa8a2f002a00643e3957524d21db49c587b52a8a56047ef8f5922191f1e414877b0982353c3f987c68ad74654414878f0f1a48fcc7e87690eda006429f928f09fa56020fecadf180615c45fe4175998e32fc60b817503fa65d4ca6856a83fb05d40fe94931f6d07f60fe8b1502ea305ccbc9269197e652400a8b7f06960fc41a887511abe1db43c8882d197a37645ae8a5705620ab479a4cbd872632f26afc175198e32fc1a89935162d2dfe5bf938a99bf0eac1ce8b24998f1d5c65fcc170f1d32f65c08b5c983b4dac1b24c17a92a2ba40ba8c17232a48fcc7e80170032303cc9a8c1d069632de2148fb6983b64d47bf83572fe63074198853f033932c67be8576983b5934172823f0c2250b41a04c1782ea07f48ca834f06a20d0cbf98c0f22aa0aac60acf431eaa3ca46fa8f3c981f18b46a44bf38352068c7944beb8fe6484a5efc62b1a91173e91e82ab22a90fd6b9d91c487e318dc91a41a78c3e188c88f417597be069c1fa8175167a1cc43ab8751166a2cfc2e783f10eda3a6c5934bdf834e1e3a5a5c1eb18b9069e0d394952a8e2ba63168ae39d063a648b741a7834e0fd48ca835106863f0c83b9089065a41823f9c68b0d1e20423e3d0511f063e9a39fd2090ffe39b239ccb3d0d3a2cfa1fac1a71f7d0fce11c8326834f0d54023923f0f1d05060a0970c82eb2cec0ba878f0ea21d5c0fe81a707e61f1c34e876d0f2220b4684837106aa3efa1f9c1750f1e0fcc3c78751331e5744951835506a232cc1fa81a903463c9c1758f2a87eb61fc79d43f386aa3c8c7f241a782ea1e3c3a887572c5105d659d873f03fa05d4741962922de34cc34e81a71e460dc40d4836f0e720d541fa41a782ea1cfcb148d330d3a3a0c8b786570fe61db47f283551a661a743c6882d1ebe44840d38d331a3e33b428783ab07e51fceafc8d1e87eb1db4ce994850f1a0fd44168d09193a1a748f183311e460d1466383a51ec51ce61b783710f8e3c8c1aa99d3290a1fcc4168bab0e711f1e5a5869d1abe15b46b4473f9cda1dac3ff87510cea189cc464739996215b465b417583fa1d5cce994850e7e05d41b8836f0e721d5cce9948502ea0dc41b783f503523a0c8b7869d1ea505d66998e8322de05d43e38fe482eb05d491f47c78d3a34d239fc75733a639b4410876b0eb219d239ccd09280e32f22fbc73f0bee1ce21facd0b280e32fa1a6d5f1000907f69fc8c0315d207f43c787310eae1d443da98210eda1a743c8882d069a2b8c56e85b307ea0eac3e3434d8ea21d5cc1085710352068c0ce834d17e507f656f93f918062ba4741857117fe2ff43b687571cda1e34603916f105a1a747918fb702e65b848f1832903f92ba66078ae90eae15bcce994851d7a30543b68e6d101230744168bdf17ee59ccb70940523c60fd45f58cdf182e0ca446c81c7240d0d368f1932307560d3479553f9a7f21e3c39887570ea21ed4607876d0f2220b4601982107e22b742b88bf2a7f3195c6018adf04ae15c45ff8c0517fa1db440d87571cda1e34603882d17de0eac9fc5899808e09fac3fc2eb21fd51fe0ba947eb0db18fc76b57d38ed661b29fcd20f11be25e446d895f0d3a61fcbe985d927f162462558b1287e3483c46d895f07560fc42ec949aad772254b5d8082b107620ca0143f3afa61fac1f95883a3ba22542af85610ca25aeac3fc69d0ddd0636c91829f2d620a840c698b2a61b1b34986583f8c5660fac36c76924e12cbe34e8b2eb0531a74b14579f828a14e2bc5ca4d093d5c1e1c9839505ae384ab6dd7072db52ef620685b317795bcebd28e130721562e68085b717214e4e308978a998b4e4cbcf8d01074e3312a43ccf119da16a46755465980e0eb45af45a78b4e16cc698545999ce348c1d68b9ca7275e7c1d6839f19b54d46a2c93b4a4770f54c3f516b895666f25b9c6cd0d962dca75dd46526a12d9e8b58c6318820eb45b34d559abe48ec6aa4def846e4e4a046c08d07d20f94330cfb71c75023604680910cc22e2606f94948cc302440b3808d02465bcc0908a250cc207fc02d803925460d3c1aa834907f2) (ReplayFast.packedGroup 6 0x28bc30b84c909764152779c8290ede1e2c39187911de61d4c2c14f3b9e76035c15e8fb7210a41dc79f9009300e61b279dc82901ae55c4c9983512fa61e2a74cc0d301ca374a5bfc4470fbd2c7e21b8582961b4a5454c4ae391365e2c08284429513458c5e54a8199e22cfc1b68cac94ff0eac61746b98d722bf253ec3ab15a91fee3fd837106de32423fdcb1f06d62c323d8ca8915020e8453f46cf871a1ec235ccc4306da30c22e7d70315e905d63b5817489832d941d38c3481af173ca1683e90cd25b0c41480d70ede1e342c18187085219bc19a8cb9145e1a345d58d9f0d1e1ae426083451eb11ae60c58f5b01a63cea260c5cf07d2035c334942d045e08dcb6193ef10521dbc3c6858309ee10a419a8cb9269a1a34337823f145e1fec5d5868f1cb226a419897ab0ce6130437386b9247e48d49bb8f7f0d9d1ae660a923522fa2b8a330cb7f32a5035e334867310521e1411080af0dee1c7406b45cf8b9e0f9433986608b9f19cc2e78fb70d71275653e8a808d731ae433986ff04421e144ea8343210e41dc79f908920c200c474c49d593aa19bc33486b90df619cc37f82210d4e367c3bf8e690f0a20a4643830d1ec720a48e797ec93ab173c3398fb713a93d7e84e909b197f1edc84b4c15a0160aac7a049d59e5a0c1435c86730dfe08843bf866f0cd21bec2e78f2d10f60bf407392110df619cc37f82210efe39a43f146b98d721aec2e786b915de1bdc339882913aa1dfc3c28d4f197253743928fb720ee4224954850720fd2bbe33992a28d731ae424047c7861a54dc19c8e9c88f711eca8346b98cde20a43858a2f0ce6627c2e794950d720c143e3949501ce3edc3f1d0092db641d23e3d4950776386c3d445cf8ce620a426081670dce64cc50f921d29265bdc1d989d504621dfc3c291c9182a1bec37f880917163cb4c7e834315de173cca986cf197e3d5479e87e31e51173e0b3923d0b9e3c9c0cf84bb0f8d2bbe33981672a0e2bba796c673292930564148673143e27543c2877f02ce3d7c37b8d4f197253743888725254663f47b1924b182a57a41558a831e5a2b7a7b1cfdd25513d7ea4a84809eb708fc13d95f6990f48fcc7e8019190d3d662be8f7728713cee0728a3c9e6f0294a474df59f9a419c6fa90d48d571aac20e4f2d833e3cae7b8810f1f993c9e7eb8fbd05de3dc2789cf4f033e3f4a783c34f06a20694bf9853f16693a6e7c3903905d641d274cc71923d2420a746d1eb08313a2e11f95f69cc31c9c38e83569ad319549c04d5f86ae052452c4bc980865aa492994d495f72f2461c8bcc8c27106430990328d5747ac34f44c18ad2357c26082bd1ad113062b4867315f61aac2604d6995f61aac7fa4d5f8ad2088467dc6730579337e66f8b31074a2c7a5abc4390051290ebf78feb0725088611094cb2ae908861108593905e130c2f442d38db25d92110c0af1ef20884140859300121bec1698beb0ef61ed413d834b14865cea110cb57044132fe7a182ab20192d5e41480af143e2d5c7db45938cde3de4414989f1e0a1c2c8e2973b2b5e1e32169c82933a61e345d58f2d197e0a82110d081105208845ff876d0f1a1d5c0fe422190521304369870b015e287c3378f79162a421c110950508e23a3423187572106674c3c686930eda0bec16990752f861ef42c98ac696af1dbc214834b0f19088683b9087162a20a426086d30e1602bc30886770cde3de437382e916ae33ec3bd8757102217446cf822096af130433b88290dce02bc1748b5719f71e343b685d109ee3c1a5abcb1509821b4c33787571022367c25d8b5694871b64a278a42998f01a46e94cbf859e1ed2521ca3d0046290a256caa11a3e12b468745d18ba256025f6c62b29c92d5e21e98851d692c96c2691f4958f2b1ca9f8b31073e2c9242ac047302502be05788550f1e2d2e57a85f186aa0692057cb57015e0ffc2f884c5169517c6057882b1d060ffc42a89170be2654c1178cc71e7d2d5e057816707fe2d2e42a99531e7e2b8eb158bca90ab21540578ae330c61e3c5ab83ff06a23edc5a54b5796ae11cc42a4b57b22e02ba571c8550c4e2b84571485590aa1e3c057986307fe3edc1f883512a8d21568ca80af10aa2d5ca5f876b30052d5e1a880af07fe2dfc5ab94bf0ede3eda5abcb7f10aa02bc1ff877b0c5219d4324834b06ca3eda42acb57098602ba047cbed10aa023a5abc0af07fe20ac2f5822f197e3a0c663908716fe642c39c81a506a60d145ab4cc79f6e1dbca1694bf0c92484a65fc70b0cd2417ca4241a59f7e2fcc0d24cbd95062fbc5fd893518091ec634787b0982f1a746914bcf980a1a746034bc7932e5a8a575d8b515d52d2e8ca9813008e2d2a5bfd075210e52541788f86969741d48428fc31f7e3e1c83b95bb0c3e2d2a5abd30f2112418483b910f1e7d2bde7458c0295c31aa426041758ffe1da4a5e40af82ea2f2c057878f0ea2663c934997915f639840ba8ae1232a09fc91a835106960d5400a938b105a2d5c56b991f046e08bc1068af715e92d5e88c910b1f4643d47f0861f027233ec7d74afb815e05d43c789d78eae59da4eacafb182d1b3e4ea8bcd13ae2d5c5e78bc70d9e401257dc0af02ea1e3caba87570eda2bea057c0af197a2dfca5094950c5a5a7c33a8649285a5f9a5bfc0af02ea2dfa65ec0af182f05d40b38b7fb2a6))) (q (ReplayFast.packedGroup 6 0x3f6e8c48fdaae071dbcb3756f3a1163f1428d9096a2331fdc88c54b7853a28f2088c259296e0442709c3912a86384a32ac8090caa367ab75c5f521395b6e86c850721d95b6672b8e629fd73fac56355879002168a58ccb193011553e745942c959b08548c48169159913e640a84f89b4f0ab46d3552d904a1f628f8c2ed23e14ce60689338844320ac11053cd903262921dcc3b92a9d3a1e11c8e86863b1a2c18e459b8162166a3b1c8170ec548a60b39228a403017c90041839036060a992c7f52b0d0c061809324a593021c964465f8c3a197a02bc64100ad4b76323952c8037006c3845295905a4a5a8f9c76f279944d63fc91349d834b74bb74d5d89523b02300c5030c0134f68f9928c98db14546ae44f9895e13e230cc62f0c312ef6b9996c2977334f45de8bb896d70ce4b834ab598da319c2d88b6a955b5e2c250833b21ed151e55a85471559318699a87a3284e577a62bd2950c0e4a4a611caf9185e315c6118c412636318262bcc57151a12bc63056a387f665fc1fc5697a1223e440f890cead2b5a5484854cf87f60fe43fc94cead2b3e441759040976b08dc11f8bb4970b0e745c25685ae365c8a7b9cf9f03e207bc7b95673864a4ccc11c92908a8f12c42a34a1187d637fc5084ce3b0a64e4c671483f9fb241cc09c8fd9107e42baafbceb1042551c6063823f28e13f6eafb816b82e205ac0144a138d0a45ba200c401142537d66fa90a29f3f3f6c88081ed1f3d59be7458366ac831a1cb9c9390a05b2094816431d863a5baa3b9c60d0ee65ceab1bca330645513ea278299100e374a4d6c9ad21212f9e3fb8be6ac674b1c2fb48478556211a9c1d383072d58be9b58b4eac571fdcbe055f99f56043c7b055f7839602d2af8c89b09421b7c22155e98e5a0544abf49a7a08e269c86155b79de2022a5cfcba3173e15bc565551baa363e52ad7cf891f8a423c84b81fb2125448644a87df22415666c1290ceab031ea4b79829d0c2d3dae25196b11ed555fe87b9569949a226aa9fd0d50f76433aa8dc1a11e3941a638b871920d13dd60d0834c88033dd420055159e9e043c7cb54cba1b23f4c28590eca52b56140e79294a91f5e6c8665475a11a402c84988f920c551ae86a90cf0a06432a2fad07321be41342fa90c8a88b28a418f823928e9506e00c941aa4eb187c93a5441a1ee1292a05c02921ee502aa1cc93f0b85192e325951a9deb43dc77a84a0a40f481ca9353f98a6a4fe427a540790564d12903d2fd240d040ec3a8103020e10fa19fca29067e4fb2903d207316a180cb3754058af650e27bac1ef03e23dd29fcd7ad0a7d0d361a6807ea7df147c85153ed93920c7a9d8d2072d614e062c09380a3b73d0484c900b055e476a9d1c26328814e06415946aa61f4294857850321514c261cf8f40a5df612c2829856938b271467852c385220c6c87c4e8d9d1a348a954d40323ba549a950c6c312cd271667689c517193dae250849f020a3daa94ad2932b0a183473e5207a5fa62d45149859063d47ae447924aa3b742647a0908b30da402a8e4c0990c3e5d1a8b3d3b119cd40d64e4832292cf259c81a97b106f20e9c4b3516399de34dc1d68ba49b1f363c68c51559a6e34d42558d18a2435ac414f980d00c2129a88fca83180a12c46014f6d872208dc7b650f7820243da88cc7f90ca9443e3fb9166938b27146604bb5816a285a35fc6bf175328743ec4a79976a2e4453c893517511ca63d18728a21b2aac69b84af1a312f5e5eb8adf180a2fbc98d8bd0a21715fc21f50f59a462e742d88d1ca0d71c949495051962201dc5495035ae0a33c280ac23f2ef53fbe5638b5b1fd701dc1204fe580ee4fea746c5a91a39306e59a8bfd00ee2a8244bcc1b112e2fd2737d02d2541223eabf976d111d340e0e7859e97732f042d68bb8838711940e143f38f520e4451983f2871f54541c74c0d802a63d21c7c2a127da0e3c4cb4be78ffe201c4058d028d433a343504a858542265c3d2828100120a8414f93ed132e007400f8e6e93d30e8c1d78cd293cf059c3738b6113d22a144f38c0d18224e8c5f34fe1aafa2f2a7efc2bd25453f7600e95de9f4f0d547d344c7adce131a7dfd6411f7e342c1d78b949f7f0eac1d48bc09f5f096c8ed4fa7869e1f726fecccd1a3e37f46734fa397de301c6018a8317963fbc5fd4f83a8f658cc30b4f7d943a1f5a7bbcf892122043c7a0495192a241827b6d543072208e48174d838b6a5772056c0ad1b053d6e00c96969e77304ca0842218eda511206bc0d704423bce7fb900294fb3bcc53e8ac89de70ea49774e998c3a1382644c44327de00740ed4c8799120b0466d4c358afe5e0a5e4d0e7187e30d41d08c548fc742ccb17466181e2623a23dc5190f6e1aaa110c67301ae088423d866907fe189c37b882f2af61adc35d86a9015e56dc3c283db2666566456b8b811c82321a23dc0d7044219a41ff86270dee20bcabd86b70d761aa4adb933307b656643f1422181ae130c06b882f0ce60884334866f1de63cec7db422181ae130c24080d71de619cc1108785313e11ec337882f0e1628bc3bf957b2c123a64c4083050fc511ee417870b119a059c79f957b2c12654c3308bc908f53cee1228f052e11341e2a98d069de70ffc06bc0d71e7610a4414876f0f161c8ca16823f0f2208bc11b96c307d23bcc9a6862f0036) (q (ReplayFast.packedGroup 6 0x60cc9ce92e30bce20943d981dd098a26f4abd84b91d820a5c1eb9189042646345e1823b0396072434a846f0d5a1af4aef8e6f06aa21541a4971b02e64b34b178a5918464c3c86085f50a0e146486c4e6f904a4b8c292852b1cdd0a5e760939d25c6179c14b823b20270d3c109429786aa60cc760939d25c6179c41285d70f66077402398bf08de21541a786ad055205cc1a491892e36628ca4595f72dd218ec026829720263a6c8609531208645b47cb989721d9410e7c982eb208545b628085c3127624fc8d588ed05160d6c83989fd1f094306831908f2116424cae790969d83082c9ce8473183b1d443ee4bc38fba56f423f4a59904a1ab435e95df064e0a4486098a2949353e49df95009453294c0464a11806e1894ad346a18dd21a824ccc7dd071262323a6c96712664c74ccb44e9837a4c1a19fc28100121d32180c33f266618ccc918a330e9220043fc87d90c660cfc999992314661d2440087f9100e5d644e483430e5e0c0418f823101fe26648ca846f009629642f7977309d2160ca424999869e18cc1a183d707960e6c51987492ffa13ac3198681183a1b6434a96d5300a5b5432b831f01fe28cc36c86c7286209dcbb98a79152a2d1c126866baf9e339a275d0831f863e1c83b906113324222180c633067e4ccc51999232d4a1b64340943113920fac172831d2cfe201c400874906861cbc1a7830129a25212180c7492ffa0c044bd933b07e7069459a433f8c660cfc01e804b07e60d0c1df80d71bb251121f9c33f0096011c01e863301ae13ac1f983572ba21d24519967289d70cfc025803d01ae18cc1a58339145257441c68b74867f18cc19f87f9100228ccc918749250d0cfe319833f05ae604ca1889c907d63cbc19281d130fe08fcabc8dd914920d3c0a9866b24e213ac39284e30e025414c92466b9e5e18cc19f987f03a2604cabc8dd90cd62842524c633067e1a1c79781d12af237645248a11a8360af24e4c6332546010c4e4992132aa1a1c05487a5077e2dac894892d1d8228425b5c28f05222dac30b49c9a546272423998c094234ccc7978325077a45b24e4c6333246590c02186c508e6338c23a86851786128c118823f139224b4ccd8a1103ba0d441a197631c962a7ac91c6d92e456486ce386ad254618ccc908a330dc21d24b8d83d7125a5a8415b8f6e9d4f3a9c54c59218086590c1919035125a08c41eb999a9b37366c0575919ac2e02bac89d48323e54ece9d9879f0f423bf418b591186e20fdac82c08d1e99640e04680ae8e0b1e2cbe98704b12719ccc4955dd9a6657746775901810a02325aac08d02592c8e94d84a495a30dc45688b55164622e645c93a4b1ff1d5ca4258f5af9a2822989ca09262651725f0c82124921ab45f058ef82ce33bac76c1671a655f6e0b3975716da0db4bed81672eae0db46544ed38eda3b4ac74c57f122d635e15d808cb18f03741ed4c8d84d63232c62c6210266262439b56d7812202ba800c62721f117b626c90010bda1ffcb6b58bd856e0aec06b58b38f7a1a92c56cc53151612c462858ab9a1e12bc55058a9886e15921a6c02f06995dfe11c977e87c30f841ee8c96b14f17f4ae658a59a42339c68789351541628e41286bd1751522e131948aa5131edc2fb91bb238d3d9e7b390ac80fb01f4944954aab97572c6884d6fad3e59f412f8d6f2cd16286297847ead130b8c16f868f2d11621634782e2ac0f2b2c1d68b269d773aecbd151f7ac0e1e2492491f6a70711d43ee5161b0a657449c14cc5998a425a5c9cb9322c162066778ba51a5e281469b587f80460cdcaef58758b3e2ad278fd71130a639f24cdc167133515562aa8f1eb0c71eec78c90f2acd743ac3dc90ec8d9f1c9c3678808988f59ac6234839880a015441c5859805a00cc7944ca79ef63e3c7c9826d0c012cde310861b21e106166538b37030a2c42bccc67b2f31615e5018e8f0fa95a76b4e86628faf1fe440087d68567347c63d8ca50566339ac26cd5108856096673917f1a3d6086301923487170e2c73b58098dba484ac01c2b120ed5fbead5847ea2cf459c68f57ed9f8a424c284908aa3b364b48f1492392464762bf3c7510d7a2872be0c46d2e36226abd8c06900515eb62db8b7caf575bc4b538a4caf1333bc61c8d32af0734d461c8cf0ae73312c63d8ccd1a42472c6914a1d943a2dd262fcc5f187231028bccba318722e328b0d7891729159e5f38566a2bf5ce47a9515da2f245848af862122b9458630d861d22c14dc68e093709bcb18846f25291a4164a443f15641979e2f2a5c1c96720e927a6b2095d0898313044f48ba7074a2e0a260c4c118a950eea1d83569aa74abca604cd9a8060c9c52b9782829f18948f240b1829e02c22cbc7ff0fea354a058c0b10b2e3362596cb2d18055e6ea61927b05ca1eac2ce53718f52185a065c0cb2d3d215e3108856956b2da455a4b2d980216ac5af49fb93f64dc254ec9fb165a094c54e577f847e054c87b5765a12e43b4875906d23e2411a596c9fb26e22cb2baec8170bc5515ea2b977eae733ce47a08f5523e23cf2b99c02309ba5c5ab86c28d28615c2630f841494d7095412c8a6aa6e3096c9b85013a03a40347bd989720255c1e86490ed0b0e437ab0fc5190a02437a190d2ff277a0c82564d61f1591350e2e385cb0b9a350ab82cbb5010523e680588f92119) (ReplayFast.packedGroup 6 0xaa4046514382ce52845b698d700da059cbab82552b96450c9a3887911ba451e8b8920f1a65450e2b496050ba144e67a8810f21a13fbe1cd821516cd219e08b8867232d3f7e59d8a6909622cf279dc1f1173d3cbe67684b119dd3c6ecac82bc9bff50c4329946c9b330abcc364cdb8c5a4c7266cc2b103524a2a19ec4750679332e35380ae991b0ad40464c878afe020a5ddc10f2d5d295e3a78f58946b46fc6f445558f3216a497a42ed847208c410741778e4215520a1c23f06ce4ef2031d40314ae018c66c40a5977660e2044d7c7094d01065ea804102860d541a7834905da494c0538f5b282256c41c880a501560224799817709ee14bcafd85810afa59fc6659181191a28d42398c86991b500cc268429105a3232665c14305da3d6c0208bd5011205dc2be858128220294ad880a706920d3cc7e877f056e64d41b28c8c990f5b548c084a70d265a6c06b96d9105209e49c54a35815611dcb258633254632548c08b750982182451a8c87228132563398dfe990f448c8a687172e9528d68a49139225a44c4a9d91428113050c1768355146a321ca0880ab1eb6010405380890a6a674ca5f89b90b461db427a408982860bb41a78355069228d40448c87282202ac0528041014e494c1c88bd50a6a1e3cce994850cda0adcc5e8b75326a09ac79d9889094e132c2608d98811302240574c8782860d541a482ed282202ac51a8475232a18e42949253192928d60a182ed028f051ca0842ed83fe050c1a4834f1e5e1efc94082ed06aa28d4c5f81732a0a49dcbd38f5f19b63404631839d190d28d651a8041254605a410281ff17aa3fbc15e8dc71e3528d61a781ff02860d24020846d254618cc23a82ed02d205cc102835517aa0adc57097a7146a11cc9c980d11e3e58ec94e957f0052151c033948e946b443c73642ed82e607fc1a4834f02860d545ea82ed0c5a63f415b92e1317a28d46658dff97e219b450e4ccbb17e3f7a51ac169040a07fc5ea80411bfe332c51a93ec9fbf49dc94087bf1fbe3d7e7af98632cd53f7e7ef908b213a425c643851918c53f7e8738c54990f40ec845909d212e146464342eda9262f540ff8205008205a406880291b8e3fbc0a18349069e3cbc3df928106aa46045ba8fdf05da0d24020816901a200a45ea81ff040a371c8a38fef057a3eda176c2ed20e9451e0c5836285db0af4c03908720720bb4b4151078c0609e41514fef83fe05a41028bd501a228c27f5ccb506da34027b6ccdf2c913cbe0a1820517aa07fc0b48349069e01046658f1b81a200a2665cdc72eb26454797414384e6050a65fd09720da0dec82344fba1264254845900b213213ec31f92749847188c9594143997e010418282fd04fa0d240a18f6d01ce3c6c04690751e7e308c7f74cbf80820c1417e827d0692050c7b680e71e3602341aa8309197e441c6118ac716b63fac1b88f3d1e720dec6654c23860a0c241aa83490286010461180d31431441e07382e9220e01048a38c0d30a9441e84e909b0c42418c38c903b09ee542c39e4cbf80820c1417e827d0692050c7b680e71e360d5418487b3197d3db68e09581326d3c6e96a83f90c1608bc78d4143943e039c1a4827d06aa0bf41848305277602340208f6d011e41d479f90892072421c83091f109ee05dc0a195ad1fdd3db60468041197e384c9b88393003e3db48c04cbf85d201048af84f72f3a17d423596eb220e1ee465f515f811a457cbb28f191fde426a96ac3fb2d460d243fb973aa20f437428190ea9d7b20a43c64c95a90a674c3c786931cae1cbc77e4bd59cca02dc5ea82c306aa20143fe834f0fb238ec581800907ce0fa473b8e391c4e39041ad837b0f7632525eac3551d7a4b84c274b5980120f9c1f483e51c7239041ad8b5917a9441696a910722021edc88255598a5e5412a98ca292991224615788912a99525e0f7995e901f203c3fc88070dee525aa94c1671502173c34e96cea9f3059c39c8af4a98f59f4a6352c7800a4b1ca714fd19fa2146c28a90e09fa33f442868fd2a933039c240431d893e0c742504bf18f0e1dfca4b4add82ce2fc456e40ad8d0e02b41724eef9dde13caa45d9792d6937e6125824f15e5234633d86a0915b385493f42f5902a1a741d2879b05820bd2114c6cd0d3a08a217ac8d1055a0bd44568df897ef1b2c25592b4868b0d141b24bf582ce57225f8cbf717ea2fc48b5c25722d5511619a8772a75b1a3cb56887b1b3e1b3c78d52858e2e57d243ec7512a5116be760928489d3060412585af09d2056c43e539d8d76059cb6b533b8d764652745c6350a5a24a21b4ce8b25b20da298ec2b71a914c3e0f58b6492cb14440f78004896f259425b530780763cca971c2b90119249e493822b2ab215328c6c76f2d990cf62388708853709f413d82cd067a0a6a8b6c0dd16a943063cd83a725e5410e04d965b277e4eb27bec27301193b06410866d0ce23df2737c11523322a72611c7f73399307611d979087b30f6407399cf30912f0e1c098448b3733643ef41c983920f5c60e42978faa0a5c3d0879f1df907261eb81c9273a11cc10a41c9a73a0724232859a94b312e4aa4459b83924e7423381c9273a4b8c2f3882507ae084c3ed84b90b3526f6c0a841a8beb4c3cb0f96da839307241ec92e30bea039c5e145f58d86072214bd1810fa9072e57594988393)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f54581835b1bd2389c295943f1cee0d44720837b192209cc61383a904222de2295c08d041a37045ea8de9001238ec1618e3906b60b241c5c2ad0cae0a041f482bd15b2361a106c8051cee0d540048e3b100a39dc1a5852b016e0b24156823304760d441068b590715201672180351c760b2430f80091b42369c71c89692a1e0d244778a35083514ae29580b71c7600241f3823304760fa41f2834b06a20d5471c820d1c8225b41ad8b7b073a2de2295c2c907d7195cc27438b816e08cc11d948a85930b241c58e4300120f9c1f483eb1cd6390471395371c9e14ac9c894f505c20b7c7398dc10c22008c1a08e39100a0d6c71d480585e20f9c1f483e5184e30a41cf83a1208514ae1f583e72a6e393c7208e4300120ba44028bd51b8200d404d8b1503ba0314429885b026623cc4bb83491c1a38e471d8e7306b619e4c6491bd319e161473b852b1cb52c564028e3b31ae2c541a48b5984e62d62402c80531ae38ec6f48d87162a067c0048d8700a6390472183e707ca2b1c3618c231ce520160738c1c85930e2c1f3823304760f941648ed11cd6390473988050612083495048059c8237a471d880507ce0f94b0b8d87033e3db43a88b749da30e2c1a4800907ce0fa47208e3906f638ec1ad8c9285930afc1c586951da22f547bf83550692390473b82c91c71522e1068b6512db25b46f44ed1871637a4720948b1c72543c161834b1cb63b4473b548b9c82390c3118139292e39921c5c34f0686390c1a8838aa87f147c298543380a600c430f863f2d39506609c815c9eeb00bc7ba43f58c920fd23b9ca2f0db21dccb5e53d78aa255129e7c2b12a954f1e23a8214a77f43dc25053bd9f36043c869538b97ce5c5a0a7c0370a3e053a9bec517034200bc96a515785e219e404d91bd277e455a9a9d0d5021e3e723a6c6090e99248e09d89229e4300cc7905333a0ce410486982c921a918067af8600a37746ec2fb52898c424a22790c02f006e3c82965c62125a9053e0a7964ea43362c453b496d83d6390203ec05500f9227e30f87190f76146490c47138a261c4a164c7b90c4219eca80896d113e04cc38c82c8a4331cf496589aa9b4700bc6d140f581ea4862998caf5160e2ccc59f8acb119e2c8298eccab115e334297ac76d2c490c5636683149c2f01dcc9547359e7e41dc83c908531aa595233fc2ab1f6518062058ba680230234a738fd931ae3f5430e95b91f9e1c5c2118fd309ee0aa415a8fb304da18fc3008fd708d211d47e58f71002219fc7de823d05fe0c04b3f94608c03187438b86010e6a3f2c4c584631076385c7e652dd84e62d6a96ac1390e3256a2521c3bb14854b0e5ea94909feb2b847fa528b8062548293bc2553221166e083859aa4bf0f9ca0c51f180325cca630c6c318c1137e30684dea37f18ac96e5145b10a4d4a6c8c825140525ee2d9897a93930c244e44a9d807e4eaa3bac775315117b62bd85ec83a30744ad649fb953a175c4fd423d82ce08f2102c20517aa36427accf590a7d1d8e2e387628307096c0c146138c36184a571ca4d15c53bd601c8ef49a0f341ca074e1f803a387a5edc3ed17b5137e30384de8e6f187439b46bf8d7e1f72592c64716492b0653e8ac0935f4f3cb61454b839e4df49bd845329be26bc69b88011a06074c6999145102e3fb426684d922462aa469484a704b610942a58b3ca28b073c254967b153e4dec229880103a65074891c23126ee43da7f6c4532eb513fe7f691410a1213fc8918e8b2289451e30b84592979450e4a3922f12a60f8c444831502f24f1a89ac447267d444e3a7988c9fc72baca1e4f738ede293a6e7c6730e19299e3398ff692f7095c2b893d6849f537c60040ad8ea202b20c8c24b049a093c53340ad8d0e02b47b940ff8d0e518c17190fb032102b60568be101fe16041df995524f6577c0c8c01730f503fea5c8231104a1af4a818687226a400430686470c922b3cbbd87a52666450a056c82517c2540c34384b90bce450c88991472946577c05680ff0322200499941918972209435e823d159e1d443bf857f12f64cc4bd4819097c3373c1188dd93216209425c8fe32286444ca819433159e2f828a3c7a5077e2b3cbf35143aa061a1c9c8981d0f4a2b3c8004fe39bb21af434395032915373e6e7925e9f4b635c3c74f9f895632627b9c6bd1f6108f66ec8f9f047a18cc89483eb0d0e4b0a11ecdd9047a0bfcc0980171ee6577a7cfcdd90d863e7a7b9c7a51ee53e7e9c887a5047a3dce1df8b7493d33dcc7cf8fa503d63f8a456d4c32a6e57ea11ecdd90c5e1a1c11e87490c2d08f6361862f0c1a1f3c3e58997045208f41a589e88efb0af4057422981f65de20e5ca4d136906ce85988ad241506c640a8228835747c47be914302ce5d5c25498d700da1db40e5808d29420aa40438b6d2fb646fc0d581b30aca15a48429077228e41e430f88dd29de21e44b481b111de65b20d9c08d010a635c0b3978d088106aebed816716da5d5c12a908520ee421c8a386e911ba32ac332887902fe25a40d981ab11de23920e5c08d22862bac0c7877d23b25b0c02e81cb0eda0d9c0a891f11efa12a404394d7142a29040668e1f09025b849c851f1aa0a00fc8a198d70afa465a8dfd43f2e6128fe07d8a3ea287450ca5097db0ede12a40468087149e0334b9897a0a32f663cb0291a6a2bf) (ReplayFast.packedGroup 6 0x588c68e92b104ca06f49f38ce6889f347c55084ad0962348435b882323990f4600981f11e8207b41cec34f1e51031600981dd0d2a11bc23984651e863d3c78e8f47140e07c447388f3018a347c95885b70b56348ca8c8c611e71031626284c309720ffcc524013818a11bc0098f42818b2e742548f53018a131426184b903922a846908d0f1e9e348c59a869d01e620543de82531896045cc3e919d19ce237c8c840c59e9e347c5ce80c50b52348c22783d107360e743ee43d187ae3d021cec3d119ce0e74666834b2e25113e69183d9189503165ce80c50b82541449f8f4323fe23da062cf530f7a3d040628d210d3a0f4c62540c59a3e12a40b384bb1542343c12d9255233a237ca2e93b719cd004e5ce869508e611947a78f1d1e8e00d4503809b11ce23c447693fb11e6216c49f8109018a004c2c5844f089617ec24184cb0dce1bfcae68f508b17347c2398f1d08ca3d1c04d8f4f0d2a12a42c285a90b0e348c7a595a107a21adcbb6848319ce3484b89844d199a19f41ce92b4802728b451585d70986170c2de8d21166a20542c5817b02fa004a2c5cf531b12361423284c509723d1c5508d0f0b1603cc129888b3129202e85490eb2eea3d3a3fed15f0ff9201622984a68ffb1ff4c0382b1055640623fecf351ea20ab4c0347bf85e246f23c0c0090c4e1e043bd866d1a9e3e84a29431da8da43ec18e47778dae51b45ae452ba8060624bd84485ad5a50b2222d8d7025910161c68b8a87d720bc25486b707d65cdc38543eb905e1d6c4d943e99a1e0f9e2578d2087cb3fb4229956286f736e497c8e30836718fc448407d87ca05340218a4103660d0c03e8239047e054c182811d04620f9c1bd43e5801205340218a4103660c141a1807d232a08e411f815307ca18e41a8811d219e037423583e9255610c43368e9e87d308c41ed9335156a0f9ea6885ea87cb08c490f437b81fa0b0a03ec231243e01f2161c1672df101f611f8343060a01f4a4a82b706c6053408d82b7055204242e78271a0123cfc843979320ed01f61a883050366053408d80fb023a4574138807d057a386ca508ad720fa3f0c79f90872072421483b802f11a101f613883050086290408d80fb023a042403e4271808603e407b985483670d3c06f8043148205341aa814501f6047407b823932e606cc9999090836708c40a683f9008629040b480fb047205143df920b00062d946fc8155023603ac0b380b720ea3d0471f81b3037607cc43f8881108a236c0cc8aff265a2bca0d9c231029a0fe40218a4102d203ec11c81450f7e482c11f816718762bc4619918506da525415b8363184d053611f8109023a03ec08d82e9008629040a681b300fa0cccc8f40a3a1a218f4858407d80120d441c58135046208e474a8e871816549c154863b069e0d0c03e8f531ea23d247a28f551e7a3ce459b867b080a3924138895680fb01f486890d3216241f483390d5209e410459b867b080a255c9e7407d81464574161837b00fa3f1c7eb96991f910dee87990bd2d3242ba03ec02f00fa147cb3c8e8120c101f603e909e858743c47ea906f2cf242aa051c46b058643147ea90b92092028c017826f10710b0e16186e9230661c484390f31fae42ec28e8cfe85870dec161903920f2121483d437ba1e63f5c85d861d1b450b0e59b96611b5e25840cf88371f96364c7e441b385d205341c58043148203e408d80fd01f6047407b823102ce042416183f9036642447a09075230a0decb5f438b856e52521bdd099230a41d41588043220e0ccc51e91e325b21ddc222846b211a4aec84541b384620ba40a683f901f6010c52082c301f203740d942c99ea643bc87990dd1d323f5a161c23925020ccc743414d85d203ec07b8239029a0b0c1a899732ace0ba402182c33292046c15e823106a20fe452089f3029a08e41aa80fb01ee65cc1c882c90f0a1cfc0d28cde8593402c7a08fc520c6067c1ad8b108587010c52089f301f2046c07e82c30c7209e431694a11f6e3cfc8429077300e403c76b42c385d2010c52089f3029a046c07e80fb04fe0af416194a105920dec1ab8ec102d22e04998909b2a5241d21bdc009023a046c16482e92942195c07e80fb04620e6c1a7837b0efe3a7cc63437b82ce06942f58b272eae2cf459d9313160d0b26004816705d2010c13f811b01fa03ec08e823f046208e43df95791e62520c4df834f0d4e51540d2975729f2434a161c11b05d2010c13f866d05790536174811b01fa0474118814d26be5dc415e9820829b08c4021834b06860fe452089f302a20534235863912521f7427b8f5f150239620a6c0fb01ee08fc11880f900860d2c76f8343148205447dd8135249614f463d82e905be3334160903b207a412c7de83a30c46053211dd3e52c4108ce0cf81ed00090846203809b1079083620291f88323064453a8ac8801338ec1088e77001239ac10687fd10161e349708de931ae5344a828d871cca396c27b802f033e138449186210b0e39cc2348e4e84230024735820d0c56012cc9e4009842238e41a582111c720d246f4950f1cb6002431f820d1cee1874942850b132221c41a18e412abe370423584751cf50846106821127c20faa108c00906b608446f4838b0011084632b820d0ffa202c11a420d80120f9c119823b07d20f9472182c91c7608341618dc11c72)) (q (ReplayFast.packedGroup 6 0x591c4ca8807100208f4bbc804306721cbcbce8109310e37d4bed8270851330f463d82730fae0a3c07d82a9010a021c09082b52862656cb1696df2d4206ac5d78379142a404486a9067216204d4cb4889305111f5e1479247056a491cc6b96d532b50a3e26282df01920fb425487d722ce15a43c7948532b60a341478d648faf12a493c8c890fae15a4a4299d326524c7c11e988d17d11f5e61c8c8881ab30bc1b68af88193035407d80c90fae5b7cb52834f27a11f5e07d82b52d15032606a825f01f61f5c14780c88faf03ecb6f95312cd1035607d81cd0fae0a3c1de8d8d01a91f5e1de995b0dba1b8465d42df87da0e6c5c2995b0fae1b8436e8b6705be32ee0e683fc85bf49e41f68b6704be03ecb6f92590952131416f4b85873603ec1478b8504be032665d8017019257da65dc25f2c722dd206ac25f2c7203541ab814900512e161cd83ed16ce671c11e87dc87530fb4bfc83a917091f5e07d995b063e08f43eb4c959ede2b22648cb3506da32925f4c3ed17d20db4bd68fea97d32fa45a44c89adfa2d12630c3bb336d311e34e9304987b52846734c2998521d74a824177a99605dc7e785031fb130ce59984af14d130a64128c2908de1f543d08c330c724e04a824c3ba55610c2619c825184618e4614846f1dda19b48ca4c29928a5412613d2ab2ac9308e36193ba841b4224843903920f24184310871904de19ec1064177a996141428e90de801300240bb4c1d80124eb2609c0092bcd295e0048a5697e300245f84c0b801232525f5c00920010506004814097ab00246b746cf80121b3a32ac0090ca92f1e004906a977300246834b7b80123d625bcc00919112dd60048d5e96bb00247304b5980122f1a5a1c009281d2cae0048bea829300240a44b158012514a2cbc0090b2d080e00482028d1b00243464b1180125372581c009262d2bc6004970095b3002482a4acf80124e12564c00921f12af60048dc694eb00248ef4a5d801248a2520c009240128d6004926280cf00240334a3180123542307c0090c1d1b4600486d0945b00246a74a2b801232ea353c0090d4d28960048c128e4b0024392471d80121c724dfc009181526ce0048b2a93530024567472780121c9a4cfc009157925de0048a5c92db00245184969801245ea4abc0091449245600489a891ef0024935487b801221ea408c009102120260048808848f002412348d1896230e2405c0bd17391fcea2584d930310b7e87396770b9e5b0216cc1cd123902a600487f305fa0d2c054835506a20af4c9a97b711a21a3c36882df2d120b64a5d947b034a3db47e29097212a14445a142df80121fcc17e80a9057a5edc468868f0da2182c1a8834b00863dcc1548093021208f4a2a88f705be65cc153891527d201342068471101523de00487f305fa010c04980a9057a5edc468868f0da208f41a899351ee60d5416c85d5213653e4a9490fe91a30b8c14892128fe700243f98629246d0c6e004831b1ab11fce3f987451df910365dc949f081a356c2db8d56912316dc128939f245607e2445c52d271d20e641c8c52907b08fcbda4839817a2e92418caa11a42333468e89b718f51c562058f7f16c91a7e00487148bab2e042ea467f88a61f7a33ec2b5060117565b28c3d188d170e0cf8fc48b8328cc99444ad8ca252da227c67f1e510fae7a9819f1fad0fa60048cca87cf4b0c04643d19062373a1e1c5b70ba90e962be91d8874715f43b6944a873b0db44cf40ffa5e21f02062c009159e265c15e4021a54a37fc87d401380263d4c0628020802703fc35d8c4b0d6e348c0b38aa100263d3c1ce8b9d21ea02f42db83af1e3a347c7a0846d282a60b21cecf4f02ce004c7a4938d1a3e12b42ec85a90dae3d3468e941d08a64d0c6818ecf020a53ac50640ff80263d2469080ff1e3a04b455098ab0962347ca6f8f4f280e2e7487a80bd0d86312a07fc4751e863d3c1d180ff11e6239c906839c81ff004c1e1846d1e8e3d3c69180ff01ba08f45ce99db1e7103fe009830908da3d1c6908f49154262ac1f384a32a6603fc79c43a380260f0c1848f4f1896348c7a083af074a1eec5ce8ccd1eaa07343179160818b004c1e18d231e923d4c1d18d210d3a03146258d1f06e6039cc558f4f29be43d21d1cf5300261b9c38498871e8647fc20a98bd11d6525491c897105d248cc79c40c589621a7455080df1895008634a80132a0a1202009c0211a46004c0628d1f0b6e3d3a062c0c51ea6004c0108d230952131426184b915423484687824d24aa1a748ce8c4b11be4e94c1d8ce68043002425487b3002603140ee8f530042175c26284c3097220945508d211a1e3d3c126925507a2217478e890b08e21cac7a195c111da23ac49f89710b76596c2c2858705d23d2c7ad997b2c1232ea010c0c51ea6004c0ee87b31a3e0fa478e847108ce3d0c8ff8f471e9e105433c92b10b56239c47587a32e22509c99a88f312e208dc11c8ccd2a321124b2d869f07463ce424182e90dce3d048a294d32c9a132c3058605316a03649b48021246d0fa61e88f4e87873d241e18b9d0392037422743c39e9202dc2c5937315420f0c1f583e8878752e41348ce726e62a847a483eb1a4220742e083c307aa4c2466645c198960ea47a09349077e03c4a148c7a8b1700240ee80b71a3e113c0b380df27d25cd4bf48c4b267a) (q (ReplayFast.packedGroup 6 0x37aa25ace790162278c21782b91bc237746bb85192c3a63dc489893b006e20dc47998e51ba24a7c6dd844931f2373459499071bbd02c605884b513c6048c6c440b19c8a39e40588af90062278c73c89130ae624044dec4671dc92406312890090c321844b9d1fb23c1250673c8625083623b449f89e30ae663dc7808ee51daa019c78449139cf2189421782b91bc23774480c9bd31ed15d628f85cb0b8e59740d085748ae75714c7244b59b8610be4f18e790162188421784b5006a639c20d88ed127e63dc780842f096a39e42b980b08b7717342e38d1f0972343a2b9c0350c42106c476893f31ee24bc473883711fe3b942e585c70b7615cc78445bb80ce3b5458d88611e1e635c6d644b5885e02c473c84b50b76118c77287b731ee25044c885f68b7739e405885bb096a3adc21780b1057239e42e685cb1d8a1edcc7b893f12e63aac717890114b236442298d4509b234fa480c91308a623d62e685c71a86136469d45bb9d7e587476244b5885e39e40588e450b9a5554482893f31ee2484c79895d0c423c04a8285291c16455c754834329c63a12224c5cd0b965b1a217c42f1ccd10fe2e485c731a610f62298d2c885f13dc73c85192a0a3912216c09b0b9a1724c6d838481630ae473a40678aa2124421f8d430162179c03342e5961e493215ccb45139639e425a89fd0b76224c6e582e51be63b14c7189051202248447a82b91d7e140cc7942b98c66277421e8eb30b9a172ca8f842f085a480c76480550c76387437f86750572365221ed4ed0aa2112430686110c0e10f424a8ac8939727f473c86253212224c6e145bb93fa2d1425a88931cf2272c3198e450c4a276447f8ddb1bba2ca46ef86ff0b765974b0b8d769653172c2e385732b2e5c224ecc5131b51272e4ec89dd1396189428988fe93fb0b945a28b29112639e46e88eb71bf63b944fe87bb069e3a82224d4ed0aa21834818939285cb2d1459484b5112639e42e485c705ca112475b851f16b1112673c8893096a2ca45a282e516aa18745a38be916aa18741728b4717090e162e485c731bd0b962e685c90b8e372c6e8851f23c2377447388ed026623cc49f8451089611242de8dbd012a19dc0f782e51b920de41c296711b892d565aa8c17175e372c6e88ddf0c4e1bfc8f08ddd0b77239c47688f3127e11442dd8dbd0f6657425d7cc170b92171c5d78eb716b347847728b5911d9305e28f8be98a3a3b125d7cb850c4a23fa5c2c5c90b8e638cc8e8ec496b307b4c8d4b5593b227444ee8625168f147c47f4b459652224c73c846f0c6227644e889db0b92171cc718905124224fc5a289e50a3a637a5a2d4e50a5213dcc7989ce965311944f149fd8b92171c4fe8519302d23fec7188ff2b35258e312964f24c223a42fe8962896b224c73c82ff1b86278c714846f1c8a12d457cc5191ccd12d631289e3096a2be258dd64f161f47eca8f4af988ca394225ac4b52b352b5e2bf8e328b7717242e385ba932b146428f8e0a912711cc4f148618b9a172cc6847d790c206b23c1c62d0cea601445086a68ecb1a3c353458ba49210c21f7c6512f190d8e04c973c81eb037407a42f5967e0dc467840f581ea0aa4046825f2d3e59f4a63966901f655941a187f70ffe2d641b140f5a9260aa407a84a922d903d6154808d17f22b5c0578569067e097c0b380dd27e645b4b4f967d298e59a426289b307360f5c1de80f701f62c6461c808f13d61fec34e82f501ea28ec63d40f587de2c1459480f5161d0fbe1b78c9d193215c48b5433f82ce327c0b3837106d62c6a17bd10f08610b7e12c9866851f12e49a24289899a163a064d5ff0ff902a663d80c90152671c11e912902ce336cc2d40a9819202a41448c3d0eca347c59a881f01f60234bc2927711c2253c6918b9d273e12a406f8b54851302a45fe40c9815203245fe412b829a04c2064c1671a4230f406482892f7a04aa144c25d04aa2d12095c167187a5f7c46f89790192312c63d8d1f02565fa468784bf0d961e0c2b485d12c22195c3b697c91a4504ae68f97df11b6257c371812b1a461b8cbad92fd047a49ec138c7a5077e4822095c3ab28e63fb468e40c9989630f463d97bd01f603240958255166904ae59a812b098a63a2095d7df11b6229c46e887904ce0fb468d8271268e01b4262812b016e4dccb408d2316ce1a7417c42718ad25152064c1671a4102a661e8c7b04e6032405480fb02ce348459a917111ba230c93c8ca502fe630c62582710dc26022138c1671a424ca4cad823d0522421c19f8c1681530fb4054927901aa0eac3a896ca81530a24054980f04ce09c2054c7450eaa1d4405485c0851303ec3a28755056a5de2138c16704be5bec39883ed01aa32245a3945d0ea2238446d8be9129e257c8a9949b2c5103261398c7b187a0b7c064828f0fae09c4222828924f232243c785692aae4a9c2188be8851304b41449431035641f2144c2b5025909c661e8c7b04e60a2416f80c9051e1f5c138828d05224fa41f792fd28520bdc1c28d3c87df059c64897e920f90bde9f480b707da25fc0b3810925fa50a415f823d07de32245a380d528ba55e447088db17d2253c453915330520bda1f7c4a308d6120c05b83ef20fa3cfc843907711c246dc4428b9d1a3e312c985858b0d3a58046984271a4460fb407d82a92862656c18f96df057a) (ReplayFast.packedGroup 6 0x171c7728dfb043e07b42de893f11da2392112c42f1b860d1c05885c90b8e08947728dfb1dc607b428d85bd127e23b496d87851dcd08966e180b131c6241449f822504c21e141a38dc311fe187c2178f0f070a383a130cdc331c623cc473842f068e09841728e0f0c3e6422172c785016109861a380b10a3609843c28f0e84c30d1c30f996c844b10bc1a38dc31e12381c28d8384843f10bc1a385611bf50306001851d0a91000e2e485c71a5a0d1c20980030b9a152425d85c7043e2eb46e18167155e02f462c86bb087e11fa001c21f0a920d1c20980b100060ba4060933708a612f423f862f0b2e3c7ca13859d0472577c3908a4d094e07c4112855b162a20b45c083db05c9089617487ed044a172c2e38cdd321a2ae46b3859b282e322a0f8c62f0f9e1ab451886168183000c174821f0a92370c2e685c7175a2d040f8846508b60e7417780c111ea5e6c71441f18b9a171c001821f175a2d040f882e9068e104c05887310fda08943f3847f05ca165c3e9859d1a9a3c2c47a40c1885e056c6f540038006042410f842f0a92370c1a38035082617342e384bd175a352c62c8b4103e203041ce862304c235349e0961b19e60d8c47a83d51be10d8e2e685c7043e2eb43f694c328ce3352130c5cd0b8e087c5d681f11a8610bc1a3841301621cc43f682250fce3c2c47a82611a7503062e685c7043e152425e8bad03e22d0462c8109085e370c1a3803501621cc43f682250fce119411e86c306c635340608f0b10a623d447998e30acd000e10f8549068e104c05885cb0b8e000c265845308fe18bc1e68b6518ca07c417287d30d8a1db44168a2c879b152426584530006087c2e383c705ca07c45d142e5885e0d1c2098dc31d423f146f8842d1d5107c62178dc303d607c47054003843e0d1c20980030fe217342e382e518b231ac6218a8f266e114c5c3847f0d2a61ba1cec42f073a370a172c54905ca114c265439d9c2207b478842e5843e0d1c20980b10e621fb43f385c708fe4cd434a86c319c20b941ce8d711a121f044d288e327490e7600187f126ae02c439880030fe21fb43f385c71a161f0490a89a285cb000c3f885c714f62efcc378b94843f15246e18347006a02c40ee821f09760b943178465073a073c78f82e908a239421cec0b105ca10bc2a482150fa60e6c34a821f097612f439880030fe21fb42e487e70b8e35ac55d8d6d30de1f0468289a3079a25e4b088c6685cb087c1a384130b92171c21e847e843f17242e385cd1a8e350c21783470826087c26c82618afa14da10fc5c70b9a17246a3842f043e15242328d43068e02c469d8261073a382c280850d1c06381c27393d71bee0b942bac7851c1d0e762e385cd1a7617246a38d43068e02c428d85150a123c0478484e727ae3b543c282e51e1d098621783471c22146c788421f8b92171c2e68d47039e350c2178347082602c439887ed043e60cc6a6847f042a083c34a839b168209849918cf3073a32ba2b0c5151dc5143e2f687f70a1d157e2af962b0ac111262a485cd0b9611222a4c0b10a920d544f242e59b860d1c01a82e48a93370c1a380350b92171c4ed851b03da16f449f85488acf17242e38ee51bf66384770450f8fea1fca281c5972e461b4225ac50531b90d1e25a85cd0b96171c1a38d27089312e46884437839e1f221a3c449068e37cc6e184370a1e3b1221bc347096a02c42e685c90b8e140c2b38d2d1a2a1c7c0e78491086e186423f4567896a11242ba4503896a11242e685c90ace098c10781cf0a05159e2249635016217342e485c71a5a345438f81cf041e08c431b845d149a182c3ba84a70ace16543684347896a112405885cd0b92172c2e38635068e118c2df8d2d1a2a349c38f81cf08ba2934107843716c516fe1a3857584c6083c0e7851d8b9a1724281c4b91a251146c7191d52a2d0d1e6e183470a0607b4733434788c611bc7058e111bf6638c482893f08a23f14a8280b109ee149c701851d068e37b228ec5c92a56247c481846331c637ea25ac4491b86279425a89db0a1f07b4281c5cd0b92171c5cd8ba329be2e8225ac0b106a20852228c5c90b8e07c43de85be889339149f080b0885f0d5405842b98c3e106a102c683102102c621782051bba10bc10284491b6e0ae46f080b113c639e428e98d908c63742224c205085e11246eb82b91bc239e4b0e8ddc889302c4294950501610816058847113c502c62178e79016208142248dcb1d8a14740208df288930814058842f1cf214644ca80411bb9081622482050062244c05880410892081401889130162278c15c8e790b92171c25a85030aea2184479891b31e6119c4a091e11dd23c444768451127e38dc2de81dd24a5140e2248205006239e4312972e896b0ae473c8e0b12023842224c9e3085e0ae473c8dcb1d9612d4762420593c610bc15c8e790892372c7658ec5040a12d6c6c84671d6d08162248d951d8a10bc6e580b11cf2143c28e85031d8637cc1028ebe889302c473c84b508921464283899513b236b47808205a8864c1c02d80590409112625a80b1089225cc0208e0a92e70ae478889e3006e15cc4de4449896a0ae473c89cb006e24046d882b91cf200dc48080b113ba3c549718e23007227f476c8973089127f605893aa93bb00e473c803712020ae458d93ab1db1272e05884b50082)))) (q (q (ReplayFast.packedGroup 6 0x59cbc442f389fe02dc18f82bf05e65e242a3c8a712fa22a446f96112e7e4cb468544ff816e13fc627871f266a5b7a1fec4bd100e1fe432181670c5a6014139835d162a635c34583fd2d1a151c23f43fd900e1fe432181670c5a04943c6980504e60d7458a84c531ae050434583fd244211fa1fec27305521fe4a44835d100e059c58a82772d3e59f408486dd01f60c7c519877107fa5d642ea966d211a426c7a0969921151dc6400880706863a4439782d7272e5e543b880288d132b6c1b68bd28283059c66d41258d161dec3e487570d12049408e80dd02811f26262877b0ff25224c6b87850d161d443ab868901ba037c0d28ac106a20b9484b46898d021a2423f47ab81ba2f523bdc64324251a2e34586e58eae5412345c46f08c618ac40387f902ce635cc11878d2c1211c4b3e94a125c24f4440084bd0d1628cca68872f04e60d0c19c85d52b5d1a2e40387f902ce635cc11878d2c1211c4a50967d25c24f4432186e50d1609cc40094d50e291c7eb9f8c4331ea309238ed8f5188513fe6358c39188913b600e8cc6881f050c97f42b387760ce41ab42258d9e0d5a102c225040a1c7a112c20504c24092102cf2d098611c41028261105212a40b382e901ce03940698f790eea195c33986fb081e1e141128b2b0ef6204438e8915101a1eacb7687c90eae287c276840d06960d4402083f51432035c03684ff0566279a27fc96709fd1f267bc8f0d0f820c82207c77508ce20a4207878d0cde19cc130923902e9103e3ba86fb01ce130c238820531ae035c0b382611ef219bc3538d9f081e20a47768673333248e402083050f6a0d5c1d2833324862dec925840d19891f0614c98548eeb0984812871f84c23de4414905f0e0d18663c591810c271dbcaff45f39fa23f1c28890a6840b12ecc5a847102ce081406b45ed877a5f0a2e6c059094d172e25d98b50a3b19cc0b3851d1e351726c5a8f1a8b330544b7f86d30b31171e29095db0b332ee45a18a2b1cfa154c2cc45bf88b238222ddcc192f5d00e601c967f2d5226044ab8eff005104fe8419077210e418483f8fc320ea188c09f94968b371894bfd4575a39e3a3a2b9c5e704d5159e25c85e88ac31154bc5455b83da3f3229bc537086a0fca2a4d19f31150b7e07882de8a8f488424992448007000c8a1450d8006249a280c0032789116e0019938887b000ca6d442f80064f22115c00304550f660018844878b000c44443018006256a023c751008d028e83e8fcd01463d2485894f111fa3932023d849317e011c18083d7278d0c061eb804707b25ff418083c5085e07243d981dd042a468ca1d83572a1a1adc23997c10a8e3f3486a90a31422432a1e2d3c3078a518c10a43d9b17e18cc023843d07ae443ccd686ad169d011ec5f83d72e360c04280939107b210f4286854908b6152499c80468a93129424f846d2311011e02381692c725ec428ec05f05791436b8d910f07b211cc8c48465094e116cb6643d987b214061a4971287b310bc18083d903924e440b983d702de575454f84cb0692010485190d5219e5a544d68519186d0f6621e88230ce65cdcace429790420a5a180c43d085e0f5cc5f83d904f20c041488a1c896b1ba4018861288b71ab43238bea86330c6453a42a5abfe19441528fdd279510f61ec843d0b1662fa21ec43d07ae63f410a44518d6e2a7a224c5f5087f306c009443da54662fa217c0dd085d10d6977976b309510be1eb825f2312084c5149668825f04b409780fd035510b6888911d0dd2446a209c67d304d0f369aa898e873b1e8c87e41f5903607d4b7142c385862dba1c2c7e302ce18241c28d35154e2e8c6768c51017a20649b080eb01e6464c68a43858c121f8c0b383850b6e31545558cf1017a207c9b080eb01e6464c68c4385af1e0b9430487e302ce2e9c5b28a77171a4f3461c88e110ca0e1408b88290eae2e7cc499218870b059c53b80eb01e6464c5cd4363a27e088c45b42e585ca34d45d185b91a3d0b96c178ca11a45098613082e50f0a2b82172c47305ca006a1a3c5232a890b963a2826188e60982101c20307b5098657796d502c10896314871d0c2d087e3238eb523e9019e29193d68007000c0334165a826481a001c0031126000c4f18e75085e119c6f58e51006e15cc28d8e66800300047f840679c8a059400184710006276c2e6847508d6019c4e989d12b7e46d425a420580be5eba0b2c42f1bd503063e588108163291431482050c2d019e0588635000624a42388527139d000e0018067044a152406081650a1e16ea0b2c4490005019e112821f0a92370c1a385c90b8e399c0b2826103da16f449d893f123623b425a926508ca087c2a48ed900ce3c0a130c549043e10bc1a380b11bee651c1308de31af636642ba4165885e02c41b185751b860d1c01a85cd0b92172c2e381ed0b7a24ec4a1893f106e21cc476959b0be610d4006816484c31524001821f0922017c8854225868e0894130851b0a123c2478083851daa0b941b18f0e85cb0d1c130851b044a0b947844261844a10bc1a38e0b1c0e140470183851bee0d8c1308e0e870b087c033854886c70d1c30f8dc3006a2c3c20c4261816210bc11287851c0d08962178261068d087e2178347044a087c130c5150a1a382a10fcdc3043e638c47988e7140e0d1a10fc2250ad210bc1a38dc30b92) (q (ReplayFast.packedGroup 6 0x115ca20977b08d2374c00f816d04620834267910905f627a4367420daa0a1d5c02282730c5a19d4323863b05d20c341a184cf30f20832267ca1f080b09cc7db438fa676035a0c5ca1f04e602347db8a1f04f650b41b28331031608bc1a195f7182a48ec4b342b3880a1c5210cd4850f6905367af910c808b11d41c787dd04320114c6b82b3310e11ac2388f5f029a133ccd486d70f9d133e022847108d60e3c15998d7043211d43ee8f5f029a533c2518483099e621c27b862b101a25143518aad0f9e17dc526971d13121ea447987c10baa200c87398ac8f83423ca99903a829b11d423887c122aa44349f4973504ce091c1b9814d18a91f063398c06871f0864c6b82b3099e621c27b847508e20d3c1828343071620341c7901b20e2421c7eb81391ea600bc1f587e6871f0d0cc6b84f7071e1edcc3c8f4f20da405c3e08fd2871f4654339838f0f912036022988708d611c431587ed0fe31f3c24f47eda90a1484be347cf91362c940c490f68f9325148aa438f852e465210cd8d7099e621c27b847508e208641a78343071d1f06017835b033e04e43e7438fa19e3d247e690d320fa419c3db819f005e4b2a19ad4830d4d086619a82b731ae133cc4384f708ea11c41c790cf1e923f347af909120fa067c2fb81ef04310e3ec6b988708d611c49708529008263fc066973528fe65bc5929794866b0cd426742b3899e0aa41598335a32a621c27b847508d611c486982e9219e4a2485f42b38552635c15992e1066a037c057433580820ace31587c101be039c23a93bb0552635cc438471128a0c1450f83570d4620a43c9870b239a28bc744826b05660cd4882838f12ce30523e0c2a923291666702849e899f11d487987c11fb21f24017988709ee133c66d8599060a0d0c8ca9073055204e4844901d033e1f9e1ad87cf82c61dec43447958ef621222ccc4cf008a1f243e098d71fb21e54c4384750c5611ac23883570fba1a8c8ca85992a26529c844909d033e2b022ccc3570cda3b34af497071c1243b478c85988d47621c315846b008a11c413980df307e2ab46ae44cf8f921f047ec988709ee1b9c339919505d20c148768f1921124274351819f03de133a3e4d8d71ea91f06235988731ae05cc29492e108ea11c43e487cf069e01041a4914d27d2037c3e047cf869e01043ee93e9122e037cc3a47c985d20d3c0208349213a4fa43e0d4a725211e5623890d48ef746ac0998e2b28910c863bd86690ce60c843b78ebd16564bfc908834b02850c863bd866f0cd219cc36c816706422cacce99395059e5b5a3bdc82925a61dce3548ff48ee350f4b5d476b84b6219a3b2c53f251d1c7e1d689828d9f1f748828ba68d1707ec83f45998cea0a5c698444987b257620fac15b0b6a07d21f4d34d23e50cce32389a9100a2282191c2a9232a035a18cd415153d0b4e5ed8c3915a107562ea81d51ffe185c16e93a8854b147c85540ffa126418c47c909480370b4c00d860d0c22181c956401b86660c8c18c8261054a58d400d82952859006e18c82610646059c169801b0df2011c41483330ed608541cd93b72af627ec30588090f2a180c94b87311fea15a4254869515024a64bae881701fd0cce938831886470b4c18c83552fa6398a18cc2d32ae10a9616995710d7620a416983191fee0c8c9a68a2d0d061a1ca3e82a486470b4c41483230c664a5a191c26133a10c6604682d301ae11bcb6442d38ce6023434580d70c92059c18c96d70efe0fa43378673011a1a2c06b82d3145e0cd43b942d38ce60c64046868b01ae192416982a3002a48fa169c1670ce6023434580d70c9219bc4148bab1b3e0c64b6b877f008e0b4c91386cf119a0c8c102834324e50b4e339816706325b5c3bf8e6910522eac169808d0d16035c324991f02860c8c347960b2c690c66199866f10520b4c339808d0d16035c324804708921dbc3b28bab1b3e1c7c14c8599059a0c6436780e1323e0bec6f7459990522eac3b7866f0c9219cc1918143244e1664466471f8ede19cc38f83f48ecb1a2c37b86fb29310cce3378673011a1a2c06b8047045e0ccc224991f2da21c7e3b7866f105219245d592271b3e23343678599840a15d61e9830c889319bc41482d30ce6023434580d70c920a84b5e87b5059e0f4c5ae8616866719cc046868b01ae19240b396d70efe0ccc1f4c2a12d7a1ed4c5783e91cd2511a199c67302ce5b5c3c28263045e19bc41482d3011a1a2c06b8649323e11242c183332dea28bc5d58d9f16f5112619a866f105219243398a2f19722eac6cf868f27620e92169c673011a1a2c06b8649105219bc0b782d305425af43da98af31fa039c16793951b3e63c42ba847e85a705bc339808d0d16035c324816902e620a433781670ede0b4cb6b84490db21f0481a880905b630744d7871e889319cc0b3808d0d16035c3b782d32dae1e143248173105219bc1fa859908910b4e0b781690ce60b4c1a483f48e3f55ec2c1468b8c561a2c0b994e48d17292c33991948a8f2c645ee41df83be08aa27fd48324d10ff644d8105231d0c7e1c086a685f31af43568c9485e708f49944141a1a20ac47a441258eca3bf208ec8070ff2059c092878d0ad26014139948906ba0ff408e84670282131425486c701ba1f8c4bf80b70cae059c27f82f3063e5cfc2a382f90d3a323cc7a8d0a863f) (ReplayFast.packedGroup 6 0x475c20d8f49005e04dc1a581630272419a09bcb35083605541d8880d21a2435419a91d712ba3d240178569219e121409b907d0efe1a8c00282330bee2cec0f78a0a866b106c7a4802f066a23544388163000a04e483383430b3742440f790ce866b23b420d8f49005e083419a90d529a21426b2790a287635344106433582aa433c1d883350a121e144234509841a41f4291841b009654948ca8a4b02822d821d8c63706a24a8c91a92372122434c174834b0f7a07bc4d683b0841b106c28484f7041a4354296880d0f0a4342242c1631f99083686587310a1213dc20d8f490e92428c406803121a208342cd8fcc850b1214142459b8e2e1cc41a7859b21211d2686587170a1213dc20d8f490a5e3f34867802f027641f40cf892302c6161c43890bf132211a48d990d2830f061cbfc45098a12435420d95052196428c2838f490e2e3d922cdd0d521461894867953f23ca166a284d0cb0e920d542848fcc8e931d241aa8fcc908f106c40690d08e93432c09d841b1e9241f43c290d11b02211a20dc41b10ce3f34c6b874921a11f9e64690108837219c7e6841b0fce023220dc41b0696435220dd0a310ce3f34c6b90d1006e147c8af841a90cf635c1aa90d521a23234808907d1b42214a142c28510c30d5486a428580a641f401887310c4a593c78b88e711e246ac428928b050a0d6c4294285a19a014c8688285195632943bf86a32b1e32a2242d01120fa428c7a4803106b2593c47388f123562144be29449251642c431d84852199214e1a49066901b428c7a48657006241f40a0841a83c307841ad90108837428c20d8fcd20fa258c86a834b20ce04e46c08f49011a323440690108837428c30f841b11da25741a4835520ce435438c96628a131424423d50521450836c6b90d52146432c284813b1e923a0483e41e9901a404415b81e921a23d240cf802f20ce04e40aa950509ee058c435884b1b4a42c442390cd0a5a21d41064847901a404401790670272067c27b816310d6212c6d290b1125615dc422c541280507a68688f4920ce04e40aa90a32fea36020f0d0670272428c0cf832d21aa0d44848802f1ca607840ae91d711da59520f0c19f005e07a40f081eb108a21344638374908b01fc040804f00a210ba406d06702720aa41ad880d1e9200bc0cf80530ef666e2406c2bb05020af43f3d067056a404415d90d120fa055486787e7101a5fd428894e72199203683e82bb21a20ad480890670fce433c1ad835104e642440f7880d008e1d74b7b8b6516fa64dc0c3480d86a2424413982b5202241f4833835b08521d5cc9a8c9b14fe32d23f3c15521aa56642984749807a5344445946b2196433c86a87172cc626244c8891b10e238c46da90bf08d63e4234fc4f72ffa4a742fa40c18e921af43568a4d0c2e1a7c06084c88f9f070c25247c9aada4fd415c46ed9036177c98186ec85371b3460f4149942a046c0a4429985320a6a3e3c74f05ed1f0601e996a8f77149ca82467fa0ea07bc841455b856e6462267c67f0995081e314831b0e8658da100c201040e091a1c0c57f29750cd62ad8f9085c30d2c83342b38f0e0894970846f08e218aca82804b04fe635c66d82b3023a2f54a44995b0d4e0cd41ed8b8b0e290ace231862b29a2012c13f866d1c1254142c084f7044a336cc6b87870f0a4b842b4846f08e2195cb4d943105c21a9c19a8b8b2a9e0acc1a1838103ba4b34baa85cf1e4e48f4ca88edb033e133c31082ef258e40da1c0d75507023c9c91e99511db6067c3108b4d09c3138486c4381956a3c4c1c042b3842a0acc1ab42e18fda293436d834306720b84381c2150e29171e45089a887032bfc5308aed2b1e2bf2112c62b0e061bec2378f790b8e1a9c6cf84bb237e1e141c087ff0ce64b8423184712a0a012c13f84f73332089417d83432e061ed47db8e58844b089418647139042280a367d31f161263d45a946a38b0252fa267d2e10a423dc47c98f970e2e04ecc6b8f871e3a067c0178163124621c42c389911f1e46cc2348f9a889f145c4b287bb2c651116b1c820e87530d0c38a4365b10261c4874420d9f9a41f48688f4921aa3a64865413180fa04c20c5c25f2211061e1d4901e81a75e040c380ca8027023400988290c5a035c1c79505232a1e4c8e68f050e161d5c0228ebd145e534423e8ea506861f1a009c62d0026659422240138c5a19d4323818b1d06395c106836500264a8c91c949505d2287c18280d31f8641dc843903920ea00dc311924d0cf623ac84189713165034e0218fb701a6374a009c08d0cea191c2e997490d46113c26781a50f0a004a267cfdf167a29a41ff84af1f6e2ccc80a942c8027069400986a6889f3ca4795844f1505004e0cf8f551e86147cbbe967900261c5c79e857d099e3d2a351cae91f8641dc53481a50f0a1a9c844851f2efa59e4550871720c215f483f84cfaece490a1b2c08d02aa01041a7834906aa64d41b28fb715d23e1c844907720c229a45548a9915261c6440e817f0e2608ea106c08d214641f47a490b120220aac56f8a83033e3f34020834906aa4d4c4239066831754143ab804509ee465431686750c8e3a0c72b820d20fa062c26792e109360d24a4744cf811a3d247c890cf19923f340f68abe841b54143ab8045088a25148ca804b0c5a19d43238e831cae174cba48a9f2f16))) (q (ReplayFast.packedGroup 6 0x3fc3ff83930baa41d4849908d20c60b14805403ba8860d54046805f003a05cc023803b00ba160caab8ed30c2a09cc13c985327263e0c94e405d807605a402e93ed011a016402d801d02e6011c39b826312da29cc0e781ff04e655ec9c9869f04f21b14342847909525ce239bc52f2f75104eb3f841328c11c3ebf18bf10efe2c0a2cec4a9153e114c76780e50c06107c23b84790d821c3c400937b0b3a56c4a00470f88a65074c3082392e15039622981d32e4a2934abf89190842367c23b847901ca614a1f2c70f09521cdc2298fed07ca3b3c40086df09b235cc2d1473782ce12a42eb81ab22aa16dc916949c8e1f1e8c3ae8d610bae28d43d184a9153e5084b9289190eb22932382c89b10024d0a2aec55d27726222357cff92ffd1a267d7939f044645dc4a4465f897204ca32ac6cd037d192e9d283ad27aa270a243c94f200a4e7c46b88850496580c0de933f032e121c115464187a65f0a2fdc3af04a216dc34e8c470fd64bca095c12b025917ae3b6870e8b9b1e644e645bb8c3e1f222d7d8532ba24dc22d0c4730fb5166e2658a9f02651466a0984288a133304590836d192513d64158d7e89d71fec3448be289cb1dbc338887a89bf11542534495904249244044493adaa127c10688290e09121631e93f681a7034ca16444f9cda20843a883d50ffe1914357441b8ede374a200c01d002a2604c8096a912ad0ec674d83512a0e3a6c1a7846f068613aa1bbc82114ad0d1e218955732610cd63a7829685c3295450b824683d31d442d7415d903213943e14145ad62603425240ff9ad219540ed40a589521c2454f40a3828a539c0528d7501fe40940f4815d2a0a0514290852f014a56bc23180a283d30574a828145014a35d407f84710e12028e6ae80a282bb54140a294e70a5e07a408d99010242057404641e985c2131419a80a5028a541417085210a5e539c6ba80ff30561fd40f48167230a595c2d095491efe0c34629433581fe11f426282e1aa0a0514290852f29ce029407f81ab03d2118cad741e99f8a44f47d48401227644cc89b87b70c4238b20a2d505014a35d4b0240a5807e02940a28463026e12f40454145814a120c07f9505092a124c893814508e2293425c871109be1d1cc6b8c8d03d25f0c304914b1f5644ac89790270c3618f433c955504da4eba0f4c711224e03fca82914f1f5a44c489690290cf25554136864110862234310874b22a1051620f9504814b54140f480a5066a0d1c20f803f08d6293477881450a72138c26d90f72be105162358ef1100e00fc29497c705c205143258ef4868f07a42358ef1007e0294a828521066a107cbe3808d0116052609080cd02910cd60f4803f08d63bc4bad808a85c35c5c06685ba814b55dc0f4863508d600fca828ef12bf6539c17093e101fe635c38495ed212e610c3a580a5149a468c44d41e9aa0a1d5c07f95051f4a14bc23e821508a61604a82852101fe1f74c6b8709191a0234c6b80ff2a0a13dc15495ed014a45248a6902703d24502170d455050b17ac2f48a9d046262e207fcf7d01fe5414290852f08d211d4ad740ffb1ae03fa106c1ab153d03fe3b9846908de18c4a8284f7007e0834c8594550bd617a436295d12726614c54e941b0116024411687f7275239f4700805d052613d41a080fe841b11d4237820d04334f843c7420da12a04cc10a840b1df2425a0f4c7170c7e197a0f0c46f0265058e96c966e82bb03345ba414194a6532209bc05f0b9904d62658457094d04ce09a90d50dca04d486a82e120fa428c05181331f9a5694866413582663f340a08f49005e04d480880a3219a41f40d18731026e42441a1906703d222d48e880af21a20d6417d8218826f04cc7e680a3219a41f40d1813682831f9c09ac1331f9a028c866907d0346145c09a8f4931ae434429890670686424409bc44f219d04d60998fcd0146433483e81a30a2e00bc02982ab1cfe419c1a19091026a23244c883770bee0eb47ba413582663f3401780a3219a41f40d191e68267028c86688671e9204d4868907d028206a41aa90d50266434c310834f0692424483387b90e321cdc4c8898b131a213c41d89710102198c08485fb00821efc7c8413586aa04d41a78045026e0d5486a813321a642443dc80a3219a219c7a4907d0352610cbe1969715a904dea8281358266434c1aa90d50c42219c7a480a3219a428ccae81632cb904ce09a98d70146433409a907d1e922b8466d901106aa43544298007855606a41ad8375118a2324099884f000e548209ac3550f1e028e1d881351f9a028c154841b1e92428cbfa880d21a20adc808907d033e531209ad0cf026a083429295052146211c28c8860826b028c33990cf19b60d5486a901125c2428c05186730cae0aa420d8f490a320a12051c13701461e1409a92e12b3104d609b80a30f0a0cd486a40a3826e13dc10680a30aa213c483384851f9a434420d8f4929a241f443a814103c1028e24290d108363d2409a80a3056241f209acfcd026e43541d893ee8147121420d8f4921a242c47e6802f041a41f4051819f1b4a1504426834723ae04d40ae83510b3512161aa813721aa0834a688335a14614648674137841a04dca688846826f04dc7e6841b1e924b8485180310f0a4354312850902c70d24476954120cd04de20d8f49026e067c83e4137866a) (q (ReplayFast.packedGroup 6 0x1c340ac81f68fd75a9c51947e78baa47ac5b3470d8436163c2c3938682d70414176810102d50a4614894308b9b31cc25f8c808283037404280871452047c0a0818b133e4b222cccb2711722c8229bcc2118a22bd45458c5501e2095c976975c87a32db4a4e83ad22a90dce3d0879f1dfa46021b3c4af24a90cce2bf991683872fec54184af180905168e28829288a28bc5d54061853e01840a240db87a211cc09b99030d621b0419983670ffa635cbf097e30c8a0c1c0e183732cfa5a7c06980db0aca14da0e1d903060e11cc0e194bb297e0d542cc41c388e604dc0e1823f23121594a1685379f6e42048418f871e7641d21b3c3d132061ac4360833308ca352472b878f24d265e43c8882b0b9a132c0e187df224208e411f818d06ce168c921808d06aa14da2e6c473011a59f41838355299216660d283fb88162b2a199cdd506661ff21e8c46508e604dc34a99030d861b041e883fb297655acb738cbc87f7301425486950b360234b3e969f07f649a42d18bef1806301c5fd8c010b5225aa1fdc6952fc6352417983fa87a3640c36086c3180a119425481370d2a12e425e83d11baa5f8c6a481c30fbe08fc1fdd42d17ad0f463c792690e622fbc5418c03180e09649b28b5f268630042d485cc861737542cc403f807e56da09bd6f70fd60c2c09b84bb0dae0f4209bc30b07f61fac13986332e461b1434281372eb66562185d90306161ac436086bb2fc21c32199d6b1112a500c5de91dc8617180c305860d0fce0c2c5269903326a20b490f870d076a08c419947fb949a070cbbd430bac1a0c2a3f5d60d0fce0c2ec8186bb0616132c18394a686171f9cb0686bb0616166a3f3c7e70c5e19c43c747e7a43e08c4a50882d07f658343f386850d021aa45169987094e166a105c20b29d10fee319960d2942487c3f382310d0a1a0435483fb08de1faa1fdc82d1e0e0fea3f3c70d094a1f9a3f5c89b0b351c36416870c8fcf20b43ce45f39fa217cc854451f90e600dca0c851f0fce41b228fc34b10e600143f3851f21d91f9e28d8004894b19cc25287e704e6614a3f3c7450161129633986c30f010dd6ca18bb085170d6c14591a906e903862528467094d033e07080cf30a91f6e2dc80bd2dc91b7636e94850dc23bda344c5b70d111f26073864082b305648fe886e8f8f097c11c80f701f228ea30ac9690c291f0e0dd864a8f7f5fdc7a8418f8ef2063c8ec896914791e5625d81328d7f183441083d50d7d181630286110d0a5e2a06ac0d51881148e33996b10a451dee87d976f026d1dde12389771ddd0c2ea53808d06151dce319984729a91d6ea6a928c8e931b34bff44db97ce4e2c8f884db1fd11d1e1de993706625c8414a91870f5a644a39bc76d0eae20b450747138eba54b2388c63316291c3672b8790836329bc5388a6114ca06c453146a18b021a822f5c57d0bd5086e9d2821b267d0c4e4d088a30625177625885dd044e4162355c2270bb91a863b7972a854b43c41528fd48c2b26ccb1c432781d6088c90283268b4343dc2cd449198ae340a23dccf1155634d44688d3686f7124423f4233932221c4119426185e24c3a0d3c91d0ba901e603c813906b61e52074c13906b61dea053c7b7316d024e796804302ce09841bd81a7012603a4053847309861684c2297410c29069e0ee816706f6119c19e8f2d00821b9c350801b20ee41ec8438fc3210600dc0d3867932be11ec09c908906964182350c47306f70984796804302ce1c249c48a0d0e1a2724417882328c60dec07480a70c2b53541cb94270b7f175470c437b9e5a1c244e492a30552542419e804302ce010437380d1149e006c7e19077210a00dc81999670c7a4024a939078867b3cb419e42619e5a0cf4796837b04c21c221bdc16708ce18541bd85bf0db25c7402097fd0df21b9c00d90872ace41ecba690768c2b1b4c36a921286f716fc36a87f91e5a010c0b3804101d202ac30a8637145e1d6c1fd87110e420754849908f1f8a4264845837b212d18562df81672e36200436c971d0086029c1cb87f91e5a010437383fb0baa3f1484c909d21165b1401b98a72e9516fe36c971d0daa20043fc88071e5a010c0b396a90b7e4a8c35b83430c2a56c4a6a921d045e23dc78d46158686059c02083512ffa077441f801b1f86254483b45bf8db25c740b3835100821b9c2df8fd31f8e3f647de8fd70cf6567a2dfc5bf0036421c79686d92e3a1c24233979902ce16fc02083512ffa1b9c00d907706a200dcc3c86aa8b7f1b5479698450086059c38484672d52168c1a885a100821b9c52f84c308e200e4bfe860921d23f4c85490b71e9e00bc31e95cc8b433cb4c228709104650dc2d083512c1115ee0b3977725ad157600a944e825f12a409745238ce61dda1d2c3a52879147615794328a27005c70f414b82961572287c74f0e2513b600a84ec8013148c00444fb903a49da274c57b0a1d104e3fe84fa858b189c60541ffa80a14fa0edd729238905a6289926081ff187c350408985de292202ec56d09d1002611f800880770d3c01d8f7d082500ee046827328860d241aa808d057609e401d804100ba4c1c39b8c0d0f8e016402f801f003a614c36285af0d0a16fc23c808903b655cc4ab405d9b3a0234c99867300764c1c154827304f20d541a48a47288659fca0d851d0d6e5b24380857312ae) (ReplayFast.packedGroup 6 0x551c844834f068618847e1937d20c1054e0259197002208a4130804b29ee13dc23881530c56047432b967d0292118c23784bd02ce5284336818b1cfa336c3ab8273050a0b1c0d28274858f18ac24d821f1c490a1611482730022118c238967d0c5619b473e846f023a062ca5081530cae09840a484c504ea06a43048f4e84eb13144bf84a902ce2b045a686cf15e62cbc59842618096465c0b3811d19b6656a114c011015e3bec7db814d08e200440b38cdb2d3e50b20d3c4c516750536b029504829300440d3846f029205343c793e11e4649a42388463098a59f42d193d121d664c45a641a78c72069a0eac4c50952059c6028add18722b9c604825530bd069e0a6814908de00448d694d11b660b220c5c66d052e2044564414d829a11c4231846f098a0044b3e81532a0a43ac315866d066a39f43044153acfa1eac5f693d0829b195c0a4816729422f7c0a696c31f6d05360a68167180a12a43778985129e12f42628bff15ba27fc601414d829200440b382a9029a52845ef983f232a034c1548fb6829b0524237801121de0ac47a9414988de421a0a0c47f0d224b92093c67b058d048e32286431606614a052c78f0a4a5b54c5d8bc6807f3df431c98d700961f0409980b3014a11ac020833d007e539c1a8834b01465414293874b0eba035454e8319153e17a4b1d911903aa513206ad77f2ad100fe052847501660294235803f014a0cf40598133153e5ae461484010299029605986390266635c06a8123084611a44a280a4824718e402591a731ae5814c6b80b3153a04cc4a294e7092503560598639009603547789505153a047e24f84a12f162ab4080874b2ee5035631c804b234e02cc06a858105090356c6b84690e1218e43e0943121f602cc099804b01aa56e4a7391ad315a3dfc1a1977f153a5faa06ad8d70e1202cc09998ad1efe0d443c740b3b1ae012c8cb95052f0e18e48d694e72b7254144019195010a059c09987c131ae012c106943101665cc4b2b80d52eb6502c23490fb0752054a06ad7ab232902cea828639010a012c23580cd029226d4bb981ca802300442b480d51f490046046827301aa635c04691812daa52840088085010e0aa40b384bd023e11bc24a846530a64e4c059814126c659d434f85d507b64264846908b0c7a49d208fc4bd098a0354c6b808d23021e3ca508011010a021c091811f0212052c0d3812730aa2bac04a8513074a160c27b818b25825f0c2ea909b1f12028c9fe908a83172f141cc81730315069ec6b808d098a052c06a918129420044042808702463dfc1a7818b2869052e19a8346824f52842e784c5002252840918028816700440468123023e049c52a925f259100a625483b12d81004606a98d70f1e00a4a8284f70c72323423184bd047a03540468085010e048c08f812731ae0424a6880b3314239640c58011034e3b6c59b814b1f3243a471e90da8297541427b900f0295069e06a812321da3e7486481fb21bd052e76d814b194e3e5a0a5c14b0686028c13982608297187439d899110e221644e390170a6241b2014c08d010a021c091811f024e00a2059d165148100a625e823d08fe00a405995490f4e1654bcd88ad04ea28fa014c4bd08fe02ccaa4802912ee3a8a06ac08d010e048c08f81270952059c3a887550e8a52843ab841301aa1a5411e85c1097a11940a08c1304e632341a583510af6611c214840b0da217cc17340d58ea20d4406a814b097a0234042811f024e11040d38ad8829713143ab80d52aae160c046812304e6104c0428087023e049c57895f708fe304c2b140d5811a048c13994a7097a1d5c20987550e8a03547bf8c8d069608a474e847e81ab1314209808d0552048cc6b96772102438c8538f95006a035424290b481ab12f4b3a8aeb029603522b1c0b30e29104e04680870c6a64f20d3c4bd2b06193c11b81a729ce55dc2b141a7897a0234091805f010e182cad5860302ce11fc13986c4829712f4305808d010e048c02f816709ee4e3c13998532fde023404384f731ae194c1aa81270246017c1a88edd294209cc08f814b271e12f456c9269034e104a0a5c60d02961dda1bfc82106fd13f627e853b05211f862ce86088d231a443f045998b322cfa423c7a3284d0a6eb9f8c390535210e94d83fc8ed712c43b5482383423f0a408c7a11021202e055892c8ec71e341dcc76f23890cae37f86fb10462f0c40887d481131884044429187fe347c1488a1f065615a4b6b432b8522306c6908aa1311625348ce9493143e312c258880b02250a465508d2109620ffca49882d2f662e7414883b918f664d4a04839b07960ecc3b1832a877320b4bd984b110362cd41f180f1077259dc62d89f713ea622c97381bb186e0ecc0c143b981e21b34258881b166a4d9ca118ffd26ea355434a856f19ae1d441dc42919a420ffca498aa1173a20b4bd9876d052231ec42185692cee39b43b148439ffa312a148c76d07fe20b4148859a865730dc1958c6285231b8c97e8291286220243479213056e1e2a41fc10b03e51d8e9b38d228d935d3c1b3437fa90a1e34ce9849525550cae3cd81bb273e17ec979889111a6251c4a489f513ee30bc34b86992ca6232c440895f0ec646941bf86c906562562417c7510f4a4a1a406c25b136107de34499ba82b31e6440c8255037a0eb42d8821b140a))))) (q (q (q (ReplayFast.packedGroup 6 0x4a40b38109047a03ec139816308e61194b3e818b030e3edc79f908520ee3e1c8e49038830f0a740c3418b913a02d20c3c27b30a9058e1508153a88a3e020a4c7f90d02603432691f281f703ec17996d50dc23ed208ec35105f604749944029829215a405494a102a600a412f8129098a0044254816701ba59f4b3494c7157a03dc1cd83bd0f5658e4b0a97832f1237f434e83511ecd0526a5080a90ad213144bf84a902ce1f8c8bc97832f120524b0a85fb2c221b2c25e8d148053054ca5080a90ad213140088167047a11ccc2993932cfa5a7c232802904f209dcc2385c11e3e058ca6a875b0b7d058e25e98b5098a004412f87ab136626fc0c7858281eb25fc0a4917880530044239969f047a1a54a5084c5095200a47db9991323e3f8419480f505a627120a9d4a1015215a4094801102121ff415e816302a611cc25e81d50736531c54441639796059c5e74153a1de3d4c80d851d215902a62b484c500221d4441094810152054c0b182bd08624604887839b030e5da4aab41878d2a12f40ea41638ea2308c1ae86a70f4a1d441b99481015212a426285691fc1054e1ae875102c61a9c1b9815282c7162c0b192af0861058e26288210ea233e2054c2a906ba1d4409480110152054c3fe86a70efe18b43d2816325462c0cb4f942d287648ecc4c41638d4e1e8c3a893bb1f4e48fc00c837682a70d743a88167181e208430c82f3187505264c28987129e238cb69932f19d902a6410835d0ea2054c88788090f4a1e8c15484312902011c61184c512fe195c2b484a902ce058c0548d21030e05220b1c1670ba604a434f415385525204410835d0ea204a426283d712fe054c18b8431230262ec3fe834f0ed21864567830f003e568c0544153873615a409484c50952059c32b86a70ba61e8c34f80a91a42052636698f504c104a60948149235a181c237847108c6628402480112cfa5a7c0a98f33253a097c30a4153802211c4b4f84c5025211bc23181493142160caab91ad0c0612f4ce4883d088259a46064149a942058c142950509ee04a46d994d108e2118c2378011021259f43d5859f0292062c61d8b6906220b1a0a4c471050a04a4a68814908c604240a982e70809047608e96d486233e5c7a790c31fa643640cf813b1c410b9e09494d108c611c4008967d0b3e54143d581631b66052425e816715d6034c66d918d058e2cdc17394571e9e3f4c27090ec85cf04a46d9801108e212f4575816701a6336c8c695050f56058c2b4846f095230e41cd8600858f04a4a68846308e20a140a4810902a73f0c83f8f8720f6420c019815282c70b9c77d801108e2541417382c7025236cc23784c502c61f741888f5f1781058e173847102525344231846f098a0bec139863900960d0cbaa81630a8d0c46238840a85cf0a142628c50858f1f1cbc2428588de04a4174801108e2062c6d98c3b2a0a1eac23194d12eaa0524a50828505e229f478e819f1ee10a1617494a108de04a400884712d3e062c6d98c3b29a2118cbaa81492b5e0d0cc8f8274831718e48ca812908de04740c5427582ce5afc34e8a808317062c1594261ae7e33f2114cb3f15962c9c1e18b3a82a719e4cf0955a825352840a9908108de12f42628011095208a47f185c504c2354c69c8275098a054c84084bd04523f8c2e282e704aa11bc57582611aa634e420f8421029211c423181671a66345434e968702520a141b482c711b20a04b188c8085cf131459d84c502a6420425e82291fc6171423782611aa634e400884a904eb0f0c3d58b9e84c313140a99081097a08a47f185d08453541411481532102131413085c4845308a4262827516750b1e36e9328850b5e8c1cd830c84eb09541ee822902a6118c23784bd098a00440b38d331a2a32a440e86cb1aa6098469a8d270ece09d446c97a30f5660da13ac43d0602333c3cc93351a5908a6a82826102a6420411482752a0a11c423784c50952589432082c684c30984238846308de12f40b3842113762ed4b82996f0a4e1e3cce99485307e1a4c77e427584c2054c840847108c611bc26280110b8a2c9c3b690810ae2339c2108d53176a65bca258529290e0a12130c22902a64204238846f098a004409482610b8a2c9c2b88ce70842354cb3e969f0f5650accb79457099a134a130c22902520afc0a984bd04ba207c130827516664d445834275aa0a131407d80112d1611c4b4f967d02a611bc25e84a90842107c13a82cf059a0b1c5f384db316a1592163d081173e354c1e18d3884c308a409482bf02a642040a4847108c611bc2628011095204242b88261061e02a4b3e969f0f5609d416582c70b3e354c3a642c7a10214a429390891f8632cc0d088571eb909860a99081045204a42b78571103e097415f846f097a12a40b383f711c2236446f894f245e25e413082c7190631f463c86f31aa61db432b8c8524d252c43f98c7e858f12f400884a902ce4ed468b8ca318f21bcc188865705020a0c15e8bfa84c3343c9da80a882530afc0a984bd098a04a41304285a22e3f0a094c4c531da33b4008847101f604a4124967d098a5a2c15f815308c631445d182cb1266333cb88839f1d7634b213ad0812c4a420c9d38d53156909860b38b3b19da32046998d1528be45c2114c2290dca054c237987884531b94237847102a642040a480111e7e) (q (ReplayFast.packedGroup 6 0x3f140cf81b081cb039414ed505023f12a44a240e58c6211a40b59505084212a46ec8307023e2a7ca6780e504d60a7400f843b087255fc3d48b78853b12a42348a9f060e533c0b5826b2a0a1f8423a8dd908420a74af88bb5048e38544b39096853b18c4234816b2a0a10842548307023e2a7ca6787e1093a43dc14e82a11f02194c84189f31e363eda150c60d053d047e2548a9f277e007c08f429f803e0624221416b82d60a7caeb8a4a853f05ac23a864082d711d423484a90c625c8c14f8d5d02d6226a14fc6312e4611d423484a92bae0bb444d9407153d0a7625484210fe22a7a14dd48509290a161b694aa84c30e6ca534229b1f6558436a86d31ded07963fe82bd01ae447a0ecc6331cae10c436241d58b02581202bd0791f86421483b9009006e015a0d9c62b2e921a9a0d3d46d00c105ee0bd817d1081063e54c8a8306e229a20c5c6e31a2d061e69b8047174904a60dd822a823b1fdc2a98b4281535b0c2788428811f000c099402981be0046096800380061d440148003011e004405480ae8053000c05486bf089e00a2047c273011e08f400180fb8ea20a5a065c821105d023e047856900061d441bf408f80060d7499480cb098a023c4bf84a902ce02a49d988210ea200a4736882f2102195c887839b01f6314c14d86b881f7131425490452532142461c82c118e503debe686ee811f5bdc0014029800602a4c98400381ee09cc00180cb16be000c6038029095216dc04783ad263d023e001808f17dd03e61398c04800703e407b80030052032c00884a901be59f407d811d263e45fc5ed935b1002602a08ec0fb01ee000c00880df2cfa5a7c0148167294227ac06584c512fe12a417286090232259c61c91910ad223849d3894f173e4e7c69c40fba94200a406580fb307a33c207dc0f701be12f40148167000652844f580cb098a25fc25485e1129a25e407d90230dde1b1c365869526b633dc5c7811d198503ee07b80df00065284065865719e22e3407d8c611982047607b80290952234c15f811d0619023e77d80f6800700a406584a9000604a41b8808f16161c7c561408f800604a407c837101961314a50802901ee12a425e808f263e581c17a408f86e20dac1548b4d030e2f6c99a81d9088e2b14047890d1625061e61c93130ad2195cb0282e48253000c06584c5294225fc07c8029095204a417a84bd171a16dc366881b0bc2408c4a382ad245e4bec67241298006032c26294a112fe03e401480f7025200442548b7118ee2c141b78c6f0ede061c63897a5066209ec50c4187a73e25244af88810b6e0e9c86088910f3606ec4588a5124ce1a6405b89c31e4253fa001c0cb098a061c1728029095203e440d80cb098a52844bf85e1030e45fc5c6822919e231ccc12818f0d9a07d496f97190ede07941138002830f032ca50802901f21d5c0c3818b031f12a440d84c512fe17844a3922f22fe325c63995e5097a33920c5c4c5025212a40c585b70b522e3425f8569173e5aac5d0418b995a33c464284bd1b1d061e06584c5294203e401484a9030e062c6788609097e52d469c418b81961314a50897f095216dc25e8b73171a009425f86570ad258120c3c4a901961314a508229005212a407c881b01961314a50897f0bc2254c47197df129a25e44a3922f06b231cc366921b260a195c30d9605097a15f46728ce925f606cc9bc40f98052528406584a902ce34dc5d28b3d19de0dc41e1402981ee3bec2628ced030e131460180f9019613144bf802903160dc40d3418b898a12a4bee86c70d9a32041799086805312f40d3869501f213ec46c922f06e2131468a80f9019613144bf801109521b2c01298370cae00a464095e525f632a414082af08520d0c7ab402981ee037c06584c518c200a449982bf32f24ca20c3c27301ef528407b4163876211cc84340f7898a058cc7684bd098a032c0b18fbf01ee25fc67684c509525ffc3658d1482c703dc06584c512fe12a40b18187097a063c0c58b6507562fdc5cd418f8fc62fdc68c418b8b6e0eb4357418789522e3461f85fb19e1058e0b380cb31de34dc0b38c530952058a07cc1672d6d03de262816701ee03e434e8d33019612a40b38cef02c70eac98f85b7174903e607b94a5019604a426284a9174e1f8c678905b2f060b9430485691a721d5cb5540f798aa30fc0658b65098a12a49d288e1129e4e7c62840f58eae286a069c3bd24f9032e06e80112cd203e407b967d04be111204ac08f074213aa026cd330ae25772014c095009a00a400880d3009a1ff40148273294215a426284a91f6e562204ac011005209cc02687fd17f2528405480951f6e1dbc4f9942d09da032a04ac4c50952131a026c02904e60134b588d9705322252026c029015215a4026801102c609cc5fc94a1098a12a406f8c6112ce564c08e80659e8242641589074809b0044014827317f252840548569098a12a402682a3054201943b7973b33220ca44b391790b3255941a48f410b8641d2026c569015200a432880110252058c5fc82e92942131425481670212013425e80df2d3e061ccc8809512ce5e24bc180f518f220548d786f12aca186c7a08f892e8e422a026c01102521314254829f1f6e013479f9087210a41dc83c85cd0c360ba408480df2caa3e1c4739747106e026c04c83cc82c75284262801105d2) (ReplayFast.packedGroup 6 0x464447088d7174a056469984b329be244469788f3267e555438641598952095440c87b307da458c8c888db12be23844a78ba528ee401469085690ade34a43b6810d1a5e114ca2584d92a3904364a7900511ae221412a83dd037a626c0ac8197021a08aa191cc5304aa4f344708885075620643d983ed06462e94c4087db29be348468b80f3023e4d82191cc5307562064191936101e6197c68b43238952501a109c3dd04aa4f344708263016e31a40b581b704261dbc1a24275a24211940304267802e61cc3e74247800651b403097ab12dd06ae0019538829f406c80e87b7202d04c687790f10f6e43a203ed077210a421c25a8f3e80f306ac0018085025a01f49f49735048e099c098830529020d4402387b3011e059c1a7834300f209d47e19061210a421c8448f3f116a1c640a786e920ee11acb88832e84eb09d409894811f6e06ac1a88297026101e60018085025a52541c5804505520c8c19d80791fae41c41f5832d215901e619d80850c4201e47e38fb3067a3ca203cc08502120d1c7a1900d00f241921a3c33b0c4202141a3833d06b90cbebf295dc84eb04c40d5808500065cd41a88c268263021400181310259080e2a3808f02ce2f645fa833f06de3e7a098c1ab02620cbc1a8830500fa0214001973504060de41a7834302120d941548369323e09d21b4cfd71ea641c487983eb027265a445e808084eb09d42e74365810a000cb9a985086bb59e479e43479f6659e4803433d8212014c19b8f671e2d0cee04290f31eaa4074857833782125e4a197c13103560214001801106a20c1403e834f06863f0cb9a90872112418410181390e320de4197987931890c8e7e1908920c259e483b41318356021400182650262004217bcd33174a282c69b423d986212ac61641ab847a52840478003060e059c31982f72e461b1434289b522aa0c640d5881916d908f618c8003060e059c17b823d010a218c9f487728633000c042946e85ef18cc18387cd25ae12520d5c08f0006059c31997230d8a1a144da9757293a092cb7c823d0d2a02141cd877316da4d0405b932682435efc1c8834b2301046e0b3823d0c6649fc8b040fd9726606a072c455039502ce3a882f680230214008408789ea3eda042c08d04e6000c099956b03560234c6b97ab000655ac0d5808531ae059c4da8455016607642404085811a528404280872ad6635c00181210236033406e813307ce28540d589770632661c07e93e301665eaca0e89b508da10d419191810a7a5b345b3840d01c90c8e1a881e91c3207442ea4319aad6000c09981ab31ae037408d80b72942059c070979716ee5b54686846d0c120d92188c6330d890b8657a823b187d03f607e800328520b84081430b98e62e341de83d71982472c67842ed8b4e3a32173ca7709622e9206ac01701a90b4e0cf848a858f300c5f795fd2dce4c7a160d9511e4e0d0ca91967920e23e141779036856b059c04882a38ce60a8600b9570853b005c3c940018342145c2fb899110e2213c000427f945e08a600b870a83b71d5c0ed420f802e1b120edc8030ad2083c13f81db2e2a51ec2cd8cb9045109fe2b499d3268611a407a420fa68a58ec21b87f50a4a58f20edc4531a061c1423c852905d906c60e783a3285608bc9bb416b816e042c10781b7045505865938a69167a2ccc39c8934812750c42cd401b8eb22b8a00bc6bb002e006c25496c8802f19cc04691950ce61bf437b86a90d66035c0ed8649002e32e200dc795003501a612c899d2656495200dc01b011a04cc03486730c660ad435480931cae61a2072d435212d024e38086ff0d6649c430792968037078400d402b8f96265a00dc6bb026600ac37f80930c660aa438086f900d21b9c35b86a9200603940b094ad02d6006c1c2993306a24a5a0b0c355252d039687490a91e9e00c485b90d7215100ae09986ff0d7601a43738633012609fc42a802b01ca11940b090771e7e42147c38fc3210641ec30f851b03da026c7f28c5c82c305847cc82b11e3905860b090ab1ea243a47ea819f03da483428f88f082c30ac47a18f450c7a1972072c13309861aec057856902661c040b386b71f46301c5e58bfb1506300c96680f31f5e2d7a034c6bb036201a4c5a816101ae11bc0b3832319f603940998af7186a400a0b0c069011a017c0b396930b91039604686f7053901a60348c8d00d20234339816700be3c6a034c1610ce60af435d81610c66500c03486530ce61b5c15084bb141a09dc3549271281629b419d952701ca50a2150c1610c6606c4a01855710ea194c33986a9097649c450695e12a4e481c1a19429070e247439741618dae058414ec1b10d4e1a0c5888519112a0e3a0b0c6d7097605820d8c1b115c25424aba41b18b964e7200bc7270ce648fcc7e92b7002e2d749b58b1d0712103a0b5d079210a435c83b40e596d6599a06ac4a90c620354614845108d2039418584a5104249243368ba910f654141a187ec81cb541406a86ad0c6203942968fb081cb12a406a8c29084211a4228863101ca5e2c060849f277e5d7c271979e81cb2a7431880d5095230a4356845108d2128c07286c30ef9039632992a92fe2500a06ad50501ca1084c2993930c625c8c0b5847508d212a414e8a9f0fc2128cabf986109ba00fc0b680d506860cdc0d884c1220106c626095f91ec2))) (q (ReplayFast.packedGroup 6 0x21e41ee804d04c6038c17494bb1c9615a42bf80031a522aa40c0934702d60c8a07ccb3d292633bc12a811f1a6e20641fb88dd10f20134a5d85690afe06bc0c08d2881c7314c59e804d307633bc0718c5301f2047c69b804d307633bc59e801b1a420dc40978ba50b72420a097cb3d06e2047c69b8819009a20ac98880e729762aa410a856902aa385a08fc751023e308c629411f8ea20134415801b1a4230a408f902d0fb21e7c34f411f85d201340e49373155220e408f916919de0f7459e8ba50496006c690815b0ea20efc56b837f19a234a42b481bb030207cc43b887f110a5afc1b883d90fca0c5c60280f3190619b40c584e4823f5d84026c04d032e047c00d8d33167a0134a498ba51a42205cb8c92df074e05fc98e404d8036047c6908d33167a15c4677804d1b0616cc0c3411f9a66006c6908b3d0ae2047c5d2812f19de0dc495e8c0504e6314a097cd33025e065eb7b8d36825f20b459e801b1a42047c5d2815b0b6a095c4bd89491102294466883b3249e2aa450f8c53075e1f6a08fd493003634840238d370b662cf42b88cef2d7e0dc49538c0507421d1c668411187fe33ba071c3d3174a006c69083d5077634dc3e18cd08037062407198cd025e065c6298111174a34dc1d7811f1a66205c0c4801b01c634bc9908839294e2aa2097c12f1679065e0888ba5036a33440ed8d37074e065a0edd6f701c506d60719399190606244578cab036a34dc0ed83f8825f04bc07141db87c6006c6978111174a047c69980e304ca2aa459e80f102fe04bccef41b58eba209a0cbc1890036047c08897e5212d06261cd801b1a5e04445d281bd01c6047c6998b3d031202dc1e587372d660bda0c4c1891552006c088811f2fca065c41c8f96832f0f1c0714189a942038a088d49301c7065c0888aa9023e34cc677881f04ba006c6978d370f3216a407181b503b661ac9c3931f254e238434a84a9153e15a446b9479090211f420f844708aa115c59e858d0ade13349c58d2881c7047c699801b1a5e34dc2d4811119de02dcc4080d101ce038c62983ab263e4a9c54f8569167a15bc6948a170eda06245ab856483b70e6cbe141b5823e34cc00d8d2f1a6e16a4677825d174a458c10d9387263e111c34a88fa832f011c0888aa9023e34cc677881f003634bc5d297e5037a22dc0da411199de047c699801b1a5e2cf410697e5022234dc0148c5322d24a9c2b480ba80530214014412f823e34cc2b787371a51047e2c09659003634bcb068b3d19de037c69b8111832e047c68b40df8b0202ee3a7837e803704bc00d8d3703b6458c05d401b81be006c3d1871281bf006c06f8d370f46444c2c0874f0535037e1cd80bb81be04bc0ed8cef103261ac470886507ba2e94126801b29be345c07984e91a5213dc51b8a39167a06040868111128a5994115890724aa02e405d822d037606e40f38c0500de20d490b8cd111ce258499a8a070cca118c22c8efd22b1076e00d82692cc904beb2c801b81be04242cd812f1a6e037c699801b146e28e42a59337174a07dc668412f825e0e74677412f81be34cc00d83ed103e04bc0ed8d3722c60e841d58cd118a60f043d785ed2e42320c05b96bf05bd076e097839b0f46085a0dad23b18a504be06f8d33003630e409781b51a6e114caae84d91a5215bc59e41b5825e037c699825b103e4644470894f00364e7c2a58ba4825f037c699825b103e46444708865129e006c61c81091a2e132c9e980b7025e34dc9cf81db174904be0238d3301be096c40f919111c2219468b93d310721b0c287401b8212006c54f40df9552000c06f8cef03f234dc50081b481bf000cbc3808500064fa4a40820d1a6e0994047812f0486345c5d28003010a489464180df019a314c8a288cf19a21ebc1d983968487114cac38fec841b02143d541f995522cf40478085000648b408641b58f4606d41cd8216836b520467781b5011e34cc1f292a6836b2cf4699856f0bd634a200dc10909525c9422994210b3a3b3caae87a31462136400d4197974a092c2d881bd103204341d693a5011e2384554886501e6397c92a81931381047e086808f1552095440c87b307da458c8c888e110ca2e9446b894f273e34cc08f811700de044405d8885146e120ca6f8d2f267e1c342d888bb02ae084208fc0f301e2345c64184b929be128c89a8d2e8223043440c87b307da458c0478aa926c2065c0798d16821b095440c87b307da458c8c888e1110a253c5d284a9021a62040ac8d21023e34cc80285b7295215a42b781b503f2088c69481550346068466887570746136429d81111cba2aa4042824282b316e4b72410d821a12a412a88190f660fb48b1919111ba21e45d2956b1552043cc8b8945066615a46908d2902b60604beb410d816e095440c87b307da458c8c888db12be23844a78ba51a6651dc8028d210ade34a4144810d1a5e0e8c0ac84a9041a5f2c54f428984aa20643d983ed22c64644470894f174a40142b78d2928ee348405b84a907ba02f4554808502b25f2c68b83a3090e34ba0acc4a904aa20643d983ed22c6464447088d7129e2e940cb80b702b202f455480852f9660446999477200a34842b4856f1a520e8ccb782891a5d065e12a88190f660fb48b1919111c222145d2988129be34cc2db81f9266e33420acc48304aa20643d983ed22c6) (q (ReplayFast.packedGroup 6 0xc020425d800639ba126c0033149092e00198aa848f000c4fd4243800629e2120c003221908f60019050846b000c88f421d80063d6a10bc0031619084e00189d4841b000c3d84203800656c20f4c0030481072e0018cbc836f000c5d941b580062a520d5c0031259069e001828682cf000cca9414b80065b7209fc0032d5104b6001969a8257000cb3f412980065042090c00309950476001826a8237000c537410980062a32072c003152d03760018a7081b3000c55040cd80062a62051c003155502460018a82811f000c534408b80062a4a042c003151501f60018aa480f3000c548405b80062a9a02bc003154500a60018ab68043000c54d4011950e000e03c8319000602cc02b80290ea207a441086710cda443c52e4003814601f4241802100ae0aa400180852132022c00897ab05e657b2008c08f0006426437480572f5600444b789b508da549c235805a810b02147a08057055200a40018671019a0adc096909b20160cdc84580911251028e03e8057014619c402b808500062d44b7a80e52c5d028e010807d01b2120c02b82a90146023a06cc0570052021400180cd2f5635044da40cd8006059c509880f1369028e84c91850117023c08484b70cc901f603e8057010a000c096876f05260364066985480fb529c03e956b2fb6023a010d4a72ad6023c0b383d10116015ca5380290baa55ac01087ff0fea1eb427f94830f16484c3ab8b1e8043015c13c8029294e175406e80030116028c4da80852e3e00a4001802081bb00a404280030c223ffc19c822d2446599a051c0570052000c40084990db61b8cb5396670672072a045c057294e00a42ea8003011625bc18e87a92d4e06aa045d56b294e023c0b383d080fb01f4045804b00f2023cab5800302ce222c0088475008a11ac9c1910522aa5b544da408b80fa1b9403e950500220114b02407d80fa01e4a538029010a000c09693e901ba41d408d920a80fb015c03e82b720ee015c15480852012421c19b8f3e80fb01e4045802902ce314c02b94a7011e0aa4042800300fa04ac83a83af0756097c5cb408bab8e023a02bc0111712000c042812d01162b7cab5808b1806022c0b38c0501462d7c05b8029010a02bc2b48057024204742be8bfc8243022c0148bcb01462d7c1cd83af3002495c60340578116023c0b38c052ad65c9c40d80a316be033406c80b7005202140578569000604242c180571bce26d47f6940308da3004596841b085a4c841308fb6823b206c2da92bf2dc9028e001916c81170c64014956b011e000c0b380a30ffa022c629811d112a069c4cd836f0479047601480a3010a000ca50831700f20474af785d48117028c042808b00f2047684c82b11e81022e3fe80a32ad60e6ca53808b010a000c18b95ef1701022e2a38895048e022c10140a381460214001968e814700a404780a300f202cca5387e32205028e0b3801a81231d5c022408b86e20dac0479891067d017e090896680b701e4042810921323d04815851d224901666038b5f0b722ff2026c3df025100fe86f90ed03f6432201ec085012209e413981b5007e12a415a803d0116017c02d82bb283659fc646841b00b20ffc4158c870146201cb6a8d632de228cc11a87112e5a0d541a583512a8a013409f40a3807a0214045805f00b6016464383ff2cfe323420d809104e606d401f84a90576506c8e984c901460d541a587510eae551490995050cee0474026c4350b9e2a0434e8ce718f629ac0268748823b3abc842900920ee41fc7e190610b4a408496d826d0c3e0872051c085007a022c8e9967f191a106c02f805b00b2321c0c283ff07c220ac01f80910576506c036878f0f16643c2b485e7023a54144ab85f5036e339c6528b35154231ec535836d01e2112202cc085007a59fc646841b012209e413981b5007e12a415a808b00b2017c15d806d0b36024cbd5877b09921f3c07084a702961154909878f252a15a429b950722fa3dfc94c8a81187217ec18540578db61b7c9ef403f810a0244139803f057600f4045805f056a016464699310f1e2c8c1aa83510b36028cc9a963b0fc500fe0428091057600f4045805f036a04cc15a941b2cfe323401f841b00ae166c1ff8ea703f20db461941f9952612bc6514057af56510201fc27904e604cc01f82bb0552021484290770dd2421c01d867d1f86015cc6595b50d0a11b43628f870f661d44b2f90832ffa23b40f6943883ef3dfc1a882c083cf11c401f40a381463f14805909920ea42548458515006e16ea0edc05f010a510a0e4cf05313e0fd20dac2a3003506be1dc83f4832f1ba400d418b869601120c3c40325d660d208fc829002e55d493492d30c2504460478a8316be300c3448bca821b0dc496840f988ee15ac24040e381d6089c763406984a62c9a026c5cf07562a0200dc01b01f22e94a4996bf167a33bc1b88c050e8e3344071811f1a6e09549e688d9245e0eac40c804d10564c44a038381051e2aa42548d291a2e0604079837d00d24d84641828d042503e602681dd021a044200dc11f1a6e2cf4026801b1a4203e45d2815b049616e47e1810d19de49741d98cd114a2220c43c812f06a62b5c694412f8ada4ba2086c11f1a6e006c6908ba50b72038c59e8819021a023c1b18aa881f303e40aa8b3d292633bc12a811f1a6e20641fb88e111ba) (ReplayFast.packedGroup 6 0x1c3a88a0309ee541434f40fd81fa07c2010c311004206240f8c2ed054219bc19581d1828a004a0c4c021104203f636c831f0535008602380b307960f541df8569000e0e6c3a88821140603f4010414984c2585207ec2890afa040c2b4839b01fa06240e88c39029103f614481030ad2006c0e882e70962030449b807c8043348468f8363004207c461c40219722008407e86b486c7098462f43118ea2001c14b40b381661d4441083730fb102ce05987510fba5d1441083630efe20243d183110ba61d44003858118521a7c13543638ea220841b283111d060d8c39f43658ea247da1b1c6270f390d762bf812086a74f64602426b811a09aa1a3c64907dd02b600b80ac83cb005c0f24345802e338a19fc0172d0906c62be81b0867b005c388421fa37e087a0f0c01703c10cb600b8bf08623005c43e4175802e05d2034c25900d1048e00b81228617005c50942ed802e2f0a00ec01d0ab90b8ea0a800685bf005cae842c5802e6582160c017308d0a7e00b97228537005c9694275802e473a133c0170e0d0026117800884cb005c9c9423f802e165a11cc0171bb1080600b9852815b02b400341e59b3e451a0f0cbe1000d076e00b8f6282cb4b742ea4103820617e209ac89d026904de2588549233104ae61480068203005c08041298ea200aa080c0ad1bb103de1ff80068107114cafd405f89623fccc45402b802e18bc28140158bea5ff4ac2804127d5001e02f80170056614c9c9801517e245bc3138a1301620a240308083000e12a4095845f01ee5e9c0f840f78472018414f912308f204a429f4007810600ac02f8017002a45bc343828925fa01845f881372726614c05886572f4e03dc29a9889000d03de12380171a42347c63d80f70d9a51ec1769022800f020c00b82890266125c02f802b08e6018400a916f0d0e4e4cc2980b114262fc429f8007040251ec7ed843927f1001e00b805f005600545f880612726614c058853f069e017c0158061002e4e4cc29801501622fc429f808322de1a1cce9813703b6156c1a483930baa427484a90751e82402c003906281ef005c34a8d211a3e31ec5b3978f0d9a03dcac59022810700ac02f8017002a45bc343828925fa01845f881372726614c05886270cae1a542b082c1095208fcbd381e101064fe46908d1f18f61b3412385d10dd5005601e805f0056005c00a862f2e46165c36895d102021df4a01994d240d0056080805f0056005400b8dd910aa0d240b2833a802b017c01581e5026611cc00b985302021e3c2b4806104ca21d42a8833b08860054c094265affa14f41488fef1a3e30e467341e5807a1e3c03080170202079443a91b10bea07c600d80d90962347a095c0170d8a5c8ca7041118222301a080c05f0056005c9c99853025607c4090847304ca08e4118810502021112132c633065907c602f802b002e07c4144412b80be005c1448061025611ccb2581aa8257005c144805f005604ac0f8c605062104ae00b828904ce120c02f846503e243a47cb90c3216e42a404d861f006a1064473883711e6554ca99844d1e9e411c33b812b05c507c602f802b002e0a249c998530c1218cc0f0c017058208e422e4153845e58ba030c0d503c100ae030882102a60cec35e86ad05f200ac7d8415380c2017c00b878106e6125414486e306fe0b141cd86c70ad2195c02386950036054c90f8827049208b499e81d10dd61bb417384b10b5601f20e8c05b190234b466789b718a1054e0a4897f2f9d052661f8c73019a3ff467640db84ca312a060cf2f01990186023805f002e0a2435e924900c25b341bf870f2fc602346a486a7326a1e943d1920b20ea425c60a8b2c80c31d043e581f10181017e00b827300c21194360828901b61b0c18382ff04f6017cc0287871baa19d416f8105053607442e381d32bf6139c2c1405f85fe0c1c00b827300c211bc50f86b10512023436181490ffa476c02f92130dbe054a02fc30704e6005c030846f01b602340a491db0ffa0bfc2398465143e0a24361918100be09d421d84391f021ea45ad97c30b0509d613d8acd14864b720a9c27b24260d541a584c90876292c70992dc8293005c139828905fe4bf4030846501b65ac40a4827500be4c943684061802e09cc144808d0266035417f827b25fa0c2c0f28f6b00c2115c25681528617336c009405f860e64d418482ff002e0a2436191812daa0b7c11c91890b46017c70c40db861609cc31380171a92004c00b80da8617005c3c78273061604cc06dc46f01b50c2e04680170be20c2a19dc03d0579099e371810704cd07e60fc8fd48673118c3ef8120866f28ccb1b87b50ede050a197c0171ef22caccc2432d8c2e293426f432387c603c41e2431d967e301c03b80a281f319ccc6b92e101ae19243c3866f0f26148c0a28d9f01f107e6a2881328007000c0fc431980063a9a133c00304cd0b9e00182e681ab000c06a430b80063f7a049c0030125079600181e4831f000c0c741618006058217bc00309f90bce001880a85bf000c3e7420b8006082a148c00305210b0600187fa8387000c0e142bb800611ea14dc0030b4100ee001803a8513000c2cd4135800604d2143c003099d051e00181468073000c01c4279800615ca135c003087d09a60018c1a84cb000c4184261800662b20c8c0030321097e00192188083)))) (q (q (ReplayFast.packedGroup 6 0x5444a7181690a0e439443a90dc80fb0d54000406d80ce0534aac800080cf00041a4801700ce195c8438cdb20360aac06b90bb0c5a191c33a806d20e210a41ad8273185501b60008349069e426cc9a80b32b66439ca41839480cf005c00092e121ca18ac024865700da39c400d93e117da126c87984f721ba43ac38b80671f3601fc25484630dde431c4c2809b0b0e03e409084830896020c4828d2d00fa248412d810b09a2135c2a2813d0455020e04181d30b3e075c7048105046e40ba07cc62b0002126c86e90eb25c24394033807f08c6431c2c384b9043e52bc85d855f045a150c2cf8d2480ff2fb409993bd0bb2251402d406780024f840224001802e00f47a9908700020aa415882ab21de303c80d401f83ba08740334001800243947eb803d1ea6421c0cf802f003e42b408f88f110a254f403f90bb001a014c169901b21e61e14877951110ea445486e401f802e3f5c01e8f53033e00bc00f90ef0f0a336ca68901b21ba05dc0298416803f195c025803d29a2222c1644001807a3d4c7eb908701f2406c15580530ad2067c00090ef0c7e1e3c145834b20e1000600b803d1ea63f5c843802f01f2406ca90885111e2043c31c884d125e000485d819f0cae60fc323801b011e007c19a84f70af22cfc25897d9026616a42db846316722b2c6cf934281f3000485d908701f23f5c8568515007a3d4c0cf802f108a32c207cc569029a03a600b8cda803f3f5c59a851121d50006212803d0ad23f5c7a99087033e050c8778001215a043c28a80f92b4a23b415482ab20e224bc80d86490ee249bc86e872d02a20d2c3b24001802e050c877803d1ea601547eb9087033e012c000847129ee336c7cd90eb09ee406c0f682ab0699000600b814321de109401e85691fae3d4c843819f0266000415482ab2036007ca368b171645007ec8b97568003050c877803d1ea6015421285691fae421c0cf8ff1109220dc00094f1240618ec80d82b70ee22b92000c03d1ea601547eb8ff1109a24bc424814321de421c0cf85410a86437400f90f30a2e00042bc834d0b6e43aa00fc62d210e00f47a98fd70e42149c7fd84f1003e41c4074901b056e19249a5831b066d050e7eb803d1ea6421c0cf802f19b20ac4a9e952f2a222124879883729e61eec86e411fa15a3f5c01b91e121e61e1487795110831043e47290ac81af005c8778055215a00c4738806d01ae43cc31292b32d22106412988e7106e46ac07c908707d606640208f9b021e042c00d8cdb0dde406c4c2826d24065f143b3850c81f342b401880d721e6189420c88f110a2652c84340d780621e1484390e53296214447888e506aa3f5a00cc27b04fa12b430b40179052005c00c8266815f0084c9840199fee005e00b82a30df61b64400866f03a1005e06b816101ae19bc33481450656118c0c980191d6a0654414811f036a02bc3c6817501f2005ca8282fb09ee3d7c69c8e24823f0a8cc8c40d7b1ae20a408f814301ad047e414811f02870894114411f854619a43bf831f1cd219bc3538d9f03724c540a181af023e076c97f41b98efe20a408f80170391006608f8829002e1c9465c801903721dfc0e4c68d08fd06e600c8161b1ae035c057d8d710520a8c0b080ae803300640dc4161864206d43b1401990521c9465c866f0cd21a9c290868f29ee00640b041b9b1ae20a415180af036a466c41482a331ae02bc0da878d0ede674c337849b0e4a32e400b824508c61a4c55882fb06ad06d608f832e832b19bc334819310524a0c8fa98b5003e1db44048d9f032a1c942a884f3036a149c3c641b5b1ae035a0cad8b531ae087c06b4193905209d207cc5931de603e4151808d1af2130c00b95050686072406b40f98986005c07c87850afe0a8c6bc83572a0a064a077c0ef022d047e15a811e828b20a4114411f840a20a4114811f0eea1e1433782a310021b640a2804501ad047e10288292bd6081408f80d7105219bc3348ead310d047e41482a3053a047c33791c5035e1dbc3c6872304fd064e278924b04d505860f284f2822b094c5d38cd3017a0f7c9b681bb022a3214217885f030205fc4408d2b195a07cca6b819503260472069c01700362a0440a83e1000e1a540b08003036a033467280690d9613e428082170f36098c0698508836b0db404589351945000e00d831906da000a0c4c06105d20804003878f0616062425c884283130ba4003878f0c4e203c160882b17560c2cc8b82e9000e52ec415919b05be0b0407b8265002e1a5425481632f4e52bc11682310b460d149fc8c7b16ce348412181b50d9a4d7407894251a0105ee0038473322e0ba40154149847e1b4208ec08d1e7d03f66298c49095e0212064c03d1e7d004e1398012815b0c0c05682c480e71b3407883e304b65b4c02f8ffd261a563c09b894712a601bc039922f24b6268433d809901fa027e04f80c9237103f622d83d92a9a05ec44c40c981e206ec0dc8312804300842b480b307960f541cd81490ad2032418f9468819302cc1e583d50736208440080fd1796052436c86d7058604cc1958317019103f605983d50d8e201c0238b65079625fc1cd8a670862314c13086572e7e4c6462140218042001c3a88297104203f402380b3079604741ea83bf0ad220840c4831703e22a143fe82352af907c61448093112a17e20c4c5d31042) (q (ReplayFast.packedGroup 6 0x571c3df81f90dd200bc0cf90ab249a188c47892b3001a015424590b921e2445428f801f21b5065609982bd0276065c8ca819525460fc402080672b8e1efc0fc86e9033e42ac80c82a52989065615e8197232a04ec09981a300ce1ba485586230329068e15e81970122001c1ff82bd0266066682980070b1600ac0434197857a04ec0998005032e1ba40338007060e03dc0488f7717de1b0ca039464832f3e6489c8090832b3d447cc8bbb2031064e4a294f6802f3a2c01b4003802e000a07ec01701f9062e00b83528183005c06040db802e036a0bbc017067105d600b835c82d3005c18c4161802e590200dc0170035057e00b877282a3005c0d94093802e024a0a6c01703b1051600b82f68287005c690413d802e070a09dc017180904e600b82ba826b005c6294131802e04d2096c0170b5d049e00b82868243005c1a3411f802e1e0a08dc017307d043e00b8260820b005c12640ff802e08d207cc017039503b600b85d281af005c74140a7802e27aa050c0170259027600b86748103005c08d407b802e31d2036c01719e9014600b8ad2801f3e5400785111f2d003e0078f931e3a3e6403687bb1f2a3c74a8d8dbf1f163e1c01782b911d220ec476892f11e2214430f82b10cce15e47f880810822206c128804f00a212c421781e3101901b67cc802f1f3a3e1c01b82b112c63e2a007c00f1f163e647ca8155295a0ae447688e9107624bc7c3956f03463dec9378577108a3e32007cf9900c2019c036813308c6005c0308067014e3e5c7c785050b0e003c6d98f9d1c8e247c481893d2b7e63ac24185d70511003e0538f971f1e36fc07684cd007a18e4025815500c2019c7ca951b001e102c1a892b8801f161c282802f0276057c434886d10d623cc007893d109663242a285bd0016028404e85db0bb210bc03d40a781da00bc0aa806100ce035c0fd81ed0a0a029c3a8875706a2085484787bd176d029e8648621014d035e07690c30136035ca828db309ee00dc00b813b0812336c84194cd202d035e86180ed005e04ec01e815529fa438407c90e9007a012c01b80d7271d03e600b84cd00c2019c66d9083202e0aac136805306ea084485b8483043d03b601e8f4f1e3a07ec7a340d78a660694030806700da04cc23883512f860fea036c017032d00fe00b8240806f005c01b8133007e01b201bc06d007a11bc0338b372a0a13dc06b878f2ab211c429080371f3a3c747c98e991ee100de01e955901da118c237806701f2556401b8fd881f361643db80f91f963f3c33c87171caa470c8c540f98f6e029c2fb82331e9503b68768f4f1fa63a6486c40d7aa0a420c06b90812ab211c423185211f863e1c345907a81af15a43c740d59eaa1edc7a7406da10a1e3ca82806100ce2cdc01e8f5121e213dc29785211faa04c487490db033e00bc96a95f320de0d0c84c403f81aa065c033403788c6534401f4031802e0482002c273000900a600b8288800b005c06b830900ce01b401482fd05d203b400281e7031600c47aa908921e20ac460286e908e204ca018cb3709ee1ee423591bb2a02471c81f400580da035c076830900ce00a427b82fd00820ba40028fd90f723ef433d8fc7006e00c401e8f28800b01b406b80ed061200a417e830505d2001201bc62301f1001603380050bfe19ec81e904d208e00dc8f440059ebe019c27b8005215e188c01b80f9a3da1072002c03d00ce13dc3108de521523d0c0f786a512ea21c4002819f20ed03b6184806705fa0c1402082e91f8a427481d867b01da42640c5908b1ebe3792076c30900ce0c1417e903b0cf601047e282e9007a3d0401780ed2116019c7af91ee81db005c32b84712bda006a06bc06d060a01041ab406d8eae00a60148305016500a6036802901f203b418482fd060a0104a8280170696019c17485f3086a5bcc004888f326a647c139810501ae120c144406d80520d2c07c830900ce0bf4182804105d211ac2f984350f0a00244479935323e09ccb7981052152411c8748fd3006e19ec07f806c820b1ef4082851b207a4194a7d9076820b3ef47e094fb1f8503e6076830900ce00a41829505021e03e4073801706963484020846702665fa437481b708a6103485490e91fa641b43118785027219fc63690e081f303e401482fd060a0412087c0e7002e03e4076802905fa0c1414482e9090604141a582e501ad04161e7810e81f3541400b830900ce0c1417e903b0cf601047e280ed05d2422c3118037083a039c47388eb11e625c435287b3212e10342c29519211e119c22997e9026503b601481050f0a03e4182925d06120bf417480b7007a3a2c076810f99ce047c666810f069667aca2c411f87420e7c6918047173903b600b8d2100ce40ec7a0908b230a426406c8ce729b226ac07880ed024e239a082c0f900820412087c34b1f71041601e83f281f3010407c95050be503e6182925d00520bf40208e8b086a223c1a58009016615fcc8f981f04e6584c4b38e968053005c07c829101f20c2418287dd1ebe00a45a482731a0202340868c1081f3541402097fc81af32fc4d3407f80fa004e00b8cdb002501f61a780b3065901b6233813280cf019c01e8f5280cf0004033834920e1019e03e90f300da019c87790ad2caa23a441d9087056253bc85d800100823e6c01693f70bfa0edc80d88ed12ba) (ReplayFast.packedGroup 6 0xbcc23b837f0ab209e451240238046008405d402380561d7441287d50f421e7c6c89843008e0ba4614804d090211fc25c8461069e008c0ff404d843a01040ff403f807a0692015c751000e209401585e9005600fc01c8061008e001c1ff81912ffa02cc32b80070d2a0e6c3e686a7128a1b1c3358142807f00ac01e8002807300ec03f8002805700ac00384b900c25ff41ff869506fe02cc050839b020900ae1a780b2801b2cfc00f8d3507fe00ac00680a3003633c417a8a81180e09cc3a3833118aa2e9c214963f05020a3446c8c85245e5ee2015c00d0146094c00f8d350036334c05f8ba7005633c417a8a8112ce6504603876f11ba238446c972d10f248bc69180c502b634ac0c0856d009e5f5a006c01f1a6a0ffc00f8d350016006c678881d015a028c5d3800d007e3464246819b132500365d38039001a028c00d8cf113f2236491783dd04a6007c69a94df1a6206f40268c8501e20c5406383d8809b4ffc5c14039801a315405f90b320e9003600f8d35001a002c01c400d8146006c67889f911b248bc470800d04a60f4c1dd8ba719a6022c64280f1062a0134063c28102fe060465696c31a55022e1dd8cd30736028c00d89f911b2232c46e88c311c2094c045848d009a3464a1886e32e1a0a0437a8cad0fd20d7a01ccba70146315405e80ad0ad23e1c01c834f034902fe00f800b1a6902b606480bf015a33c400f8d351066028c078801b2f66497462a839b07660f24b778114815b028c00d89f911ba21e4129801f1a6a42042bf85811a56348c056812e817f006c0158cf1103a321418e801f1a6a022c840823b0b02348c056c15b00162e9a045c17902fe06046568d2b0ef2031a015c01f07fe34d200fc0a30036175c2588b3f003e20b4a4997b3174e315405e802b03ea348c39b8d391ffa04dc64280f31a325914081402b803e524c5d380a3005620b4bd98c55017a2cfc00d84b104b606a40cf96d3026e25241118881326a0e6c0f9402b8146006c258825b011615a4b69894d233a044c02f8227167e252c43c81ad003e524c50f8ba718aa07b4015408b803e2cfc00d881b014612c412d808b2da64dbc02f894b1a32089c43c81ad02aa02b4691815b29262e9a056c0a301e23214371825b003612c4b69894b124a089c075801f105a175c05f8d2b015a1d7c9ee854d01c61094266875702ee0512056c0ad0f1902fe3b6919b015b1e443a18753040e5de2045c01f167e162439b962680ab4bf4014401f967e006c40d80a3096233c402a80bf003e15a42c49903019e022c6428a810cc1007e02a8c550036206c05184b119e202fcc2e8ba7167e175c00f965102722a040568c06819f015462a801b1036028c2588cf1017e61745d38b3f0bae640c0678d2b1a724de409c80ad1501033e02a9903017e535c54080c8817f006c051825b09622cfc6788055017e483c4708865097e22140d096270bae3f0c067825d044605cc5d387e303e5033e59f80a3003612c467880bf097e06847e1825b00aa315490788e110ca0c742c488d9245e031465680cf190a1db40cd96270ad20f742eb8007016e02f40858ba707b206c40b88eb91a62071c669813307620b5cb8b96ed0a5614a40a040cfa742516c177931a818b028c00d96c329ae0a04bdc8c84817f0c7402a8c55167e175c54081a9027242cc056c7471791015602a82f504e6301a045c0a300365b0ca6b82810caa321202ac0c9167e028c00d84b119e212fc2c4876d2c4e15a48bf85d703421d5cce98fc30fe605cc304404f910a06ec41f804c808711fc01ac453006100ae05181dd00361ad41cd99352165007600e80cf0aea0b3c166829904fa09ecba940278cae0a0419d401f84aa0fdc46e887920ba623a006c08d063a3cfa005d743008e028c034800d0016039c00f81551991002e0069743008e33c400d881d014601a4005882b04c631549a2828f003e12a468c815524aa264c42e8a8114b649e49178cd3285e321200fcb3f014620aca5d9345051e0e042b484a91a3234ac92a81810fad00360238b3f2e8633c400d800b1056098c0068c5529760a3c1c085691a3234ac0c0801f02aa05bc0138a810ede0a4c75880412025007e67883dd00362074051806914b6334c5e4989d27b605ac470400d84e6002e0469743008e33c460380a3021a2cfa001c00707fe018400192a300560ba417f800b031e578a005c00300560c1c9518133000e0ffc8298f770d8609ec7db80870ede501c1a589672a862862001c01b003e04cc00383ff0552003400584af20a618cc003882b0afe500c01a929700061814599403584e604a2001c00710564a5c27a86050005002e154801b00c2001c1ff8569019a002c415808f06da022c14a83e880170f7479f908520ee3e1cb2a861f006a4904b4888f104aa45c4005817d009e216c47080bf03be009a015c01f00c218cc00383ff3132010c0c7858102420be406c802b2fa1010e9518133000e0ffc0cc401f8ffa065200bcf3f210a41dc841906120ea227c844400d832a0014020800d08ea18cc23680170086007c00d4043800e0ffc31980ad254627240218005027e0154100815f041203449a289bf0fee293a02ac007008e1f343e88203018a17bc15386ad02a5007e00381332ffa0cfc4158581258a0ff41254017800a04a2006c0170036019c02080050266))) (q (ReplayFast.packedGroup 6 0xaca2b85df128e24c499f8407019a00d44a6919d129621e45f7805f02862cd45138077337e468411381ad03d600cc2aa405f8102029c029803112fe00aca2b85df019a00d44a6919d17de2c9c027c0770bba1aac0c5403580a60302018c053018207740158081014e2fbc00180cd003628845118069187e007ca438ceb31161e644a3894d2736232c498919d18e6013c099803109061b8c083803500f61a5c036805f0b224bdc049805526b2111c6c59121057e33044848359070622fcc67406d819a01b400d405f844607140e0805f00ea563203dc053019a02040018c3f00d2001c2aa839b3082456caac9172806b033400d988b129a25e401a861f0c461bba01ac0cd00361e6403481dd006a01b602e91a0806b574c04b809b0b2100ae5f7807f00562e3402980c1006a073c04980290266049c9a78875320900d604080cd04b6029c02980c10bc625348ce811701e231ca015c0cd00a603040068053034e020405385e3129a467408b80f102262fbc001806d026600d401880a7034e178c4a388cb03ba006c61f8c730cb61964371812700f6339c99b802b1982259ca01879b064d01ee6398a2303ba046466089c511a601ec6be406d810216dc0538053034e178c4a6919d022e03c49b7806d19ca069c2f1894d233a045c11380eb129624942298805084a006cb9f87ef0a9e33a4045802b19cd022e00d85b70bba2c9a03dc733114901b6363959100da1b8c03d4043800e010c240408199da014e0298bef00ff033402ec077164d014e03f882b0036005400180cd001a28840348c3f102a01745c6965929760e04a0380e727460a3c046805319d212a47928cc119ca36ac3cd86cb06ce4c04364885d084e188c34b83010ec2061a02ec01b002a003440a8003187e03340348a2100fe100c02e86230d2e02042d885b919d6339c20a94df09d2239c0b48ce519d21b2c1b39301084e21744aa890b0ec21cac21e8447266a3302040c08d1e9d017600a800d102a033403486c919ca12e4a6f8b27128a33ac67387990b6206f402e888702b633a466087c513da0e6cb7084cd111e325c2c782cb02fe24e41918c7280ff020403f808b0132107c04f80a30eae14e2051c5270f1d027e41580d71cae586204cd5050101022e04580d7105601fc040862b27c21e72045c07f043202060468f4280ff023400d8f4f0b02014e0668069002a003467385ad0b7233ac5c694df19ca0d9c42e8003121615fc61f872b01ce014a03ec005246901c61bd803080a7111c029406fa73e25244af8881128e232c2db879b074e52cc52892670652055439883c706ad018e003801680a7124421b405181e61b2c40e825907ba238446c88df10ca243c4bc8367091e6254037863d0d321a5ca9a86630f2e258418088370ec210ca013c6cd116626144d080270de500ce34b869924a225244af8881128e24c448596032c021e642c7933f0066055c05c9267250a1c5c4c488f31236255441a955109aa10acb07404f80e203ba023c81d0d9a06fc4d082b1115500e65bf933e805b26840298099005a027a015c4d9074608dc2cf4017800a0c3200ac0b3002e1b0c00180170056005423787d3069e5ff2015c0df1895005e1a88c29104a1f543cf8d9101be4eec001869f1895005600b86c30266000ca5c8249002e1d4435682e302561a5409a80fd336a0ccc059858b0736195c0918beb0d8e0054be78c4080475db49254017802e2094614990b297211dc240823101561d442bf99b524da02cc13896090faa615c105872913320e6c070924b00c6036a00bc825002e0f5409994df000603f200bc7a30ea21f62007c08d1e81000e01580030082003c174807d000e000c020800f00720ba42f28355069e12e41a483ff0076018400b814d01661e2c08091c10ebe439c027400385d2011c0118051007a00ac34a818904720cb40b1800280a300ac023835120ea0d2c31b802305d2001c09683ff21cd011e023802b0c660ba4011829f00a205ec007405185d20522023c03d0056011c011823906860ba40118189000e0ffc0308695065a000c23997fd0972085405087e70209011e1ab803d00560ba4023805108e601fc00140518056011c174805100ff008c1964051805600f40038047000617941cd83ff0c660ba4011820f067a12e43af804fa69a034a026cf2905623f5201fcdb3006d003e007803f0056011e1a88023031100fe7ca82e91d26425403382eb03c24112007c00f0ad2008c01f400f801e15a401182e906aa3dc4023806705e20d447e240479b360aa41aa80f7047208fc1a8834b072608540b28fc4801f15a4011800f007f0624015400f82aa15a401f8569001e011c0338007009a52ec5654047801e008c02380bd33a22b5434e8050801f00ac2b4802305d209941008189016200f4007404d817a023a023c0dd0d3a0202015c0670046003434e801a8047008ca82802b1f4e00ac02382e903ee032c55940478ea200ac3ee82e9008e008c0a3821d00ce01341a181ab05e6211c277804f2ffa437c7ec9707215e4324839871b2b86415a027c02305d2011c10e804d0056051c0d5884709de0bcc3ee834300ce5ff40a1869b0f6641a439e89891322246c4778415215242847e38e4721490136026802b05d2011cb0492ab03560bcc79b847702ea39b2026c02b0fba0f2c02382e90356) (q (ReplayFast.packedGroup 6 0x11413199eb06924b3a022cb2100ee039200ec01d0089003e187800e80a30154022404f82060112025c0930089011e630804480775c34022402fa4f20112016d431008900aeb878044804b0c9402240118006004200cc6490031008600185ce803b1fac3b7812528e10066314809c802f0d845274011821e5852007c01b003e002c007808f09f6237c4bc8371023a011440d804b0bae00441408283055e1ff490d80d701da18b4254823d0052185ca1686472029004600f84fb11c2253c1b885d7000e402400896d301d2571a008c5690ade063402b400f808a006c366804b001612c4078800f004a5f7c08e82af11b248bc18a400f81e212c4366804705560ab43b5400b80160ffc07f800f0042044456f814b001e002c01080ff000604ec6018091001a2d7c4ef89e1273e01bc0288be4801f000c5e5937f00172b7c09d801f04aa003c41580910022002c00c932d11be25e4147813d002d006600f800b0742003c008805327462f92005c00f0016004600880212dcd00465af8adf0042007c0078091180e04ec12a932d0022006400e813d17fa537c0178c00803b007c00e94df30ca111c10d8c00803b237c4bc801f002e04ea00ccadf0042007c0078091180e04ec12a932d11be25e44158581128a159c254801793be278401d8bfa80230084b73808d0122003c56f8021001a011409d801f04aa4cb446c922f24b623845af826f11ae1b34415800313c2004433d80170b02159c09e804f17f5005e09d80f104aa4cb4470886513c22364917925b04de2214366805917fa192c0ac80b7005a545408b4011803e0eb407c870d049d003e010800f180604ec04884b1058d003e003801f0006008409d800f0736005c0088bcd112e00644fc88d9245e017200cc1cd27e25d4402f8546802f2b7c00b85710055005e56f800f003e03fc029839b04aa04ec40e84bf0bc6005c4a381cd2ea248bc9f8806305a2016c00c8212802f0084007820d003e2b7c1cd800704aa04ec40e84bf0bc602544a3922f002e0afc92d801d0089017ebd28019803264da007c0ff001e56240fe87c9000e00840b08066801f000c56f800f15f6640c046803317e5003e56f83d32b2606a4007405d802e016e15f82cb24b60112010c01524da0084c81405380062f2a028d399076a060c022403f811a2cec02d810d180500c60038067007a15f4019803f00625ff41348f431e523d5406a8fe68063150401e8637069601f48f180311f6e1cd2013c4b13116253c013404f80a24c62024c36d050a23044fc403b80a200ea022c049008a09cc5e8404585520114024404b84b6095c0474045943e0112024c0031841011603c801f17a22c1c046810c80771b2c8d74039958e059408681e8805f4e9447088d7110a0eb42dc879902ba22ec285940c802706a44114001aa0a1d5c00998d70002000c01c803a8003000401c801331ae001417f82fb0fba08540d28f5f08162b52000c0e90002018400b802f04e60d0c1e38cb680035414000800708de2512000c0030026646401c80451fb200047e987b7052e3152022c04501d25414009802f0072635c0258001034a1c0c78e8f4d1eaa0d0cc2c80488097000c0cf8af48093000c05d8b01029e1edc73f906c805f00e400998d721023cfc7e181a1005e000c57a402f8072004cc6b90811e7e3f0c0d0808f005e0014574846f21123f0c00090831f0e40e4c3b8eeb0111004e00995050b02001c0248785007209cc1dd815106ae0e3400b4013b1ae534431595050026118c02580a101061604024802104e6047a009c01300934654024846f01f60aca024d5050b02000c08781328077069457a4039807218ac24d8bed25c220ac2b3821f2cca08bc024823131ae05b4027803b205e01ac15b809c809f2fb43159665046208b4024819308c611c405a86a102da126c970882b0ace087c237965909ee58349f0801513721e7416e82db05aa38d41a085d507b651d4712403ba8fe2fb201ac10f2d8100ce01c8035006500e6003834f06aa1f7401c40338afe00ca01ac785009e001c00a803b065a0ffc139857f0b0200d2027c0530f0a00840274053802a1e14027c34f00733d7c006403597da03b494985f504d23d547a18f3f1e9606741ac848906923cf2019c355000616042b4882b07fe00540aa84f5014a006c0068185102a00cc13985cf05c100ce01b808722ea09aa015c02b0ad21f24c81402b8ad2175c00185d1011a59dc134802b1e7d00c60038071090100ae0ce8a4b287a0d2428c401f8056007cbea8080805700c4066802b00a62fbc046805d290e3d3a018c01f0ad2014c3ab85c50eda5234b5587f302361e2200fc01f005749b40018c3e803f017c00d80cd006a02040538053006225fc01594570bbe25348ce894712622fbc9cd801f006610940278b8d18e600e4672404f81e666fc5934033806202040159457019a00cc5f78b27011a01dc7b4403397de0204029803112fe0334053802b28ae177c4a3890b2c1e00d49cd8033009e46c4672943118e5013e5f7808100a600c44bf80cd014e00aca2b85df128e242cb07801f006a4e6c4988ce5171a31cc2c784cd310650c200fc01f010100ce06680350102029c029803112fe00aca2b85df129a46745f78033173234040278b30806700cc02fc02b19d500ce0188b8d0102029c029803112fe) (ReplayFast.packedGroup 5 0xc1ff80008007000c00680010006487c118993506a220b4002878f0f1a52140748015000e0092002c569000e002c000993506a20ecc41698bb000a00a2003c0030032005c003800f002201cc004400b81d2012a000c0010016006c00f800300263cfc1b88008803700040464005800a013a00cc0050269005e002810e802b001497a4013800a059a008c00513e1003e00289ee801b00140424009800a2bd2003c00518a100060028009000e195c00181350002420401e82b71e7e021461f806915ea5f7caca801311be31240208979005a414c5044001800a001c0048003000200342e782b7069610a2006c0051056000ca4299d31756173a000c0050012001c00086570006004400789d7001900460028029000600ec2e7400d800a043c12381350d9a003cb3b92f52c4a530407a96ab156a408c7df871c800f00340048785000200140198003000e5f442c08c4a801b0014006858100121e14019800100060adc2e78005000602a4c18400d800a00242b486570006003c00692b70095003e002810f048e04d4366973f18a10026004878f000a000c01e8b4a80130014008833b001200bc1408003026a08840074011800a15a4001810f2d820014004802f00410026002833b0502000c09a86cd001230fc0428af5246245c2004c005000600cc008801503aa005ca8283510696173c625991f046e0024a0f87e32fd9005e002800309ea173a008c005000600443ab8583329a173a008c029015e00cc2b49181006e00441cd8357002e33e4409801900364dec011401b800a000c09a8d1f004e042200cc0050fc5005e0028033067600a4bd5801107360d5c13b8003021e04cc8d885cf0262005a008c0050ad20042007cc3f010a2bd4615804918990036015801c800f00140018569006900160078355001e00143c282730032000450f8757069609ac2148fb72b750016139800b000a00f40078751001a287c1a8801f00ca49a40d283a12c0e0b645904005807a09cc005803904e600f40078db3001600c40028751001a287c3ab8351003e09ac03283ad0036146c00382ff008a3d3a01cc04d1f8500c685598031e85006e0078751001a006c13980670d32287c00f8005007a0ba4cb688f110b6147c086837101863e1a007c031006609cc50f801f0f1e035c13e80e91cae52fc007403184e6287c01c950504d65f44bf9924b1f6e02a407484f50062160a01cc27d04e6287c00f803901ae03a472b86a3001f00fc007804a80730014139808d143e007c936990f006e001c01f800f0f92010c02380510c1200e417d9096808b002c1d683a104be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39219 : (runProg 6 (evenMask 217) (s39219,get4 s39219 0) p39219).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h82 h88 h90 h92 h100 h102 h110 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s39219 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3254 127),Z7164,(R u1 Z3 1)⟩,⟨Z703,Z4340,Z703,Z703⟩,⟨Z1659,(R (R Z5272 u36 36) u100 100),Z1659,Z1659⟩,⟨(R u49 Z2524 49),Z6144,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z166 u36 36),Z3452,(R (R (R Z7507 u24 24) u88 88) u92 92),(R Z166 u36 36)⟩,⟨Z917,Z4773,Z917,Z917⟩,⟨(R (R u102 Z1976 102) u110 110),(R (R Z5469 u36 36) u100 100),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u113 Z2727 113),Z6416,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3663,(R (R Z7639 u92 92) u110 110),(R u79 Z341 79)⟩,⟨Z1111,(R Z4951 u76 76),Z1111,Z1111⟩,⟨Z2141,Z5737,Z2141,Z2141⟩,⟨Z2899,(R Z6659 u110 110),Z2899,Z2899⟩⟩,⟨⟨(R u15 Z519 15),Z3829,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1471,Z5127,Z1471,Z1471⟩,⟨(R u124 Z2280 124),Z5970,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 Z3108 124),Z6933,(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u127 (R u124 Z3291 124) 127),(R Z7334 u92 92),(R u65 Z27 65)⟩,⟨(R u15 Z731 15),(R (R Z4513 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1756 102),(R (R Z5317 u36 36) u100 100),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2546 49),Z6272,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3521,(R (R Z7523 u24 24) u88 88),(R u1 Z212 1)⟩,⟨(R Z965 u81 81),(R (R Z4861 u36 36) u100 100),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2025,Z5607,Z2025,Z2025⟩,⟨(R Z2776 u38 38),Z6503,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z390,Z3703,(R Z7687 u92 92),Z390⟩,⟨(R Z1177 u88 88),(R (R (R Z4992 u36 36) u76 76) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2164,(R (R Z5771 u36 36) u100 100),Z2164,Z2164⟩,⟨(R u113 Z2946 113),Z6721,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z580,Z3875,Z580,Z580⟩,⟨Z1504,(R (R Z5152 u36 36) u100 100),Z1504,Z1504⟩,⟨(R Z2344 u110 110),Z6000,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3152 127),(R Z6976 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3325,(R (R Z7404 u24 24) u88 88),(R u65 Z66 65)⟩,⟨(R u79 Z753 79),Z4628,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1814 u100 100),Z5366,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2610 49),(R (R Z6358 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3572,(R (R Z7541 u24 24) u88 88),(R Z270 u38 38)⟩,⟨Z1025,(R Z4905 u76 76),Z1025,Z1025⟩,⟨Z2066,(R (R Z5653 u36 36) u100 100),Z2066,Z2066⟩,⟨(R u102 Z2798 102),Z6548,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u65 Z434 65),Z3747,(R Z7719 u110 110),(R u65 Z434 65)⟩,⟨(R Z1287 u81 81),(R Z5032 u76 76),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2189,Z5823,Z2189,Z2189⟩,⟨(R u124 Z2992 124),(R (R Z6795 u24 24) u88 88),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u15 Z631 15),Z4040,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1534,Z5189,Z1534,Z1534⟩,⟨(R Z2373 u38 38),(R (R Z6046 u24 24) u88 88),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3199,(R (R Z7082 u24 24) u88 88),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3394,(R (R (R Z7489 u24 24) u88 88) u92 92),(R u65 Z126 65)⟩,⟨(R u79 Z787 79),(R Z4735 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1923,Z5400,Z1923,Z1923⟩,⟨(R Z2670 u36 36),(R (R Z6382 u24 24) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨Z290,Z3618,(R (R (R Z7557 u24 24) u88 88) u110 110),Z290⟩,⟨(R Z1071 u81 81),(R Z4929 u76 76),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2116,Z5704,Z2116,Z2116⟩,⟨(R u127 Z2850 127),Z6607,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z482 u26 26),Z3793,Z7768,(R Z482 u26 26)⟩,⟨Z1382,Z5066,Z1382,Z1382⟩,⟨Z2237,Z5853,Z2237,Z2237⟩,⟨(R u63 Z3030 63),(R Z6835 u110 110),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z677,(R (R Z4215 u36 36) u100 100),Z677,Z677⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5246,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2478,Z6095,Z2478,Z2478⟩,⟨(R u63 Z3232 63),(R Z7113 u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3258 127),(R (R (R Z7308 u24 24) u88 88) u92 92),(R u1 Z7 1)⟩,⟨Z711,Z4356,Z711,Z711⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5288,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2528 113),Z6152,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3460,(R (R (R Z7511 u24 24) u88 88) u92 92),(R Z188 u76 76)⟩,⟨Z940,Z4783,Z940,Z940⟩,⟨Z1989,Z5493,Z1989,Z1989⟩,⟨(R u113 Z2738 113),Z6448,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z353,Z3670,(R Z7646 u92 92),Z353⟩,⟨(R u82 Z1121 82),(R Z4962 u76 76),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2145,Z5747,Z2145,Z2145⟩,⟨(R Z2908 u88 88),(R Z6675 u110 110),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u79 Z551 79),Z3842,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1482,Z5135,Z1482,Z1482⟩,⟨Z2303,(R (R Z5975 u24 24) u88 88),Z2303,Z2303⟩,⟨(R u124 Z3118 124),(R (R Z6948 u24 24) u88 88),(R u124 Z3118 124),(R u124 Z3118 124)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R u127 (R u124 Z3295 124) 127),Z7350,(R (R u65 Z34 65) u81 81)⟩,⟨(R u15 Z738 15),(R (R Z4560 u36 36) u100 100),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1783,Z5341,Z1783,Z1783⟩,⟨(R u113 Z2569 113),(R (R Z6295 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3531,(R (R (R Z7527 u24 24) u88 88) u110 110),(R u65 Z226 65)⟩,⟨Z970,(R (R Z4865 u36 36) u100 100),Z970,Z970⟩,⟨Z2030,(R (R Z5613 u36 36) u100 100),Z2030,Z2030⟩,⟨(R u102 Z2782 102),(R Z6519 u110 110),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R Z400 u88 88),Z3725,Z7700,(R Z400 u88 88)⟩,⟨Z1235,(R Z5004 u76 76),Z1235,Z1235⟩,⟨Z2171,(R (R Z5776 u36 36) u100 100),Z2171,Z2171⟩,⟨(R u113 Z2955 113),(R (R Z6734 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z585,Z3881,Z585,Z585⟩,⟨Z1514,Z5165,Z1514,Z1514⟩,⟨Z2351,Z6011,Z2351,Z2351⟩,⟨(R u127 Z3163 127),Z6985,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3351,(R (R Z7408 u24 24) u88 88),(R u65 Z70 65)⟩,⟨Z758,Z4648,Z758,Z758⟩,⟨(R Z1892 u38 38),(R (R Z5374 u36 36) u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2624 113),(R (R Z6366 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z275,Z3586,(R (R Z7545 u24 24) u88 88),Z275⟩,⟨Z1048,(R Z4910 u76 76),Z1048,Z1048⟩,⟨Z2076,Z5660,Z2076,Z2076⟩,⟨(R u63 Z2811 63),Z6559,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z446 65),Z3759,(R Z7727 u110 110),(R u65 Z446 65)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z5041 u76 76),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2204,Z5831,Z2204,Z2204⟩,⟨(R u90 Z2998 90),(R (R Z6799 u24 24) u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4152 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u90 Z1538 90),Z5197,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6059,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3203,(R (R Z7086 u24 24) u88 88),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3412,(R (R Z7495 u24 24) u88 88),(R u65 Z130 65)⟩,⟨(R u79 Z794 79),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1956 102),Z5411,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u124 Z2678 124),(R (R (R Z6388 u24 24) u88 88) u110 110),(R u124 Z2678 124),(R u124 Z2678 124)⟩⟩,⟨⟨Z294,Z3633,(R (R (R Z7561 u24 24) u88 88) u110 110),Z294⟩,⟨Z1076,(R Z4934 u76 76),Z1076,Z1076⟩,⟨Z2125,(R (R Z5711 u36 36) u100 100),Z2125,Z2125⟩,⟨Z2871,Z6623,Z2871,Z2871⟩⟩,⟨⟨(R u90 Z491 90),Z3799,Z7825,(R u90 Z491 90)⟩,⟨(R Z1392 u92 92),Z5083,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2242,Z5859,Z2242,Z2242⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z6852 u110 110),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨Z683,Z4227,Z683,Z683⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5254,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2501 u110 110),(R (R Z6114 u24 24) u88 88),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨(R u63 Z3237 63),Z7121,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u127 Z3263 127),(R (R Z7313 u24 24) u88 88),(R u1 Z15 1)⟩,⟨(R Z720 u110 110),(R (R Z4432 u36 36) u100 100),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5297,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2534 113),Z6163,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3498,(R (R Z7515 u24 24) u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨Z950,(R (R Z4803 u36 36) u100 100),Z950,Z950⟩,⟨Z2004,Z5587,Z2004,Z2004⟩,⟨(R u113 Z2745 113),(R Z6468 u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z374 u24 24),Z3689,(R (R Z7669 u92 92) u110 110),(R Z374 u24 24)⟩,⟨(R Z1151 u24 24),(R (R (R Z4981 u36 36) u76 76) u100 100),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2149,(R (R Z5762 u36 36) u100 100),Z2149,Z2149⟩,⟨Z2912,(R Z6695 u110 110),Z2912,Z2912⟩⟩,⟨⟨(R Z562 u76 76),Z3848,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1494,Z5141,Z1494,Z1494⟩,⟨Z2319,Z5988,Z2319,Z2319⟩,⟨(R u124 (R Z3122 u92 92) 124),(R (R Z6952 u24 24) u88 88),(R u124 (R Z3122 u92 92) 124),(R u124 (R Z3122 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3299 127),Z7378,(R u1 Z39 1)⟩,⟨(R u79 Z744 79),(R (R Z4568 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1788 u36 36),Z5348,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2573 113),Z6326,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3540,(R (R Z7532 u24 24) u88 88),(R u65 Z238 65)⟩,⟨Z990,Z4884,Z990,Z990⟩,⟨Z2050,Z5634,Z2050,Z2050⟩,⟨(R u102 Z2789 102),Z6534,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R Z404 u88 88),Z3733,Z7709,(R Z404 u88 88)⟩,⟨(R u90 Z1262 90),(R Z5011 u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2178,(R (R Z5782 u36 36) u100 100),Z2178,Z2178⟩,⟨Z2965,Z6746,Z2965,Z2965⟩⟩,⟨⟨Z589,Z3980,Z589,Z589⟩,⟨(R Z1525 u26 26),Z5173,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨Z2358,Z6023,Z2358,Z2358⟩,⟨Z3175,(R Z7018 u110 110),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3359,(R Z7423 u92 92),(R u1 Z90 1)⟩,⟨(R u15 Z762 15),Z4680,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1897,(R (R Z5378 u36 36) u100 100),Z1897,Z1897⟩,⟨(R u113 Z2635 113),(R (R Z6371 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3595,(R (R Z7549 u24 24) u88 88),(R u102 Z282 102)⟩,⟨Z1057,(R Z4917 u76 76),Z1057,Z1057⟩,⟨Z2104,(R (R Z5669 u36 36) u100 100),Z2104,Z2104⟩,⟨(R u63 Z2826 63),Z6574,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z452 65),Z3763,Z7731,(R u65 Z452 65)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R Z5050 u76 76),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨Z2217,Z5839,Z2217,Z2217⟩,⟨(R u124 (R u90 Z3004 90) 124),(R (R Z6803 u24 24) u88 88),(R u124 (R u90 Z3004 90) 124),(R u124 (R u90 Z3004 90) 124)⟩⟩,⟨⟨(R u79 Z656 79),Z4176,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1542,(R (R Z5212 u36 36) u100 100),Z1542,Z1542⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6071,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3218,(R (R Z7090 u24 24) u88 88),Z3218,Z3218⟩⟩⟩,⟨⟨⟨Z147,Z3418,(R (R Z7499 u24 24) u88 88),Z147⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4750 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1963 102),Z5443,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u124 Z2688 124),(R (R Z6393 u24 24) u88 88),(R u124 Z2688 124),(R u124 Z2688 124)⟩⟩,⟨⟨(R u15 Z308 15),Z3641,(R (R Z7565 u24 24) u88 88),(R u15 Z308 15)⟩,⟨Z1096,(R Z4940 u76 76),Z1096,Z1096⟩,⟨Z2133,(R (R Z5716 u36 36) u100 100),Z2133,Z2133⟩,⟨(R Z2883 u24 24),Z6632,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z503,Z3813,Z7835,Z503⟩,⟨Z1411,Z5091,Z1411,Z1411⟩,⟨Z2255,Z5870,Z2255,Z2255⟩,⟨(R u127 Z3056 127),(R (R Z6887 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z691,(R (R Z4275 u36 36) u100 100),Z691,Z691⟩,⟨(R Z1628 u24 24),Z5260,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2505,Z6127,Z2505,Z2505⟩,⟨(R u63 Z3244 63),Z7132,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3268 63),(R (R Z7317 u24 24) u88 88),(R u65 Z21 65)⟩,⟨(R u15 Z726 15),(R (R Z4476 u36 36) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5307,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2541,(R (R Z6240 u24 24) u88 88),Z2541,Z2541⟩⟩,⟨⟨(R u1 Z200 1),Z3505,(R (R Z7519 u24 24) u88 88),(R u1 Z200 1)⟩,⟨Z960,(R (R Z4849 u36 36) u100 100),Z960,Z960⟩,⟨Z2015,Z5600,Z2015,Z2015⟩,⟨Z2764,(R Z6492 u92 92),Z2764,Z2764⟩⟩,⟨⟨(R Z379 u24 24),Z3694,(R Z7679 u92 92),(R Z379 u24 24)⟩,⟨Z1167,(R Z4987 u76 76),Z1167,Z1167⟩,⟨Z2153,(R (R Z5767 u36 36) u100 100),Z2153,Z2153⟩,⟨(R u49 Z2921 49),Z6712,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z573,Z3866,Z573,Z573⟩,⟨Z1499,Z5147,Z1499,Z1499⟩,⟨Z2340,Z5994,Z2340,Z2340⟩,⟨(R u63 Z3127 63),(R (R Z6956 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3319,(R (R (R Z7399 u24 24) u88 88) u92 92),(R u65 Z62 65)⟩,⟨(R u79 Z748 79),(R (R Z4579 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1809,Z5359,Z1809,Z1809⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R Z6350 u24 24) u88 88),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩⟩,⟨⟨Z249,Z3557,(R (R Z7536 u24 24) u88 88),Z249⟩,⟨Z1006,Z4890,Z1006,Z1006⟩,⟨(R u102 Z2058 102),Z5644,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2794,Z6542,Z2794,Z2794⟩⟩,⟨⟨(R u1 Z414 1),Z3741,Z7715,(R u1 Z414 1)⟩,⟨(R u90 Z1268 90),(R (R (R Z5016 u36 36) u76 76) u100 100),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2185 u110 110),Z5818,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R (R Z2988 u26 26) u60 60),(R (R Z6779 u24 24) u88 88),(R (R Z2988 u26 26) u60 60),(R (R Z2988 u26 26) u60 60)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4012 u36 36) u100 100),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1530,Z5183,Z1530,Z1530⟩,⟨Z2367,Z6032,Z2367,Z2367⟩,⟨Z3195,Z7063,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3378,Z7455,(R u65 Z115 65)⟩,⟨(R u15 Z766 15),Z4720,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1905 102),Z5393,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2654,(R (R Z6376 u24 24) u88 88),Z2654,Z2654⟩⟩,⟨⟨(R u102 Z286 102),Z3614,(R (R (R Z7553 u24 24) u88 88) u110 110),(R u102 Z286 102)⟩,⟨Z1064,(R Z4924 u76 76),Z1064,Z1064⟩,⟨Z2110,Z5689,Z2110,Z2110⟩,⟨(R u127 Z2841 127),Z6595,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z470,Z3769,(R Z7763 u110 110),Z470⟩,⟨Z1341,Z5060,Z1341,Z1341⟩,⟨Z2224,Z5844,Z2224,Z2224⟩,⟨Z3008,(R Z6819 u92 92),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z660 79),Z4196,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1546,Z5239,Z1546,Z1546⟩,⟨Z2465,Z6080,Z2465,Z2465⟩,⟨(R Z3226 u110 110),(R (R Z7094 u24 24) u88 88),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩⟩,⟨⟨⟨Z162,Z3434,(R (R (R Z7503 u24 24) u88 88) u92 92),Z162⟩,⟨(R u90 (R u82 Z905 82) 90),Z4761,(R u90 (R u82 Z905 82) 90),(R u90 (R u82 Z905 82) 90)⟩,⟨(R (R u102 Z1972 102) u110 110),(R (R Z5465 u36 36) u100 100),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u49 Z2706 49),(R (R Z6399 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3647,Z7613,(R u79 Z331 79)⟩,⟨(R (R Z1102 u18 18) u24 24),(R Z4945 u76 76),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2137,Z5732,Z2137,Z2137⟩,⟨Z2888,Z6648,Z2888,Z2888⟩⟩,⟨⟨Z512,Z3823,Z7852,Z512⟩,⟨Z1447,Z5115,Z1447,Z1447⟩,⟨(R (R Z2268 u36 36) u60 60),Z5956,(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,⟨(R u127 Z3063 127),Z6917,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z695,Z4300,Z695,Z695⟩,⟨(R (R Z1653 u88 88) u92 92),Z5267,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u49 Z2513 49),Z6136,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u127 Z3250 127),(R Z7154 u110 110),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3255 127),Z7165,(R u1 Z4 1)⟩,⟨Z705,Z4344,Z705,Z705⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5273 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2525 113),Z6147,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R Z167 u36 36),Z3454,(R (R (R (R Z7508 u24 24) u88 88) u92 92) u110 110),(R Z167 u36 36)⟩,⟨Z922,(R (R Z4774 u36 36) u100 100),Z922,Z922⟩,⟨Z1977,(R (R Z5470 u36 36) u100 100),Z1977,Z1977⟩,⟨(R u113 Z2731 113),Z6428,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3665,(R Z7640 u92 92),(R u79 Z343 79)⟩,⟨Z1112,(R Z4953 u76 76),Z1112,Z1112⟩,⟨Z2142,Z5739,Z2142,Z2142⟩,⟨Z2902,Z6667,Z2902,Z2902⟩⟩,⟨⟨(R u15 Z524 15),Z3830,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1473,(R (R Z5128 u36 36) u100 100),Z1473,Z1473⟩,⟨(R (R Z2290 u76 76) u100 100),Z5972,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u124 Z3109 124),(R Z6934 u92 92),(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u127 Z3292 127),(R Z7338 u92 92),(R u65 Z28 65)⟩,⟨(R u15 Z732 15),(R (R Z4515 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1762 u100 100),Z5320,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2547 49),Z6287,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3524,(R (R Z7524 u24 24) u88 88),(R u1 Z213 1)⟩,⟨(R Z966 u81 81),(R (R Z4862 u36 36) u100 100),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2027,(R (R Z5609 u36 36) u100 100),Z2027,Z2027⟩,⟨(R Z2777 u38 38),Z6504,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z392,Z3706,(R Z7693 u110 110),Z392⟩,⟨(R Z1179 u88 88),(R Z4998 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2165,(R (R Z5773 u36 36) u100 100),Z2165,Z2165⟩,⟨(R u113 Z2947 113),Z6726,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z581,Z3877,Z581,Z581⟩,⟨Z1508,(R (R Z5153 u36 36) u100 100),Z1508,Z1508⟩,⟨(R Z2345 u110 110),Z6002,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3153 127),(R Z6977 u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3326,(R (R Z7405 u24 24) u88 88),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u79 Z754 79),Z4632,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1815 u100 100),Z5369,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2621 113),(R (R Z6362 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3575,(R (R (R Z7542 u24 24) u88 88) u110 110),(R Z271 u38 38)⟩,⟨Z1026,(R Z4906 u76 76),Z1026,Z1026⟩,⟨(R u102 Z2070 102),Z5655,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u102 Z2799 102),Z6551,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u65 Z437 65),Z3749,Z7720,(R u65 Z437 65)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R Z5037 u76 76),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2191,Z5824,Z2191,Z2191⟩,⟨(R u124 Z2994 124),(R (R Z6796 u24 24) u88 88),(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨(R u15 Z632 15),Z4048,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1535,Z5191,Z1535,Z1535⟩,⟨(R Z2374 u38 38),(R (R Z6047 u24 24) u88 88),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3200,(R (R (R Z7083 u24 24) u88 88) u92 92),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3395,(R (R Z7490 u24 24) u88 88),(R u65 Z127 65)⟩,⟨(R u79 Z788 79),(R Z4736 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1951 102),Z5402,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R (R Z2671 u36 36) u60 60),(R (R Z6383 u24 24) u88 88),(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩⟩,⟨⟨(R u102 Z291 102),Z3619,(R (R Z7558 u24 24) u88 88),(R u102 Z291 102)⟩,⟨(R Z1072 u81 81),(R Z4930 u76 76),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2119,Z5706,Z2119,Z2119⟩,⟨(R u127 Z2852 127),Z6611,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z483 u26 26),Z3794,Z7777,(R Z483 u26 26)⟩,⟨(R Z1388 u92 92),Z5072,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2238,Z5854,Z2238,Z2238⟩,⟨(R u63 Z3031 63),Z6837,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z678,(R (R Z4216 u36 36) u100 100),Z678,Z678⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5247,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2479,Z6107,Z2479,Z2479⟩,⟨(R u63 Z3233 63),(R (R Z7114 u92 92) u110 110),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3259 127),(R (R Z7309 u24 24) u88 88),(R u1 Z8 1)⟩,⟨Z714,Z4360,Z714,Z714⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5292,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2530 113),(R Z6155 u110 110),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3464,(R (R Z7512 u24 24) u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨Z941,(R (R Z4789 u36 36) u100 100),Z941,Z941⟩,⟨Z1990,Z5495,Z1990,Z1990⟩,⟨(R u113 Z2739 113),(R Z6456 u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z354,Z3680,(R Z7647 u92 92),Z354⟩,⟨Z1122,(R Z4965 u76 76),Z1122,Z1122⟩,⟨Z2146,Z5749,Z2146,Z2146⟩,⟨(R Z2909 u88 88),Z6679,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u79 Z555 79),Z3843,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1490,Z5137,Z1490,Z1490⟩,⟨Z2304,Z5978,Z2304,Z2304⟩,⟨(R u124 (R Z3119 u92 92) 124),(R (R Z6949 u24 24) u88 88),(R u124 (R Z3119 u92 92) 124),(R u124 (R Z3119 u92 92) 124)⟩⟩⟩,⟨⟨⟨Z35,(R u127 (R u124 Z3296 124) 127),Z7351,Z35⟩,⟨(R u15 Z741 15),(R (R Z4561 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1785,(R (R Z5342 u36 36) u100 100),Z1785,Z1785⟩,⟨(R u113 Z2570 113),(R Z6302 u92 92),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3536,(R (R Z7528 u24 24) u88 88),(R u65 Z227 65)⟩,⟨Z978,(R (R Z4867 u36 36) u100 100),Z978,Z978⟩,⟨Z2038,(R (R Z5614 u36 36) u100 100),Z2038,Z2038⟩,⟨Z2783,Z6522,Z2783,Z2783⟩⟩,⟨⟨Z401,Z3726,(R Z7701 u110 110),Z401⟩,⟨Z1248,(R Z5006 u76 76),Z1248,Z1248⟩,⟨Z2172,(R (R Z5778 u36 36) u100 100),Z2172,Z2172⟩,⟨(R u113 Z2956 113),Z6737,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z586,Z3885,Z586,Z586⟩,⟨Z1515,Z5167,Z1515,Z1515⟩,⟨Z2352,(R Z6013 u110 110),Z2352,Z2352⟩,⟨(R u127 Z3164 127),(R Z6988 u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3352,(R (R Z7409 u24 24) u88 88),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u15 Z759 15),Z4652,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1893 u38 38),(R (R Z5375 u36 36) u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2632 113),(R (R Z6367 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z276,Z3589,(R (R Z7546 u24 24) u88 88),Z276⟩,⟨Z1051,(R (R (R Z4911 u36 36) u76 76) u100 100),Z1051,Z1051⟩,⟨(R Z2081 u100 100),Z5662,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u63 Z2814 63),Z6563,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z447 65),Z3760,(R Z7728 u110 110),(R u65 Z447 65)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R Z5044 u76 76),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2211,Z5832,Z2211,Z2211⟩,⟨(R u90 Z3001 90),(R (R Z6800 u24 24) u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z646 79),Z4160,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u90 Z1539 90),(R (R Z5198 u36 36) u100 100),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6063,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3208,(R (R Z7087 u24 24) u88 88),Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z139,Z3413,(R (R Z7496 u24 24) u88 88),Z139⟩,⟨(R Z810 u76 76),(R Z4744 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u102 Z1957 102),Z5412,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2680,(R (R Z6390 u24 24) u88 88),Z2680,Z2680⟩⟩,⟨⟨Z300,Z3635,(R (R (R Z7562 u24 24) u88 88) u110 110),Z300⟩,⟨Z1084,(R Z4936 u76 76),Z1084,Z1084⟩,⟨Z2128,(R (R Z5712 u36 36) u100 100),Z2128,Z2128⟩,⟨Z2880,Z6624,Z2880,Z2880⟩⟩,⟨⟨Z492,Z3800,Z7826,Z492⟩,⟨Z1399,Z5084,Z1399,Z1399⟩,⟨Z2243,Z5863,Z2243,Z2243⟩,⟨(R u127 (R u124 Z3049 124) 127),Z6873,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨Z688,Z4256,Z688,Z688⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5255,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2502 u110 110),(R (R Z6115 u24 24) u88 88),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨(R u63 Z3238 63),Z7123,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3264,(R (R Z7314 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R Z721 u110 110),Z4440,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1712,Z5299,Z1712,Z1712⟩,⟨(R u113 Z2535 113),Z6164,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3500,(R (R Z7516 u24 24) u88 88),(R (R Z193 u76 76) u100 100)⟩,⟨Z951,(R (R Z4828 u36 36) u100 100),Z951,Z951⟩,⟨Z2006,(R (R Z5588 u36 36) u100 100),Z2006,Z2006⟩,⟨Z2750,(R Z6472 u92 92),Z2750,Z2750⟩⟩,⟨⟨(R Z376 u24 24),Z3690,(R (R Z7674 u92 92) u110 110),(R Z376 u24 24)⟩,⟨(R Z1153 u24 24),(R Z4983 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2150,(R (R Z5763 u36 36) u100 100),Z2150,Z2150⟩,⟨(R u49 Z2914 49),Z6702,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z567,Z3849,Z567,Z567⟩,⟨Z1495,Z5143,Z1495,Z1495⟩,⟨Z2321,Z5990,Z2321,Z2321⟩,⟨(R u124 (R Z3123 u92 92) 124),(R (R Z6953 u24 24) u88 88),(R u124 (R Z3123 u92 92) 124),(R u124 (R Z3123 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3300 127),Z7387,(R u1 Z40 1)⟩,⟨(R u79 Z745 79),(R (R Z4572 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1789 u36 36),Z5352,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z6335 u110 110),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3542,(R (R Z7533 u24 24) u88 88),(R u65 Z239 65)⟩,⟨(R Z995 u24 24),Z4885,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R (R Z2051 u36 36) u38 38),Z5635,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u102 Z2791 102),Z6535,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R Z405 u88 88),Z3735,Z7712,(R Z405 u88 88)⟩,⟨(R u90 Z1264 90),(R (R (R Z5013 u36 36) u76 76) u100 100),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2182,(R (R Z5783 u36 36) u100 100),Z2182,Z2182⟩,⟨Z2971,Z6747,Z2971,Z2971⟩⟩,⟨⟨Z590,Z3992,Z590,Z590⟩,⟨(R u90 Z1527 90),Z5174,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2360,Z6024,Z2360,Z2360⟩,⟨Z3177,(R (R Z7054 u24 24) u88 88),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3372,(R Z7429 u92 92),(R u1 Z91 1)⟩,⟨(R u15 Z763 15),Z4696,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1899 102),(R (R Z5379 u36 36) u100 100),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2636 113),(R (R Z6373 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3596,(R (R Z7550 u24 24) u88 88),(R u102 Z283 102)⟩,⟨Z1058,(R Z4918 u76 76),Z1058,Z1058⟩,⟨Z2105,(R (R Z5671 u36 36) u100 100),Z2105,Z2105⟩,⟨(R u127 Z2834 127),Z6580,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z455,Z3764,Z7754,Z455⟩,⟨(R u90 Z1333 90),(R Z5051 u76 76),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2218,Z5840,Z2218,Z2218⟩,⟨(R u124 Z3005 124),(R (R Z6804 u24 24) u88 88),(R u124 Z3005 124),(R u124 Z3005 124)⟩⟩,⟨⟨(R u79 Z657 79),Z4188,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u90 Z1543 90),Z5235,(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6075,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3221,(R (R (R Z7091 u24 24) u88 88) u110 110),Z3221,Z3221⟩⟩⟩,⟨⟨⟨Z152,Z3420,(R (R Z7500 u24 24) u88 88),Z152⟩,⟨(R u90 (R u82 Z901 82) 90),Z4756,(R u90 (R u82 Z901 82) 90),(R u90 (R u82 Z901 82) 90)⟩,⟨(R u102 Z1966 102),(R (R Z5454 u36 36) u100 100),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u124 Z2691 124),(R (R Z6394 u24 24) u88 88),(R u124 Z2691 124),(R u124 Z2691 124)⟩⟩,⟨⟨(R u15 Z309 15),Z3642,(R (R Z7566 u24 24) u88 88),(R u15 Z309 15)⟩,⟨(R (R Z1097 u18 18) u24 24),(R Z4941 u76 76),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z2134,Z5728,Z2134,Z2134⟩,⟨(R Z2884 u24 24),Z6635,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u90 Z504 90),Z3814,(R Z7844 u110 110),(R u90 Z504 90)⟩,⟨(R (R Z1416 u26 26) u60 60),Z5094,(R (R Z1416 u26 26) u60 60),(R (R Z1416 u26 26) u60 60)⟩,⟨(R (R Z2263 u36 36) u60 60),(R (R Z5899 u24 24) u88 88),(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨(R u127 Z3057 127),(R Z6889 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z692,(R (R Z4276 u36 36) u100 100),Z692,Z692⟩,⟨Z1629,Z5261,Z1629,Z1629⟩,⟨(R u49 Z2509 49),Z6131,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3247 63),(R Z7133 u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 Z3272 63),(R (R Z7318 u24 24) u88 88),(R u65 Z23 65)⟩,⟨(R u15 Z727 15),Z4484,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1736 u36 36),Z5309,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2542 49),Z6252,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3506,(R (R Z7520 u24 24) u88 88),(R u1 Z201 1)⟩,⟨Z961,Z4852,Z961,Z961⟩,⟨Z2016,Z5601,Z2016,Z2016⟩,⟨Z2766,Z6495,Z2766,Z2766⟩⟩,⟨⟨Z380,Z3697,(R (R Z7682 u92 92) u110 110),Z380⟩,⟨Z1168,(R Z4988 u76 76),Z1168,Z1168⟩,⟨Z2154,(R (R Z5768 u36 36) u100 100),Z2154,Z2154⟩,⟨(R u49 Z2932 49),Z6713,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z574,Z3868,Z574,Z574⟩,⟨Z1500,(R (R Z5149 u36 36) u100 100),Z1500,Z1500⟩,⟨Z2341,Z5996,Z2341,Z2341⟩,⟨(R u63 Z3128 63),(R (R Z6957 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3320,(R (R Z7400 u24 24) u88 88),(R u65 Z63 65)⟩,⟨(R u79 Z749 79),(R (R Z4580 u36 36) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1810,Z5360,Z1810,Z1810⟩,⟨Z2594,(R (R (R Z6354 u24 24) u88 88) u92 92),Z2594,Z2594⟩⟩,⟨⟨Z258,Z3559,(R (R Z7537 u24 24) u88 88),Z258⟩,⟨(R u82 Z1012 82),Z4894,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u102 Z2059 102),Z5646,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u102 Z2795 102),Z6543,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u1 Z415 1),Z3742,Z7716,(R u1 Z415 1)⟩,⟨(R u90 Z1271 90),(R (R (R Z5017 u36 36) u76 76) u100 100),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2186,Z5819,Z2186,Z2186⟩,⟨(R (R Z2989 u26 26) u60 60),(R Z6781 u92 92),(R (R Z2989 u26 26) u60 60),(R (R Z2989 u26 26) u60 60)⟩⟩,⟨⟨(R u15 Z621 15),Z4020,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u90 Z1531 90),Z5184,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R Z2369 u38 38),Z6039,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3196,Z7067,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3380,Z7456,(R u65 Z116 65)⟩,⟨(R u15 Z767 15),Z4728,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1906 102),Z5397,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2660,(R (R Z6378 u24 24) u88 88),Z2660,Z2660⟩⟩,⟨⟨Z287,Z3615,(R (R Z7554 u24 24) u88 88),Z287⟩,⟨Z1065,(R Z4925 u76 76),Z1065,Z1065⟩,⟨Z2112,Z5692,Z2112,Z2112⟩,⟨(R u127 Z2846 127),Z6600,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z472,Z3771,(R Z7764 u110 110),Z472⟩,⟨Z1343,Z5061,Z1343,Z1343⟩,⟨Z2229,Z5846,Z2229,Z2229⟩,⟨(R u90 Z3009 90),(R Z6824 u92 92),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z669,Z4204,Z669,Z669⟩,⟨Z1550,Z5240,Z1550,Z1550⟩,⟨Z2467,Z6083,Z2467,Z2467⟩,⟨(R Z3227 u110 110),(R Z7107 u92 92),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3437,(R (R (R Z7504 u24 24) u88 88) u92 92),(R Z163 u36 36)⟩,⟨(R u90 (R u82 Z907 82) 90),Z4764,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R u102 Z1973 102),(R (R Z5466 u36 36) u100 100),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u49 Z2707 49),(R Z6404 u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3649,Z7624,(R u79 Z334 79)⟩,⟨(R u82 Z1107 82),(R Z4946 u76 76),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2138,Z5733,Z2138,Z2138⟩,⟨Z2891,Z6652,Z2891,Z2891⟩⟩,⟨⟨(R u15 Z513 15),Z3826,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1452,Z5116,Z1452,Z1452⟩,⟨Z2269,Z5959,Z2269,Z2269⟩,⟨(R u124 Z3099 124),(R (R Z6918 u24 24) u88 88),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z696,Z4320,Z696,Z696⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z5269 u36 36) u100 100),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2514 49),Z6139,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3251 127),Z7158,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3256 127),Z7166,(R u1 Z5 1)⟩,⟨Z708,Z4348,Z708,Z708⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5274 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2526 113),Z6148,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z173,Z3456,(R (R (R Z7509 u24 24) u88 88) u92 92),Z173⟩,⟨Z938,Z4777,Z938,Z938⟩,⟨Z1978,(R (R Z5472 u36 36) u100 100),Z1978,Z1978⟩,⟨(R u113 Z2732 113),(R Z6435 u110 110),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3666,(R Z7641 u92 92),(R u79 Z344 79)⟩,⟨(R u82 Z1119 82),(R Z4955 u76 76),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2143,Z5743,Z2143,Z2143⟩,⟨Z2906,Z6668,Z2906,Z2906⟩⟩,⟨⟨(R u15 Z531 15),Z3831,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1478,Z5131,Z1478,Z1478⟩,⟨Z2295,(R (R Z5973 u24 24) u88 88),Z2295,Z2295⟩,⟨(R u124 Z3111 124),(R (R Z6946 u24 24) u88 88),(R u124 Z3111 124),(R u124 Z3111 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 Z3293 127),Z7348,(R u65 Z30 65)⟩,⟨(R u15 Z734 15),(R (R Z4516 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1765,Z5323,Z1765,Z1765⟩,⟨(R u49 Z2549 49),Z6292,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3525,(R (R Z7525 u24 24) u88 88),(R u65 Z221 65)⟩,⟨(R Z967 u81 81),(R (R Z4863 u36 36) u100 100),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2028,(R (R Z5610 u36 36) u100 100),Z2028,Z2028⟩,⟨(R Z2778 u38 38),Z6508,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z394,Z3719,Z7695,Z394⟩,⟨(R Z1180 u88 88),(R Z5001 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2166,(R (R Z5774 u36 36) u100 100),Z2166,Z2166⟩,⟨(R u113 Z2952 113),(R Z6727 u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z582,Z3879,Z582,Z582⟩,⟨Z1509,(R (R Z5154 u36 36) u100 100),Z1509,Z1509⟩,⟨Z2347,Z6004,Z2347,Z2347⟩,⟨(R u127 Z3154 127),(R (R Z6978 u92 92) u110 110),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3327,(R (R Z7406 u24 24) u88 88),(R u65 Z68 65)⟩,⟨(R u79 Z755 79),Z4636,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1817,Z5370,Z1817,Z1817⟩,⟨(R u113 Z2622 113),(R (R Z6363 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3581,(R (R Z7543 u24 24) u88 88),(R Z272 u38 38)⟩,⟨Z1027,(R Z4908 u76 76),Z1027,Z1027⟩,⟨(R u102 Z2071 102),Z5656,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2801,(R Z6555 u110 110),Z2801,Z2801⟩⟩,⟨⟨(R u65 Z440 65),Z3756,(R Z7723 u110 110),(R u65 Z440 65)⟩,⟨(R u90 Z1320 90),(R Z5038 u76 76),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2193,Z5827,Z2193,Z2193⟩,⟨(R u124 (R u90 Z2995 90) 124),(R (R Z6797 u24 24) u88 88),(R u124 (R u90 Z2995 90) 124),(R u124 (R u90 Z2995 90) 124)⟩⟩,⟨⟨(R u15 Z633 15),(R (R (R Z4084 u36 36) u76 76) u100 100),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1536,Z5195,Z1536,Z1536⟩,⟨Z2401,Z6051,Z2401,Z2401⟩,⟨Z3201,(R (R Z7084 u24 24) u88 88),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3397,(R (R Z7491 u24 24) u88 88),(R u65 Z128 65)⟩,⟨(R u79 Z792 79),(R Z4739 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1953 102),Z5404,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R (R Z2672 u36 36) u60 60),(R (R (R Z6386 u24 24) u88 88) u110 110),(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩⟩,⟨⟨(R u102 Z292 102),Z3620,(R (R Z7559 u24 24) u88 88),(R u102 Z292 102)⟩,⟨(R Z1074 u81 81),(R Z4931 u76 76),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2121,(R (R Z5709 u36 36) u100 100),Z2121,Z2121⟩,⟨Z2855,(R Z6615 u110 110),Z2855,Z2855⟩⟩,⟨⟨(R Z484 u26 26),Z3795,Z7788,(R Z484 u26 26)⟩,⟨(R Z1389 u92 92),(R (R Z5078 u36 36) u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2240,Z5856,Z2240,Z2240⟩,⟨(R u63 Z3036 63),Z6842,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z679,Z4224,Z679,Z679⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5248 u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2497,Z6110,Z2497,Z2497⟩,⟨(R u63 Z3234 63),(R Z7116 u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3260 127),(R (R Z7310 u24 24) u88 88),(R u1 Z9 1)⟩,⟨Z718,Z4368,Z718,Z718⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5294,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2531 113),Z6158,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3465,(R (R Z7513 u24 24) u88 88),(R Z190 u100 100)⟩,⟨Z948,Z4792,Z948,Z948⟩,⟨Z2001,Z5499,Z2001,Z2001⟩,⟨(R u113 Z2743 113),(R Z6460 u92 92),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z357,Z3684,(R Z7649 u92 92),Z357⟩,⟨(R Z1126 u88 88),(R Z4979 u76 76),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2147,Z5751,Z2147,Z2147⟩,⟨(R Z2910 u88 88),Z6683,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u79 Z556 79),Z3845,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1491,(R (R Z5138 u36 36) u100 100),Z1491,Z1491⟩,⟨Z2316,Z5980,Z2316,Z2316⟩,⟨(R u124 (R Z3120 u92 92) 124),(R (R Z6950 u24 24) u88 88),(R u124 (R Z3120 u92 92) 124),(R u124 (R Z3120 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 (R u124 Z3297 124) 127),Z7356,(R u1 Z36 1)⟩,⟨(R u79 Z742 79),(R (R Z4563 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1786 u36 36),Z5344,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z6304 u92 92),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3538,(R (R Z7529 u24 24) u88 88),(R u65 Z232 65)⟩,⟨Z979,Z4876,Z979,Z979⟩,⟨Z2039,(R (R Z5616 u36 36) u100 100),Z2039,Z2039⟩,⟨(R u102 Z2787 102),Z6528,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R Z402 u88 88),Z3727,Z7702,(R Z402 u88 88)⟩,⟨(R Z1259 u26 26),(R Z5008 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2176,(R (R Z5779 u36 36) u100 100),Z2176,Z2176⟩,⟨(R u113 Z2958 113),Z6738,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z587,(R (R Z3934 u36 36) u100 100),Z587,Z587⟩,⟨Z1516,Z5168,Z1516,Z1516⟩,⟨Z2354,(R Z6015 u110 110),Z2354,Z2354⟩,⟨(R u127 Z3165 127),Z6989,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨Z88,Z3355,(R (R Z7410 u24 24) u88 88),Z88⟩,⟨(R u15 Z760 15),Z4672,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1894 u38 38),(R (R Z5376 u36 36) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2633 113),(R (R Z6368 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3591,(R (R Z7547 u24 24) u88 88),(R u102 Z277 102)⟩,⟨Z1052,(R Z4914 u76 76),Z1052,Z1052⟩,⟨Z2083,(R (R Z5665 u36 36) u100 100),Z2083,Z2083⟩,⟨(R u63 Z2815 63),Z6568,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z449 65),Z3761,(R Z7729 u110 110),(R u65 Z449 65)⟩,⟨(R u90 Z1324 90),(R Z5047 u76 76),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2212,Z5834,Z2212,Z2212⟩,⟨(R u124 Z3002 124),(R (R Z6801 u24 24) u88 88),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u79 Z647 79),Z4168,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1540,Z5204,Z1540,Z1540⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6067,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3212,(R (R Z7088 u24 24) u88 88),Z3212,Z3212⟩⟩⟩,⟨⟨⟨Z141,Z3415,(R (R (R Z7497 u24 24) u88 88) u110 110),Z141⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4747 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1960 102),Z5414,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u124 Z2682 124),(R (R Z6391 u24 24) u88 88),(R u124 Z2682 124),(R u124 Z2682 124)⟩⟩,⟨⟨(R u15 Z302 15),Z3637,(R (R (R Z7563 u24 24) u88 88) u110 110),(R u15 Z302 15)⟩,⟨Z1085,(R Z4937 u76 76),Z1085,Z1085⟩,⟨Z2130,(R (R Z5713 u36 36) u100 100),Z2130,Z2130⟩,⟨(R Z2881 u24 24),Z6628,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u90 Z495 90),Z3810,Z7832,(R u90 Z495 90)⟩,⟨Z1400,Z5085,Z1400,Z1400⟩,⟨Z2246,Z5865,Z2246,Z2246⟩,⟨(R u127 (R u124 Z3050 124) 127),Z6875,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨Z689,Z4264,Z689,Z689⟩,⟨Z1606,Z5257,Z1606,Z1606⟩,⟨(R Z2503 u110 110),Z6119,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨(R u63 Z3239 63),(R Z7124 u110 110),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3266 63),(R (R Z7315 u24 24) u88 88),(R u65 Z19 65)⟩,⟨(R Z722 u110 110),Z4452,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5300,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2537 113),Z6168,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z194,Z3501,(R (R Z7517 u24 24) u88 88),Z194⟩,⟨Z952,Z4831,Z952,Z952⟩,⟨Z2009,Z5597,Z2009,Z2009⟩,⟨Z2753,(R Z6482 u92 92),Z2753,Z2753⟩⟩,⟨⟨(R Z377 u24 24),Z3691,(R Z7677 u92 92),(R Z377 u24 24)⟩,⟨(R Z1154 u24 24),(R Z4984 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2151,(R (R Z5764 u36 36) u100 100),Z2151,Z2151⟩,⟨(R u49 Z2917 49),Z6703,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z568,Z3854,Z568,Z568⟩,⟨Z1496,Z5144,Z1496,Z1496⟩,⟨Z2338,Z5991,Z2338,Z2338⟩,⟨Z3124,(R (R Z6954 u24 24) u88 88),Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3317,Z7389,(R u1 Z42 1)⟩,⟨(R u79 Z746 79),(R (R Z4576 u36 36) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1791,(R (R Z5353 u36 36) u100 100),Z1791,Z1791⟩,⟨(R u113 Z2575 113),Z6338,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z244,Z3553,(R (R Z7534 u24 24) u88 88),Z244⟩,⟨(R u82 Z999 82),Z4886,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5637,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2792,Z6536,Z2792,Z2792⟩⟩,⟨⟨Z406,Z3738,Z7713,Z406⟩,⟨(R u90 Z1265 90),(R (R (R Z5014 u36 36) u76 76) u100 100),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2183 u110 110),(R (R Z5785 u36 36) u100 100),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R Z2986 u60 60),(R (R Z6765 u24 24) u88 88),(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨Z591,Z4000,Z591,Z591⟩,⟨Z1528,Z5175,Z1528,Z1528⟩,⟨Z2361,Z6028,Z2361,Z2361⟩,⟨Z3189,Z7058,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3375,(R Z7432 u92 92),(R u1 Z92 1)⟩,⟨(R u15 Z764 15),Z4708,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1900 102),(R (R Z5381 u36 36) u100 100),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2645,(R (R Z6374 u24 24) u88 88),Z2645,Z2645⟩⟩,⟨⟨Z284,Z3603,(R (R Z7551 u24 24) u88 88),Z284⟩,⟨Z1059,(R Z4920 u76 76),Z1059,Z1059⟩,⟨Z2107,Z5683,Z2107,Z2107⟩,⟨(R u127 Z2837 127),(R Z6587 u110 110),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z459,Z3765,Z7757,Z459⟩,⟨(R u90 (R u82 Z1334 82) 90),(R Z5053 u76 76),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨Z2219,Z5842,Z2219,Z2219⟩,⟨(R u124 (R u90 Z3006 90) 124),(R (R Z6805 u24 24) u88 88),(R u124 (R u90 Z3006 90) 124),(R u124 (R u90 Z3006 90) 124)⟩⟩,⟨⟨(R u79 Z658 79),Z4189,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u90 Z1544 90),Z5236,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6076,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3224 u110 110),(R (R Z7092 u24 24) u88 88),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩⟩,⟨⟨⟨Z153,Z3432,(R (R (R Z7501 u24 24) u88 88) u92 92),Z153⟩,⟨(R u82 Z903 82),Z4757,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R u102 Z1969 102),Z5461,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2696 u100 100),(R (R Z6395 u24 24) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u15 Z320 15),Z3644,(R Z7573 u92 92),(R u15 Z320 15)⟩,⟨(R (R Z1098 u18 18) u24 24),(R (R (R Z4942 u36 36) u76 76) u100 100),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨Z2135,Z5729,Z2135,Z2135⟩,⟨(R Z2885 u24 24),(R Z6639 u110 110),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u90 Z505 90),Z3816,Z7847,(R u90 Z505 90)⟩,⟨(R (R Z1418 u26 26) u60 60),Z5095,(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,⟨(R Z2264 u36 36),Z5922,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u127 Z3061 127),Z6894,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z693,Z4285,Z693,Z693⟩,⟨(R Z1630 u24 24),Z5264,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2510 49),Z6132,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3248 127),Z7135,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z3273 63),(R (R Z7319 u24 24) u88 88),(R u65 Z24 65)⟩,⟨(R u15 Z728 15),Z4500,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1737 u38 38),Z5311,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2543 49),Z6255,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3510,(R (R Z7521 u24 24) u88 88),(R u1 Z207 1)⟩,⟨Z963,Z4855,Z963,Z963⟩,⟨Z2022,Z5604,Z2022,Z2022⟩,⟨Z2768,Z6496,Z2768,Z2768⟩⟩,⟨⟨Z383,Z3699,(R (R Z7683 u92 92) u110 110),Z383⟩,⟨Z1171,(R Z4990 u76 76),Z1171,Z1171⟩,⟨Z2155,(R (R Z5769 u36 36) u100 100),Z2155,Z2155⟩,⟨(R u113 Z2940 113),(R (R Z6717 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z577,Z3873,Z577,Z577⟩,⟨Z1502,(R (R Z5150 u36 36) u100 100),Z1502,Z1502⟩,⟨(R Z2342 u110 110),Z5998,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3140 63),(R (R Z6958 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3321,(R (R Z7401 u24 24) u88 88),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u79 Z750 79),(R (R Z4588 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1812 u100 100),Z5362,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2597 49),(R (R (R Z6356 u24 24) u88 88) u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z261,Z3560,(R (R Z7538 u24 24) u88 88),Z261⟩,⟨(R (R Z1021 u88 88) u92 92),Z4897,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u102 Z2060 102),Z5647,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u102 Z2796 102),Z6544,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u1 Z424 1),Z3745,Z7717,(R u1 Z424 1)⟩,⟨Z1277,(R (R (R Z5018 u36 36) u76 76) u100 100),Z1277,Z1277⟩,⟨(R Z2187 u110 110),Z5820,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R Z2990 u26 26),(R (R Z6793 u24 24) u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z622 15),Z4032,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u90 Z1532 90),Z5186,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R Z2370 u38 38),Z6043,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3197,(R (R Z7068 u24 24) u88 88),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3392,Z7460,(R u65 Z117 65)⟩,⟨(R u15 Z768 15),(R Z4733 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1911,Z5398,Z1911,Z1911⟩,⟨(R (R Z2668 u36 36) u60 60),(R (R Z6379 u24 24) u88 88),(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩⟩,⟨⟨(R u102 Z288 102),Z3616,(R (R Z7555 u24 24) u88 88),(R u102 Z288 102)⟩,⟨Z1069,(R Z4926 u76 76),Z1069,Z1069⟩,⟨Z2113,Z5694,Z2113,Z2113⟩,⟨(R u127 Z2847 127),Z6603,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z480 u26 26),Z3773,Z7766,(R Z480 u26 26)⟩,⟨Z1364,Z5062,Z1364,Z1364⟩,⟨Z2230,Z5847,Z2230,Z2230⟩,⟨(R u90 Z3010 90),(R (R Z6825 u92 92) u110 110),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z671,Z4208,Z671,Z671⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5243,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2476,(R Z6087 u110 110),Z2476,Z2476⟩,⟨(R Z3228 u110 110),(R Z7108 u92 92),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3439,(R (R (R Z7505 u24 24) u88 88) u92 92),(R Z164 u36 36)⟩,⟨(R u90 (R u82 Z908 82) 90),Z4771,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R (R u102 Z1974 102) u110 110),(R (R Z5467 u36 36) u100 100),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u49 Z2712 49),Z6408,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3651,Z7625,(R u79 Z335 79)⟩,⟨(R u82 Z1108 82),(R Z4948 u76 76),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2139,Z5734,Z2139,Z2139⟩,⟨Z2896,Z6655,Z2896,Z2896⟩⟩,⟨⟨(R u15 Z517 15),Z3827,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1468,Z5120,Z1468,Z1468⟩,⟨(R u124 Z2271 124),Z5960,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3100 124),Z6927,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z697,Z4324,Z697,Z697⟩,⟨(R Z1656 u88 88),(R (R Z5270 u36 36) u100 100),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2515 49),Z6140,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3252 127),(R Z7159 u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3257 127),(R (R Z7307 u24 24) u88 88),(R u1 Z6 1)⟩,⟨Z709,Z4352,Z709,Z709⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5276 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2527 113),Z6151,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨Z179,Z3458,(R (R (R Z7510 u24 24) u88 88) u92 92),Z179⟩,⟨Z939,Z4780,Z939,Z939⟩,⟨Z1981,Z5490,Z1981,Z1981⟩,⟨(R u113 Z2733 113),Z6438,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3668,(R Z7642 u92 92),(R u79 Z346 79)⟩,⟨(R u82 Z1120 82),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z2144,Z5746,Z2144,Z2144⟩,⟨(R Z2907 u88 88),Z6672,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z550 79),Z3832,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1481,Z5134,Z1481,Z1481⟩,⟨Z2300,(R (R Z5974 u24 24) u88 88),Z2300,Z2300⟩,⟨(R u124 Z3114 124),(R (R (R Z6947 u24 24) u88 88) u92 92),(R u124 Z3114 124),(R u124 Z3114 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z3294 127),(R Z7349 u110 110),(R u65 Z32 65)⟩,⟨(R u15 Z735 15),Z4525,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1782,Z5340,Z1782,Z1782⟩,⟨(R u113 Z2568 113),(R (R Z6294 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3528,(R (R Z7526 u24 24) u88 88),(R u65 Z225 65)⟩,⟨(R Z969 u81 81),(R (R Z4864 u36 36) u100 100),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2029,(R (R Z5611 u36 36) u100 100),Z2029,Z2029⟩,⟨(R Z2779 u38 38),Z6512,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z397,Z3722,Z7697,Z397⟩,⟨Z1181,(R (R (R Z5002 u36 36) u76 76) u100 100),Z1181,Z1181⟩,⟨Z2170,(R (R Z5775 u36 36) u100 100),Z2170,Z2170⟩,⟨(R u113 Z2953 113),Z6733,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z583,Z3880,Z583,Z583⟩,⟨Z1510,(R (R Z5156 u36 36) u100 100),Z1510,Z1510⟩,⟨Z2349,Z6008,Z2349,Z2349⟩,⟨(R u127 Z3162 127),(R Z6980 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3328,(R (R (R Z7407 u24 24) u88 88) u110 110),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u79 Z757 79),Z4640,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1871,Z5372,Z1871,Z1871⟩,⟨(R u113 Z2623 113),(R (R Z6364 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3585,(R (R Z7544 u24 24) u88 88),(R Z273 u38 38)⟩,⟨Z1046,(R Z4909 u76 76),Z1046,Z1046⟩,⟨(R u102 Z2072 102),Z5659,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2806,Z6558,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z441 65),Z3758,Z7726,(R u65 Z441 65)⟩,⟨(R u90 Z1321 90),(R Z5039 u76 76),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2203,Z5828,Z2203,Z2203⟩,⟨Z2997,(R (R Z6798 u24 24) u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u15 Z634 15),(R Z4100 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u90 Z1537 90),Z5196,(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6056 u92 92),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3202,(R (R Z7085 u24 24) u88 88),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3399,(R (R Z7494 u24 24) u88 88),(R u65 Z129 65)⟩,⟨(R u79 Z793 79),(R Z4740 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1954 102),Z5408,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R (R Z2673 u36 36) u60 60),(R (R (R Z6387 u24 24) u88 88) u110 110),(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩⟩,⟨⟨(R u102 Z293 102),Z3632,(R (R Z7560 u24 24) u88 88),(R u102 Z293 102)⟩,⟨(R Z1075 u81 81),(R Z4933 u76 76),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2122,(R (R Z5710 u36 36) u100 100),Z2122,Z2122⟩,⟨Z2859,Z6619,Z2859,Z2859⟩⟩,⟨⟨(R Z485 u26 26),Z3797,Z7789,(R Z485 u26 26)⟩,⟨(R Z1390 u92 92),Z5081,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2241,Z5857,Z2241,Z2241⟩,⟨(R u63 Z3037 63),Z6847,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z680,Z4225,Z680,Z680⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5251,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2498,Z6112,Z2498,Z2498⟩,⟨(R u63 Z3235 63),(R Z7117 u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3261 127),(R (R Z7311 u24 24) u88 88),(R u1 Z12 1)⟩,⟨(R Z719 u110 110),Z4424,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5295,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2532 113),Z6159,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3467,(R (R Z7514 u24 24) u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨Z949,Z4795,Z949,Z949⟩,⟨Z2002,Z5505,Z2002,Z2002⟩,⟨(R u113 Z2744 113),(R Z6464 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z366,Z3686,(R Z7651 u92 92),Z366⟩,⟨Z1129,(R Z4980 u76 76),Z1129,Z1129⟩,⟨Z2148,(R (R Z5761 u36 36) u100 100),Z2148,Z2148⟩,⟨(R Z2911 u88 88),(R Z6691 u110 110),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u79 Z557 79),Z3847,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1492,Z5140,Z1492,Z1492⟩,⟨Z2318,Z5986,Z2318,Z2318⟩,⟨(R u124 (R Z3121 u92 92) 124),(R (R Z6951 u24 24) u88 88),(R u124 (R Z3121 u92 92) 124),(R u124 (R Z3121 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3298 127),Z7361,(R u1 Z37 1)⟩,⟨(R u79 Z743 79),(R (R Z4564 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1787 u36 36),Z5345,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2572 113),Z6311,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3539,(R (R Z7530 u24 24) u88 88),(R u65 Z237 65)⟩,⟨Z980,Z4879,Z980,Z980⟩,⟨Z2040,Z5628,Z2040,Z2040⟩,⟨Z2788,Z6532,Z2788,Z2788⟩⟩,⟨⟨(R Z403 u88 88),Z3729,(R Z7708 u110 110),(R Z403 u88 88)⟩,⟨(R Z1260 u26 26),(R Z5009 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2177,(R (R Z5780 u36 36) u100 100),Z2177,Z2177⟩,⟨Z2961,Z6742,Z2961,Z2961⟩⟩,⟨⟨Z588,Z3962,Z588,Z588⟩,⟨Z1520,Z5169,Z1520,Z1520⟩,⟨Z2355,Z6018,Z2355,Z2355⟩,⟨(R u127 Z3166 127),Z7017,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3357,Z7416,(R u1 Z89 1)⟩,⟨(R u15 Z761 15),Z4676,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1896 u38 38),(R (R Z5377 u36 36) u100 100),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2634 113),(R (R Z6370 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z281,Z3594,(R (R (R Z7548 u24 24) u88 88) u110 110),Z281⟩,⟨Z1053,(R Z4916 u76 76),Z1053,Z1053⟩,⟨Z2084,(R (R Z5668 u36 36) u100 100),Z2084,Z2084⟩,⟨(R u63 Z2824 63),Z6571,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z450 65),Z3762,Z7730,(R u65 Z450 65)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R Z5048 u76 76),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨Z2214,Z5838,Z2214,Z2214⟩,⟨(R u124 Z3003 124),(R (R (R Z6802 u24 24) u88 88) u110 110),(R u124 Z3003 124),(R u124 Z3003 124)⟩⟩,⟨⟨(R u79 Z648 79),Z4172,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1541,Z5207,Z1541,Z1541⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6068,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3214,(R (R Z7089 u24 24) u88 88),Z3214,Z3214⟩⟩⟩,⟨⟨⟨Z146,Z3417,(R (R Z7498 u24 24) u88 88),Z146⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4748 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1962 102),Z5432,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u124 Z2684 124),(R (R Z6392 u24 24) u88 88),(R u124 Z2684 124),(R u124 Z2684 124)⟩⟩,⟨⟨(R u15 Z305 15),Z3639,(R (R Z7564 u24 24) u88 88),(R u15 Z305 15)⟩,⟨Z1086,(R Z4939 u76 76),Z1086,Z1086⟩,⟨Z2131,(R (R Z5714 u36 36) u100 100),Z2131,Z2131⟩,⟨(R Z2882 u24 24),Z6631,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u90 Z502 90),Z3811,Z7834,(R u90 Z502 90)⟩,⟨Z1402,Z5087,Z1402,Z1402⟩,⟨Z2249,Z5867,Z2249,Z2249⟩,⟨(R u127 (R u124 Z3051 124) 127),Z6876,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z690,(R (R Z4273 u36 36) u100 100),Z690,Z690⟩,⟨(R Z1627 u24 24),(R (R Z5258 u36 36) u100 100),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2504 u110 110),Z6120,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨(R u63 Z3241 63),Z7131,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 Z3267 63),(R (R (R Z7316 u24 24) u88 88) u110 110),(R u65 Z20 65)⟩,⟨(R Z723 u110 110),Z4456,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5304,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z6238 u24 24) u88 88),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3503,(R (R (R Z7518 u24 24) u88 88) u110 110),(R u1 Z199 1)⟩,⟨Z953,(R (R Z4839 u36 36) u100 100),Z953,Z953⟩,⟨Z2010,(R (R Z5598 u36 36) u100 100),Z2010,Z2010⟩,⟨Z2755,(R Z6488 u92 92),Z2755,Z2755⟩⟩,⟨⟨(R Z378 u24 24),Z3692,(R (R Z7678 u92 92) u110 110),(R Z378 u24 24)⟩,⟨Z1155,(R Z4985 u76 76),Z1155,Z1155⟩,⟨Z2152,(R (R Z5765 u36 36) u100 100),Z2152,Z2152⟩,⟨(R u49 Z2920 49),Z6706,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z569,Z3861,Z569,Z569⟩,⟨Z1497,Z5145,Z1497,Z1497⟩,⟨Z2339,Z5992,Z2339,Z2339⟩,⟨(R u63 Z3125 63),(R (R (R Z6955 u24 24) u88 88) u110 110),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3318,(R (R Z7398 u24 24) u88 88),(R u1 Z44 1)⟩,⟨(R u79 Z747 79),(R (R Z4577 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1808,Z5356,Z1808,Z1808⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6343,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩⟩,⟨⟨Z247,Z3555,(R (R (R Z7535 u24 24) u88 88) u110 110),Z247⟩,⟨(R u82 Z1000 82),Z4888,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5639,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u102 Z2793 102),Z6539,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u1 Z411 1),Z3739,(R Z7714 u110 110),(R u1 Z411 1)⟩,⟨(R u90 Z1267 90),(R (R (R Z5015 u36 36) u76 76) u100 100),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2184 u110 110),(R (R Z5787 u36 36) u100 100),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R (R Z2987 u26 26) u60 60),Z6774,(R (R Z2987 u26 26) u60 60),(R (R Z2987 u26 26) u60 60)⟩⟩,⟨⟨Z618,Z4004,Z618,Z618⟩,⟨Z1529,Z5177,Z1529,Z1529⟩,⟨Z2364,Z6031,Z2364,Z2364⟩,⟨Z3194,Z7062,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3376,Z7444,(R u1 Z104 1)⟩,⟨(R u15 Z765 15),Z4712,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1901 102),Z5390,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2647,(R (R Z6375 u24 24) u88 88),Z2647,Z2647⟩⟩,⟨⟨Z285,Z3613,(R (R Z7552 u24 24) u88 88),Z285⟩,⟨Z1063,(R Z4921 u76 76),Z1063,Z1063⟩,⟨Z2108,Z5687,Z2108,Z2108⟩,⟨(R u127 Z2840 127),Z6590,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z460,Z3767,Z7761,Z460⟩,⟨(R (R u90 Z1337 90) u92 92),Z5057,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2223,Z5843,Z2223,Z2223⟩,⟨(R u124 (R u90 Z3007 90) 124),(R Z6818 u92 92),(R u124 (R u90 Z3007 90) 124),(R u124 (R u90 Z3007 90) 124)⟩⟩,⟨⟨(R u79 Z659 79),Z4191,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 Z1545 90),(R (R Z5237 u36 36) u100 100),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2454,Z6079,Z2454,Z2454⟩,⟨Z3225,(R (R Z7093 u24 24) u88 88),Z3225,Z3225⟩⟩⟩,⟨⟨⟨Z158,Z3433,(R (R (R Z7502 u24 24) u88 88) u92 92),Z158⟩,⟨(R u90 (R u82 Z904 82) 90),(R (R Z4758 u36 36) u100 100),(R u90 (R u82 Z904 82) 90),(R u90 (R u82 Z904 82) 90)⟩,⟨(R (R u102 Z1971 102) u110 110),Z5463,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2700,(R (R Z6398 u24 24) u88 88),Z2700,Z2700⟩⟩,⟨⟨(R u79 Z328 79),Z3645,Z7583,(R u79 Z328 79)⟩,⟨(R Z1100 u24 24),(R Z4944 u76 76),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2136,Z5731,Z2136,Z2136⟩,⟨Z2886,Z6647,Z2886,Z2886⟩⟩,⟨⟨(R Z507 u76 76),Z3817,Z7848,(R Z507 u76 76)⟩,⟨(R (R Z1420 u26 26) u60 60),Z5099,(R (R Z1420 u26 26) u60 60),(R (R Z1420 u26 26) u60 60)⟩,⟨(R (R Z2266 u36 36) u60 60),Z5955,(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,⟨(R u127 Z3062 127),Z6896,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z694,Z4287,Z694,Z694⟩,⟨(R Z1631 u24 24),Z5265,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2511 49),Z6135,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3249 127),Z7153,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3274 63),(R Z7333 u92 92),(R u65 Z25 65)⟩,⟨(R u15 Z730 15),Z4504,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1755 102),Z5316,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2544 49),Z6256,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3517,(R (R Z7522 u24 24) u88 88),(R u1 Z211 1)⟩,⟨(R Z964 u81 81),(R (R Z4860 u36 36) u100 100),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2024,Z5605,Z2024,Z2024⟩,⟨(R Z2774 u38 38),Z6500,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z386,Z3701,(R Z7685 u92 92),Z386⟩,⟨(R Z1176 u88 88),(R Z4991 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2156,(R (R Z5770 u36 36) u100 100),Z2156,Z2156⟩,⟨(R u113 Z2943 113),(R Z6719 u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z579,Z3874,Z579,Z579⟩,⟨Z1503,(R (R Z5151 u36 36) u100 100),Z1503,Z1503⟩,⟨(R Z2343 u110 110),Z5999,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3151 127),(R Z6971 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3324,(R (R Z7403 u24 24) u88 88),(R u65 Z65 65)⟩,⟨(R u79 Z751 79),Z4624,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1813 u100 100),(R (R Z5363 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2598 49),(R (R Z6357 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3561,(R (R Z7539 u24 24) u88 88),(R Z269 u38 38)⟩,⟨Z1023,(R Z4904 u76 76),Z1023,Z1023⟩,⟨Z2065,Z5649,Z2065,Z2065⟩,⟨Z2797,Z6547,Z2797,Z2797⟩⟩,⟨⟨(R u1 Z426 1),Z3746,Z7718,(R u1 Z426 1)⟩,⟨Z1280,(R (R (R Z5020 u36 36) u76 76) u100 100),Z1280,Z1280⟩,⟨(R Z2188 u110 110),Z5822,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R (R Z2991 u26 26) u60 60),(R (R (R Z6794 u24 24) u88 88) u92 92),(R (R Z2991 u26 26) u60 60),(R (R Z2991 u26 26) u60 60)⟩⟩,⟨⟨(R u15 Z630 15),Z4036,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u90 Z1533 90),Z5187,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2372 u38 38),(R (R Z6045 u24 24) u88 88),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3198,(R Z7070 u92 92),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3393,Z7469,(R u65 Z118 65)⟩,⟨(R u79 Z786 79),(R Z4734 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1913,Z5399,Z1913,Z1913⟩,⟨(R Z2669 u60 60),(R (R Z6381 u24 24) u88 88),(R Z2669 u60 60),(R Z2669 u60 60)⟩⟩,⟨⟨(R u102 Z289 102),Z3617,(R (R Z7556 u24 24) u88 88),(R u102 Z289 102)⟩,⟨(R Z1070 u81 81),(R (R (R Z4927 u36 36) u76 76) u100 100),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2115,Z5699,Z2115,Z2115⟩,⟨(R u127 Z2849 127),Z6604,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z481,Z3774,Z7767,Z481⟩,⟨Z1366,(R (R Z5063 u36 36) u100 100),Z1366,Z1366⟩,⟨Z2236,Z5849,Z2236,Z2236⟩,⟨Z3018,(R Z6827 u92 92),Z3018,Z3018⟩⟩,⟨⟨Z676,(R (R Z4213 u36 36) u100 100),Z676,Z676⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5244,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2477,Z6091,Z2477,Z2477⟩,⟨(R Z3229 u110 110),(R Z7112 u92 92),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3451,(R (R (R Z7506 u24 24) u88 88) u92 92),(R Z165 u36 36)⟩,⟨(R u82 (R Z913 u81 81) 82),Z4772,(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨(R (R u102 Z1975 102) u110 110),(R (R Z5468 u36 36) u100 100),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u49 Z2719 49),Z6412,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3661,(R Z7638 u92 92),(R u79 Z340 79)⟩,⟨(R u82 Z1109 82),(R Z4949 u76 76),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2140,Z5735,Z2140,Z2140⟩,⟨Z2897,Z6656,Z2897,Z2897⟩⟩,⟨⟨(R u15 Z518 15),Z3828,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1470,Z5126,Z1470,Z1470⟩,⟨(R u124 Z2274 124),Z5968,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3105 124),(R (R Z6932 u24 24) u88 88),(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨Z702,(R (R Z4332 u36 36) u100 100),Z702,Z702⟩,⟨(R (R Z1657 u88 88) u92 92),(R (R Z5271 u36 36) u100 100),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u49 Z2518 49),Z6143,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3253 127),Z7161,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39219 ok39219)
