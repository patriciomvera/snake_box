import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s12276 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 97863514751026) (lf 155655) (lf 155655)) (lf 44535523123217) (lf 3457359) (lf 8265069196502723313736)) (node (lf 1286173) (lf 12839366271999406604316) (lf 1116978477548142608) (lf 6375899156)) (node (lf 11142328850567594852366) (lf 16846332147) (lf 1116976278525034520) (lf 93461307031560)) (node (lf 11953940561512800755778) (lf 974943) (lf 123151745138732) (lf 91264834125836))) (node (node (node (lf 24740957921293) (lf 103359462277180) (lf 24740957921293) (lf 24740957921293)) (lf 16309248211) (lf 3375457) (lf 8265105228598277226574)) (node (lf 778273) (lf 794719) (lf 837769590141796368) (lf 97862910771250)) (node (lf 93696104730989123407757334) (lf 16980582645) (lf 7896134288639582126104) (lf 6979485704)) (node (lf 1646665) (lf 3375377) (lf 1117002666804314156) (lf 120952453627916))) (node (node (node (lf 10035389081661512728588) (lf 990902974870585418) (lf 10035389081661512728588) (lf 10035389081661512728588)) (lf 1761433) (lf 3187075) (lf 122606686879752)) (node (lf 2214830097) (lf 1990887) (lf 963882476215304208) (lf 1099000917242314812)) (node (lf 2039993) (lf 66528440393833) (lf 981870486713892892) (lf 1098976173398310920)) (node (lf 129206509478091) (lf 3440927) (lf 900819985864507438) (lf 103361072824340))) (node (node (lf 14429905047) (lf 138003542139035) (lf 837753097467133968) (lf 122608163454988)) (node (lf 1884327) (lf 2056427) (lf 702645107840745496) (lf 122609103142986)) (node (lf 12685107357) (lf 16846250203) (lf 9150485866255372320796) (lf 5369266184)) (node (lf 51132458639373) (lf 3359035) (lf 8043681238323460374586) (lf 8117414160427787976742)))) (node (node (node (node (lf 2617368583) (lf 1098976173398753330) (lf 2617368583) (lf 2617368583)) (lf 53331750395921) (lf 3260753) (lf 8265123239698251857992)) (node (lf 33537050976269) (lf 16980353243) (lf 102258474057744) (lf 14965932052)) (node (lf 12550856883) (lf 16846315731) (lf 9297978751853001097240) (lf 4563501064)) (node (lf 1459221259950268482) (lf 2023647) (lf 927841584031383596) (lf 101159633616908))) (node (node (node (lf 9887797121270329483274) (lf 990895279094595644) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 2007251) (lf 3490145) (lf 9298167932724164952142)) (node (lf 86441664369572614215221262) (lf 1843423) (lf 900822184887795728) (lf 122607492726834)) (node (lf 1107986675685277846) (lf 8121147447) (lf 8265105198911463276568) (lf 801734195516096520)) (node (lf 57729796874311) (lf 3293461) (lf 981896874993221676) (lf 111057654333452))) (node (node (lf 3422724115) (lf 1843353) (lf 3416479) (lf 14965833736)) (node (lf 6509830161) (lf 7047258181) (lf 963883575726948368) (lf 122609103093828)) (node (lf 138001394393267) (lf 13872528070710259417144) (lf 819740897712652316) (lf 101160438923272)) (node (lf 128657491853515) (lf 3244331) (lf 1117002666804314158) (lf 115454224498708))) (node (node (lf 18143619751945) (lf 9224371956933029675210) (lf 1008889885857349648) (lf 122609103093772)) (node (lf 7046897703) (lf 15772246187) (lf 7526974227183351070744) (lf 122609103339594)) (node (lf 2072765) (lf 2072701) (lf 8265060165114212745244) (lf 108858631045128)) (node (lf 44535523139655) (lf 3522875) (lf 8265060181606887161914) (lf 909818389563260966)))) (node (node (node (node (lf 4899151881) (lf 990893079265837112) (lf 4899151881) (lf 4899151881)) (lf 12396644407632502259728) (lf 3424599) (lf 8265069198701746569292)) (node (lf 85837127663781805736280076) (lf 15101305037) (lf 117653515894800) (lf 122606687125542)) (node (lf 1548467) (lf 2007157) (lf 9297996766251510611992) (lf 134148203315208)) (node (lf 118211393167559) (lf 8658034785) (lf 900822184887795756) (lf 101162049536012))) (node (node (node (lf 5301739535) (lf 990902974870536260) (lf 5301739535) (lf 5301739535)) (lf 12618104422856248573974) (lf 3285391) (lf 9150593986731289870426)) (node (lf 1826977) (lf 12987084341976450695200) (lf 1116994970222805008) (lf 1004418177973239864)) (node (lf 3825655833) (lf 16712130775) (lf 9150593950447406153752) (lf 93463857414152)) (node (lf 44535120437257) (lf 3424537) (lf 981897974504865836) (lf 828753594659684372))) (node (node (lf 151734215417874) (lf 1117015867253129368) (lf 3383707) (lf 122609640030216)) (node (lf 1319065) (lf 16577781959) (lf 1008923970718318608) (lf 122610311200836)) (node (lf 1126003273486450842) (lf 8389615675) (lf 7379535384781250838556) (lf 1098979471933243400)) (node (lf 51132727140427) (lf 3457327) (lf 8043618185729653817398) (lf 765703203097755686))) (node (node (lf 1269787) (lf 9224371956382669815962) (lf 85764994203664) (lf 122610311200780)) (node (lf 32438747504683) (lf 16913350860) (lf 9150287705672744402968) (lf 115455701016658)) (node (lf 1548473) (lf 16980599029) (lf 8043708243428550230044) (lf 134148203872264)) (node (lf 113813078204559) (lf 3195205) (lf 9150593969139103825978) (lf 8117414162626811232298)))) (node (node (node (node (lf 2885804043) (lf 909828286778523704) (lf 2885804043) (lf 2885804043)) (lf 12470512451469747699730) (lf 3490139) (lf 9298140910026889052236)) (node (lf 990895282853224602) (lf 14832738461) (lf 138546786959376) (lf 1099000915765919782)) (node (lf 2007225) (lf 1675407238955417700) (lf 9150485864056349065240) (lf 103358119706632)) (node (lf 117661570236615) (lf 3326211) (lf 1116994970222805036) (lf 103361072824332))) (node (node (node (lf 1687695) (lf 6979977284) (lf 1687695) (lf 1687695)) (lf 9076798001593970114710) (lf 3252619) (lf 122608834625599)) (node (lf 1237135) (lf 942181) (lf 1008916274136809488) (lf 1004413780195098684)) (node (lf 1515703) (lf 16577781975) (lf 900805692213264412) (lf 846774590507466760)) (node (lf 50033081294923) (lf 3490077) (lf 1135024762163740716) (lf 97861903990804))) (node (node (lf 5838675991) (lf 104576584825608357357895706) (lf 109955994976291) (lf 14965440524)) (node (lf 417827) (lf 8121032807) (lf 1117015860944044048) (lf 1004418178912763974)) (node (lf 68723570860077) (lf 16980599003) (lf 7527172387765978988572) (lf 990895278289027080)) (node (lf 51132458688525) (lf 3227955) (lf 9150485880549023481910) (lf 7453313359374526644262))) (node (node (lf 12550643867) (lf 68725718605853) (lf 918820090991050768) (lf 134155384815628)) (node (lf 15704998059) (lf 7852679219) (lf 918817891967926296) (lf 134148204068959)) (node (lf 565315) (lf 16980353213) (lf 9150593952646429409308) (lf 6979485708)) (node (lf 44535523156041) (lf 3342661) (lf 8265060189303468556360) (lf 828760194950823986))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1098976173398458418) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 53331750412305) (lf 3178833) (lf 9298086864632337252424)) (node (lf 15944730714125) (lf 15101305051) (lf 1134992876326060048) (lf 14965833748)) (node (lf 11142328850567594819598) (lf 16443662547) (lf 6863008534118911098904) (lf 97859890413576)) (node (lf 1459208065542299714) (lf 115457138689183988937637950) (lf 837769590141796396) (lf 91266444738572))) (node (node (node (lf 42333143965709) (lf 103361072889916) (lf 42333143965709) (lf 42333143965709)) (lf 133605361377491) (lf 3408225) (lf 9298122896727891165262)) (node (lf 778267) (lf 778331) (lf 918834384642424848) (lf 1004411580500721714)) (node (lf 135802102669479) (lf 2040053) (lf 8265069170114444247064) (lf 765703198936973320)) (node (lf 44535120453701) (lf 3457297) (lf 1135017065582231596) (lf 6979878924))) (node (node (node (lf 10035389081661512728584) (lf 111057654382666) (lf 10035389081661512728584) (lf 10035389081661512728584)) (lf 15101255881) (lf 3219847) (lf 122607894986760)) (node (lf 6509830173) (lf 1990891) (lf 981896874993221648) (lf 108858027065412)) (node (lf 1531963) (lf 70926621122665) (lf 1008892084880769052) (lf 846777889042399240)) (node (lf 129207314800843) (lf 3490079) (lf 1116992771199516718) (lf 5369266196))) (node (node (lf 117659959230615) (lf 138003407855819) (lf 900803493189845008) (lf 6375899148)) (node (lf 15436529831) (lf 1925323) (lf 6715317487938654404632) (lf 945866978798223434)) (node (lf 16980091067) (lf 16846250171) (lf 9298059818845317169180) (lf 6979878920)) (node (lf 14832738507) (lf 3391803) (lf 9298059835337991585850) (lf 846767996390572070)))) (node (node (node (node (lf 1677860873) (lf 846777891995222072) (lf 1677860873) (lf 1677860873)) (lf 53331750363153) (lf 3162451) (lf 9298140907827865796680)) (node (lf 51129237020685) (lf 14832853149) (lf 109955994976272) (lf 14966128660)) (node (lf 16308986035) (lf 16846315699) (lf 7379535382582227583000) (lf 5368807432)) (node (lf 1630279) (lf 16779231454) (lf 1008906378532012076) (lf 909828284765110284))) (node (node (node (lf 9887797121271134789642) (lf 108857020432452) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 2007261) (lf 3514795) (lf 8265123247394833252438)) (node (lf 1319067) (lf 1827035) (lf 963872580610506768) (lf 122607895085112)) (node (lf 1107986675685179542) (lf 7986667575) (lf 8265123213309972791320) (lf 828755793682972680)) (node (lf 44535120453641) (lf 3326229) (lf 1008918473160097836) (lf 120952453726220))) (node (node (lf 5570207763) (lf 2040009) (lf 3506557) (lf 122608834625544)) (node (lf 10805813401) (lf 7852564549) (lf 1008919572671741968) (lf 14965932100)) (node (lf 138001394393243) (lf 136905708437688) (lf 1008892084880785436) (lf 945857082320945160)) (node (lf 128657491869899) (lf 3457325) (lf 1008923970718318638) (lf 6979977236))) (node (node (lf 31337759285257) (lf 8191345281055680184474) (lf 1116976278524854288) (lf 14965932044)) (node (lf 7046750217) (lf 2072811) (lf 7600761203478323494936) (lf 122610311200848)) (node (lf 516155) (lf 68727329235005) (lf 9150503880653881835548) (lf 111056043720712)) (node (lf 61028197556239) (lf 3350935) (lf 9150503897146556252218) (lf 1098969576328790054)))) (node (node (node (node (lf 9740205143287027277830) (lf 101162049634360) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 12396644407632368042000) (lf 3490135) (lf 8043744298613848326220)) (node (lf 121508719730843) (lf 15101304989) (lf 119852807585808) (lf 122606687223846)) (node (lf 16443220147) (lf 68727597867123) (lf 7527172385566955733016) (lf 91262015406088)) (node (lf 127007486189767) (lf 3162371) (lf 963872580610506796) (lf 103358656905228))) (node (node (node (lf 5301723147) (lf 111057654333508) (lf 5301723147) (lf 5301723147)) (lf 14430134471) (lf 3482023) (lf 9298276029010826690656)) (node (lf 1269911) (lf 106390194929471084095471648) (lf 918844280247222288) (lf 1099000916973879352)) (node (lf 8120639543) (lf 16712130743) (lf 9298167903037351002136) (lf 93465468026888)) (node (lf 57729259970569) (lf 3473689) (lf 1008919572671741996) (lf 846767993437601812))) (node (node (lf 151734483853330) (lf 51133398278219) (lf 3506559) (lf 122610311200776)) (node (lf 1843361) (lf 16577781927) (lf 1135024762163740688) (lf 6980100164)) (node (lf 1126003273486385306) (lf 8255135803) (lf 7896044218846057807900) (lf 103358656905224)) (node (lf 44535388921869) (lf 3506479) (lf 8264979114614571089974) (lf 801731998506172454))) (node (node (lf 3959660571) (lf 1810525) (lf 819740897712504848) (lf 6980100108)) (node (lf 90068884532266470469812234) (lf 7449731119) (lf 9297861658262689251352) (lf 122609640210514)) (node (lf 1548449) (lf 16980599005) (lf 9150512887853136592924) (lf 134148204068872)) (node (lf 122059683872966) (lf 3227973) (lf 9298276008120105762874) (lf 93463857627178)))) (node (node (node (node (lf 5033287691) (lf 990893079265935416) (lf 5033287691) (lf 5033287691)) (lf 12470512453668770955282) (lf 3539291) (lf 9150593979034708475980)) (node (lf 990895282853224602) (lf 16980353181) (lf 109955994992656) (lf 93464864260138)) (node (lf 2007229) (lf 139104933028083) (lf 9298059816646293913624) (lf 4563566600)) (node (lf 126457663258823) (lf 3211529) (lf 918844280247222316) (lf 1098981670956531724))) (node (node (node (lf 44531361898509) (lf 134148203872324) (lf 44531361898509) (lf 44531361898509)) (lf 1843415) (lf 3375481) (lf 14966128703)) (node (lf 1826967) (lf 876579) (lf 1117002666804314128) (lf 103360469008444)) (node (lf 16711622839) (lf 16577781943) (lf 918820090991181852) (lf 97861098684424)) (node (lf 99739700883462732043010058) (lf 3522845) (lf 1135026961187029036) (lf 990893079265738772))) (node (node (lf 5838921751) (lf 121510733439179) (lf 702645106632753168) (lf 122607492284428)) (node (lf 3691372583) (lf 8121032777) (lf 1135030259721961488) (lf 1004423676470984774)) (node (lf 68723570860061) (lf 16980598971) (lf 7600959364060951412764) (lf 103361072824328)) (node (lf 51132727140421) (lf 3309875) (lf 9298086854736732602422) (lf 828753596270444582))) (node (node (lf 14698127515) (lf 68725987057693) (lf 927827290380009488) (lf 122606686879764)) (node (lf 33538124898317) (lf 8255332403) (lf 1008889885857513496) (lf 134155384815720)) (node (lf 581699) (lf 1139548161054572732) (lf 9298275991627431346204) (lf 828753594659684364)) (node (lf 53331750412365) (lf 3162439) (lf 9150503904843137646664) (lf 9002839868166017318962))))) (node (node (node (node (node (lf 2617319431) (lf 97863514849330) (lf 2617319431) (lf 2617319431)) (lf 53331750395977) (lf 3211601) (lf 8043744296414825070664)) (node (lf 51129237069845) (lf 123709890977997) (lf 3087368208) (lf 122608834625556)) (node (lf 11289920813158002606098) (lf 16577880275) (lf 7379517368183718068248) (lf 101158827950088)) (node (lf 11953940561512800755778) (lf 2056439) (lf 900819985864507436) (lf 846774590507466764))) (node (node (node (lf 42334217707533) (lf 103361072988220) (lf 42334217707533) (lf 42334217707533)) (lf 133055538446547) (lf 3440993) (lf 8265123242996786741326)) (node (lf 188431) (lf 778327) (lf 1008906378532012048) (lf 1004418177570586674)) (node (lf 828762948696850582) (lf 2072821) (lf 9150512885654113337368) (lf 828753594659684360)) (node (lf 57729259987013) (lf 3490065) (lf 927853678659469356) (lf 111056043720716))) (node (node (node (lf 1543675923) (lf 134148204068944) (lf 1543675923) (lf 1543675923)) (lf 1843401) (lf 3375485) (lf 122608163454984)) (node (lf 2214797329) (lf 16242262246) (lf 1008918473160097808) (lf 122608834625604)) (node (lf 33539064487979) (lf 66528306077753) (lf 1116978477548273692) (lf 101159633616904)) (node (lf 1053962173398221003) (lf 3522847) (lf 1008908577555300398) (lf 6979878932))) (node (node (lf 1253401) (lf 138003407855771) (lf 927825091356721168) (lf 14965833740)) (node (lf 15436529831) (lf 1925291) (lf 6862891440528599253016) (lf 1004423676739420234)) (node (lf 16980091067) (lf 16846119099) (lf 7896125283639350624284) (lf 134148203773960)) (node (lf 14765629642) (lf 3473723) (lf 7896125300132025040954) (lf 909818389160558630)))) (node (node (node (node (lf 40133852274697) (lf 909828284765208632) (lf 40133852274697) (lf 40133852274697)) (lf 12396644407632502292552) (lf 3277139) (lf 9298167929425630068808)) (node (lf 51131384569877) (lf 121510733389981) (lf 112155286667280) (lf 1004400584578973734)) (node (lf 133053390700723) (lf 16309182643) (lf 8264979098121896673304) (lf 120952453169160)) (node (lf 47834058006599) (lf 8658067577) (lf 1116992771199516716) (lf 101160438923276))) (node (node (node (lf 1171471) (lf 108858631045188) (lf 1171471) (lf 1171471)) (lf 16376365266) (lf 3539297) (lf 9150593984532266614870)) (node (lf 1319063) (lf 1827031) (lf 981886979388424208) (lf 1004411580903374904)) (node (lf 1107986125593821334) (lf 16712130803) (lf 9150566928849641881624) (lf 846770192460890120)) (node (lf 57729259986953) (lf 3375385) (lf 1117004865827602476) (lf 6979977228))) (node (node (lf 5570453523) (lf 1646745) (lf 3539325) (lf 122609103093768)) (node (lf 1319069) (lf 7047274567) (lf 1135020364117164048) (lf 115455096930372)) (node (lf 846779546229620890) (lf 2056315) (lf 7379517370382741323804) (lf 990893079265738760)) (node (lf 1679437) (lf 3506477) (lf 1117015860944044078) (lf 6789167522324991524902))) (node (node (lf 10330428900450345598984) (lf 9224371956933029675162) (lf 1134990677302771728) (lf 115455096930316)) (node (lf 7046897673) (lf 1925325) (lf 8043483061248158040088) (lf 14966128720)) (node (lf 516151) (lf 114852675792889672658288700) (lf 9298077833243826683932) (lf 115454224498696)) (node (lf 61028197523471) (lf 3547567) (lf 8265105217603160948794) (lf 9002812842170206535722)))) (node (node (node (node (lf 2885787659) (lf 891813888269008952) (lf 2885787659) (lf 2885787659)) (lf 1728595) (lf 3539287) (lf 8265105227498765598796)) (node (lf 103364831715482) (lf 123709890863261) (lf 123151745122320) (lf 1004418176765280294)) (node (lf 2007219) (lf 68727597867109) (lf 7600959361861928157208) (lf 93461307097096)) (node (lf 127008023060679) (lf 3187075) (lf 981886979388424236) (lf 909830483788398604))) (node (node (node (lf 5301723143) (lf 115454224498756) (lf 5301723143) (lf 5301723143)) (lf 16577650887) (lf 3277173) (lf 122606687084582)) (node (lf 1269903) (lf 12987084341976450596896) (lf 927851479636181008) (lf 103360468910140)) (node (lf 66524279136281) (lf 16577880279) (lf 9298275989428408090648) (lf 1098971775351734280)) (node (lf 57729796874249) (lf 3490073) (lf 1117005965339246636) (lf 93463857414164))) (node (node (lf 1237015) (lf 67626072694811) (lf 3539327) (lf 6980100104)) (node (lf 319523) (lf 15503777959) (lf 1008926169741606928) (lf 14966128708)) (node (lf 1548349) (lf 16980599027) (lf 8264979100320919928860) (lf 909830483788398600)) (node (lf 51132458688581) (lf 3522863) (lf 9150422830154240180278) (lf 6936804525309719674918))) (node (node (lf 6107144219) (lf 68725987057755) (lf 837755296490422288) (lf 14966128652)) (node (lf 1523883) (lf 1990771) (lf 819738698689380376) (lf 120953259155548)) (node (lf 1515681) (lf 16980598973) (lf 8265105201110486532124) (lf 91262015406092)) (node (lf 122059683872910) (lf 3260741) (lf 7600977402648716738632) (lf 93465468239914)))) (node (node (node (node (lf 5033517067) (lf 101162049732664) (lf 5033517067) (lf 5033517067)) (lf 102158438020456222074355730) (lf 3277149) (lf 9298167931624653324364)) (node (lf 120958896808090) (lf 9298167940976811278492) (lf 123151745138704) (lf 1004423674591936554)) (node (lf 134153036562610) (lf 16980549875) (lf 8265060162915189489688) (lf 5368872968)) (node (lf 126458200129735) (lf 3293453) (lf 927851479636181036) (lf 111055641018380))) (node (node (node (lf 44531361898505) (lf 134148204068932) (lf 44531361898505) (lf 44531361898505)) (lf 1761481) (lf 3449251) (lf 14965374984)) (node (lf 999887088542466190) (lf 106994141370981130044981282) (lf 1135017065582231568) (lf 1004418178241675324)) (node (lf 12416639129) (lf 16577650871) (lf 927827290380140572) (lf 97861903990792)) (node (lf 99740291179273090748661770) (lf 3359007) (lf 1117015860944044076) (lf 101162049536020))) (node (node (lf 12282175639) (lf 138003542139091) (lf 83565836697616) (lf 122607894986764)) (node (lf 3691307015) (lf 7449960523) (lf 1135043453861691408) (lf 122608834904134)) (node (lf 68723570745373) (lf 16846315739) (lf 8043681221830785957916) (lf 1098981670956531720)) (node (lf 44535388872717) (lf 3424567) (lf 9298276005921082507318) (lf 9002839861568947552294))) (node (node (lf 14698373275) (lf 68725718491165) (lf 981870486713761808) (lf 122606955347988)) (node (lf 1351112876580225036) (lf 7718199347) (lf 1116976278525018136) (lf 1342275592)) (node (lf 614467) (lf 1056863) (lf 109955994992684) (lf 846767993437601804)) (node (lf 44535523155985) (lf 3162443) (lf 9298077857433082495048) (lf 9002857882564526833714))))) (node (node (node (node (node (lf 4764803079) (lf 1098976173398556722) (lf 4764803079) (lf 4764803079)) (lf 44535388905489) (lf 3244369) (lf 8265105225299742343240)) (node (lf 51129505521685) (lf 14832853197) (lf 100059182366736) (lf 122609103093780)) (node (lf 11289920815357025861650) (lf 16577880243) (lf 8264961083723387158552) (lf 103358119641096)) (node (lf 1459221259681833026) (lf 2056415) (lf 918834384642424876) (lf 1098976173398310924))) (node (node (node (lf 42334217805837) (lf 1098981670956695612) (lf 42334217805837) (lf 42334217805837)) (lf 1810643) (lf 3473761) (lf 9150593980134220103758)) (node (lf 778263) (lf 778319) (lf 1135007169977434128) (lf 1004423675128807474)) (node (lf 1107986675685277862) (lf 8121147479) (lf 9298086838244058185752) (lf 846767993437601800)) (node (lf 40136939708425) (lf 3178773) (lf 963882476215304236) (lf 990902974870536204))) (node (node (lf 1812111379) (lf 2040033) (lf 3391869) (lf 6375899144)) (node (lf 6509830169) (lf 7852597349) (lf 1117004865827602448) (lf 111057050353732)) (node (lf 94905178124558541550600218) (lf 13872528070710259515448) (lf 1134992876326191132) (lf 909828284765110280)) (node (lf 128656686547147) (lf 3162411) (lf 918844280247222318) (lf 111056043720724))) (node (node (lf 13745439023113) (lf 138003407790235) (lf 963853888912556048) (lf 111057050353676)) (node (lf 3825524745) (lf 16846250187) (lf 7379400274593406222360) (lf 111057654505546)) (node (lf 1548445) (lf 9298289549712696230074) (lf 8043699236229295472668) (lf 108857020432392)) (node (lf 1695823) (lf 3506491) (lf 8043699252721969889338) (lf 91264834371622)))) (node (node (node (node (lf 4899086345) (lf 101160439021624) (lf 4899086345) (lf 4899086345)) (lf 101553310987325458780586000) (lf 3359063) (lf 7896134317226884448332)) (node (lf 51131384569869) (lf 139103053766813) (lf 113254932512784) (lf 1004403883113906214)) (node (lf 1515699) (lf 9224480056519836713138) (lf 9150422813661565763608) (lf 6979420168)) (node (lf 98531217821735768226848834) (lf 8658067553) (lf 1135007169977434156) (lf 990893079265738764))) (node (node (node (lf 3154255887) (lf 111056043720772) (lf 3154255887) (lf 3154255887)) (lf 12618104422856248672278) (lf 3309923) (lf 9298167937122211463254)) (node (lf 1319055) (lf 1827023) (lf 1008908577555300368) (lf 101161445752888)) (node (lf 1515577) (lf 16712130791) (lf 9298140881439586730008) (lf 93463052107784)) (node (lf 57729796874309) (lf 3408153) (lf 963883575726948396) (lf 765703198936973332))) (node (node (lf 1243008891927830546) (lf 2039961) (lf 3359103) (lf 14965932040)) (node (lf 15100813469) (lf 7047274535) (lf 981902372551442448) (lf 120952655151172)) (node (lf 1126003273486450858) (lf 8389615707) (lf 9150404801462079504412) (lf 101162049536008)) (node (lf 44535388921925) (lf 3359023) (lf 7527109351664846848054) (lf 6936741474914936373286))) (node (node (lf 101165808427158) (lf 9224371956933029609626) (lf 85764859985936) (lf 120952655151116)) (node (lf 1400875) (lf 2072781) (lf 8264843990133075312664) (lf 1004423677276291154)) (node (lf 516143) (lf 14020102025499227422780) (lf 7896134290838605381660) (lf 6979977224)) (node (lf 100949364644900102929432590) (lf 3178821) (lf 9298122885732774887482) (lf 828755796904312874)))) (node (node (node (node (lf 5033271307) (lf 909828285167910968) (lf 5033271307) (lf 5033271307)) (lf 12470512453668972421186) (lf 3440987) (lf 8265123241897275113548)) (node (lf 120957017759898) (lf 16980353229) (lf 136347495268368) (lf 1004423674323501094)) (node (lf 1548473) (lf 1675405039932162148) (lf 8265042148516679974936) (lf 101158828015624)) (node (lf 127008023109831) (lf 3285391) (lf 1008908577555300396) (lf 103359462211596))) (node (node (node (lf 5301985295) (lf 120952453726276) (lf 5301985295) (lf 5301985295)) (lf 14430036119) (lf 3309941) (lf 122608163479612)) (node (lf 1826971) (lf 123709958095008) (lf 963880277192015888) (lf 122608163520572)) (node (lf 8120639513) (lf 16577880247) (lf 85764994334748) (lf 828760191729549320)) (node (lf 1646790) (lf 3391773) (lf 1008923970718318636) (lf 93465468026900))) (node (node (lf 3691192343) (lf 104576584825608357357961242) (lf 109955994902544) (lf 134155384815624)) (node (lf 352291) (lf 135255433986214) (lf 1135026961187029008) (lf 134148203995204)) (node (lf 33539064438813) (lf 16980599019) (lf 9150422815860589019164) (lf 103359462211592)) (node (lf 42336231399437) (lf 3162419) (lf 7527172402059630149686) (lf 828753595465138214))) (node (node (lf 6107389979) (lf 53332555816989) (lf 900805692213133328) (lf 134148203995148)) (node (lf 1917099) (lf 7852679251) (lf 900803493190008856) (lf 122610311299164)) (node (lf 12617973920) (lf 16980549853) (lf 9298122869240100470812) (lf 103358119706636)) (node (lf 122059683840142) (lf 3293509) (lf 8043699260418551283784) (lf 93465468338218)))) (node (node (node (node (lf 24740957888523) (lf 1098979471933636664) (lf 24740957888523) (lf 24740957888523)) (lf 14698602707) (lf 3318163) (lf 8043744299713359953998)) (node (lf 120958896832669) (lf 1826911) (lf 138546786975760) (lf 93465468461098)) (node (lf 93696104730989123407855638) (lf 2007283) (lf 9298077831044803428376) (lf 120952453234696)) (node (lf 126458200178887) (lf 3326221) (lf 1008916274136809516) (lf 5369266188))) (node (node (node (lf 44531361882121) (lf 108858631127110) (lf 44531361882121) (lf 44531361882121)) (lf 2040023) (lf 3506553) (lf 14965440520)) (node (lf 2214830105) (lf 1925351) (lf 927853678659469328) (lf 990895278490615868)) (node (lf 1515673) (lf 9150697582724241866934) (lf 963856087935975452) (lf 97863514603528)) (node (lf 120410416455883) (lf 3408159) (lf 1135043453861691436) (lf 103359462211604))) (node (node (lf 14429659287) (lf 138003542139083) (lf 819738698689216528) (lf 103358321360908)) (node (lf 1491111) (lf 7181262891) (lf 702645107706527768) (lf 1099000917913403462)) (node (lf 1548475) (lf 16846315707) (lf 8265042150715703230492) (lf 108856349327368)) (node (lf 51132727140365) (lf 3506487) (lf 7527172404258653405242) (lf 846767994779959334))) (node (node (lf 119859250954395) (lf 12839492374438441861196) (lf 1008892084880637968) (lf 122607894986772)) (node (lf 164930771066892) (lf 16577896691) (lf 900803493190025240) (lf 91262015340552)) (node (lf 680003) (lf 1007711) (lf 113254932529196) (lf 91264028819468)) (node (lf 53331750412361) (lf 3260747) (lf 7896134315027861192776) (lf 97861904138290))))))
set_option maxRecDepth 524288 in
private def p12276 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xe4a0dcc2ab055e0a5c45b86e906ee14bc29381b90a3d0dde34584ed06ee1bec27682270daa1bcc165804b05ee0ea214bc4ed052e1bb415482af0a4e14cc32ec20308d9196e15682ab10a918f615682af03310c96192837a875301441d4831889db0e1c31e84ed02d20dea276c6f705520aac29084ec8c7b1bdc15482ab0a420c94276c4ed0c7a14ac13d852e8c7b09dc13c85328a4302c405b84b782ce0262233c8b70dd1040601b8100809f10a402741718dda119c126817088cf0aa415782ad115212dc30382030bfd0d960e786ec82e30ab41548529055e1484376820308cd006633a81710cc20d94164863d0cba046408786590cf2196c17c8049030e0fbc1fc83f5030a0eac00c417182e218f6076863c82e305c432e48b785560abc448c2e303890d960d9863c80fb0d9403e815285f70bec1a8810689db13b444884ee916b012417c80510736041a459c08910a522761ac8268878b0eac02841fd867a227200cc42f020e216c0ad8318801307f41e2400381aa00640048002916301ac0d98870915f0b0c17848ad857e0bc2220c32306950f7e00a802887ab0b7c0be439d88820f7a0fec2a7006e02a20fdc1fb03f218040fe84b8859b0e74015417b859a05ea1c1c3d5070522ae17c83168827104c11848a99152082c0ff84c8915313441008620860f0c2c18340918046030404848a7864e0164118488d8192080c44641218656016c09048a582ba03c444348a384f60242117c059064e08ba22ac27d02b611521e7c2290471051e0618146826b04d41e748a1826a015c1948120913f227c2dd82770a8d227e13a827b0a8122760308238912309d42794889818e01b21e7c05707220d4e06383ce840b0b9407b41fb83f6082410284b4828f01cc1a98277028e2244048484d806203041018041911221340204435819210d4021489b801a01b2200c401084d226610f838504d9225e0528042912b09bc449c0b503e90eee1dd809091230ee41f3445580e60d4422a8090911f00a43f8c39f07f1113e0ab80f10fe1111e0698446819f033c227488d80620102442c07302b62212445c33507150c1e183838a82030bcc080488984f60e3c0c7488780e622161a88146881b0ab4206488381e2051a1e7c2b5076201b21d0c3cf0741220605c806e90a3016c118445586de0eee1dd844c88a70174095445180b201b2227c293056d11260658096852b033c14a82b6888f0a4415b444380fa0d94137409f8896027c1584441813e0ad221ec3a3008510e61c983ee886b0e8c21382b488670d441b7442b81a60ada20fc3d907e910661a7836e87db0fdc15e42b3871e0ac4211843106dd0966165887c84330a84428401382f2004a0dec2a304b104060b78100831f0a84159417b82f6063a090c16d0241040e0b7810282fb05f40de410781b2041a0bfc17f0431085e0bf8216843b05fc10e43c187da0f021f4c3ed07d10f561f683d4815310ac05443b988560ee21f5c42b08310e9621583a480070fac001439f87d60e7a1cec41f07391006219840087a310cc1e843cb88660f2a208c43d082110c6224844687c711241f143c388a20f0a1ccc4510731103e228840e885f10c421a441d88621072203c439080d10162218404872711041c9440b8882102a1c1c45507050f1622983828787113c1c142bd885e0af2054c3c301510f061e280a8877b0f040544399877a02a2001c39900050e4e1c98002828f05ac0a342578546095a117c2a5045d08c6152823083df0a9c0f741bb82fa06ea10dc17f04350ac615082b090d304fc43440f385be03ca42ac30d044910960bc885484d30aac13441f3855e07ca0fbc2af03ed08e6156823884e30aac138426d855609b2135c2ab04d509be155826e856f0aa415b43b1884a10f41d843bf877e02a243fc04b10e1104e1ef842b08250f7621e83dc90fb0c5c0c3843787ee10da43dc04910e10ea61d4843690f30b4c1a5487785d60b1243ac2d5033d061e0bc818687770fb41dd471f86b6053a15ac2a105691c363ad870f01121c82046c8750e1a023404786fc8e1b1c7c044870c90eb1c64383808b0eb121ce0c283ee90e305e40288429030d146628c800b097521be298800b09b102ce05580b300dd21b6393871301121bfa05dc0b1017601ba435c2d30715041606c810490d303440b4817690cf0d6c0a9486589661564010859a90c71364010857890c313c4235802109f9217e0d982c9030d20c60ef81dd03a620c2079c0d7003a03ca1fbc41f07ed0ea620f83a890bb05e40f0808b10aa216c214c3f907570fac1d543d7857e0b041b340e385aa038a1d3c0d302ed0e6e1d3818588820f5a08fc16d023d004e0c2801307360fc21e7c451079d0ede22483b686af0d5c1aac3550589096603a8258813f10ac214409d813a02ac04f485b8092014a1cdc4430735215e2078451075906060bc8180831305e40c443c790ae0f1a1cbc397086a0c6242cc33d00c204a21fec3fd10af11041f7485585960622429c04b00a5214606180a905620ef42288420909f01b41a483b5876a10ac21f436386c6053a0fac2af03e90fee22083fc872b0e541fd440d80be02f21ecc39708190f261ec84390791213621383a388660e8a425c02f0085212615581bf03e90f861f084510889211e05780b5013507e6102820703f2132a0c1c1790305) (ReplayFast.packedGroup 6 0x101639980e90e45100638780e90dfd0f563a187d501d6202a00ec01d07a90c960b4832487e30bdc18c43ed903a1f6c075874887d7203c3a481b310390f863e281b10e4104b6096872f0e6606bc398412d825a06d41f043e987d21d6c3a981af0ead0fa61f481b5036620821f4c823036220920b2c16502a501d603a80730bc10f461f283d102010f8e03a80730ba10f860d887f486430c841a540f781ee1c7a1eec1d7102d094e1298884877f07ec08284b283ff07fc266409f84f6027a1dec05b04310eee1c6815d114a094e1f08432843309dc03a8218834f09ec12981a682430a2c090430f84160e72111c223061d0ede0708126823f047c1de43b187620ac2134c221037e09a21dac29901390ea6085815082430884090439d891e07fc245414781e2051a1cbc85711110dde1f183be813f027c2194343868609421a3c057071e0d4a1a1c21f03f9008e0118538825b1fdc0d987f280c301840964341844e09c209ac00b02690c5e38587ad03661e7a036c85700d90c361c880c7073a22820bfc04b02fd0c0e1c8806d076a0d1a17dc06102550a5e03a83bb0831047e1ee811e84630d2c128421584a2089c11c4213888e09420fcc237033907be1c880c7056906b61f6842483570be412c41a985f20124083408580920212027c015009d069e06188a2834b0a6404b41a382f2217a0c7c2c9052d047e194811e8313063c20081ee824301ec136410583f2041426282010c21041610581ff097d03660c480d9024206b408240d9831203643b081a90ec506260d18121031204120d1c0d90ebd062609081b5105504160828838824306c40d981a7107d04160da81ab1059036606c876f034a1d9a06cc1af03461da2043c0cd02ed021617c810480d7012c02486a48067103c21d400380060b240c6400380660c0c114803306060abc156808510ea06340bc82fb10be0fd421783f907de06cc0f58003044e1a5a019c18d02f20bec42f83ef010e0c5c2058185036607ac18683a900d600ca043c115042a0abc156808510ea06340bc82fb10be0fc420283f5085e0fe41d583ef081606cc0f5830d06ee0aa414f82ab0312000c116839702fe086c043806900ce21f4429831906860d04040807506d208c414e8415081e073434983c1084200f41588212810f063417d81b3075207aa042c18d02f20bec42f83f5085e0fe41f781b303d60c341db80030db6089c1818085062e21c417d81eb00d6043c16e408582f2217c1f7840b030a06cc45888710067019c090400383120eac0c2818d02f20c341bb82ad053e0aac139822d042a21541cb831701b2216c43e8871063204140428087000609ec01943b7831a0bec0d981eb075201ac08c82dc87530c34438418d855a0abc0c6412185fa04140bf81210656104a186c04b00920ea4181830d062d0ea615682ab009608941814397855a0aac17b82f90606215418bc2ad055e0c5a1bbc2ad055e18e443a8634862f1a8c43a868c86070ab4157869510ea1b6217dc2ad055e192c43a864085bb0ab415786ad10ea1a3a00cc0190cc907ae32c82ab055e0d940f5404f81f6013a15cc7f100550a5e0d9818084af06cc0d7864e83d700d4343801703d61a0c16481d7034a06041f783fb0d1207a40be82df040a19f20f5c0350d0a0abc15681ea84a70edc21182b083d721d433d80eb0c7d06f610180310869063634888750d89062615682af0d3221d436f408f8d2e21d436d404f811e00aa01ac68b0daa00d40f586f7009e08a437981bd03120fe41d5818c837b00d40de81eb04521bcc02586f7009e1b5415c821b07b20fd414b818283d708ac01a41bd806a06f411586f6837b06f401a82ad0556094c0f541bd806a0ab415581bd03d71bcc1818224837b1ba40f581bd0ded07ae14b86d5009e060c1fc83ab0d16063633a808b10a5013e36a81cd03aa119a01ac6d5009e073401a404f8daa1bec165818907ea10bc12b82f7062e1bec12b868b042a0634027822c837b078c45b404f84e6013c17b82cb03120fbc205804b02fe0c9c02c83f5085e0fe41d583fb0c760a7c4298319017e0d3c1c681bd026e0d220dec075087e10ec1f580a9078606f400d81eb05ba05f212bc18d0df60b2c0c483f5085e0fbc0c283f9009e18ec156829f05561bcc42a86a90d16000e17c83ab059605e442d804906320c5c05f807505f6041c082827904ae056c02b841708360f741f483c11142000c443418d8df60b2c0c483f5085e0fe41d583ef030a05e4027863b055a0aac0c686f310aa1aa406c82f9044e1bdc345885b00920c5c05f8085020a00cc13d831880670aa4156829f05560abc315862500b608bc01984110779063637d82cb03120fbc20582f70436012c3454171872e0fd2027c6750752013c11486f2809f08ac37b83770dd2094c02780b7089205c415682ab055e1a2c045824d0ae215740c681990db90f160eb818887531bec15682ab0d160ea41e288550d521b5402481b8878b1bec34583a90de6012c0dc86d487530ddc37481d30dd90dde15582af06cb0b8c0e542e985560abc17481ca852f1b5437681a1034618f436e404f89da1a2c11586fb044e1bcc02586d5009e07340dcc425078a0fe2027c1b906d213b415482ab053a020414b822704561a2c36a86f30df61094025804e852f1b5401ac8b706ca1ba2019c033006a)) (q (ReplayFast.packedGroup 6 0x2c405b809703d6023c0508035023e0ab415786d102f205ec0c783ef07f203ac1cf8697005221d40db845708ee007c1c9417b8dd60774338411f823e1b42014c02907be005c34e82e90dc904864478180811f0ab41578005000e023a08fc2570069028e1e2843707e1028602580490d4e196c377409185ee086a023c2a505460a9c0238091023e187a048c09101420a1421540a1812208ec1228047054e0a942ff83950c1d024602382a705420a94310823d05420a9c023821d0c01022e05081f6808f08fc0488047053e028c0458197087609fa045c047063e05ec048808b05460a84051804703ee02e426a81210c12081c30b81c1058a0ce41e74121847a0242051c1f30146011c14f82ff0542022c0bd82a301220644304819709aa081c07c861681470244023830103e6065c108408b8122028c10f808a8147024405180b511320882051c091008e085c051830104fd028e048829f071608d40fb409182f6011c15182a5054218ac04880a30c5e0c741ac889503860b14090820d03ed048615082a502f6011c051862f054618ac0488359016a08a413640a386d202440bd82a1054a0a8c31580a30aea048403d824304b60694456425b85460a84152862b015e07dc42484d10326185410386068487083c16281c304dd028e023809102f60a8415280a302360a9415082a30c56011c35f827d0c2a06fc114808a812305ec15082a5054618ac144828b0c5e15d404880a382ba16da048c04702f60a8415282a30c560a241458575050e1854317827306220dfc051837d06da112c1dc809109a108fe1158046847303440bb421d89da0874369422181720a7c1c58221032e083a110c23904c607ca10bc19703ed03e617682c4814f0b8c0e440a1817208e2045c89304d5011e0bd80a7054e0a9415080470502022c3108629043e0a2444e408b82f6022c15282a1042e028407c4217814e09c4140404782f6022c15182a1008e08f410b8609048208fc29582430c61085e0bd8047047a022c15382a1042e1804120823f0a46090c3134217814e09c4023c17b008e0a9415080f9049618b418a82a5054205ec07c82a70c420a8c31580a70116011c0fa81f3016a064c10b825b044209bc108c2e1058903e615282a102f6029c15386210b960a8c315808b0c0e07cc268819d040e0afc30a8287088617b407c82110d3d05ee122817a84b706840458047042e096c369417b847610ac14182a3054a18140bd82910c2505ee15282a302f509c60f981f50466065c05a8271041f0d741b082c4814f083c11d820f0702029c04582a10dea1b4c0ed8241047e08f428e861b048617e2107c3bf0702083c15082a5077e022c050c24d049614a43168137054a0a84050800b09a10efe053842a872b0a94153820709910e0614081bf0702029c15282a7054210ac310438184760e0414081bf054e0a8411f8626870308f4140823b01160a840df82a70c02090412185228503029c140823b05460a841c080a70502022c120823d0a560a8415186310c12090e00882428703029c11f828185460a94150842b0c55090e09b80a0842f068436986f10596085a107c2a505421854303820709a1083614f838282f7081c26740a7841a089c0bd40a187020284053837d109d047e15382a30542047a0bdc08b008e1bc40bd83d907ea083a10ec1b10ca9083e21281dd0ce5083604586d2823f08ec312408b823e022c0f281cd008e083433186c7077e0ffc1ec817b044e1b32106c11f011607940e68047058e06bc0c083ef081605ec20f81af043a090a045c11f039a011c16382a70542022c0d7820c8117047c0f181cd05460a8433186cf0c8e083c204841d01160a02107c2a7054206d4107427f85c60b12108c0f10b6d083e01f820e823f13b4108811e843b0efc1fe8180842308440ee81db039e0872121c2270dc50876333866f05c60bc414481c88423011c16384be823f13b433182a3053e0a94108840308120e541fd840b083a047c361824303a6077c36386cf05c60bc41b9838b05a20874162424384860efc36382e305e209fc35a80fb040a1a6a13fc36905460a841bc827f0d9d0846108803f0c8d084615382a10421087617a8307060a1a84366804d043914be11a819e8a3f0a9c15182a5054218ac0c8862489db06bc0da864684870a9415085a70b36090c2d5408b81161a0225fc2a705420832233c2a3054a0a8430282450c55107e113866c877f0a9c15183be84b70a9c150825b0dce073c106c20d0301085e0c3841f02f70bdc15182a5042d011e02386d703ba19da023c0470dad047e15382a502f5011e02382a70542083408f43bf802e06ea08fc04703020b2437c40478dae06bc37c4045808e0114024811e83f70efc0fd85f9040617d2198c3310695008e0128022889312f4005851a887f002c27343098016142a182c30906090fce19a838b061208e2106c3f30419101e289800b09650fce20383f288770c0417fc2ff071509a61ae8268886b0cbc19682c488470504210431b90ee0cb418d834a86930c9c1a4442182ce021a20dc0c511350c16182838a87070b441c54103854e05bc17983830205017602e806e882f06740f9441582ce04fc043416586b60592090c35d02410bee19e82fa85ab0b5407042b187220ac2209c1e103b61e32208c58501b615f20eac1d50f49) (ReplayFast.packedGroup 6 0x100407680e70f050ab60998504845308a4409416582ee02ac0b2429d8032000c19f415385ca05dc14e815300d50aae3de8813103e00143fc421d8fde1cac07587cc83c31e4438280eb0ef5053e0a7821d101d07660f0819c83ab174c06d85c483a3056415941cb839607440ea81d8839f07740e741e187ae000a0eac1e103a90aa6062820c85430bb41b38018853f04dc098858c831b06341ab41d98f3e076441741d79072075c421429d866602420ebc1d70f59077e0ef878103ae1fa2147c28f0139098e099813709c6141c281809f0a110976131825d03c9007e1eb801e805706c401540078362001a085c35f021500260b78008808b05b402240a182da02820efc7e70fca074c3bf41d1839621043d581d7106d072e0e881ca829f087414e81df0f11042e085814e853b087440842858b92036c2ec423186820a720e5c2311062072a0bdc87706ae05ea0c7c18f0031027e0ad809e84f3162c06d858084eb0d6400c426d8666110210cc2190eb6039c3f1421981da03a43934037806e0862130c01901220dc417841fd86360cbc190406180c20b540fe425f80060672118c83710621e82115c16d006e0282114c7d701d61d12058c2850162158c13b860a83b70a6c04e4103806e040a0e7c1cf0f5107460ef81d103b61e720fdc1fb0b8d088e19c82d6831b0ce40c6421d8826206c0ee878e8403087c14381e483571d743a981ab0e7107fe1f581ff036a06c440941ff8e8a06bc3a741fb81b6175a09dc2c502fa00cc1db41158276043408a813b0646090a084c109002d07b61ba82e105e107ae17181f4825305f4094418585c20d9a089c1130459052e01a81848127052c13080928397073c3d341bb85d60dd40dcc17d003105261c281490251039600c801f02fa03920cac2e106be0b120c7c17b06720b120c6c19505ad0616025822c82ff083c111417d86760cdc162416186aa0bc20a8c43506950096013802508ed020e048808305e10486169826c821b0e141a54109846e0662083c01f01c902f60838109017a1672084c2bf040216ca083c39d092902f6101859e8177099c17381ca816f02dc314820109b502de10581fe816309ec13a855c810b02bc440403f8eba00fc41340738212057c0a8401b80920be4165842503720fbc1fc83f5030a0fec1d5842f010a041c00e885b11560c6402b8073110a02fc1c683e7031e02a400d81ba8057077401540a390b610a40c34079819a01e40b080948007000c1c1409180060872041c003045101ae001810c80a7000c1f9404b80060c1201ac003087500ce0018306803f000c435401980060e2a00bc0030179004e00183050449001e01f81dd0025000e0018007044e007a002c2cb10f5000e00180170d62097c00180170d660bdc002864300320684355867f059609640c3804b07de0fd4438840b085e05fc18c838d006a062c16e80eb006500d612f8003000a06dc00cc2a9055a0e2411840178242097c00183890cae00d41a5834504be195c0028007003e0aa4156822704a219440d082f70541001605d800383d600d4003801f053e0aac15781fb022e00640588179059208ac11380b7000a06cc0d183ef07f20fec20583ab00a618dc35c86c10d7a075c00b82f70096028c429809102fe06e412c8393071a0d3c05f80830832019c19382bb01aa112c22283c302fa000c0f680a880a70224029810f00d502de32286510c9a22cc2148278816302c405b8095055e0aac003801f03f600d400c86b70c921b2404486cb007e11ec07581e903190a8632482590cad09e616483c484bf001c115801e824303b401a402b807e0482003c00704e60aac157802a838b05ac01b83771105001e00382730a41001e1398007070e0c92003c00705520aac0e2861d0c2e09e42b441c5838a15b413a8566838b09dc13d8618800f0bf415782ab0542071412f4005800a001c00142a185420bf60e881d90cd50a86171825f8dc2077c334421f84be087a0a8c13902a20a84094404180420102028c0f107a22292000c00100a107ee0f18890834f05e421c821a813f030c04f413d8186069a082c10503f5017609e805c84d30a1c13442e9808e1aba04fc38f013d0afe0d0830e854b011c35d42a382b21f3a150c0ad02ed0a5e02c838f026e0c9c181888906d60ec2145c38f056909ae08f842c82a30e140af826b02a103f607e83cb07c900ce1a48033114d0a16306855f04f21822140c32f05ad061e165818684ff058404341ad862a0c4c0d6427d870a0dea004c2a70011054e055815280130bcc004404d85fa0132138c0b7071501360268145020e0f24079426f80f2053210cc38f0431069e1c781a684db048c072426b815605da12dc15b0865095e44683a10201094e16580a284870ccc0938879076d08fe06684b68127024c03f422986e60e2a110c15b04a5087e131822c843b0b841c5406d865601640368850843707740c0421785960b2440f421185f2041a106c05900da229a0e0c13700b20e5c45341a5834a003c008845c834b122c00584f680c30cf4030405d81a20172011c0230915063e13c829682f70ab4445410d860e043208fc16d00ae0f02050c391077902661af83a880f701ec1478098811f023c3c4878d039e1e2a047c08f101e074c406408f83ba0f72015c36503c900a6044802a803f194c3758671007e))) (q (q (ReplayFast.packedGroup 6 0x15fc2c485b30b6216bc24780cb0b6900de01b8203018213ec2c581090b6d00de243848509321254249849102da016c01b4049829e013407a804904220f6c1fb818300dd024609c81b7115e0bc417080d70121021604281d6826b03a42a584e1026a15220a9c4a1013e129a0a7c7d30e7a03ac4024125871e04941b741478eae209407587de827b086c0ee82b8810b073c042413b836e04ce16a80008263058c0b2412b854e0712093c179035904960638296813302cc04c411d8e3e0b9407b4113818e0c0201fc03f0f3502660a58224811f023c04c81af03621dca086c7c30f9606cc38e4109801601b2081c00b038103d63f5884501d61dc2026c7bf0f6a1ee43e3804d0f9103ce0c981b681d3153c24084f10af615e4005834681cf002c10640dd831a063a065c02f014102ce13a828904f9025605a80af012902663b281b51079001e0df81f7000e0f5a049c0db0205023e422883b03661dc2043c1970445021641981d30f45007e00f80e080df20843f987ff105e013441a406b870a063a00ec15702ba178a000c001049e007202fc0cb0166025a000c01d082a0002012c2f307220622009c55f0406156a000c00110d20072000c001115a004c06c81a1003a03440fc806e8027000400e81e1049a008a003c0b50299000600080d90342007411c80d1016602140af840d021221240ec4001803a08e4176802503c203d4088811b02be0004035824d000e004c010805e802715340998560800f126c047848a800300740688085016610340e6806507da08a41558305059206041fc83ab000e004c1438001010d001e16480010e2e21fc3a54001859203ac00380010f61021e38b873710ba1d32020c0c90081017e2d081330b0900ce02f8052804b05f422940238046219200ec01d048e007406780870066007406982b7074e0de4456809301ba0bec0ce80d901320bdc01281e081bb0de445782d701b207b404180d7846a0a7204cc09910ca078204cc513026e108c2fd4093812608a40f081dd07d9024e0ff8033003a078404380cf10c9008e0128022810f091400e4033888e007600e826d006600742118323003a0d2c196832f01f20cc40f0815105c6092c0ce841701b2041443281d701d2077a019c033003a046c1a5832d065e03e41258092809f197429340458c0612f4101860c80670074019810d02a2054c08e403b8a8611bc101853c80670c8c00e40298a72056c2c8401d803a00a4128803b05f603641198235008a00cc0d2804f053e1dbc16d84fc808b020c130822c806700a4128801d0076036411a80190122081411982fb08420bbc0228197032a03e4107803302aa04f409b8131028e17542a7809f0bb9011606c819b0582021c116811b0089021e143836702be0116157821901f601aa01dc25108420bec04382bf0dfe0a1409b82ac803b00a417481ff04a20bec102801d034a16142d084f70b3e122c22c87450e9e1d2439287050e561c5c06e80c7059200ec00a8045034d0076014820504a20bec00e809383fe078411483ed03ba0bf200ec2ed031e078410e80fb07aa046c1148217060a07841c281ff07da0bbc0af801d0296079410f82a0803b05cc0e6818307de0fec1fb80d702f20a1c0f1809305760c1c17a82df003a0af412c81e703d20b6401c81091029023e07884a8810f021c00582ad0a31021e25d813708c5013e14f82e6805300a404781cd036e05dc04380ab006602641758877009e064c0e381ca8133073417881cd05c20b8c11881ca811f023c014c11b022200a40db842102d2057c0b980f5013222b445781ed05e200641718235033e0cfc0fa80b9024902660aa81b705da08f404c806301ce064c07c826901e60a7c13184fc81e701ac131813d0262175407885c281cf00e40cf801700060f5c13280930459026609d817d03720f5c093828704ba044a047c029040a00cc0db8177010e02b405782af043201ac07d80990326023c17781bc813303e416281eb0379023e0c982d102560a7c16e82fe80d7101407680e70fa100a6014806b039a023c0a782e306f20bc2035c02902d200a408d815f01ea06841f681b703c208a410e821704360fbc1fd806b115a0bc41718091060e08d400e81e7033d01ae11481e103420fb410b821b07de0fec0db823d00d60b04168800304020a82035c0f9033e052c0f381e3003a0c1a014c029039a023c0a782e3009f06dc1788373000600cc43b4029836e00a41878177015a00cc08e820510ee0594168812b00d500a60db8177015e00a445682f105c602440fa852e805305dc0558033040a06dc0d0809901f20b44150828707aa08740f0822901f600540c183f9073e013c01487ba806700cc01a811c813306840a1809900fa03e40c9836507aa08740f08229060e03ec0c183c701e50c3e01a8371000621da183c8190fb203ac3a34305903e1f740758750837b13e42d585ad0b4a123400583910379051e2e6886f0be2218c0788700827b04f409988610a1e13c4280852d028e14c209ec50909c6117c28383e3004204f2181c0c108d10c0606480c308b50bfe43084f10a6a11ac298884d0a490bf620381fb0e490bde27b81370b410b9e27d84f70416117216ec13309e903d60af80f485af078415fc2bf026204dc2ec42bf855a218215dc42102be05a443282a1067203e20f0c1e1055f) (ReplayFast.packedGroup 6 0x43c08c8241047606940368025003205d401c834d002e01c403780210cbe00f2037c4bd006a12e2033c04d01f2000c140822300b304fc109403f828204fc02c4037806e061a01ec2a50042030401f87930f0a03fc3cb8005079a00f403380a880db10fc23b406380060c2425440518006045c1028051027204fc06f80630e321c4c37e871501f61042031c1a500c601b43bc80fb0f6d01b603680eb0ee901b607d80eb0f5d018e3e080eb0f65009e38f88ad004d015e254813f0611014608683e1021a06d403b404f863210dc0d1404d8272037a020c0bf04b6088422680f1023e170201dc4f709fe145428d84e700a2142a012c0c3004900c6160806c805f01ac21a82508013020c01780d3074e0024090806e8013020c01783a70b3600c42ac8023001205740ab810f0bfa04742ef4031819e00be041803b0b8e00bc2fa84b30bf20324018804102020f4c1d2884b082a101a020c59b01e201e42ef4031896600c42cd8559004601043cb82570bfa055c07785df0e3e043c098402f807617e42cd84b30106171c017804d0bfa01042ac82f1012a07aa026c083009a008c3858869080d00ee08285f90b36020c01d85fd05d601342ac802300f605dc102805700c60d6403e804f0372177c0fd81570ef9015e041804d00ae156203dc59b010602ac06884070e0e055c10288670bbd015e2cd8083040a0b542e3805704be0d641ad83730bee177c13b844e809b0bac066807b00c60b5402b825f070a0dcc423809b009a07d201dc10506d222b401d806303e6070c178403b833a08d401d80188107057c2ef81690bfa166c0aa85c701e2059c2ac802301fa229203bc721035e1c6a037c083056d01b619a817e80b70a0c128405985220942023c0b5015e025a021c869034900ee1708160806b09ec02d402b80561fec3a080ed101100ae40481170ffa1d043c38803059208143f680fb002a00ac403400d801a137c237824d049214e42a1820b001a137c23780c9006a151c14584270746010a01ac00d10d2137a006c00d006a11bc2a1803b0a8e0e3c06382b5084e0e8c0058046807700342a180c700b214e401d801108de01b42a28391026e07bc1a98427014a10f2036c14103f9016602c800d0a86092c2a28391018e0ad421383a3026e11bc005889706a50166006854300da0bbc29d400d848a14e4037853708de003401780c5047614fc02c8137088e106c29d83b3040e10f2037c2470a89011e4258536807714e4105846e806b150c237820b0a7201b401a824d09bd00d629c8035047a14fa01ac539007614ec2a180350a6e05bc0f981bf0a8207dc016846f00160324023805900de151409b8451075a0ebc177840f073210c42a3889f045e0954092406f849614e201ac46f031606440c9853f0206151407c82c3006a000c0a840438a6e00bc021800f049a14e2036c20908dd018e05381f280af021c0bd404f8032048c083404d84e2099c0e4402786c6009a014c0290e7e06bc39d4029836a06c4400401d805200742b181590aa100a601485a2809320a43ac80eb0fc100de1658170804f042c1624025817e0c0a00dc46d02ba116a004c0570f31000e1258119049a0024175817505de06dc16a80dd036e0b5409c8169025e068408780f7048a018c0c583690166119c053802504e60dcc14d8227000601fc0cf801703ce00b4013801b09d211e42b48565020615aa00dc037009217a400d85aa8093012400d85cf0bce179405085ea8093161c2d485ad0142169a01bc4c5098e130426180a10945009e042804d004e012401b845a80930824024403788ea11fc240847d08e601dc089826b0561009e01b804f004e015c0ab850d04121182027c4fb0412117201bc04f004e015c0ab8037001608240ea886c80af1c1c075877c809f013c005820904f221b2027c4870926125424880a1092d013604280f503be03ac3b6870b0ed6094c3b04025813208b2004c24d012204e4097810f022e05d40128299001100960db823d029608b414e825d044900260f18273040a07340db80e3031608f41228227050e147c00480f9033e042c0f381f5005a0094026855308ea155c2aa810309c9013602680490226013c02b857b0aee039c279405786a20742027c5450a7e039c26f404d88e611c4241846f01e2036c1514025804a00dc060804f00ae01342cb405780420574037404f8bde144407385f2809b164c2cc85950142160a01bc4b1094212b425580a1095d009601280c1003600dc2de85b701ce13ea01bc09f006d006e0b5815700421ddc01f87930f0a006c3ca40378b7e16e42dd80a10b1d0096012849509b2136c1dd849c804b054c04f84d309ae028426e4009836e018c10280e303160684079800300720d341eb8017028601c401b8009009200942b984eb020615ba024c57909de15d400582a8804b00c4089820301d2009409a400988e611c4240845b08fe11ec02b83910652044c0044037806e012402680c1004201bc0ae8093009e080c00585db00da188a049c6330c5e039c299406f8eee00fc3838785001622d2026c04d08ca133426580bf00b5013602684d109b2129426d849d064e0e34049404d8226016c02684a680b70574159404d89a6127c26b822b09b9012602480210f021eb4075870a8093051c0ae84a7093e11b426d84dd01b60c3201bc049006e)) (q (ReplayFast.packedGroup 5 0x17c0178019001202ec11f4009808e07da003c017000e22b40708024800f004c00e8105000e029c008800306b20064004802e804f000c0dc8129061606140a481768047007400181b701ca037c01381bb02ed004e009801d01b1004e00e81b70006004c01484210045004e00987ac8053000c00e8001036e0bbc17680e5004f003c06f80e100ba01cc08a834307ad00960018000803b000c099401b800604ea00bc003001d005605b804480271e34076870a80230b8c0f9400f874e05a40af81110492046c00080df003e090c42c813b01a6016c15b400d818600d2004c23905c605a4178400783e60412002c01308ed000e0028051022e043c08c82050006003c00380090022005c00a80fb001a09bc00d808f005205140d4848907b6081c166401b81f600542c8814500561cfc39d82c70279005e38487030e1e1c440d780a280231cbc096873501461ca2004c3e90011003e08c810f022e0144002820500060134386886d01aa0b3c00780890e121c2c38187010e2206bc0a2818710e606a2007c08d01021d743a987570e0e1ce41f481dd00460be40f1875d0ea61cb41f481ab0eaa00dc16f812680131d743a980a30e71001e39e87710eae1cc40a2885b073606a2002c005022e02741498117000a001c00780950006004417888ad03ea0b840cd81050032048406c8009010a03ac0ef4011800a045c0ed400f85c6029c14782f0800f045c1da80058006001408b8205025a0fa409f8010800b045c102800700a2043c08c80270046001400e8057008604fc0ab806c800b1e4c3cd87850f320b2400282f9014609640328069009e0e340318455080d001e08b8205000e042c00182ef001e00741768051021e04640258017003600cc029806b031e00c40d2806d00c60154045834d00ea05ac01d803d00d212d4095849a80370464003804b000600fc1164017800e012c08b82050216000c00782c100a2043c08c819d033600c403f800305de007415281f900c2050409f8175034a01b4031801700ea05ac01681f1007a079425e84bb08c609cc1c68040801f045c00382c100060bbc1f480d9001e0672003c0f90036001c001803901b1001e00d80f900060bbc08b8205021e001c00e8141027e05d40a6804d016a021c01281e303e9001e00d80f90006045c102810f000e00e60cb814100b1009615b8250800f03e417781f303ee001c0f181bf015e0adc00c80b105a6012200dc003022e0814012812d07d203640cc82410023069407d8317036a06c43d1400f801e0044120801b0349009600182ef004a04fc0d2806d02ba1122012c00300ce066407c82d1046e000c177811700a2) (q (ReplayFast.packedGroup 2 0x5c002801501ca000c0078013017a05741a6800d004612e406881730042145c0058706802f0bb4177801d03ee037c0df80af0172009a008c007000600041768023003a001c001800f00020bb405680d1005e006410a811501bd00260018001000e0bbc004828d04fe007a004c007052a000c00e82ed03ca) (ReplayFast.packedGroup 0 0x36004c00e80d9000e0bb417780030002002400881e5001e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12276 : (runProg 6 (evenMask 217) (s12276,get4 s12276 0) p12276).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [30] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h20 h82 h84 h86 h88 h96 h104 h106 h108 h118 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u120 (R u96 (R u88 Z1217 88) 96) 120)
  have u72 := (R u120 (R u96 (R u88 Z1228 88) 96) 120)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u118 (R u113 (R u82 Z2574 82) 113) 118)
  have u54 := (R u118 Z2753 118)
  have u56 := (R u120 Z2859 120)
  have u119 := (R u120 (R u118 (R u88 Z2889 88) 118) 120)
  have u116 := (R u120 (R u118 (R u88 Z2898 88) 118) 120)
  have u128 := (R u120 (R u118 (R u88 Z2900 88) 118) 120)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u90 := (R (R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86) u114 114)
  have u66 := (R (R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86) u114 114)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u82 (R u66 (R u65 Z64 65) 66) 82)
  have u70 := (R u82 (R u66 (R u65 Z67 65) 66) 82)
  have u74 := (R u82 (R u66 (R u65 Z69 65) 66) 82)
  have u98 := (R u82 (R u66 (R u65 Z71 65) 66) 82)
  have good : Claims4 f s12276 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z7594 u98 98) u116 116),(R u1 Z9 1),(R u1 Z9 1)⟩,Z2037,Z3684,Z5764⟩,⟨Z671,(R Z2370 u42 42),(R Z4766 u72 72),(R (R Z6131 u74 74) u98 98)⟩,⟨(R Z1153 u24 24),(R u113 Z2943 113),(R Z4964 u87 87),(R (R Z6716 u68 68) u70 70)⟩,⟨(R Z1733 u42 42),(R u63 Z3242 63),(R (R Z5323 u86 86) u87 87),(R (R Z6925 u70 70) u104 104)⟩⟩,⟨⟨⟨Z261,(R (R Z7690 u98 98) u104 104),Z261,Z261⟩,(R u106 Z2115 106),Z3758,Z5824⟩,⟨(R u15 Z730 15),(R u63 (R u15 Z2411 15) 63),(R Z4826 u72 72),(R Z6411 u98 98)⟩,⟨Z1366,(R u90 Z3004 90),Z5030,(R (R (R Z6745 u68 68) u74 74) u116 116)⟩,⟨Z1818,Z3392,(R Z5380 u86 86),(R (R Z6997 u70 70) u98 98)⟩⟩,⟨⟨⟨(R Z377 u24 24),(R Z7799 u104 104),(R Z377 u24 24),(R Z377 u24 24)⟩,(R u108 (R u106 Z2272 106) 108),Z3866,(R Z5968 u68 68)⟩,⟨(R u15 Z760 15),(R u113 Z2531 113),(R Z4870 u72 72),Z6532⟩,⟨(R u96 (R u90 Z1433 90) 96),Z3073,(R Z5083 u86 86),(R Z6817 u68 68)⟩,⟨Z1900,Z3463,(R Z5433 u87 87),(R (R Z7125 u74 74) u116 116)⟩⟩,⟨⟨(R u79 Z557 79),Z2331,(R Z4739 u72 72),(R Z6060 u70 70)⟩,⟨(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),(R u118 (R u113 Z2731 113) 118),(R Z4906 u87 87),(R Z6604 u104 104)⟩,⟨(R u96 Z1529 96),(R u127 Z3164 127),Z5155,(R (R (R Z6841 u68 68) u98 98) u104 104)⟩,⟨Z1942,Z3589,Z5667,Z7349⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z7631 u116 116),(R u1 Z100 1),(R u1 Z100 1)⟩,Z2045,Z3692,Z5779⟩,⟨Z688,(R u106 Z2380 106),(R (R Z4787 u72 72) u86 86),(R (R Z6144 u74 74) u104 104)⟩,⟨(R u90 Z1262 90),(R u113 Z2955 113),Z4990,(R (R (R Z6721 u68 68) u70 70) u98 98)⟩,⟨(R (R Z1737 u2 2) u42 42),(R u127 Z3258 127),(R Z5344 u86 86),(R (R Z6972 u70 70) u98 98)⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z7727 u116 116),(R Z270 u2 2),(R Z270 u2 2)⟩,(R u108 (R u106 Z2165 106) 108),Z3762,Z5834⟩,⟨(R u15 Z741 15),(R u127 (R u79 Z2437 79) 127),(R Z4839 u72 72),(R Z6440 u116 116)⟩,⟨(R Z1390 u95 95),(R u63 Z3025 63),Z5043,(R Z6780 u68 68)⟩,⟨Z1824,Z3418,(R Z5385 u86 86),(R (R Z7013 u70 70) u116 116)⟩⟩,⟨⟨(R u1 Z414 1),(R u108 (R u106 Z2281 106) 108),Z3875,(R (R Z5992 u68 68) u98 98)⟩,⟨(R u15 Z767 15),(R u49 Z2544 49),(R Z4877 u72 72),(R Z6540 u98 98)⟩,⟨Z1480,(R Z3096 u44 44),(R Z5089 u87 87),(R (R Z6822 u68 68) u104 104)⟩,⟨(R (R Z1922 u69 69) u97 97),Z3521,(R Z5471 u87 87),(R (R Z7152 u74 74) u104 104)⟩⟩,⟨⟨Z576,Z2342,(R Z4747 u72 72),(R Z6072 u70 70)⟩,⟨(R u20 Z979 20),(R u113 Z2745 113),Z4912,(R Z6620 u116 116)⟩,⟨(R u96 (R u90 Z1539 90) 96),Z3177,Z5161,(R (R Z6853 u68 68) u116 116)⟩,⟨Z1978,Z3596,Z5676,(R Z7370 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u20 Z161 20),(R Z7648 u98 98),(R u20 Z161 20),(R u20 Z161 20)⟩,(R Z2055 u56 56),Z3719,Z5792⟩,⟨Z695,(R u106 Z2385 106),(R (R Z4793 u72 72) u86 86),(R Z6256 u98 98)⟩,⟨(R u90 (R u82 Z1319 82) 90),Z2965,Z5001,(R (R Z6730 u68 68) u70 70)⟩,⟨Z1796,(R u63 Z3270 63),(R Z5353 u86 86),(R (R Z6979 u70 70) u116 116)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z7744 u98 98),(R u15 Z309 15),(R u15 Z309 15)⟩,(R Z2214 u44 44),Z3823,Z5864⟩,⟨(R u79 Z746 79),(R Z2477 u44 44),(R Z4847 u72 72),Z6472⟩,⟨(R u20 Z1402 20),(R u127 Z3050 127),Z5052,(R (R Z6786 u68 68) u104 104)⟩,⟨Z1831,Z3434,(R Z5392 u86 86),(R Z7056 u74 74)⟩⟩,⟨⟨(R (R (R Z483 u2 2) u26 26) u42 42),(R u108 Z2293 108),Z3881,(R Z6008 u68 68)⟩,⟨(R u96 (R u79 Z790 79) 96),(R u113 Z2634 113),(R Z4890 u72 72),(R Z6556 u98 98)⟩,⟨(R Z1496 u95 95),(R u63 Z3128 63),Z5128,(R Z6828 u68 68)⟩,⟨Z1926,Z3540,Z5593,(R Z7304 u116 116)⟩⟩,⟨⟨Z618,Z2347,(R (R Z4753 u72 72) u87 87),(R Z6088 u70 70)⟩,⟨Z1025,(R u118 (R (R Z2804 u86 86) u114 114) 118),Z4919,(R Z6663 u116 116)⟩,⟨(R u96 (R u88 Z1643 88) 96),(R u118 Z3208 118),Z5167,(R (R Z6868 u68 68) u104 104)⟩,⟨Z2016,Z3633,Z5703,Z7440⟩⟩⟩,⟨⟨⟨⟨(R u1 Z206 1),(R Z7664 u116 116),(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z2107 u42 42),Z3739,Z5810⟩,⟨(R Z720 u74 74),(R u106 Z2392 106),(R (R Z4798 u72 72) u86 86),Z6292⟩,⟨(R u90 (R u82 Z1329 82) 90),(R (R Z2990 u26 26) u42 42),Z5019,(R (R Z6737 u68 68) u74 74)⟩,⟨(R (R Z1813 u67 67) u97 97),Z3327,(R Z5361 u86 86),(R (R Z6989 u70 70) u116 116)⟩⟩,⟨⟨⟨(R (R (R (R Z349 u67 67) u69 69) u72 72) u87 87),(R (R (R Z7751 u98 98) u104 104) u116 116),(R (R (R (R Z349 u67 67) u69 69) u72 72) u87 87),(R (R (R (R Z349 u67 67) u69 69) u72 72) u87 87)⟩,Z2241,Z3854,Z5918⟩,⟨(R u79 Z751 79),(R u49 Z2511 49),(R Z4864 u72 72),Z6504⟩,⟨(R u96 (R u90 Z1421 90) 96),(R u127 Z3061 127),(R Z5078 u86 86),(R Z6807 u68 68)⟩,⟨Z1873,Z3456,(R Z5407 u86 86),(R (R Z7100 u74 74) u104 104)⟩⟩,⟨⟨(R u15 Z519 15),Z2319,(R Z4273 u86 86),(R (R Z6032 u70 70) u74 74)⟩,⟨(R u49 (R u1 Z831 1) 49),(R u20 Z2656 20),(R Z4899 u72 72),Z6580⟩,⟨Z1509,(R u127 Z3153 127),Z5148,(R Z6835 u68 68)⟩,⟨Z1933,Z3557,Z5615,Z7335⟩⟩,⟨⟨(R u79 Z647 79),Z2358,(R Z4759 u72 72),(R Z6100 u70 70)⟩,⟨(R (R (R Z1075 u69 69) u81 81) u87 87),(R u49 Z2921 49),(R Z4943 u86 86),(R Z6707 u116 116)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R u118 Z3223 118),Z5188,(R (R (R Z6898 u70 70) u74 74) u116 116)⟩,⟨Z2031,Z3641,Z5757,(R Z7575 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z7596 u98 98),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z2039,Z3689,Z5767⟩,⟨Z676,(R u106 Z2375 106),(R Z4767 u72 72),(R (R Z6132 u74 74) u98 98)⟩,⟨(R Z1154 u24 24),(R u113 Z2946 113),Z4979,(R (R Z6718 u68 68) u70 70)⟩,⟨(R (R Z1734 u2 2) u42 42),(R u63 Z3247 63),(R Z5340 u86 86),(R (R Z6929 u70 70) u116 116)⟩⟩,⟨⟨⟨Z262,(R (R Z7694 u98 98) u116 116),Z262,Z262⟩,Z2121,Z3759,Z5827⟩,⟨(R u15 Z734 15),(R u63 (R u15 Z2417 15) 63),(R Z4829 u72 72),Z6416⟩,⟨Z1376,(R u106 (R u90 Z3007 90) 106),Z5032,(R Z6764 u68 68)⟩,⟨Z1819,Z3395,(R Z5381 u86 86),(R (R (R Z6998 u70 70) u98 98) u116 116)⟩⟩,⟨⟨⟨(R Z378 u24 24),(R (R Z7800 u104 104) u116 116),(R Z378 u24 24),(R Z378 u24 24)⟩,(R u108 Z2273 108),Z3868,(R Z5984 u68 68)⟩,⟨(R u15 Z762 15),(R u113 Z2534 113),(R Z4871 u72 72),(R Z6535 u98 98)⟩,⟨Z1447,Z3082,(R Z5084 u86 86),(R Z6818 u68 68)⟩,⟨Z1911,Z3465,(R Z5441 u87 87),(R (R (R Z7130 u74 74) u98 98) u104 104)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z2338,(R Z4741 u72 72),(R (R Z6063 u70 70) u98 98)⟩,⟨(R (R (R Z967 u67 67) u81 81) u84 84),(R u118 (R u113 Z2732 113) 118),Z4908,Z6607⟩,⟨(R u96 Z1530 96),(R u127 Z3165 127),Z5156,(R (R (R Z6845 u68 68) u98 98) u116 116)⟩,⟨(R u118 Z1958 118),Z3591,Z5671,(R Z7350 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u20 Z158 20),(R Z7640 u116 116),(R u20 Z158 20),(R u20 Z158 20)⟩,Z2048,Z3697,Z5782⟩,⟨Z689,(R u106 Z2381 106),(R (R Z4789 u72 72) u86 86),(R (R Z6160 u74 74) u116 116)⟩,⟨(R u90 Z1268 90),(R u113 Z2956 113),Z4992,(R (R (R Z6724 u68 68) u70 70) u104 104)⟩,⟨Z1765,(R (R u127 (R (R Z3263 u95 95) u119 119) 127) u128 128),(R Z5348 u86 86),(R Z6974 u70 70)⟩⟩,⟨⟨⟨(R Z272 u2 2),(R (R Z7734 u98 98) u104 104),(R Z272 u2 2),(R Z272 u2 2)⟩,(R u108 (R u106 Z2174 106) 108),Z3763,Z5853⟩,⟨(R u79 Z742 79),(R u127 (R u79 Z2443 79) 127),(R Z4843 u72 72),(R Z6456 u98 98)⟩,⟨(R Z1392 u95 95),(R u63 Z3037 63),Z5047,(R Z6781 u68 68)⟩,⟨Z1825,Z3420,(R Z5386 u86 86),(R (R Z7018 u70 70) u104 104)⟩⟩,⟨⟨(R u1 Z415 1),(R u108 (R u106 Z2282 106) 108),Z3878,(R Z5996 u68 68)⟩,⟨(R u79 Z785 79),(R u49 Z2549 49),(R Z4879 u72 72),(R (R Z6544 u98 98) u104 104)⟩,⟨Z1483,(R (R Z3119 u116 116) u128 128),(R Z5098 u87 87),(R Z6823 u68 68)⟩,⟨(R (R Z1923 u69 69) u97 97),Z3531,(R Z5495 u87 87),(R (R (R Z7155 u74 74) u104 104) u116 116)⟩⟩,⟨⟨Z579,Z2343,(R Z4749 u72 72),(R (R Z6076 u70 70) u104 104)⟩,⟨(R u20 Z980 20),(R u120 (R u118 Z2781 118) 120),Z4913,(R Z6640 u104 104)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z3196,Z5163,(R (R Z6856 u68 68) u104 104)⟩,⟨Z1993,Z3613,Z5678,(R Z7382 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R Z163 u2 2),(R (R Z7649 u98 98) u116 116),(R Z163 u2 2),(R Z163 u2 2)⟩,(R Z2056 u56 56),Z3722,Z5802⟩,⟨Z707,(R u106 Z2387 106),(R (R Z4794 u72 72) u86 86),(R Z6268 u104 104)⟩,⟨(R u90 Z1321 90),Z2966,Z5012,(R (R Z6732 u68 68) u74 74)⟩,⟨Z1797,Z3317,(R Z5357 u86 86),(R (R Z6982 u70 70) u98 98)⟩⟩,⟨⟨⟨(R u15 Z315 15),(R (R Z7745 u98 98) u116 116),(R u15 Z315 15),(R u15 Z315 15)⟩,(R u108 Z2217 108),Z3830,Z5871⟩,⟨(R u79 Z747 79),Z2478,(R Z4859 u72 72),Z6492⟩,⟨(R u20 Z1403 20),(R u127 Z3051 127),Z5053,(R (R Z6790 u68 68) u116 116)⟩,⟨Z1834,Z3436,(R Z5393 u86 86),(R Z7057 u74 74)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u26 26) u42 42),Z2300,Z3885,(R Z6016 u68 68)⟩,⟨(R u96 (R u79 Z794 79) 96),(R u113 Z2635 113),(R Z4893 u72 72),(R (R Z6559 u98 98) u116 116)⟩,⟨(R Z1497 u95 95),(R u63 Z3140 63),Z5132,(R (R Z6829 u68 68) u98 98)⟩,⟨Z1928,Z3542,Z5594,(R Z7325 u104 104)⟩⟩,⟨⟨(R u15 Z621 15),Z2348,(R Z4755 u72 72),(R (R Z6091 u70 70) u116 116)⟩,⟨Z1048,(R u63 Z2826 63),Z4920,(R Z6664 u116 116)⟩,⟨(R u96 (R u88 Z1646 88) 96),(R u118 Z3211 118),Z5170,(R (R Z6882 u68 68) u116 116)⟩,⟨(R (R Z2024 u104 104) u119 119),Z3635,Z5707,(R (R Z7446 u98 98) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z207 1),(R Z7669 u104 104),(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z2108 u42 42),Z3741,Z5812⟩,⟨(R Z721 u70 70),(R u106 Z2393 106),(R (R Z4803 u72 72) u87 87),(R Z6311 u98 98)⟩,⟨(R u90 (R u82 Z1332 82) 90),Z2992,Z5020,(R (R (R Z6738 u68 68) u74 74) u98 98)⟩,⟨(R (R Z1814 u67 67) u97 97),Z3352,(R Z5373 u86 86),(R Z6991 u70 70)⟩⟩,⟨⟨⟨Z357,(R (R Z7753 u98 98) u104 104),Z357,Z357⟩,(R u108 (R u106 Z2269 106) 108),Z3858,(R Z5942 u116 116)⟩,⟨(R u79 Z753 79),(R u49 Z2520 49),(R Z4866 u72 72),(R Z6507 u104 104)⟩,⟨(R u90 Z1424 90),(R u127 Z3062 127),(R Z5079 u86 86),(R (R Z6808 u68 68) u98 98)⟩,⟨Z1893,Z3458,(R Z5411 u86 86),(R Z7114 u74 74)⟩⟩,⟨⟨(R u15 Z531 15),Z2326,(R Z4733 u72 72),(R Z6052 u70 70)⟩,⟨(R u20 Z922 20),(R u20 Z2667 20),(R Z4900 u72 72),Z6588⟩,⟨Z1510,(R u127 Z3154 127),Z5149,(R (R Z6836 u68 68) u116 116)⟩,⟨Z1935,Z3560,Z5631,(R Z7336 u104 104)⟩⟩,⟨⟨(R u79 Z648 79),Z2364,(R Z4760 u72 72),(R Z6108 u74 74)⟩,⟨Z1084,(R u49 Z2930 49),(R Z4948 u86 86),(R Z6708 u116 116)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z3226 u128 128),Z5192,(R Z6920 u70 70)⟩,⟨Z2032,Z3642,Z5759,Z7577⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),(R (R Z7615 u104 104) u116 116),(R u1 Z91 1),(R u1 Z91 1)⟩,Z2041,Z3690,Z5774⟩,⟨Z678,Z2376,(R (R (R Z4784 u72 72) u86 86) u87 87),(R Z6136 u74 74)⟩,⟨(R Z1259 u26 26),(R u113 Z2952 113),Z4981,(R (R Z6719 u68 68) u70 70)⟩,⟨(R Z1735 u2 2),(R u127 Z3253 127),(R Z5342 u86 86),(R Z6960 u70 70)⟩⟩,⟨⟨⟨Z263,(R (R Z7715 u104 104) u116 116),Z263,Z263⟩,(R (R Z2135 u73 73) u97 97),Z3760,Z5828⟩,⟨(R u15 Z735 15),(R u63 (R u15 Z2420 15) 63),(R Z4834 u72 72),Z6428⟩,⟨(R Z1388 u95 95),(R u106 (R u90 Z3010 90) 106),Z5034,(R Z6767 u68 68)⟩,⟨Z1821,Z3397,(R Z5382 u86 86),(R (R Z7009 u70 70) u104 104)⟩⟩,⟨⟨⟨(R u1 Z408 1),(R (R Z7831 u104 104) u116 116),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u108 (R u106 Z2279 106) 108),Z3873,(R Z5988 u68 68)⟩,⟨(R u15 Z763 15),(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),(R Z4872 u72 72),(R Z6536 u98 98)⟩,⟨Z1452,Z3086,(R Z5086 u86 86),(R (R Z6819 u68 68) u98 98)⟩,⟨(R Z1918 u97 97),Z3467,(R Z5450 u87 87),(R (R (R Z7134 u74 74) u98 98) u116 116)⟩⟩,⟨⟨Z565,Z2340,(R Z4743 u72 72),(R (R Z6064 u70 70) u98 98)⟩,⟨(R (R (R Z969 u67 67) u81 81) u87 87),(R u118 (R u113 Z2733 113) 118),Z4909,Z6616⟩,⟨(R u90 Z1533 90),(R u127 Z3166 127),Z5159,(R (R Z6847 u68 68) u98 98)⟩,⟨(R (R (R Z1972 u70 70) u98 98) u104 104),Z3594,Z5674,(R Z7354 u98 98)⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z7644 u98 98),Z159,Z159⟩,(R Z2051 u56 56),Z3703,Z5785⟩,⟨Z690,Z2383,(R (R Z4790 u72 72) u86 86),Z6244⟩,⟨(R (R Z1287 u73 73) u81 81),(R u113 Z2958 113),Z4998,(R (R Z6727 u68 68) u70 70)⟩,⟨Z1770,(R u63 Z3265 63),(R Z5350 u86 86),(R (R Z6975 u70 70) u104 104)⟩⟩,⟨⟨⟨Z300,(R (R Z7738 u98 98) u116 116),Z300,Z300⟩,(R u106 (R (R Z2187 u74 74) u98 98) 106),Z3764,Z5858⟩,⟨(R u79 Z743 79),(R u127 (R u79 Z2446 79) 127),(R Z4844 u72 72),Z6460⟩,⟨(R Z1393 u95 95),(R u127 Z3045 127),Z5049,(R Z6782 u68 68)⟩,⟨Z1828,Z3432,(R Z5388 u86 86),(R (R (R Z7019 u70 70) u104 104) u116 116)⟩⟩,⟨⟨(R u1 Z426 1),(R u108 (R u106 Z2283 106) 108),Z3879,(R Z6000 u68 68)⟩,⟨(R u96 (R u79 Z787 79) 96),(R u49 Z2597 49),(R Z4882 u72 72),(R Z6547 u98 98)⟩,⟨(R Z1494 u95 95),Z3124,Z5117,(R Z6825 u68 68)⟩,⟨Z1924,Z3533,(R Z5504 u87 87),Z7295⟩⟩,⟨⟨(R Z590 u44 44),Z2344,(R Z4750 u72 72),(R Z6079 u70 70)⟩,⟨(R u20 Z990 20),(R u120 (R u118 Z2782 118) 120),Z4916,(R (R Z6644 u104 104) u116 116)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z3200,Z5164,(R (R Z6863 u68 68) u104 104)⟩,⟨Z1996,Z3620,Z5694,Z7422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z200 1),(R Z7657 u116 116),(R u1 Z200 1),(R u1 Z200 1)⟩,Z2083,Z3724,Z5803⟩,⟨(R (R Z718 u70 70) u74 74),Z2389,(R (R Z4795 u72 72) u86 86),Z6272⟩,⟨(R u90 (R u82 Z1323 82) 90),Z2976,Z5013,(R (R Z6733 u68 68) u74 74)⟩,⟨Z1799,Z3318,(R Z5358 u86 86),(R Z6984 u70 70)⟩⟩,⟨⟨⟨(R u15 Z318 15),(R (R Z7748 u98 98) u104 104),(R u15 Z318 15),(R u15 Z318 15)⟩,(R u108 Z2223 108),Z3847,Z5890⟩,⟨(R u79 Z748 79),(R Z2479 u44 44),(R Z4860 u72 72),(R Z6495 u98 98)⟩,⟨Z1404,(R u127 Z3056 127),Z5056,(R Z6792 u68 68)⟩,⟨Z1837,Z3437,(R Z5395 u86 86),(R (R Z7075 u74 74) u104 104)⟩⟩,⟨⟨Z512,Z2314,Z3886,(R (R Z6019 u68 68) u116 116)⟩,⟨(R u49 (R u1 Z827 1) 49),(R u113 Z2636 113),(R Z4894 u72 72),(R (R Z6560 u98 98) u116 116)⟩,⟨Z1500,(R u127 Z3151 127),Z5134,(R Z6831 u68 68)⟩,⟨Z1929,Z3543,Z5596,Z7332⟩⟩,⟨⟨(R u15 Z622 15),Z2351,(R Z4756 u72 72),(R (R Z6092 u70 70) u116 116)⟩,⟨(R (R (R (R Z1070 u69 69) u81 81) u86 86) u87 87),Z2912,(R Z4939 u86 86),(R Z6691 u116 116)⟩,⟨(R u96 (R u88 Z1649 88) 96),(R u118 Z3212 118),Z5179,(R (R Z6885 u70 70) u74 74)⟩,⟨(R (R Z2027 u104 104) u119 119),Z3637,Z5753,(R (R Z7450 u98 98) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z213 1),(R (R Z7670 u104 104) u116 116),(R u1 Z213 1),(R u1 Z213 1)⟩,Z2109,Z3746,Z5813⟩,⟨(R (R Z722 u70 70) u74 74),Z2398,(R (R Z4809 u72 72) u87 87),Z6336⟩,⟨(R u90 (R Z1337 u74 74) 90),(R u106 Z2997 106),Z5025,(R (R (R Z6741 u68 68) u74 74) u104 104)⟩,⟨(R (R Z1815 u67 67) u97 97),Z3378,(R Z5374 u86 86),(R (R Z6993 u70 70) u98 98)⟩⟩,⟨⟨⟨Z360,(R (R Z7767 u98 98) u116 116),Z360,Z360⟩,(R u108 (R u106 Z2270 106) 108),Z3861,(R (R Z5956 u68 68) u70 70)⟩,⟨(R (R u79 Z757 79) u95 95),(R u49 Z2524 49),(R Z4867 u72 72),Z6512⟩,⟨(R u96 Z1426 96),(R u127 Z3063 127),(R Z5080 u86 86),(R (R Z6811 u68 68) u104 104)⟩,⟨Z1894,Z3460,(R Z5413 u86 86),(R (R Z7115 u74 74) u116 116)⟩⟩,⟨⟨(R u79 Z544 79),Z2327,(R (R Z4735 u72 72) u86 86),(R Z6056 u70 70)⟩,⟨(R u20 Z925 20),(R u49 Z2712 49),(R Z4903 u72 72),(R Z6592 u116 116)⟩,⟨Z1520,(R u127 Z3162 127),Z5152,(R Z6838 u68 68)⟩,⟨Z1937,Z3575,Z5652,Z7342⟩⟩,⟨⟨(R u79 Z660 79),Z2368,(R Z4763 u72 72),(R Z6112 u74 74)⟩,⟨(R (R Z1100 u24 24) u54 54),(R u49 Z2932 49),(R Z4950 u86 86),(R (R (R Z6713 u68 68) u70 70) u74 74)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R u63 Z3235 63),(R (R Z5317 u86 86) u87 87),(R Z6921 u70 70)⟩,⟨Z2034,Z3661,Z5760,Z7587⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z92 1),(R Z7617 u104 104),(R u1 Z92 1),(R u1 Z92 1)⟩,Z2043,Z3691,Z5775⟩,⟨Z684,(R u106 Z2379 106),(R (R Z4786 u72 72) u86 86),(R Z6140 u74 74)⟩,⟨(R Z1260 u26 26),(R u113 Z2953 113),Z4987,(R (R Z6720 u68 68) u70 70)⟩,⟨(R (R Z1736 u2 2) u42 42),(R u127 Z3255 127),(R Z5343 u86 86),(R Z6970 u70 70)⟩⟩,⟨⟨⟨Z267,(R Z7717 u104 104),Z267,Z267⟩,(R u108 (R u106 Z2163 106) 108),Z3761,Z5833⟩,⟨(R u15 Z737 15),(R u63 (R u15 Z2421 15) 63),(R Z4837 u72 72),Z6436⟩,⟨(R Z1389 u95 95),(R u63 Z3024 63),Z5035,(R Z6768 u68 68)⟩,⟨Z1822,Z3412,(R Z5384 u86 86),(R Z7012 u70 70)⟩⟩,⟨⟨(R u1 Z411 1),(R u108 (R u106 Z2280 106) 108),Z3874,(R (R Z5991 u68 68) u98 98)⟩,⟨(R u15 Z765 15),(R u49 Z2543 49),(R Z4874 u72 72),(R Z6539 u98 98)⟩,⟨Z1471,(R Z3094 u44 44),(R Z5087 u86 86),(R Z6821 u68 68)⟩,⟨(R (R Z1920 u69 69) u97 97),Z3517,(R Z5464 u87 87),(R (R Z7145 u74 74) u104 104)⟩⟩,⟨⟨Z567,Z2341,(R Z4745 u72 72),(R Z6071 u70 70)⟩,⟨(R u20 Z978 20),(R u113 Z2743 113),Z4911,(R Z6619 u116 116)⟩,⟨(R u96 (R u90 Z1538 90) 96),Z3175,Z5160,(R (R Z6849 u68 68) u104 104)⟩,⟨Z1977,Z3595,Z5675,(R (R Z7355 u98 98) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u20 Z160 20),(R (R Z7645 u98 98) u104 104),(R u20 Z160 20),(R u20 Z160 20)⟩,Z2052,Z3716,Z5790⟩,⟨Z691,Z2384,(R (R Z4791 u72 72) u86 86),Z6248⟩,⟨(R u90 (R u82 Z1316 82) 90),Z2961,Z5000,(R (R (R Z6728 u68 68) u70 70) u116 116)⟩,⟨Z1786,(R u63 Z3267 63),(R Z5351 u86 86),(R Z6978 u70 70)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R Z7741 u98 98) u104 104),(R u15 Z308 15),(R u15 Z308 15)⟩,(R Z2212 u44 44),Z3773,Z5859⟩,⟨(R u79 Z744 79),(R u127 (R u79 Z2447 79) 127),(R Z4845 u72 72),(R Z6467 u104 104)⟩,⟨Z1394,(R u127 Z3049 127),Z5050,(R (R Z6783 u68 68) u98 98)⟩,⟨Z1830,Z3433,(R Z5391 u86 86),(R Z7053 u74 74)⟩⟩,⟨⟨(R (R Z481 u2 2) u42 42),(R u108 (R u106 Z2284 106) 108),Z3880,(R (R Z6004 u68 68) u104 104)⟩,⟨(R u79 Z788 79),(R u49 Z2598 49),(R Z4889 u72 72),(R Z6555 u98 98)⟩,⟨(R Z1495 u95 95),(R u63 Z3127 63),Z5125,(R (R Z6826 u68 68) u116 116)⟩,⟨Z1925,Z3536,Z5589,Z7296⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z2345,(R (R Z4752 u72 72) u86 86),(R Z6087 u70 70)⟩,⟨Z1023,(R u120 (R u118 Z2793 118) 120),Z4917,Z6660⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z3201 u54 54),Z5166,(R (R (R Z6866 u68 68) u104 104) u116 116)⟩,⟨Z2002,Z3632,Z5697,(R Z7431 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z201 1),(R Z7660 u104 104),(R u1 Z201 1),(R u1 Z201 1)⟩,(R Z2104 u42 42),Z3737,Z5807⟩,⟨(R (R Z719 u70 70) u74 74),(R u106 Z2391 106),(R (R Z4797 u72 72) u86 86),Z6280⟩,⟨(R u90 (R u82 Z1325 82) 90),(R (R Z2989 u26 26) u42 42),Z5017,(R (R Z6736 u68 68) u74 74)⟩,⟨Z1808,Z3324,(R Z5359 u86 86),(R (R Z6985 u70 70) u104 104)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R (R Z7750 u98 98) u104 104),(R u15 Z320 15),(R u15 Z320 15)⟩,(R u108 Z2224 108),Z3848,Z5910⟩,⟨(R u79 Z750 79),(R (R Z2504 u104 104) u128 128),(R Z4862 u72 72),(R Z6496 u98 98)⟩,⟨(R u20 Z1414 20),(R u127 Z3057 127),(R (R Z5073 u86 86) u87 87),(R Z6806 u68 68)⟩,⟨(R (R (R (R Z1867 u68 68) u98 98) u104 104) u116 116),Z3452,(R Z5404 u86 86),(R (R Z7079 u74 74) u116 116)⟩⟩,⟨⟨(R u15 Z518 15),Z2318,(R Z4009 u72 72),(R Z6028 u68 68)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z2645 u116 116) u119 119),(R Z4897 u72 72),(R Z6567 u98 98)⟩,⟨Z1508,(R u127 Z3152 127),Z5136,(R (R Z6832 u68 68) u104 104)⟩,⟨Z1931,Z3553,Z5608,(R Z7333 u98 98)⟩⟩,⟨⟨(R u15 Z634 15),Z2352,(R Z4758 u72 72),(R Z6099 u70 70)⟩,⟨(R (R (R (R Z1072 u69 69) u81 81) u86 86) u87 87),(R u49 Z2920 49),(R Z4942 u86 86),(R Z6692 u116 116)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R u118 Z3220 118),Z5182,(R (R Z6890 u70 70) u74 74)⟩,⟨(R (R Z2028 u104 104) u119 119),Z3639,Z5756,(R (R Z7471 u104 104) u116 116)⟩⟩⟩,⟨⟨⟨⟨Z255,(R Z7686 u116 116),Z255,Z255⟩,(R u106 Z2110 106),Z3756,Z5823⟩,⟨(R (R Z723 u70 70) u74 74),Z2401,(R (R Z4812 u72 72) u87 87),(R Z6339 u116 116)⟩,⟨Z1364,(R u106 (R u90 Z3001 90) 106),Z5028,(R (R Z6744 u68 68) u74 74)⟩,⟨(R (R Z1817 u67 67) u97 97),Z3380,(R Z5378 u86 86),(R (R (R Z6994 u70 70) u98 98) u104 104)⟩⟩,⟨⟨⟨Z366,(R (R Z7779 u104 104) u116 116),Z366,Z366⟩,(R u108 (R u106 Z2271 106) 108),Z3863,(R (R Z5960 u68 68) u74 74)⟩,⟨(R u15 Z759 15),(R u113 Z2530 113),(R Z4868 u72 72),Z6519⟩,⟨(R u96 (R u90 Z1432 90) 96),Z3068,(R Z5082 u86 86),(R (R Z6815 u68 68) u116 116)⟩,⟨Z1899,Z3462,(R Z5417 u86 86),(R (R Z7121 u74 74) u104 104)⟩⟩,⟨⟨(R u79 Z545 79),Z2329,(R Z4738 u72 72),(R Z6057 u70 70)⟩,⟨(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87),(R u49 Z2719 49),(R Z4905 u86 86),Z6600⟩,⟨(R u96 (R u90 Z1527 90) 96),(R u127 Z3163 127),Z5153,(R (R Z6839 u68 68) u98 98)⟩,⟨Z1939,Z3578,Z5663,(R Z7346 u104 104)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R Z2369 u42 42),(R Z4764 u72 72),(R Z6124 u74 74)⟩,⟨(R (R (R Z1102 u18 18) u24 24) u54 54),(R u113 Z2940 113),(R Z4956 u87 87),(R (R Z6715 u68 68) u70 70)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R u63 Z3239 63),(R (R Z5319 u86 86) u87 87),(R (R Z6922 u70 70) u98 98)⟩,⟨Z2035,Z3666,Z5762,(R (R Z7590 u98 98) u104 104)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12276 ok12276)
