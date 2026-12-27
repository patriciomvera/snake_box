import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s29391 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211601) (lf 1044938474623008828) (lf 57349)) (node (lf 90068884532266470469812234) (lf 1135001672419213328) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 123159329751240) (lf 123158724870216) (lf 123159329751240) (lf 123159329751240)) (node (lf 7584211023) (lf 801717706734059532) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476787339) (lf 3539327) (lf 11476787339) (lf 11476787339)) (node (lf 92487031319405306755432466) (lf 7896161312436369653788) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 65426915254295) (lf 122608834625599) (lf 65426915254295) (lf 65426915254295)) (node (lf 1135041812513980628) (lf 7748542319452104507412) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 3691175955) (lf 1116999921246863400) (lf 3691175955) (lf 3691175955)) (node (lf 138001394393267) (lf 9150666016837537234984) (lf 138001394393267) (lf 138001394393267)) (node (lf 1135030266232520916) (lf 1004413778718703654) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 114852675792886373586534460) (lf 891802893421166628) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1826959) (lf 15033983072) (lf 1826959) (lf 1826959)) (node (lf 5436416071) (lf 7822257252446690033710) (lf 5436416071) (lf 5436416071)) (node (lf 7986815079) (lf 111057922941002) (lf 7986815079) (lf 7986815079)) (node (lf 3326229) (lf 9002902914162754109482) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335431) (lf 3277149) (lf 936859780415881290) (lf 1335431)) (node (lf 59927477723179) (lf 954865381221548048) (lf 59927477723179) (lf 59927477723179)) (node (lf 120410953392339) (lf 117661569302606) (lf 120410953392339) (lf 120410953392339)) (node (lf 7584211053) (lf 936825695555420172) (lf 7584211053) (lf 7584211053))) (node (node (lf 94568470126730) (lf 1335312) (lf 94568470126730) (lf 94568470126730)) (node (lf 33538930286629) (lf 9150359772062875484200) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332287332425) (lf 76973062479884) (lf 53332287332425) (lf 53332287332425)) (node (lf 2039929) (lf 6272640672762163413028) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 1135014320024813612) (lf 1269787) (lf 1269787)) (node (lf 12685107373) (lf 819749693805723692) (lf 12685107373) (lf 12685107373)) (node (lf 53332555800657) (lf 1044957720505810986) (lf 53332555800657) (lf 53332555800657)) (node (lf 2105591) (lf 1098968476817227812) (lf 2105591) (lf 2105591))) (node (node (lf 88255274414894044227608610) (lf 1008922877850550356) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 50033081278475) (lf 981884780365135924) (lf 50033081278475) (lf 50033081278475)) (node (lf 66528037642313) (lf 1098993765584724050) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326245) (lf 828760193877082162) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1220741) (lf 3228009) (lf 990907372917162066) (lf 1220741)) (node (lf 846771849111306380) (lf 1135023662652096528) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 64327403610195) (lf 123159932829786) (lf 64327403610195) (lf 64327403610195)) (node (lf 7986896979) (lf 738671708655091732) (lf 7986896979) (lf 7986896979))) (node (node (lf 10035389081661512728588) (lf 878294296783290396) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 93696104730989123407855654) (lf 100066832859176) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733439131) (lf 1004418175557320724) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153058410315284712) (lf 7674611236765148987428) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 18143888187405) (lf 878304194132918326) (lf 18143888187405) (lf 18143888187405)) (node (lf 17181409464) (lf 7896107278036934131756) (lf 17181409464) (lf 17181409464)) (node (lf 13060808272824844976162) (lf 1004411580903374904) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 8657969249) (lf 828753598149492774) (lf 8657969249) (lf 8657969249))) (node (node (lf 100617059377319) (lf 1135039058432458864) (lf 100617059377319) (lf 100617059377319)) (node (lf 100949364644900102929465358) (lf 1080980466318344244) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 128108474212521) (lf 1099005860212703327) (lf 128108474212521) (lf 128108474212521)) (node (lf 3506487) (lf 9003056040948131495986) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208417415) (lf 3424633) (lf 11208417415) (lf 11208417415)) (node (lf 1071952929991475342) (lf 95667980976156) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327672045589) (lf 8265105231896812109908) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727329415253) (lf 7305712375291212873748) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 29139004465171) (lf 878296496611885096) (lf 29139004465171) (lf 29139004465171)) (node (lf 66524279119913) (lf 136350717116456) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725718605853) (lf 1004413778584485924) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846315739) (lf 9002812838871671652388) (lf 16846315739) (lf 16846315739))) (node (node (lf 846763051944411276) (lf 1116999922454822970) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 43435608825863) (lf 9298113870836938735660) (lf 43435608825863) (lf 43435608825863)) (node (lf 1876069) (lf 1004417079401119814) (lf 1876069) (lf 1876069)) (node (lf 3260675) (lf 1044926379995103270) (lf 3260675) (lf 3260675))) (node (node (lf 7046766629) (lf 1080956277062172688) (lf 7046766629) (lf 7046766629)) (node (lf 44535523123217) (lf 8265042167208377647162) (lf 44535523123217) (lf 44535523123217)) (node (lf 8255266891) (lf 7674584201973245181964) (lf 8255266891) (lf 8255266891)) (node (lf 3211591) (lf 990893079266000952) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 90119) (lf 3227987) (lf 9003056046445689634876) (lf 90119)) (node (lf 6862972516324592599178) (lf 1080959575597105168) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 131956429430984) (lf 8265069196502723313736) (lf 131956429430984) (lf 131956429430984)) (node (lf 7449731119) (lf 828739303156154380) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624500363) (lf 92369915805712) (lf 13624500363) (lf 13624500363)) (node (lf 1089973376418857106) (lf 6420241649148895789096) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 118211661586583) (lf 1004393985764278284) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147479) (lf 936830093601931284) (lf 8121147479) (lf 8121147479))) (node (node (lf 1499287) (lf 878297596391964716) (lf 1499287) (lf 1499287)) (node (lf 846779546229620890) (lf 6715398563727063498796) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1135028616763703452) (lf 1004423674323501094) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 141304224719037) (lf 9002920925262728740900) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 6509830161) (lf 16644595832) (lf 6509830161) (lf 6509830161)) (node (lf 57730333745223) (lf 131953073193006) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040927463) (lf 1004418179583852624) (lf 16040927463) (lf 16040927463)) (node (lf 3490077) (lf 8560235099588448108586) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597579) (lf 3440993) (lf 1044946171204403274) (lf 1597579)) (node (lf 7315234853) (lf 1135017065582231568) (lf 7315234853) (lf 7315234853)) (node (lf 120410819158163) (lf 136353267253326) (lf 120410819158163) (lf 120410819158163)) (node (lf 7584194641) (lf 76973062422540) (lf 7584194641) (lf 7584194641))) (node (node (lf 3154255887) (lf 116561319460880) (lf 3154255887) (lf 3154255887)) (node (lf 64325255864341) (lf 7895990182247599030312) (lf 64325255864341) (lf 64325255864341)) (node (lf 103972048137830297584173128) (lf 738671709124853780) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 66528305946681) (lf 7453232293481722200100) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3959644179) (lf 13087653934) (lf 3959644179) (lf 3959644179)) (node (lf 139100906021021) (lf 1008900880973856812) (lf 139100906021021) (lf 139100906021021)) (node (lf 106390194929471083827036192) (lf 1004406082942500914) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2056431) (lf 9003056033251550101540) (lf 2056431) (lf 2056431))) (node (node (lf 774711505958748292) (lf 981902379597906006) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1486246157188947978) (lf 1008916274136809524) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 108807751488355205487820872) (lf 127550328864831) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3326247) (lf 8117459203021131530290) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074183301) (lf 3195245) (lf 8560280157574954451026) (lf 11074183301)) (node (lf 846771849111306380) (lf 6346436651858344083484) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 51132995624981) (lf 131956428636256) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846332147) (lf 6567788569145960087572) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570453523) (lf 13087506460) (lf 5570453523) (lf 5570453523)) (node (lf 101717107957911) (lf 8855274917277769089064) (lf 101717107957911) (lf 101717107957911)) (node (lf 120410684874907) (lf 1044957719029415956) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153058410315186360) (lf 8560054952304818077732) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 51131384569869) (lf 1080963977066709046) (lf 51131384569869) (lf 51131384569869)) (node (lf 1663171) (lf 113261241024556) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 1004423675531460664) (lf 1876163) (lf 1876163)) (node (lf 2105597) (lf 846767996659007526) (lf 2105597) (lf 2105597))) (node (node (lf 6715398561535624495238) (lf 774704900767711248) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 131405666967751) (lf 1080987063388209204) (lf 131405666967751) (lf 131405666967751)) (node (lf 136904835670185) (lf 6051198665889813790732) (lf 136904835670185) (lf 136904835670185)) (node (lf 3440955) (lf 7453376419664914595896) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1646725) (lf 3219847) (lf 1646725) (lf 1646725)) (node (lf 3154452497) (lf 102265050841116) (lf 3154452497) (lf 3154452497)) (node (lf 121510330785941) (lf 9150593983432754987092) (lf 121510330785941) (lf 121510330785941)) (node (lf 66528305913909) (lf 8560090972305744085012) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10182981046450943836164) (lf 878301994170105896) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12416639145) (lf 8265096200508301541416) (lf 12416639145) (lf 12416639145)) (node (lf 68725718556701) (lf 122606553071652) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846119099) (lf 828752497295687716) (lf 16846119099) (lf 16846119099))) (node (node (lf 270359) (lf 963880277192015907) (lf 270359) (lf 270359)) (node (lf 12027736546106405347334) (lf 9298167914032467279916) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7047258149) (lf 1004423676470984774) (lf 7047258149) (lf 7047258149)) (node (lf 3326211) (lf 1044926380263669798) (lf 3326211) (lf 3326211))) (node (node (lf 11342766245) (lf 94561490010128) (lf 11342766245) (lf 11342766245)) (node (lf 62128917192777) (lf 117660227125306) (lf 62128917192777) (lf 62128917192777)) (node (lf 16846250187) (lf 8560027917512914272268) (lf 16846250187) (lf 16846250187)) (node (lf 3490121) (lf 1044936275868319800) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 9518673074317735018500) (lf 3424599) (lf 8560226107782356140102) (lf 9518673074317735018500)) (node (lf 8633913991695749628042) (lf 426000) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 50033483997203) (lf 9298113886230101524552) (lf 50033483997203) (lf 50033483997203)) (node (lf 16175194287) (lf 8560136003903971360780) (lf 16175194287) (lf 16175194287))) (node (node (lf 24740957921293) (lf 10939170832) (lf 24740957921293) (lf 24740957921293)) (node (lf 31339638579221) (lf 7379472340983537303592) (lf 31339638579221) (lf 31339638579221)) (node (lf 1108007568553853078) (lf 1004406080392364044) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712130803) (lf 9002956945263654748180) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159239) (lf 900827139401121836) (lf 12282159239) (lf 12282159239)) (node (lf 1548349) (lf 7600842279266732589100) (lf 1548349) (lf 1548349)) (node (lf 778331) (lf 1004400584847409194) (lf 778331) (lf 778331)) (node (lf 1153060609606975676) (lf 9002947946860493013028) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 417827) (lf 1008919577168183374) (lf 417827) (lf 417827)) (node (lf 12101532535098593321030) (lf 9298113871936450363438) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 16040911047) (lf 122609506025552) (lf 16040911047) (lf 16040911047)) (node (lf 3473695) (lf 1098971775352111146) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1089541) (lf 3539297) (lf 9003056054142271029322) (lf 1089541)) (node (lf 33538124849165) (lf 15033171984) (lf 33538124849165) (lf 33538124849165)) (node (lf 8929206034056162730178) (lf 123159530176596) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 140753663541480) (lf 9003056020057410568204) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5301985295) (lf 123158389325840) (lf 5301985295) (lf 5301985295)) (node (lf 64324987297813) (lf 837761893560385576) (lf 64324987297813) (lf 64324987297813)) (node (lf 51133398278219) (lf 1004400583371014164) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643749955258445950943288) (lf 8117315080136474017828) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12550643867) (lf 1597492) (lf 12550643867) (lf 12550643867)) (node (lf 139100905906333) (lf 8264961094718503436332) (lf 139100905906333) (lf 139100905906333)) (node (lf 843877) (lf 1004418177570586674) (lf 843877) (lf 843877)) (node (lf 1958111) (lf 765703203366191142) (lf 1958111) (lf 1958111))) (node (node (lf 1026915284114751620) (lf 1117010368419266646) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 981897982089117834) (lf 14630469684) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 108807751488355205353373736) (lf 14966161496) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3326251) (lf 8560226096787239862322) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4765048839) (lf 3285391) (lf 1044956066809086040) (lf 4765048839)) (node (lf 96218744414351) (lf 92369446043676) (lf 96218744414351) (lf 96218744414351)) (node (lf 6241853525) (lf 138554572243056) (lf 6241853525) (lf 6241853525)) (node (lf 16577880243) (lf 747678909252026388) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161191059) (lf 981891931620196380) (lf 14161191059) (lf 14161191059)) (node (lf 828762948696850582) (lf 9150485872852442087464) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 9224371956933029609626) (lf 1099000914557960212) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615707) (lf 6936777502612443775012) (lf 8389615707) (lf 8389615707))) (node (node (lf 86322065875085) (lf 1135014320695902262) (lf 86322065875085) (lf 86322065875085)) (node (lf 178127595274312) (lf 123156845821996) (lf 178127595274312) (lf 178127595274312)) (node (lf 1892547) (lf 1004411581171810364) (lf 1892547) (lf 1892547)) (node (lf 17248952545) (lf 8560199068592405823526) (lf 17248952545) (lf 17248952545))) (node (node (lf 8486322024707295297670) (lf 783718697226534928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092566125297862) (lf 7822320307239519846454) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9150634525732254580904) (lf 9002677717688710758412) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3547567) (lf 936849883469054008) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1138699) (lf 3441021) (lf 1138699) (lf 1138699)) (node (lf 7583670313) (lf 116558702215196) (lf 7583670313) (lf 7583670313)) (node (lf 120960574963860) (lf 8265123247394833252438) (lf 120960574963860) (lf 120960574963860)) (node (lf 112434676543674628493180980) (lf 7748461254658811691028) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10182981059645553156100) (lf 927848736896958504) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 2039993) (lf 8043744278822639026216) (lf 2039993) (lf 2039993)) (node (lf 123709890977949) (lf 122606553235492) (lf 123709890977949) (lf 123709890977949)) (node (lf 70926889492573) (lf 846766895805202468) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 778267) (lf 1117002671837872200) (lf 778267) (lf 778267)) (node (lf 113812943986823) (lf 837765192095268910) (lf 113812943986823) (lf 113812943986823)) (node (lf 958565) (lf 1098987168514957382) (lf 958565) (lf 958565)) (node (lf 3244301) (lf 7305739408983605051434) (lf 3244301) (lf 3244301))) (node (node (lf 12416524453) (lf 11543085072) (lf 12416524453) (lf 12416524453)) (node (lf 12396716473473078771784) (lf 136351925076026) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 68727060930605) (lf 8560036924712169029644) (lf 68727060930605) (lf 68727060930605)) (node (lf 3293515) (lf 909830484728037436) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1335429) (lf 3277145) (lf 108858899628102) (lf 1335429)) (node (lf 3020251149) (lf 12214255632) (lf 3020251149) (lf 3020251149)) (node (lf 12470404365078758055954) (lf 9150593976835685220424) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 16040911023) (lf 891789699281633292) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887652997286160605188) (lf 102265520603152) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 64325524299827) (lf 7895981175048344272936) (lf 64325524299827) (lf 64325524299827)) (node (lf 66526426882133) (lf 76972190007308) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577880279) (lf 9003001981259928535060) (lf 16577880279) (lf 16577880279))) (node (node (lf 12416376981) (lf 981891932693938220) (lf 12416376981) (lf 12416376981)) (node (lf 33538661785629) (lf 8264925065921484406828) (lf 33538661785629) (lf 33538661785629)) (node (lf 1827035) (lf 1004413778987139114) (lf 1827035) (lf 1827035)) (node (lf 1007735) (lf 9002956954059747770404) (lf 1007735) (lf 1007735))) (node (node (lf 1466531) (lf 963886874261880867) (lf 1466531) (lf 1466531)) (node (lf 15638077641) (lf 9298239972726016966702) (lf 15638077641) (lf 15638077641)) (node (lf 15503777959) (lf 1004423677276291154) (lf 15503777959) (lf 15503777959)) (node (lf 3195173) (lf 6936804531906789441586) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483200005) (lf 3309923) (lf 1098992666073038928) (lf 2483200005)) (node (lf 103915460059301) (lf 1080977167783411728) (lf 103915460059301) (lf 103915460059301)) (node (lf 8929206034056095482002) (lf 123159664394326) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 140753663492304) (lf 6567779561946705330196) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 13892968591) (lf 136352529055760) (lf 13892968591) (lf 13892968591)) (node (lf 1499191) (lf 1008898681950601256) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 909808494965243924) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 113643749955257345633878072) (lf 6567806592340562624548) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14698111115) (lf 123158389325876) (lf 14698111115) (lf 14698111115)) (node (lf 516143) (lf 8264979109117012951084) (lf 516143) (lf 516143)) (node (lf 942183) (lf 122607492759602) (lf 942183) (lf 942183)) (node (lf 8658067569) (lf 9002812839971183280166) (lf 8658067569) (lf 8658067569))) (node (node (lf 56628540153895) (lf 1080987066810892384) (lf 56628540153895) (lf 56628540153895)) (node (lf 1695823) (lf 16912449588) (lf 1695823) (lf 1695823)) (node (lf 136905372803301) (lf 122610311331932) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375413) (lf 990889780731117618) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1368199) (lf 3309941) (lf 9003056064037875679324) (lf 1368199)) (node (lf 96218677297294) (lf 6420241642551826022428) (lf 96218677297294) (lf 96218677297294)) (node (lf 5973385237) (lf 8265105228598277226574) (lf 5973385237) (lf 5973385237)) (node (lf 9224480056519836713138) (lf 7748398204264028389396) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161240211) (lf 1116999920441557020) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 117659019165736) (lf 1515577) (lf 1515577)) (node (lf 68725987057755) (lf 1004400584444756004) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599027) (lf 7748434241857140441124) (lf 16980599027) (lf 16980599027))) (node (node (lf 103914386137229) (lf 963877535123947578) (lf 103914386137229) (lf 103914386137229)) (node (lf 178127595274244) (lf 8265069181109560524844) (lf 178127595274244) (lf 178127595274244)) (node (lf 1990851) (lf 1044957721713770556) (lf 1990851) (lf 1990851)) (node (lf 3187075) (lf 9002947947960004640806) (lf 3187075) (lf 3187075))) (node (node (lf 3825541159) (lf 11274616848) (lf 3825541159) (lf 3825541159)) (node (lf 8781650092016033906830) (lf 131953610063926) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449976939) (lf 6789140486433576091660) (lf 7449976939) (lf 7449976939)) (node (lf 3260741) (lf 9002947957855609290808) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9597722763) (lf 3408255) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 131951865233436) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 122605479125012) (lf 1761367) (lf 1761367)) (node (lf 9298276040563618513108) (lf 9002857866071852417044) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14295474325) (lf 1008913530189774888) (lf 14295474325) (lf 14295474325)) (node (lf 94905178124558541550665770) (lf 9298122875837170237480) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139103322218709) (lf 1004400584578973734) (lf 139103322218709) (lf 139103322218709)) (node (lf 68726792364093) (lf 7453376408669798318116) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1269903) (lf 14228676692) (lf 1269903) (lf 1269903)) (node (lf 8486430125394151096454) (lf 100067235512366) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241445) (lf 111057050468426) (lf 15638241445) (lf 15638241445)) (node (lf 3178773) (lf 828755797172748330) (lf 3178773) (lf 3178773))) (node (node (lf 1044936279962468516) (lf 981879282806915088) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 123709085573321) (lf 113263120072776) (lf 123709085573321) (lf 123709085573321)) (node (lf 13429788193594314407980) (lf 8560054939110678544396) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3457359) (lf 936852083834486844) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 90117) (lf 3244369) (lf 103361341489212) (lf 90117)) (node (lf 102816082665643) (lf 95661001654288) (lf 102816082665643) (lf 102816082665643)) (node (lf 131955422773448) (lf 131954818023496) (lf 131955422773448) (lf 131955422773448)) (node (lf 7584210991) (lf 9002812825677532119052) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624270987) (lf 107213926793251) (lf 13624270987) (lf 13624270987)) (node (lf 837769598262853778) (lf 8043735265026314502172) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 103367511432038939215151126) (lf 122609103093823) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135043461982748884) (lf 909808494495481876) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 5838921751) (lf 1134999476013858856) (lf 5838921751) (lf 5838921751)) (node (lf 103916399583387) (lf 9298239969427482083368) (lf 103916399583387) (lf 103916399583387)) (node (lf 1008927827197329564) (lf 1004417077253636134) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 139105067245757) (lf 9002902910864219226148) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 122056126677134) (lf 16107044899) (lf 122056126677134) (lf 122056126677134)) (node (lf 5973286983) (lf 9150485876150976970798) (lf 5973286983) (lf 5973286983)) (node (lf 7047274567) (lf 122609103372362) (lf 7047274567) (lf 7047274567)) (node (lf 3375389) (lf 8560199070791429079082) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597575) (lf 3318163) (lf 945866978328461386) (lf 1597575)) (node (lf 59926403964941) (lf 13422362640) (lf 59926403964941) (lf 59926403964941)) (node (lf 133605092925651) (lf 119860592590926) (lf 133605092925651) (lf 133605092925651)) (node (lf 70926084186217) (lf 945832893468000268) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 774704907278172292) (lf 1597456) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 64325524332597) (lf 9297933724652820332584) (lf 64325524332597) (lf 64325524332597)) (node (lf 66526963769429) (lf 122604942622732) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528440295513) (lf 6567788577942053109796) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1946378259) (lf 107214061076526) (lf 1946378259) (lf 1946378259)) (node (lf 12685107357) (lf 900814488306352172) (lf 12685107357) (lf 12685107357)) (node (lf 106390194929471084095537232) (lf 122606955888682) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2105583) (lf 990882085223497764) (lf 2105583) (lf 2105583))) (node (node (lf 88255274378863047984037892) (lf 1080980466318344227) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1486246157188972619) (lf 12482723892) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 66528037642281) (lf 1099000918718709842) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162407) (lf 9002839868166017318962) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1351813) (lf 3309929) (lf 1044950569250914386) (lf 1351813)) (node (lf 103365704237220) (lf 1117024657037197328) (lf 103365704237220) (lf 103365704237220)) (node (lf 48933972369429) (lf 131956025983066) (lf 48933972369429) (lf 48933972369429)) (node (lf 8255332435) (lf 8560027921910960783380) (lf 8255332435) (lf 8255332435))) (node (node (lf 1204243) (lf 878296495806578716) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 8855256902879259574312) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139083) (lf 81370236518420) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445854497302812360888) (lf 7748398213060121411620) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 33537050976269) (lf 13087719478) (lf 33537050976269) (lf 33537050976269)) (node (lf 2097340) (lf 8855337969871575646252) (lf 2097340) (lf 2097340)) (node (lf 1892581) (lf 1004417078461595704) (lf 1892581) (lf 1892581)) (node (lf 17249050873) (lf 9002839861568947552294) (lf 17249050873) (lf 17249050873))) (node (node (lf 96218610196615) (lf 1135043456478969976) (lf 96218610196615) (lf 96218610196615)) (node (lf 100949364644900102929432590) (lf 1080981565829988404) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136905372803273) (lf 1099005867393450088) (lf 136905372803273) (lf 136905372803273)) (node (lf 3522871) (lf 1098976173398786098) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13356032135) (lf 3449251) (lf 13356032135) (lf 13356032135)) (node (lf 3154485289) (lf 10469408796) (lf 3154485289) (lf 3154485289)) (node (lf 7852433429) (lf 9150548947436481200212) (lf 7852433429) (lf 7852433429)) (node (lf 68727329415221) (lf 7674647256766074994708) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 46731190509587) (lf 92362466721827) (lf 46731190509587) (lf 46731190509587)) (node (lf 12416639145) (lf 138549740404776) (lf 12416639145) (lf 12416639145)) (node (lf 68725987057749) (lf 1004417077119418404) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846315707) (lf 6936804524210208047140) (lf 16846315707) (lf 16846315707))) (node (node (lf 990878240020267148) (lf 1135014320964337722) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 47834057990151) (lf 8855401020266358947884) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315726437) (lf 1004418178912763974) (lf 7315726437) (lf 7315726437)) (node (lf 3285391) (lf 91266713583654) (lf 3285391) (lf 3285391))) (node (node (lf 57728185999397) (lf 1116985074618007568) (lf 57728185999397) (lf 57728185999397)) (node (lf 62128917192783) (lf 9150485882748046737466) (lf 62128917192783) (lf 62128917192783)) (node (lf 7181262891) (lf 7748371178268217606156) (lf 7181262891) (lf 7181262891)) (node (lf 3260743) (lf 1044936275599753272) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 155655) (lf 3277139) (lf 909835982286176326) (lf 155655)) (node (lf 8633913991695816810658) (lf 1116988373152940048) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1728595) (lf 7896161336625625464904) (lf 1728595) (lf 1728595)) (node (lf 16175194347) (lf 828739304498331660) (lf 16175194347) (lf 16175194347))) (node (node (lf 7453250302387237781643) (lf 107213658325008) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8929061901273685835922) (lf 774711498374479912) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1108007568553951430) (lf 1004396184787566604) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121147447) (lf 9002947938064399990804) (lf 8121147447) (lf 8121147447))) (node (node (lf 1761431) (lf 107213926858796) (lf 1761431) (lf 1761431)) (node (lf 1126003273486450842) (lf 6862972516317008347180) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1135030266232471708) (lf 1044957720237375526) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 141304224522429) (lf 936838888352776228) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 303139) (lf 16912449571) (lf 303139) (lf 303139)) (node (lf 5973352521) (lf 136351119769646) (lf 5973352521) (lf 5973352521)) (node (lf 16577798375) (lf 122609505861712) (lf 16577798375) (lf 16577798375)) (node (lf 3522845) (lf 9002956957358282653738) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335443) (lf 3473761) (lf 111057922883658) (lf 1335443)) (node (lf 4094009357) (lf 13825064976) (lf 4094009357) (lf 4094009357)) (node (lf 133604958691475) (lf 138552290541646) (lf 133604958691475) (lf 133604958691475)) (node (lf 7584161873) (lf 1098955282677694476) (lf 7584161873) (lf 7584161873))) (node (node (lf 5301739535) (lf 117660831105040) (lf 5301739535) (lf 5301739535)) (node (lf 33538661720085) (lf 8264925063722461151272) (lf 33538661720085) (lf 33538661720085)) (node (lf 12691792317210438565960) (lf 1004392886789505044) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 70926621024345) (lf 7674593222366639472676) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 6107389979) (lf 1116999921649516590) (lf 6107389979) (lf 6107389979)) (node (lf 12684992669) (lf 1080958476085526572) (lf 12684992669) (lf 12684992669)) (node (lf 123709958095056) (lf 1004411580500721714) (lf 123709958095056) (lf 123709958095056)) (node (lf 2056415) (lf 1098968476817391652) (lf 2056415) (lf 2056415))) (node (node (lf 1026915284316102818) (lf 1008923975214694486) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 129207314800843) (lf 1135017065582231604) (lf 129207314800843) (lf 129207314800843)) (node (lf 108807751488355205487820840) (lf 127550328922200) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3162411) (lf 9002902918560800620594) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1105927) (lf 3244397) (lf 9003002015344788996178) (lf 1105927)) (node (lf 103365704188044) (lf 756690502795198492) (lf 103365704188044) (lf 103365704188044)) (node (lf 7852433491) (lf 136354475212896) (lf 7852433491) (lf 7852433491)) (node (lf 16443662547) (lf 7674593213570546450452) (lf 16443662547) (lf 16443662547))) (node (node (lf 10134659219) (lf 927848736091652124) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669491) (lf 9150422822457658785832) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675210) (lf 81371108990996) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153058410180968632) (lf 765702103854563364) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 85835946946058649289785356) (lf 1080971125167358006) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1728707) (lf 116559775957036) (lf 1728707) (lf 1728707)) (node (lf 1876131) (lf 1044957721445335096) (lf 1876131) (lf 1876131)) (node (lf 17249018097) (lf 9002857875967457067046) (lf 17249018097) (lf 17249018097))) (node (node (lf 8486322024707362447522) (lf 10469212176) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 114912858267791) (lf 1135030259721961524) (lf 114912858267791) (lf 114912858267791)) (node (lf 9150666052579048063176) (lf 7305577262904345001996) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3506491) (lf 891813887195267128) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13490266245) (lf 3375485) (lf 13490266245) (lf 13490266245)) (node (lf 7583686697) (lf 109961632350236) (lf 7583686697) (lf 7583686697)) (node (lf 134704470319253) (lf 9150666041026793046100) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727329169461) (lf 801722104780570644) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10182981059645553156114) (lf 837761900606865448) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 16711622839) (lf 8855392010868080934952) (lf 16711622839) (lf 16711622839)) (node (lf 12839492374438441861204) (lf 1004423674189283364) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9298289549712696230074) (lf 8560118002699601379364) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 516129) (lf 963880284506996808) (lf 516129) (lf 516129)) (node (lf 12027736550504451858438) (lf 9150666019036560490540) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7852630117) (lf 1044957722384859206) (lf 7852630117) (lf 7852630117)) (node (lf 3350935) (lf 9003056034351061729318) (lf 3350935) (lf 3350935))) (node (node (lf 12416524455) (lf 819749693805658128) (lf 12416524455) (lf 12416524455)) (node (lf 53331750363153) (lf 119859250413626) (lf 53331750363153) (lf 53331750363153)) (node (lf 16846250155) (lf 738667311950757900) (lf 16846250155) (lf 16846250155)) (node (lf 3162443) (lf 9003056044246666379320) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1106053) (lf 3490135) (lf 945864779305205830) (lf 1106053)) (node (lf 1417261) (lf 116553870114832) (lf 1417261) (lf 1417261)) (node (lf 63228026216531) (lf 8265105225299742343240) (lf 63228026216531) (lf 63228026216531)) (node (lf 16040943823) (lf 846753703007846412) (lf 16040943823) (lf 16040943823))) (node (node (lf 9887652990688889487364) (lf 13086654480) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 64325255864371) (lf 94569274638376) (lf 64325255864371) (lf 64325255864371)) (node (lf 9076798001593970114710) (lf 1004411577950584844) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130791) (lf 990873288056700948) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642887) (lf 13087637548) (lf 14429642887) (lf 14429642887)) (node (lf 33539064504349) (lf 7822203208151649861676) (lf 33539064504349) (lf 33539064504349)) (node (lf 778327) (lf 1004403883382341674) (lf 778327) (lf 778327)) (node (lf 9445872513900345000124) (lf 945846087607533604) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1351843) (lf 1080977171206242382) (lf 1351843) (lf 1351843)) (node (lf 128107132035271) (lf 8855419035764380090414) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911015) (lf 1099000918584492112) (lf 16040911015) (lf 16040911015)) (node (lf 3490079) (lf 1044928579286925354) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409392645) (lf 3162467) (lf 8560235120479169036368) (lf 1409392645)) (node (lf 59927477723173) (lf 16107044880) (lf 59927477723173) (lf 59927477723173)) (node (lf 8043744303020015894674) (lf 136353669906516) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507124957392) (lf 1098955282677858316) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 11745222795) (lf 131952334995472) (lf 11745222795) (lf 11745222795)) (node (lf 93091568025198314593337380) (lf 900812289283096616) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 67626206978131) (lf 1004403881905946644) (lf 67626206978131) (lf 67626206978131)) (node (lf 113643749955258445950812216) (lf 8560036937906308562980) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14698127515) (lf 113262784528436) (lf 14698127515) (lf 14698127515)) (node (lf 1135011022429847708) (lf 8855256905078282829868) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 876645) (lf 122607492595762) (lf 876645) (lf 876645)) (node (lf 1153058960071049438) (lf 9002776811174164250662) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 1368103) (lf 1135024766928781398) (lf 1368103) (lf 1368103)) (node (lf 1053955576127045770) (lf 15033172020) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 136905372803303) (lf 134148203995224) (lf 136905372803303) (lf 136905372803303)) (node (lf 3211569) (lf 9002947954557074407474) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9666409167489918418951) (lf 3482023) (lf 127550597431384) (lf 9666409167489918418951)) (node (lf 131403384971431) (lf 8855193845887406506012) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672078421) (lf 138555109113976) (lf 64327672078421) (lf 64327672078421)) (node (lf 16846315731) (lf 9002758786880050085908) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013723795) (lf 1008913529384468508) (lf 12013723795) (lf 12013723795)) (node (lf 1107986675685277846) (lf 9298059825442386935848) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 9224371956382669815962) (lf 747687702325149732) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615675) (lf 7305712384087305895972) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914386186381) (lf 13087752250) (lf 103914386186381) (lf 103914386186381)) (node (lf 178126521434116) (lf 131952938975276) (lf 178126521434116) (lf 178126521434116)) (node (lf 1892515) (lf 1004413780195098684) (lf 1892515) (lf 1892515)) (node (lf 2105585) (lf 936839987864404006) (lf 2105585) (lf 2105585))) (node (node (lf 1384489) (lf 92362466721808) (lf 1384489) (lf 1384489)) (node (lf 8191291231262545068174) (lf 8265042165009354391606) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9150666052579047833768) (lf 6125057699778824273932) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3178821) (lf 8117504242315940200504) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2885787659) (lf 3539325) (lf 2885787659) (lf 2885787659)) (node (lf 7583670289) (lf 117658213859356) (lf 7583670289) (lf 7583670289)) (node (lf 134154714497172) (lf 9298167937122211463254) (lf 134154714497172) (lf 134154714497172)) (node (lf 139104933028053) (lf 828743701202665492) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10537312403) (lf 963877533915988008) (lf 10537312403) (lf 10537312403)) (node (lf 16711622825) (lf 8265105207707556298792) (lf 16711622825) (lf 16711622825)) (node (lf 139103053766869) (lf 1098968476817285156) (lf 139103053766869) (lf 139103053766869)) (node (lf 70926889492541) (lf 8560136017098110894116) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 778263) (lf 13825761358) (lf 778263) (lf 778263)) (node (lf 127008023109831) (lf 11677368366) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852564517) (lf 1099000917913403462) (lf 7852564517) (lf 7852564517)) (node (lf 3293453) (lf 7748461266753439596586) (lf 3293453) (lf 3293453))) (node (node (lf 128105521160357) (lf 927836086473162768) (lf 128105521160357) (lf 128105521160357)) (node (lf 12396644407632502259728) (lf 138550948364346) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 13429788193594314408036) (lf 747674511205515276) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359055) (lf 8560199080687033729084) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 1098987168514900038) (lf 1597573)) (node (lf 7315234859) (lf 954863182198259728) (lf 7315234859) (lf 7315234859)) (node (lf 12470512451469814947858) (lf 9298167929425630068808) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 16040714415) (lf 9002902897670079692812) (lf 16040714415) (lf 16040714415))) (node (node (lf 774704907278172292) (lf 107214866432016) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 29140480991253) (lf 8043555127638289121320) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332287348809) (lf 122604942458892) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577781975) (lf 1044916484659019796) (lf 16577781975) (lf 16577781975))) (node (node (lf 1515671) (lf 1080958479508570156) (lf 1515671) (lf 1515671)) (node (lf 68723570810925) (lf 8855220876281263800364) (lf 68723570810925) (lf 68723570810925)) (node (lf 1827031) (lf 1004418177033715754) (lf 1827031) (lf 1827031)) (node (lf 1007727) (lf 990882084149723172) (lf 1007727) (lf 1007727))) (node (node (lf 1351717) (lf 963886881576763476) (lf 1351717) (lf 1351717)) (node (lf 127557309112518) (lf 12214255668) (lf 127557309112518) (lf 127557309112518)) (node (lf 1908841) (lf 1044957723190165586) (lf 1908841) (lf 1908841)) (node (lf 3227941) (lf 7305739413381651562546) (lf 3227941) (lf 3227941)))) (node (node (node (lf 172037) (lf 3342691) (lf 1044949470007853136) (lf 172037)) (node (lf 95119232770189) (lf 963886874261880848) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 131955757547606) (lf 1744981) (lf 1744981)) (node (lf 1990771) (lf 7305649324896429572116) (lf 1990771) (lf 1990771))) (node (node (lf 927837190347636870) (lf 138549404860432) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 31339772796967) (lf 1080956277062271016) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357895706) (lf 1004413777510744084) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775456441) (lf 6789167521225479897124) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14698373275) (lf 131952334995508) (lf 14698373275) (lf 14698373275)) (node (lf 17248526521) (lf 8855274919476792344620) (lf 17248526521) (lf 17248526521)) (node (lf 942187) (lf 1098976173398679602) (lf 942187) (lf 942187)) (node (lf 8658067553) (lf 7674674288259443916838) (lf 8658067553) (lf 8658067553))) (node (node (lf 88859811120685952419553314) (lf 1117015865977405536) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 44535523139655) (lf 1080977167783411764) (lf 44535523139655) (lf 44535523139655)) (node (lf 132506789388489) (lf 1099000919389798492) (lf 132506789388489) (lf 132506789388489)) (node (lf 3391797) (lf 1044932977064869938) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1630343) (lf 3252619) (lf 1098999263142969436) (lf 1630343)) (node (lf 130853629149350) (lf 94568469331996) (lf 130853629149350) (lf 130853629149350)) (node (lf 64327403610133) (lf 8265123242996786741326) (lf 64327403610133) (lf 64327403610133)) (node (lf 2007157) (lf 765693307761541140) (lf 2007157) (lf 2007157))) (node (node (lf 14161436819) (lf 1135014318951071772) (lf 14161436819) (lf 14161436819)) (node (lf 31339772813353) (lf 119858042454056) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332555816989) (lf 1004403882979688484) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599019) (lf 801730899531415588) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506572181645) (lf 981891933633462330) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630279) (lf 8855364991469339918380) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 122608163848252) (lf 1990819) (lf 1990819)) (node (lf 3195139) (lf 945847187119161382) (lf 3195139) (lf 3195139))) (node (node (lf 7046766631) (lf 927833887449874448) (lf 7046766631) (lf 7046766631)) (node (lf 1712209) (lf 138550679928886) (lf 1712209) (lf 1712209)) (node (lf 8255283307) (lf 6936714439023520940044) (lf 8255283307) (lf 8255283307)) (node (lf 3293509) (lf 945857082723811384) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10403029131) (lf 3441023) (lf 10403029131) (lf 10403029131)) (node (lf 32439284441139) (lf 136349911810076) (lf 32439284441139) (lf 32439284441139)) (node (lf 48934106587207) (lf 122606552866852) (lf 48934106587207) (lf 48934106587207)) (node (lf 1135043461982863588) (lf 7453376399873705295892) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14295408773) (lf 1080956280485314600) (lf 14295408773) (lf 14295408773)) (node (lf 94905178124558541550665754) (lf 8855419032465845207080) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890928797) (lf 1004403883113906214) (lf 123709890928797) (lf 123709890928797)) (node (lf 114852675792889672658419772) (lf 7674737337554715590692) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1826971) (lf 14362894422) (lf 1826971) (lf 1826971)) (node (lf 8486466154191170060422) (lf 7822239238048180518958) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547813) (lf 122609103208522) (lf 16443547813) (lf 16443547813)) (node (lf 3227925) (lf 9002839863767970807850) (lf 3227925) (lf 3227925))) (node (node (lf 1400875) (lf 1008900880973791248) (lf 1400875) (lf 1400875)) (node (lf 132505178595529) (lf 116561655005256) (lf 132505178595529) (lf 132505178595529)) (node (lf 13429788191944845590572) (lf 765688909715030028) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3490127) (lf 945859281747066940) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 155653) (lf 3162451) (lf 1098981670956761148) (lf 155653)) (node (lf 96218878664843) (lf 819750793317302288) (lf 96218878664843) (lf 96218878664843)) (node (lf 131956429430990) (lf 138551887888456) (lf 131956429430990) (lf 131956429430990)) (node (lf 7449927759) (lf 7305739392490930634764) (lf 7449927759) (lf 7449927759))) (node (node (lf 11476885643) (lf 1597475) (lf 11476885643) (lf 11476885643)) (node (lf 1089973376620322978) (lf 9150539909450900865052) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 103367511432038939215052822) (lf 1004384090159480844) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023543) (lf 9002920916466635718676) (lf 2023543) (lf 2023543))) (node (node (lf 1237139) (lf 1135014319756378152) (lf 1237139) (lf 1237139)) (node (lf 138001394393259) (lf 9298275998224501112872) (lf 138001394393259) (lf 138001394393259)) (node (lf 9298167940976811344028) (lf 1004418176765280294) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 139105067049149) (lf 909817290588504100) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 2214830097) (lf 16107462768) (lf 2214830097) (lf 2214830097)) (node (lf 7047028807) (lf 9298059828740921819182) (lf 7047028807) (lf 7047028807)) (node (lf 7047274535) (lf 1098989367538212938) (lf 7047274535) (lf 7047274535)) (node (lf 3391773) (lf 8560226092389193351210) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1204363) (lf 3375457) (lf 9002956974950468698186) (lf 1204363)) (node (lf 4094009381) (lf 1080973869248479248) (lf 4094009381) (lf 4094009381)) (node (lf 118211795902611) (lf 123159127523406) (lf 118211795902611) (lf 118211795902611)) (node (lf 62129722695761) (lf 9002956940865608237068) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 94568470126724) (lf 113260637044752) (lf 94568470126724) (lf 94568470126724)) (node (lf 31339638464533) (lf 783718697629237288) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526426865737) (lf 1098955282677751820) (lf 66526426865737) (lf 66526426865737)) (node (lf 66528306077785) (lf 6789149506826970382372) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3959660571) (lf 900827139535339566) (lf 3959660571) (lf 3959660571)) (node (lf 16980091067) (lf 11543150636) (lf 16980091067) (lf 16980091067)) (node (lf 106390194929471084095537184) (lf 1098971775352168490) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105567) (lf 9003001990056021557284) (lf 2105567) (lf 2105567))) (node (node (lf 88255274414891845003001860) (lf 1117009268907638868) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1486237360290619402) (lf 13422362676) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 62129453998121) (lf 120952655151192) (lf 62129453998121) (lf 62129453998121)) (node (lf 3211559) (lf 846774592386596914) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000375941) (lf 3342697) (lf 115455969394770) (lf 10000375941)) (node (lf 95119165653132) (lf 1135039055815114768) (lf 95119165653132) (lf 95119165653132)) (node (lf 6241820755) (lf 136354072559706) (lf 6241820755) (lf 6241820755)) (node (lf 7718199347) (lf 738671709997269012) (lf 7718199347) (lf 7718199347))) (node (node (lf 3422724115) (lf 107212853116956) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 7379535391378320605224) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733373595) (lf 122605479329812) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153058410315284664) (lf 765702102512386084) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 51129237020685) (lf 963877534855512118) (lf 51129237020685) (lf 51129237020685)) (node (lf 2097336) (lf 9150485875051465343020) (lf 2097336) (lf 2097336)) (node (lf 1925349) (lf 1004418177973239864) (lf 1925349) (lf 1925349)) (node (lf 17249050865) (lf 846767995316830246) (lf 17249050865) (lf 17249050865))) (node (node (lf 127005338443943) (lf 1135043458626453624) (lf 127005338443943) (lf 127005338443943)) (node (lf 100949364644899552838074382) (lf 1135024762163740724) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 136905372803241) (lf 134148204101727) (lf 136905372803241) (lf 136905372803241)) (node (lf 3359035) (lf 846777890921480248) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1646727) (lf 3506553) (lf 1646727) (lf 1646727)) (node (lf 3154485265) (lf 1134992876326256668) (lf 3154485265) (lf 3154485265)) (node (lf 102762974726248130400632852) (lf 8265123246295321624660) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727597867093) (lf 7748434233061047418900) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 29139004465157) (lf 92369915904040) (lf 29139004465157) (lf 29139004465157)) (node (lf 1515703) (lf 8855364989270316662824) (lf 1515703) (lf 1515703)) (node (lf 53332555767837) (lf 1004418176631062564) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846250203) (lf 7674674287159932289060) (lf 16846250203) (lf 16846250203))) (node (node (lf 990895282651873428) (lf 13423108168) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12027736550504854519879) (lf 8855419034664868462636) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 7852597349) (lf 108858027212870) (lf 7852597349) (lf 7852597349)) (node (lf 3293443) (lf 1098969576328855590) (lf 3293443) (lf 3293443))) (node (node (lf 7046897705) (lf 1134999473395925008) (lf 7046897705) (lf 7046897705)) (node (lf 53331750412305) (lf 113262180548666) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040943819) (lf 738667310608580620) (lf 16040943819) (lf 16040943819)) (node (lf 3293511) (lf 101162318233656) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 286727) (lf 3490133) (lf 9002920943954426413126) (lf 286727)) (node (lf 8633859947400709554314) (lf 1135002771930857488) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 50033618231379) (lf 8265096218100487585864) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194343) (lf 9002839847275296391180) (lf 16175194343) (lf 16175194343))) (node (node (lf 1155085) (lf 94568939094032) (lf 1155085) (lf 1155085)) (node (lf 33538930286643) (lf 6715389554328785485864) (lf 33538930286643) (lf 33538930286643)) (node (lf 999917328870719638) (lf 1004400582834143244) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7986798647) (lf 945837291514511380) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282159251) (lf 878301994438541356) (lf 12282159251) (lf 12282159251)) (node (lf 1126003273486385306) (lf 7379481350381815316524) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1826911) (lf 122606687453222) (lf 1826911) (lf 1826911)) (node (lf 139104664395965) (lf 8560226089090658467876) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 319523) (lf 16913031292) (lf 319523) (lf 319523)) (node (lf 7047094345) (lf 138550143057966) (lf 7047094345) (lf 7047094345)) (node (lf 15638257863) (lf 1004423677142073424) (lf 15638257863) (lf 15638257863)) (node (lf 3359007) (lf 990885382684606506) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597587) (lf 3490145) (lf 1098989367538155594) (lf 1597587)) (node (lf 7315365933) (lf 14362001424) (lf 7315365933) (lf 7315365933)) (node (lf 133605361377491) (lf 117661971955796) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507192074449) (lf 9003001976861882023948) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5301723147) (lf 119859854393360) (lf 5301723147) (lf 5301723147)) (node (lf 64325524299813) (lf 8855220874082240544808) (lf 64325524299813) (lf 64325524299813)) (node (lf 12691900403601495457864) (lf 1004393986301149204) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 66527500640313) (lf 7748380198661611896868) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10537361555) (lf 107214597963828) (lf 10537361555) (lf 10537361555)) (node (lf 16980091053) (lf 1135001672419278892) (lf 16980091053) (lf 16980091053)) (node (lf 140752589668572) (lf 1004413779524010034) (lf 140752589668572) (lf 140752589668572)) (node (lf 2023663) (lf 765703202024013862) (lf 2023663) (lf 2023663))) (node (node (lf 8412490009117514285188) (lf 1008923977362178134) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 120410416439435) (lf 14227767348) (lf 120410416439435) (lf 120410416439435)) (node (lf 108807456308923179341512744) (lf 127558314950744) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3195179) (lf 8117477217419641045042) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4764852231) (lf 3309933) (lf 9003056058540317540434) (lf 4764852231)) (node (lf 1433647) (lf 6715371533333206204444) (lf 1433647) (lf 1433647)) (node (lf 5704933397) (lf 138553498501216) (lf 5704933397) (lf 5704933397)) (node (lf 16443662515) (lf 747678907909849108) (lf 16443662515) (lf 16443662515))) (node (node (lf 10403094675) (lf 954870333855924252) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 109962437656616) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191345281055680184474) (lf 122605479493652) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056315) (lf 9002776810074652622884) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663781805736280084) (lf 1116992774085738550) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 6778691657) (lf 117659287601196) (lf 6778691657) (lf 6778691657)) (node (lf 1925351) (lf 122607895412792) (lf 1925351) (lf 1925351)) (node (lf 17249018081) (lf 891803991590617126) (lf 17249018081) (lf 17249018081))) (node (node (lf 8486285992611741450374) (lf 1080949679992307728) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 131405532717255) (lf 1135039055815114804) (lf 131405532717255) (lf 131405532717255)) (node (lf 9150666052579048063144) (lf 7748299120674179547148) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3522875) (lf 7748542339243313807416) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1646761) (lf 3391869) (lf 1646761) (lf 1646761)) (node (lf 7583686673) (lf 9150485866255372320796) (lf 7583686673) (lf 7583686673)) (node (lf 134705007206549) (lf 9298239993616737894484) (lf 134705007206549) (lf 134705007206549)) (node (lf 112434676557187077582389332) (lf 9002812830075578630164) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10182981059645083369476) (lf 878304193193394216) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1515689) (lf 9150539916047970631720) (lf 1515689) (lf 1515689)) (node (lf 123709890978005) (lf 1044957720103157796) (lf 123709890978005) (lf 123709890978005)) (node (lf 2072701) (lf 828752498637864996) (lf 2072701) (lf 2072701))) (node (node (lf 778273) (lf 1008916278633300040) (lf 778273) (lf 778273)) (node (lf 118211393167559) (lf 9298239971626505338924) (lf 118211393167559) (lf 118211393167559)) (node (lf 893029) (lf 108858899685446) (lf 893029) (lf 893029)) (node (lf 3457287) (lf 1098969576329019430) (lf 3457287) (lf 3457287))) (node (node (lf 128105521160359) (lf 837764092583575568) (lf 128105521160359) (lf 128105521160359)) (node (lf 62127843385361) (lf 123157785346106) (lf 62127843385361) (lf 62127843385361)) (node (lf 15772246187) (lf 9002749775282748817420) (lf 15772246187) (lf 15772246187)) (node (lf 3195211) (lf 1098979471933669432) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1138821) (lf 3539287) (lf 990900775847395398) (lf 1138821)) (node (lf 3020251173) (lf 131948911951888) (lf 3020251173) (lf 3020251173)) (node (lf 50033618214931) (lf 9150548940839411433544) (lf 50033618214931) (lf 50033618214931)) (node (lf 16040943791) (lf 891789697939456012) (lf 16040943791) (lf 16040943791))) (node (node (lf 9887652997286160605194) (lf 100066497314832) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 33538661834789) (lf 7600833269868454576168) (lf 33538661834789) (lf 33538661834789)) (node (lf 53332287348821) (lf 1004413776973873164) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130775) (lf 1044916484390453268) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429905047) (lf 927848737165393964) (lf 14429905047) (lf 14429905047)) (node (lf 68723570860085) (lf 7895990184446622285868) (lf 68723570860085) (lf 68723570860085)) (node (lf 778319) (lf 1004406082405629994) (lf 778319) (lf 778319)) (node (lf 1153060609606779068) (lf 8560235096289913225252) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1368227) (lf 1117005970372755534) (lf 1368227) (lf 1368227)) (node (lf 14027399367) (lf 8855446057362144362542) (lf 14027399367) (lf 14027399367)) (node (lf 16577781959) (lf 115455096979538) (lf 16577781959) (lf 16577781959)) (node (lf 3522847) (lf 9003056036550084984874) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483134469) (lf 3195235) (lf 1044949469739286608) (lf 2483134469)) (node (lf 59926403915789) (lf 16643981328) (lf 59926403915789) (lf 59926403915789)) (node (lf 8929188018558074372242) (lf 138552693194836) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140753663541456) (lf 6125057704176870785044) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 13892706443) (lf 131954482479120) (lf 13892706443) (lf 13892706443)) (node (lf 93091568025198314593337364) (lf 11274715176) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 67626072694859) (lf 1004406080929234964) (lf 67626072694859) (lf 67626072694859)) (node (lf 113643491687329514818043960) (lf 747687705345048612) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14698111123) (lf 116561319460916) (lf 14698111123) (lf 14698111123)) (node (lf 516155) (lf 9297978762848117375020) (lf 516155) (lf 516155)) (node (lf 942181) (lf 1004423675128807474) (lf 942181) (lf 942181)) (node (lf 2105473) (lf 6789203551122010554406) (lf 2105473) (lf 2105473))) (node (node (lf 30239724216359) (lf 1008926176385433690) (lf 30239724216359) (lf 30239724216359)) (node (lf 1053962173196812426) (lf 16107044916) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 132506789404873) (lf 134155384815704) (lf 132506789404873) (lf 132506789404873)) (node (lf 3326257) (lf 945853784188928050) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1171591) (lf 3178869) (lf 1099005860212703320) (lf 1171591)) (node (lf 131403384971407) (lf 9150341751067296202780) (lf 131403384971407) (lf 131403384971407)) (node (lf 51133264076821) (lf 7896161339924160348238) (lf 51133264076821) (lf 51133264076821)) (node (lf 16846315699) (lf 6567806583544469602324) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161207443) (lf 1080953531236483100) (lf 14161207443) (lf 14161207443)) (node (lf 1107986675685179542) (lf 113260972589096) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1810525) (lf 1004393987374891044) (lf 1810525) (lf 1810525)) (node (lf 8255332443) (lf 7453286336677250744356) (lf 8255332443) (lf 8255332443))) (node (node (lf 121506572230797) (lf 927848738104918074) (lf 121506572230797) (lf 121506572230797)) (node (lf 178127595175940) (lf 136350985551916) (lf 178127595175940) (lf 178127595175940)) (node (lf 1990891) (lf 1004418178241675324) (lf 1990891) (lf 1990891)) (node (lf 2105569) (lf 8560226090190170095654) (lf 2105569) (lf 2105569))) (node (node (lf 2751782949) (lf 837761893560287248) (lf 2751782949) (lf 2751782949)) (node (lf 8781650092566125297806) (lf 113261912113206) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9150666052578913616040) (lf 6272631652368769122316) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3195205) (lf 8560226100085774745656) (lf 3195205) (lf 3195205)))) (node (node (node (lf 5033271307) (lf 3359103) (lf 5033271307) (lf 5033271307)) (node (lf 7583637521) (lf 119857237147676) (lf 7583637521) (lf 7583637521)) (node (lf 1098999269653364884) (lf 9298239996915272777818) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905641205973) (lf 9002839851673342902292) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14295408787) (lf 981891932425502760) (lf 14295408787) (lf 14295408787)) (node (lf 1531963) (lf 8855401018067335692328) (lf 1531963) (lf 1531963)) (node (lf 121510733455517) (lf 1099000915631702052) (lf 121510733455517) (lf 121510733455517)) (node (lf 68727329366109) (lf 846766897147379748) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 86441664369572614215221262) (lf 13826023502) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486466157489772093634) (lf 954858784151732270) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 827429) (lf 1004417079669555274) (lf 827429) (lf 827429)) (node (lf 3326221) (lf 828755795830571050) (lf 3326221) (lf 3326221))) (node (node (lf 15637749925) (lf 954857684640038928) (lf 15637749925) (lf 15637749925)) (node (lf 12396716465226540187664) (lf 8265105217603160948794) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 110016824881924623630630956) (lf 9002758782482003574796) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3408207) (lf 936852082492309564) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1138823) (lf 3490139) (lf 1098987168515063878) (lf 1138823)) (node (lf 24741897609229) (lf 1080963973643681808) (lf 24741897609229) (lf 24741897609229)) (node (lf 12470512453668838203410) (lf 9298276015816687157320) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 1974385) (lf 9002920912068589207564) (lf 1974385) (lf 1974385))) (node (node (lf 85771370446980) (lf 109962102112272) (lf 85771370446980) (lf 85771370446980)) (node (lf 64324987412517) (lf 8264916056523206393896) (lf 64324987412517) (lf 64324987412517)) (node (lf 66526963769431) (lf 1004423672578670604) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577650871) (lf 9003056024455457079316) (lf 16577650871) (lf 16577650871))) (node (node (lf 1515669) (lf 1080971124496269356) (lf 1515669) (lf 1515669)) (node (lf 68723570810909) (lf 9150368781461153497132) (lf 68723570810909) (lf 68723570810909)) (node (lf 1827023) (lf 122606955724842) (lf 1827023) (lf 1827023)) (node (lf 115457138689183988937637950) (lf 1044925280483475492) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 29140078370853) (lf 981901280086278228) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663051) (lf 954863182198259764) (lf 1663051) (lf 1663051)) (node (lf 66528037642343) (lf 115455969452114) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260709) (lf 7674674294856513683506) (lf 3260709) (lf 3260709)))) (node (node (node (lf 303109) (lf 3178857) (lf 9003056057440805912656) (lf 303109)) (node (lf 103915460059277) (lf 1080980466318344208) (lf 103915460059277) (lf 103915460059277)) (node (lf 51133264076883) (lf 136353804124246) (lf 51133264076883) (lf 51133264076883)) (node (lf 7852679251) (lf 7453223277486374420500) (lf 7852679251) (lf 7852679251))) (node (node (lf 1140973581) (lf 138551552344080) (lf 1140973581) (lf 1140973581)) (node (lf 31339772796951) (lf 1134999473396023336) (lf 31339772796951) (lf 31339772796951)) (node (lf 121510733439179) (lf 1004417076045676564) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905641238713) (lf 6936741473815424745508) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8043618171440365453450) (lf 131954482479156) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1540280) (lf 109962706092076) (lf 1540280) (lf 1540280)) (node (lf 876579) (lf 1099000916571226162) (lf 876579) (lf 876579)) (node (lf 8658034801) (lf 828753596807315494) (lf 8658034801) (lf 8658034801))) (node (node (lf 88859811084653856798556166) (lf 1117024659922944112) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 61028331806791) (lf 1117005965339246644) (lf 61028331806791) (lf 61028331806791)) (node (lf 132506789388457) (lf 127550597431391) (lf 132506789388457) (lf 132506789388457)) (node (lf 3359031) (lf 1098976173398622258) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208351879) (lf 3375481) (lf 1099005860212736104) (lf 11208351879)) (node (lf 130853629149326) (lf 8855211860285916020764) (lf 130853629149326) (lf 130853629149326)) (node (lf 7852499029) (lf 9150593980134220103758) (lf 7852499029) (lf 7852499029)) (node (lf 68727597867123) (lf 9002776801278559600660) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 7748434236364146507923) (lf 774711497837576227) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136309) (lf 123156577386536) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718605909) (lf 1004406082002976804) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599003) (lf 8560090981101837107236) (lf 16980599003) (lf 16980599003))) (node (node (lf 121508719730837) (lf 1080966176089964602) (lf 121508719730837) (lf 121508719730837)) (node (lf 47834058006599) (lf 8855392013067104190508) (lf 47834058006599) (lf 47834058006599)) (node (lf 1597603) (lf 1099000917242314812) (lf 1597603) (lf 1597603)) (node (lf 3219847) (lf 8560235097389424853030) (lf 3219847) (lf 3219847))) (node (node (lf 57728185999399) (lf 954855485616750608) (lf 57728185999399) (lf 57728185999399)) (node (lf 53331750412361) (lf 109963645616186) (lf 53331750412361) (lf 53331750412361)) (node (lf 7315742795) (lf 7305649320498383061004) (lf 7315742795) (lf 7315742795)) (node (lf 3342661) (lf 8117513249515194957880) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11476770955) (lf 3473791) (lf 11476770955) (lf 11476770955)) (node (lf 63225878470707) (lf 138548935098396) (lf 63225878470707) (lf 63225878470707)) (node (lf 65426915254355) (lf 122606687084582) (lf 65426915254355) (lf 65426915254355)) (node (lf 1135043461982863572) (lf 891794095985967124) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 954848892909928580) (lf 1080971124227833896) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 94905178124558541550600218) (lf 8855446054063609479208) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103322218653) (lf 1004406082137194534) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792889672658288700) (lf 891802892078989348) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1237135) (lf 14631329882) (lf 1237135) (lf 1237135)) (node (lf 8486466157489704943750) (lf 8855256906177794457646) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 134155989721252) (lf 1004423676739420234) (lf 134155989721252) (lf 134155989721252)) (node (lf 3277077) (lf 8560136020396645777450) (lf 3277077) (lf 3277077))) (node (node (lf 90068884532267570048622626) (lf 1080958476085461008) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 132506252353743) (lf 117661166649416) (lf 132506252353743) (lf 132506252353743)) (node (lf 13429788193594314358828) (lf 6789203536828359393292) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3539279) (lf 8560235109484052758588) (lf 3539279) (lf 3539279)))))) (node (node (node (node (node (lf 286725) (lf 3195219) (lf 1044938474891575356) (lf 286725)) (node (lf 102816082649227) (lf 11677319184) (lf 102816082649227) (lf 102816082649227)) (node (lf 1080987069898670280) (lf 7896134315027861192776) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 7449927727) (lf 7748461250260765179916) (lf 7449927727) (lf 7449927727))) (node (node (lf 13624369291) (lf 107212852920336) (lf 13624369291) (lf 13624369291)) (node (lf 1089971177395601554) (lf 8265105201110486532124) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 135804116164807) (lf 1004392886252634124) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147507) (lf 8560226080294565445652) (lf 8121147507) (lf 8121147507))) (node (node (lf 1237127) (lf 783720904101576748) (lf 1237127) (lf 1237127)) (node (lf 138001260109979) (lf 783720896652492844) (lf 138001260109979) (lf 138001260109979)) (node (lf 1135030266232520860) (lf 122606687289382) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224719069) (lf 8560199067492894195748) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6509830173) (lf 16107724912) (lf 6509830173) (lf 6509830173)) (node (lf 57729796874311) (lf 123156980039726) (lf 57729796874311) (lf 57729796874311)) (node (lf 6912794663) (lf 1099000918181838922) (lf 6912794663) (lf 6912794663)) (node (lf 3440925) (lf 936842188229836842) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335435) (lf 3408225) (lf 990902974870650954) (lf 1335435)) (node (lf 3020201997) (lf 1117002666804314128) (lf 3020201997) (lf 3020201997)) (node (lf 133605361361107) (lf 131955220676686) (lf 133605361361107) (lf 133605361361107)) (node (lf 7584194665) (lf 1044912086343942156) (lf 7584194665) (lf 7584194665))) (node (node (lf 1140973575) (lf 113262784528400) (lf 1140973575) (lf 1140973575)) (node (lf 64325255864357) (lf 95668786282536) (lf 64325255864357) (lf 64325255864357)) (node (lf 66526963769417) (lf 1099000914021089292) (lf 66526963769417) (lf 66526963769417)) (node (lf 66528306077753) (lf 6936723459416915230756) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6107144219) (lf 11678277678) (lf 6107144219) (lf 6107144219)) (node (lf 139100906021037) (lf 954857684640104492) (lf 139100906021037) (lf 139100906021037)) (node (lf 106390194929471084095471648) (lf 1099000916034355242) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056439) (lf 1044925280752042020) (lf 2056439) (lf 2056439))) (node (node (lf 88255274414894044026257412) (lf 1135023667417153620) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1486246156383641610) (lf 954873077803057204) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 66527500509225) (lf 122610311200856) (lf 66527500509225) (lf 66527500509225)) (node (lf 3309863) (lf 9002857882564526833714) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074117765) (lf 3178861) (lf 1098993765584666706) (lf 11074117765)) (node (lf 103365704237196) (lf 1135043453861691408) (lf 103365704237196) (lf 103365704237196)) (node (lf 64327672045651) (lf 138553095848026) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577896691) (lf 9002749779680795328532) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570207763) (lf 878301993364799516) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957927) (lf 102265856147496) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139035) (lf 1004423673115541524) (lf 138003542139035) (lf 138003542139035)) (node (lf 1121531563521933496) (lf 8117333094534983532580) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 51131384569877) (lf 1008913531129298998) (lf 51131384569877) (lf 51131384569877)) (node (lf 1630403) (lf 9298059827641410191404) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 122607895248952) (lf 1990885) (lf 1990885)) (node (lf 17249050849) (lf 8560136018197622521894) (lf 17249050849) (lf 17249050849))) (node (node (lf 127005875314855) (lf 756690501989793808) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912858300615) (lf 1080983764853276724) (lf 114912858300615) (lf 114912858300615)) (node (lf 132506789159081) (lf 134155384815724) (lf 132506789159081) (lf 132506789159081)) (node (lf 3391803) (lf 9002857885863061717048) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1384581) (lf 3187075) (lf 1384581) (lf 1384581)) (node (lf 7583686701) (lf 100066027552796) (lf 7583686701) (lf 7583686701)) (node (lf 134705007206611) (lf 9150566961834990714964) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727597867061) (lf 801722103438393364) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 46732801187861) (lf 107213658423336) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622839) (lf 7896161319033439420456) (lf 16711622839) (lf 16711622839)) (node (lf 68725987057693) (lf 90166329540644) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250171) (lf 7748461263454904713252) (lf 16846250171) (lf 16846250171))) (node (node (lf 990895282651873420) (lf 13423370312) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12027664488512367419398) (lf 8855446056262632734764) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 860261) (lf 122608834773062) (lf 860261) (lf 860261)) (node (lf 3318163) (lf 8560280133385698639910) (lf 3318163) (lf 3318163))) (node (node (lf 101716168335525) (lf 783720896249823248) (lf 101716168335525) (lf 101716168335525)) (node (lf 62127843434513) (lf 116560715481146) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040943787) (lf 8117306059743079727116) (lf 16040943787) (lf 16040943787)) (node (lf 3457353) (lf 1098979471933505592) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 155659) (lf 3359063) (lf 936857580050448454) (lf 155659)) (node (lf 8633913990596238000266) (lf 102258474123280) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 63228026200147) (lf 9150539933640156676168) (lf 63228026200147) (lf 63228026200147)) (node (lf 16175194319) (lf 846753701665669132) (lf 16175194319) (lf 16175194319))) (node (node (lf 15944059559947) (lf 107213926793232) (lf 15944059559947) (lf 15944059559947)) (node (lf 31339638579237) (lf 6862963506918730334248) (lf 31339638579237) (lf 31339638579237)) (node (lf 1108007568553951382) (lf 1004403881369075724) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986667575) (lf 8117513229723985657876) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642899) (lf 878304193461829676) (lf 14429642899) (lf 14429642899)) (node (lf 1126002723126591642) (lf 95669054717996) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 794719) (lf 1099000915765919782) (lf 794719) (lf 794719)) (node (lf 1153060609606975708) (lf 936838889694953508) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 352291) (lf 963883583041880142) (lf 352291) (lf 352291)) (node (lf 7047159881) (lf 9150539919346505515054) (lf 7047159881) (lf 7047159881)) (node (lf 15638257831) (lf 1044957723055947856) (lf 15638257831) (lf 15638257831)) (node (lf 3408159) (lf 93465736839210) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 1044946171472969802) (lf 7158066364012550996100)) (node (lf 7315234829) (lf 14630469648) (lf 7315234829) (lf 7315234829)) (node (lf 120410953375891) (lf 119860995244116) (lf 120410953375891) (lf 120410953375891)) (node (lf 141303419314385) (lf 1044912086612508684) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 5301723143) (lf 123156241842192) (lf 5301723143) (lf 5301723143)) (node (lf 64325524299797) (lf 9150368779262130241576) (lf 64325524299797) (lf 64325524299797)) (node (lf 1794139) (lf 1004396185324437524) (lf 1794139) (lf 1794139)) (node (lf 113643749955258445950943320) (lf 747687704002871332) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10537361547) (lf 107214866432052) (lf 10537361547) (lf 10537361547)) (node (lf 16980091037) (lf 100067101294636) (lf 16980091037) (lf 16980091037)) (node (lf 140752589668560) (lf 1004417078058942514) (lf 140752589668560) (lf 140752589668560)) (node (lf 2023647) (lf 8560054953404329705510) (lf 2023647) (lf 2023647))) (node (node (lf 1026913085091496068) (lf 1117010363385823267) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1053962173398212802) (lf 14362001460) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 108807751456828358694338600) (lf 7248535640) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3309867) (lf 9002920932959310135346) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4764917767) (lf 3342701) (lf 1098993765584830546) (lf 4764917767)) (node (lf 3154468903) (lf 6862945485923151052828) (lf 3154468903) (lf 3154468903)) (node (lf 64327135158293) (lf 136355548954736) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880275) (lf 8560036929110215540756) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013707411) (lf 963877533110681628) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 8855337967672552390696) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675162) (lf 1098959680724262932) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615731) (lf 6789203550022498926628) (lf 8389615731) (lf 8389615731))) (node (node (lf 85837127663781805736280076) (lf 1116999922186387510) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5704851461) (lf 119858310889516) (lf 5704851461) (lf 5704851461)) (node (lf 1990887) (lf 1099000916973879352) (lf 1990887) (lf 1990887)) (node (lf 2105593) (lf 909818390100131878) (lf 2105593) (lf 2105593))) (node (node (lf 8486322021408760414342) (lf 774711497837576208) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 113813078204559) (lf 102266795671606) (lf 113813078204559) (lf 113813078204559)) (node (lf 8855486620552901755048) (lf 666609717912698892) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3350935) (lf 909828285704781880) (lf 3350935) (lf 3350935)))) (node (node (node (lf 109962438164612) (lf 3416479) (lf 109962438164612) (lf 109962438164612)) (node (lf 3020234769) (lf 113260167282716) (lf 3020234769) (lf 3020234769)) (node (lf 134155184283858) (lf 9298276022413756923988) (lf 134155184283858) (lf 134155184283858)) (node (lf 112434528969722038816768052) (lf 7674674278363839266836) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 83418980840616371454885892) (lf 13087604776) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16711622825) (lf 9298113868637915480104) (lf 16711622825) (lf 16711622825)) (node (lf 139103322218715) (lf 90167202013220) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727732019293) (lf 9002839860469435924516) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 221207) (lf 1008916280780783688) (lf 221207) (lf 221207)) (node (lf 127007486189767) (lf 9298276000423524368428) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315693605) (lf 122608834936902) (lf 7315693605) (lf 7315693605)) (node (lf 3178765) (lf 9002812842170206535722) (lf 3178765) (lf 3178765))) (node (node (lf 15637749927) (lf 900814488306286608) (lf 15637749927) (lf 15637749927)) (node (lf 62128917192721) (lf 131953878499386) (lf 62128917192721) (lf 62128917192721)) (node (lf 1126030764498567338) (lf 747674509863337996) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3244363) (lf 891816086218522684) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204357) (lf 3211609) (lf 1044943972181147718) (lf 1204357)) (node (lf 4094009387) (lf 138546787024912) (lf 4094009387) (lf 4094009387)) (node (lf 12470512453668972429395) (lf 9150566955237920948296) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 16040911055) (lf 8560181039900245147660) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887652997285959254020) (lf 107214597963792) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 33538661834773) (lf 7822194198753371848744) (lf 33538661834773) (lf 33538661834773)) (node (lf 48934106603593) (lf 1004418175020449804) (lf 48934106603593) (lf 48934106603593)) (node (lf 16712130743) (lf 1098959680724205588) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237141) (lf 963877534184423468) (lf 1237141) (lf 1237141)) (node (lf 68723570860061) (lf 8043564137036567134252) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843423) (lf 1004411579963850794) (lf 1843423) (lf 1843423)) (node (lf 1056887) (lf 945846088949710884) (lf 1056887) (lf 1056887))) (node (node (lf 1400995) (lf 1135020368882270286) (lf 1400995) (lf 1400995)) (node (lf 15638012103) (lf 9150666020136072118318) (lf 15638012103) (lf 15638012103)) (node (lf 16577781927) (lf 122609640079442) (lf 16577781927) (lf 16577781927)) (node (lf 3178789) (lf 1098971775352274986) (lf 3178789) (lf 3178789)))) (node (node (node (lf 106501) (lf 3228003) (lf 114356457766992) (lf 106501)) (node (lf 59927477723149) (lf 16912449552) (lf 59927477723149) (lf 59927477723149)) (node (lf 8929206032956583854226) (lf 119861129461846) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1153054011731804368) (lf 6272631656766815633428) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 11745222791) (lf 136350381572112) (lf 11745222791) (lf 11745222791)) (node (lf 93091568025198314593222676) (lf 954855485616848936) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 50033349713947) (lf 1004411578487455764) (lf 50033349713947) (lf 50033349713947)) (node (lf 113643749955258445145505848) (lf 9002758795676143108132) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12550627467) (lf 117660831105076) (lf 12550627467) (lf 12550627467)) (node (lf 516151) (lf 102266124582956) (lf 516151) (lf 516151)) (node (lf 876647) (lf 1044957721042681906) (lf 876647) (lf 876647)) (node (lf 8658067577) (lf 8560090982201348735014) (lf 8658067577) (lf 8658067577))) (node (node (lf 30239321546759) (lf 1117012567442522202) (lf 30239321546759) (lf 30239321546759)) (node (lf 8634058124478159274122) (lf 16643981364) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132506789404841) (lf 1044957723861254236) (lf 132506789404841) (lf 132506789404841)) (node (lf 3162419) (lf 9002956961756329164850) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1237127) (lf 3277173) (lf 134148204101720) (lf 1237127)) (node (lf 131403384938639) (lf 9297915703657241051164) (lf 131403384938639) (lf 131403384938639)) (node (lf 7852466261) (lf 9150539936938691559502) (lf 7852466261) (lf 7852466261)) (node (lf 16309182643) (lf 7305676346494193844244) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013756563) (lf 1080971123422527516) (lf 12013756563) (lf 12013756563)) (node (lf 1107986125593821334) (lf 116559507521576) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332555817045) (lf 1004396186398179364) (lf 53332555817045) (lf 53332555817045)) (node (lf 8255135803) (lf 7674647265562168016932) (lf 8255135803) (lf 8255135803))) (node (node (lf 121508719730843) (lf 954870335869190202) (lf 121508719730843) (lf 121508719730843)) (node (lf 1459221260487163908) (lf 138550008840236) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 1925315) (lf 122608163684412) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 936839989206581286) (lf 3162371) (lf 3162371))) (node (node (lf 57727112241189) (lf 900812289282998288) (lf 57727112241189) (lf 57727112241189)) (node (lf 8781650092566125265038) (lf 123157516910646) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1925227) (lf 6567779557548658819084) (lf 1925227) (lf 1925227)) (node (lf 3227973) (lf 936849884811231288) (lf 3227973) (lf 3227973)))) (node (node (node (lf 5033517067) (lf 3383707) (lf 5033517067) (lf 5033517067)) (node (lf 1369155862459154472) (lf 123155772080156) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 134155184283796) (lf 9298276037806919712880) (lf 134155184283796) (lf 134155184283796)) (node (lf 139104664461525) (lf 846758099712180244) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10537312389) (lf 1008898686447255592) (lf 10537312389) (lf 10537312389)) (node (lf 33539064487979) (lf 9150548923247225389096) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103053766813) (lf 1004396186532397094) (lf 139103053766813) (lf 139103053766813)) (node (lf 68727329366077) (lf 9002857874867945439268) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1269911) (lf 14227767331) (lf 1269911) (lf 1269911)) (node (lf 7896134315035445444742) (lf 1080959575597154350) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16443580645) (lf 1004418179181199434) (lf 16443580645) (lf 16443580645)) (node (lf 3490065) (lf 8560118005998136262698) (lf 3490065) (lf 3490065))) (node (node (lf 15637881001) (lf 963864884028997648) (lf 15637881001) (lf 15637881001)) (node (lf 12396716473473078722576) (lf 9150566947541339553850) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 13429734148749317144620) (lf 765688908372852748) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3440975) (lf 8560226102284798001212) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1204359) (lf 3539291) (lf 8560226109981379395658) (lf 1204359)) (node (lf 59926403964965) (lf 12482723856) (lf 59926403964965) (lf 59926403964965)) (node (lf 12470512453668972421138) (lf 116562057658446) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 62129856946281) (lf 8560226075896518934540) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 94567463469188) (lf 109964249595920) (lf 94567463469188) (lf 94567463469188)) (node (lf 64324987412501) (lf 8855211866882985787432) (lf 64324987412501) (lf 64324987412501)) (node (lf 66526426882121) (lf 1044957718492545036) (lf 66526426882121) (lf 66526426882121)) (node (lf 9150697582724241866934) (lf 1098959680724369428) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12349259924) (lf 1116999921515298860) (lf 12349259924) (lf 12349259924)) (node (lf 68723570745373) (lf 9297942734051098345516) (lf 68723570745373) (lf 68723570745373)) (node (lf 1843297) (lf 1004423674591936554) (lf 1843297) (lf 1843297)) (node (lf 2105595) (lf 90167201955876) (lf 2105595) (lf 2105595))) (node (node (lf 29139809902597) (lf 1008922875703066708) (lf 29139809902597) (lf 29139809902597)) (node (lf 58829979639883) (lf 963870381587218484) (lf 58829979639883) (lf 58829979639883)) (node (lf 66528037642341) (lf 122609640243282) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309861) (lf 7748461271151486107698) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1155205) (lf 3211625) (lf 1098992666073202768) (lf 1155205)) (node (lf 103915460010125) (lf 1117009263874179088) (lf 103915460010125) (lf 103915460010125)) (node (lf 5973385299) (lf 138552827412566) (lf 5973385299) (lf 5973385299)) (node (lf 7852679219) (lf 7674584206371291693076) (lf 7852679219) (lf 7852679219))) (node (node (lf 5435957261) (lf 756694358065217564) (lf 5435957261) (lf 5435957261)) (node (lf 93694038668630720082395158) (lf 7379517376979811090472) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 138003542139091) (lf 945837291984273428) (lf 138003542139091) (lf 138003542139091)) (node (lf 141303956185273) (lf 7305676355290286866468) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1286173) (lf 138551552344116) (lf 1286173) (lf 1286173)) (node (lf 17181409464) (lf 7822320301741961707564) (lf 17181409464) (lf 17181409464)) (node (lf 942115) (lf 1004406083345154104) (lf 942115) (lf 942115)) (node (lf 8658034785) (lf 8560118003799113007142) (lf 8658034785) (lf 8658034785))) (node (node (lf 88859811120682653817520134) (lf 1117024662070427760) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 61028197556295) (lf 1135020364117164084) (lf 61028197556295) (lf 61028197556295)) (node (lf 136904835899593) (lf 127558314983528) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424567) (lf 9003001997752602951730) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355835527) (lf 3408249) (lf 13355835527) (lf 13355835527)) (node (lf 130853629116558) (lf 9297933718055750565916) (lf 130853629116558) (lf 130853629116558)) (node (lf 6241820693) (lf 8043744303011894837332) (lf 6241820693) (lf 6241820693)) (node (lf 66528306159701) (lf 6936777493816350752788) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1220629) (lf 774711505823563816) (lf 1220629) (lf 1220629)) (node (lf 66524279136297) (lf 131952670539816) (lf 66524279136297) (lf 66524279136297)) (node (lf 51133398294557) (lf 1004411579561197604) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980598971) (lf 801730900873592868) (lf 16980598971) (lf 16980598971))) (node (node (lf 121508719730829) (lf 1080971125435793466) (lf 121508719730829) (lf 121508719730829)) (node (lf 56630151028807) (lf 9150539918246993887276) (lf 56630151028807) (lf 56630151028807)) (node (lf 8929278100447367282850) (lf 1004413780866187334) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3252619) (lf 990883183661350950) (lf 3252619) (lf 3252619))) (node (node (lf 3825541157) (lf 1008898681950502928) (lf 3825541157) (lf 3825541157)) (node (lf 62127843434569) (lf 7822320309438543102010) (lf 62127843434569) (lf 62127843434569)) (node (lf 7315742763) (lf 7453223273088327909388) (lf 7315742763) (lf 7315742763)) (node (lf 3162439) (lf 9002956965054864048184) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13624254603) (lf 3506559) (lf 13624254603) (lf 13624254603)) (node (lf 92487031301390908245950482) (lf 9150512887853136592924) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48934106587159) (lf 122607492390962) (lf 48934106587159) (lf 48934106587159)) (node (lf 1117027414004498644) (lf 9002902902068126203924) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1237015) (lf 1116985077504344104) (lf 1237015) (lf 1237015)) (node (lf 103916399648939) (lf 9150593959243499175976) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103053717661) (lf 1004411579695415334) (lf 139103053717661) (lf 139103053717661)) (node (lf 114852675792889672121417788) (lf 8560181053094384680996) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1826967) (lf 15033720928) (lf 1826967) (lf 1826967)) (node (lf 1646665) (lf 102266258800686) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 1044957722653294666) (lf 1892455) (lf 1892455)) (node (lf 3293461) (lf 846770195682263082) (lf 3293461) (lf 3293461))) (node (node (lf 90068884478223274941366282) (lf 1116987273641295888) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 132506252353737) (lf 119860189937736) (lf 132506252353737) (lf 132506252353737)) (node (lf 1957999) (lf 7305712370893166362636) (lf 1957999) (lf 1957999)) (node (lf 3178833) (lf 990895278289256508) (lf 3178833) (lf 3178833)))))))
set_option maxRecDepth 524288 in
private def p29391 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x160c2448fe70ac215242a3838506d60d5c23c843b089610d47ed50e98a8a152c02d8fcb0b06016479e87970eb21e8c025818d03ae06f41268211037e0ae4419805700aa12242b085491a8e43a42a085dd1f9e0ed409d8182a1d71bdc33850e9803e3f9c2a585470c7e435e1438fa0891315842bd8ee9007a122486b90e58f3e1d9c3ed8354a1af15ec774803d0ac2435c87150dfa1be1eaa86bc57b0b4b3ba41148fe4891343942bd8ee9007a062c7f285610a9615242a2854306fe0e341c290d71fa23f2c739805b06f20ee41e38fcf0bba12242d28f7503c2068c0d2821304660a6c873c20f1f8a0bfc7d045a58bba01dc10f83a705461fac2d28759108e17da872c57b1dd200f42b090e506aa045e1bf8116a1cb15ec7748fe5219e00f42b087db0ece1e7c871c1e1054512263cf87670fb615ec774803d0ac21224739835521af15dc7f1854b0a92150c6a3837f071a0e147e88fcb00b60de402083cb019600ba244c79f0ece1f6c3cb87590fd615ec774803d0aee3f8c2b085490a8e150c6a390d71f9e0d641aa843b089a0dfc1c683851fb63f447e5805b06f20dec24483b907960e8c257843701b2060a86bc5490a8a438c86b83b4a1c715ec774803d0ac20d6286bc44d08be3f8425e8fdaa1933ba411a80351fce062c2b0854b0a8e15f486b90c9216a069c7d08e73055a033c1448fc505ea0bfc7ba80730bbe08043d587590fa6211c1ac866b0bf5435e2b085490a8e1e5c3cf87590ece1fac3ed8359217210ec22e844b1ce63f847ed80d1086e12bc25e8fcf00ea434e2ee83a8a19306442b085790aee3ba47f38235053a069a85fc69d022a0b4a331c54b0a8e0bfc1444117822e3f3c044807f1eea382433182231fc9198e08b8fcf21ae1f6c3b3879f0fae1d7c3b8807f1c1242fc2b0807121a6024a08bd0bf0ac2150c0388029003a045c3e987d70fb61d643af87670fd620cc425879f21923f8c2bc85771dd23f947f3818b219e17742fd81a7074e198c1dc854106f20d7c7e550c9a17e045c3e987590fd6150c0388029003a0e147e5837907720e9c2ee8fe4a17f351c01b803b1c12432473941178ac2150c0388029003a045c7f385770af63f947f18ee90bba0e148678fcb06f20ee41d387eb0eb21e5c42382a30b4a17da08bc56106b210ec2a38029004a351c85c844b1ce63f6c21b8139022e42fa86bc5610a8e00a4012807f1c1200dc1ac843b21ae3f2c1c28fe30aee3f9c22e844b1fc243667ed84bd086d435e21d85470a8600a4012801d06f20f1c1d68fd1086e0e347ed8fe3089615dc7f350bd8a8601c42bc857b1fc63f9c7f285df21b2382403f8fcf217a0d543e987590fd6435a85ec07f1f9e01ec0388029003a351c1c28fcb06f242f41dc8e73074e42e4870c7eb21bf219c3e950d98af23f8c2a18029003a437c1c683851fa23f2c1bc83c7003a00542bc8fe321be0e347e8854300520e147e58379079602342bd8fe703f600947e790d906b242e4045843b1ce604bc07e50df9fca177c2bc8fe321bb0d5486dc7d70ebe212c3f850d98a861f4c3ac87eb00e2178c86bc3a7077243347e887d70ebe212c7f285f721ab187420150d380fe382401b80891eea063c2a18029003a02fc7e890d303463ba42bc8fe3070a3f2c1e38378a1a7007400a90d183a601ba867c21f046a3dd403e8e08a19b00a400e83b907760de47e550cb886e3f6a864c07b2179431e06380eca18717743f8c6270bed045e09c84af003a005403780711a8e045c0c1808301023f3c7ba85e3031e074c1d487eb0fe21d643b387970f5e430c77481e91e7a0864862c24f03fd430e01b818f043a15d40d150c1a17239cc6a38355006e42fe70490bd80f242ee08b8182a17315c401d846306b142de22780c701dd42d62b982b1034d42ce34e8115091d42c613a85f6a15f03bc3ce90ad90a21df2855c79d0ec61df407650a982ea206c437878ea14f1fac433876ea14b183c31a50a38c22097a850c7bd10ee217284fc5790355427603e809aa133145c2974639869242622fec58f03da0b3403081ce8bf317f429985f88c6718cc3918638a13717742fd50998bda02241d940cb819a032c0c1508b8436422a84bc51d0c360f627ccc1991f310f5628e83d48f530884845476b8ed61ea23f2c8230fc9425643387eaa1271d643ef5091832606ba847c007000216140de5083800e001414c9082a11b219c3d5508b800e000c2ef81fea113042c0c1480b8ec6202a843c0010b060da2842c75d107d420e17b863f05011f863ae87e0a0ff41fc0de47a590d21e92840c7670fe141fe3d288690f5941f643387a2a0f7064c0d84111821e044c017410d822204340174107820e0414017507980c6073a83bc323068541d63e2887710d541ce0678286a0e31c8c341c20504b919f634185470cf937ee1148227042a37ea837cf1f045e3792836cf2b045e37b2834c451088a3f6a7e3c62b0c523fa27ccc0cf0c9a0a1a771c17902cd0a8e0c581a285270a8c77182931dee0a3c7d342a39f320a8c14682a11dc13b4638f813106150a4e14982a71da13b8e7718f999f320a641568ece9f333bbc14a8fa29dc73b8c7cc829d1f8d419e833906920d730041f78a22a0d30fa41ef8c24a0cf312451983eb18054196392906380ba01840c15061808a03f2747c43f08a23a3a82fc45906a5) (q (ReplayFast.packedGroup 6 0x2927f2c07f0761044628d8111005e04b40c146db87de0f8c51546d990de1e120d6c6db0db2157a052c193035902860508015014907360ca81cc9fa301fc1d9484b832a41e241fc74f05ce0d1225dc127097520b603f83b48f5720bc416477d865a1c423b3c6d702560bea3afc51709f614b23acc1af009211da365c541210617ea2d2c58700a20daa11bc39900dd07f63088634822f151c2a58561022e3f8c2bc85771dd23f947f3818b007a08dc36587671f8a16940d3883f053a3f447d087d30fae0a243ac875f05ea0bfc3d5884b1eea177c0fe826b0bed169608b8fe30af216923b3c18b055a08cc0d342378f3e1d9c3ed82370efa3f1211bc79f0ece1f6c3cd875f1096045c7f185791dd200f42bb8fe71fca158437b823306b217ec11b85dd1f9d422e01f809c8efb045c7f185790aee3f948648e091dd200f47f3856121720d64739843b008a05643be80fc9fa3045c7f185790aee3f948648e091dd200f47f3856105620ab414e8e731f8a3e84067804502b203f421d83588d97045c7f185791dd200f40c585771fce3f942b0854b0a8a0a8c0d28213043e433c87346c7881611ba331c6cb0e421b1a244d0f50f3508de231845d089639cc7f08fdb01a23f42110c6f50bf5068e3af884b0bed054684987d2822f054411b8e0900fa3dd42448fe70ac2045c11087d30eb21eac2448fe7034618fc7d0853f0a76054403880251fca086c2a585470cc508de2448fe7034618fc7d0853f0a7614e40a88071004a15842a58547022e08847f287d30eb21eac11b8f750446198e10082f5051108de01b90f30cc608dc7e241a383463f927e8c5490a8e10ec22590d88fd7078410a82a2834705442448fe70ac2422c774811704421f4c3eb87590ebe20cc0d1884b1f9e022403f8f751c12063c2ef8037044615042fb85830c4a42f47e583951fa108861aa80371c1201ec86041a3834617740a88071004a00742448fe70ac21fac41983a7077242cc7e58583070a1504862818f04423dd47e286f700fa17ec11b8e08a16715242a1839506f108860c781911eea198c7d041a38bba05448458ee900e212247f3859b0ac2150c7e8838d0c4a43142fb821303461d643f58221074e0e6c86641a382a200542b0854b107a068a110c4891fce15842ee862502a2422c774838d218a17dc1098071004a007400a854b0a92151c2a187eb100a0ea41d384af07720df4859843708760d4411087d4a16711e42a585471a8e3f6c859844b0836032486b50c580e200942b085490a8e211c42587590ebe1fac3eb83a906a212bc21d844b2195422e244859b033615f2841c84710ce20ca83fc43b01d91f7e0c58035046a069a2d5c5dd0bed05462d58ee9007a062c2448fe70ac205440208e73056242e43ed87670f3e07840d241518b563ba401e818b02a212247f385610a961524017877d0fb61d9c3cf81e1034a0ac43ef483f8316069c85a87df853a20fc73945ab82a212247f3854b0a92010c7f2802f0b56189c1098fe50ac21f7c704823f04763f147ba86f70bbe17d4423884b0eb21d7c3db87d721721df47399083107f033c7d047df842600dc3be87d70ebe212c2fc85f70dee177c7e282391ee916ae0a8854b0a92010c01787df1c1241fc2d5477da1720d64739844b01a23f6a3b1c5df044617da3aec6f70bf116ae01b80c3008612247f385610a9616ac73980cf01a23e847ed863f08960d643e987d50eb21d74402883f083611e40d185490a860dfc1c2837b1f9516ae01b8fe509123f9c2b0854b08c642e43ea87d70fb21d743af8763107e212c3be908b03a607a479e8585045e16ac2fc866701d9422e02181a8a0ff189c7f247df8086027a110c75d107e068e0d481d303d216b42c28f3c82a3004c0d18fe502a23f14110803700763824739823f0f47056404d422183463f940a88fc50a9615146a38ee9006a38241108f75047a4404107422183463ba402c8f3d03ae3f940c6805b1f96160c025824f20fe422a0a8c56109123f9c02580591e7a016c7e58583003e068c0a88f7504423ba401b8e0921fa440a110c2210bbe000c0c684891fce15842a5854703ae0ab40d087970eb21e8c3d587b7037e080484182b905ea0a2c7d0415180b23cf40c684891fce15840a88ee903ae0ab47f290e9046606820a8c1a300ae01540098d47006e00ec7048e730476026c0a88182834743b40d18ee9218a3dd43ef8e090476440e009809ea203015c02a90ff8606060a3efd0c51eea016479e8fe500b63f2c1c285830096007c2b083550fa61d643ef8369077208bc7f2818d09123f9c2a4854521e617741d98fcea1e715841aa87d30eb220cc7f2854121f618fc37b8fa10cc63f12862d0ed00b23cf40d18ee91fca016c7e58385031a160c02584891fce15842ef90f30426431487ec2130bbe063411f8fc50dee189c0ed824f0bea06f483e8846a1e73f942ef805b1f960e142448fe70ac243cc7e282210dee43ee1aa90f98bf643de3eb90f590b6212a879c0591e7a3f942ef805b1f960e140c68561043643cc862ce0900e60d543e987590f564312879c05700aa004c6a390f1830643be0a9809a8347016479e818d003e12247f385610a96151c0eb81a3034a0ab414e8fc51f420a2417f82151ee9439e119829d21ce3dd2876c05b1f96012c00f879f0ece1f6c3cb87590fbe) (ReplayFast.packedGroup 6 0x4666308825ca32f186c12e519580b601ba8c9c58f2271464611f910aa31f202c3ec518d90ae20ea8bcc6ff22df215c41351638fb61e423d8c7b10f25456e2bc9090a28320d4412405780aa015c0c1513d8eca1e4287ec175107143262b8917ca16b0db4248505f8da212ea440c043035121fe39d84e70a4921f63e6883090f7036c32b828890f3010c84848778dfa15ac37f486f831e45023d1c0450f4507260ca81c890db065489e475983261d62434c4a322b5219e39f90fc844315ac11048638a2e45ba42dc51122c5214e2f190c8905f1d4c31a44bb8a2212ea411c0392169207601f82368fd715a43f54201831e08020ffc18f03fd149e2878526858b0cdc16241bf831a06fa0ddc18d037506f60c681bc85830cdc16042bf866e0afa17cc33505f106960c581a48343062c0d041a78316069a140c19105011f4601d905e878314541e0476d8fa21db23e6c7d10f991f0e3e887c282eb20bc0ba480d905e20323c4c82f0f111fee41787fa8fd320bc40e4777905e1dda3e7c82f0fd100463e780108f6b1f3c3da47a18f9e1e823bac7cf0ee91d9641187648ee7208c3b9405390a6014a3fcc8530ff11f9e42987e69023218c408485790de21b240dc86f10351f1e43787c68f7721bc3dd483590ee20d23b4c8770ed1203e43b880e8fe721dc3f947c590ee1f123dec8770f792146428885690432144410481990a22062401c85b10051fbe42d87ee8ee3216c3b8481790d2205a400c86910011ece43487b28f2b219c3ca475790ce1d5a402c86710091c7643e871c90eb220438e483b90f21c7241cc87f0e3920de43d871c906b21d438e4541906e1502419c8350a811e5641985408f2720ec2a04791907215020bac79302e91e363c881748edb1e540ba47698f1a05d2029c76d00a500463b480108ecb1d9400847618ec200423adc75b00211d5e3ab80108f0b061c2878527104e21bc3c28125029a21b436986fd104a21dc3e2829f05f70cd417d42fd866a0bf225cc5110971120e2898482890b144c24243c58a2a0f121e1c5150785149628785248a47143c2914e8f88b23a3a297c5170a5d44e60ca9138a237146c88d5147832e451a89fc34b227d44260c99108a217064c88550d78312435a88bc5e3222d3f961a48fe4a183195c860482d869220b23efc56f0fbd42ce02d90b28ecf0cd43b3509f8326427a7e8c3491fa106a60c981a88357064c0d543d98a3a0f62104c197041108360cb820c8417065c10544cb8a32132a1dbc349076d0ec61a483b0875f0d241d75073833241ca1e9c51d07a50f4628e83d087af14741eb4431869610c20e7c195039d072e0ca81ca83a306540e8420f832e083a141c19905050a1e0cc828688730d2c21c4433869610ca1bdc34706f5124e28d84928923146c248448f8a36123a838c0b320e10a2e0cc828a850b0664142428983320a22108c19704210df61a3837c86f30d1c1bc4375868e0dd21bbc34706ed0ece1a483b2876b0d241da4437869610da245c51b0915123628d848c8a5b145c29644d38a32134a267c519099d133628c84cc89a31464268452b8a2e14aa8b9c34722f145161759172a26f0d2c89b512d832e44b22aec55d2289462e2bd81ae8bfb06542fe51898aee19ea0e4c1c9039e164c12e478f8f1e05d28c3c61104b5461608e834481970344065911b2179460e01d8356a30315dc2e6854f0cf5204e41788128f7f218c3df517f8c2218c28bec66f06ae1f6c42c517b818a454a12bc73304ae060a8bcc0630b320df28bbc0b7016600ba8bac551004607328b9c69722e30424169516f89f214b28b6c4570896118c746516b88ae118c72651698e7e128c272915722cf061c4189165829a1e2e3e8878aa2c704ac36b840d097114a6287852895e7128c24c8af2a2c3163c2e8515f8c1a182c2af515d82120b428adc18709ca143c39f90fd0d5e4566414886190c621828abc50f030e139429251558b1e17328a9c03b01da45468838356a29f0d2c239514d9e96394c0a18df4a2971d14388514999a211346d15147869217b42af51458aa2008c0e751438a2e1d1c29651418bbe01cc2a081ff10761ec63e787b0a27f034421b513d8b2e44e289dc44508a23c4a89cc059039d44de28c851b0861165e2cb85930e6509fe0c8827ea26b1d241a04435869610d2899c10905a944c60ca858f039544be36f830ca25b17b4044820ea2571cdc33386fc8363064c2bd81b0a253159c2d751278c3218542af512588f612b2891c18f00e60802297c3ff0ea214ba887c223221d44863aa8344a23f310c62884d91891447639c86fca237042c2475119806e444288bc18f00ee080288ac193047e4422889c67d0c9611c2888c56d06b1443e2b685df031e01cc01b820121be0d623edc8230fb544362bd867a8eff208c3bf510b808e06a2884c0470361441e3ee87818f9e1e02882c54d0a9e1baa881c5450a8e1baa425c59910954406073814ca1fb128c29250f38eaa0d02876c7490e2943a63aa8342a1cf0cbc86cc7490685435e287874107de149a867c56d06a943362b586f70bf51de63db8778a1970d1c28e851b06f91afe3aa90988d771aec35f8732a19301dc0ff47b790ce1eda862cb510be231320d7c193009206ba860c0db08710b0e19b82c2814b15e405250bd868e017c05c837ca10715e411d9079808e))) (q (q (ReplayFast.packedGroup 6 0x4c7e28d851d06fe0e1498c8c92a63b159c28d851d24d6324c8b98c890b0a16bc98dc37f2633016c1bb47018e761c0298bc5dd258b15b4962531585e20d12989c195032607e28d2c0632349219e28784e30cca219c988d1590d650ba617482d48ef3031431f829f01da1de4140530fa3d616b2986c38f0ace4c2e35681dd0b5d4c2617a820ea60f01440de52b380ea4aca982c23510454c0e17a82888f1b16341bc41a78462069a029c0530f194c0620d800b06d54bfe13482a2a5f7102c26a92faa5fb1b7426552fb899642be2588c2e834f0aac0a190af034d4be635285a8a5ef17b41da52f5a39e0a8a979c3b907e943562ee92e921aa17da978c07501254bbe09984d2a5db1774975c6250bed4ba603a85dd074d4b9e2ef822322451e9616381ce8eb71e943ad52e5858e0a1a971c10b09194b861c18354a4531a7491452df803a0eca96ec03d034d028e01280a2a5b7075415152d9897a44fa96bc0c501d94b560fb811ea5a7009404f41b98ae618fc0d2827f0f6e1e5a0dbc18d036e06e489e52d18192191420e52cf8f0203b2966c76b0fb94b2e3ed90b8a59341f40de52c78bbe17da962c359258743dc2fb52c186ae463c20d52bf8186454a875c44f0c7a43aa95ec24f04ed4aee353866ea573005c012809ca56f08d415152b58bbe0882959c4b107514ac624485f6a55f025c270909aa55b160c1c392ab8c5616b2954c5830b5928e631b862b017e28e2953c26d0bed439687281a4a54b056c04e47b18bc61ec488b52a3a11a08028bdc46322f54a86361929f8d4e2eda94ec5550cf54a6e32580d108d610d294cc15f01394a5e8ef81a4a52b03f41988680a527057c121529180e6024a947c22905454a362f6808904214a2e2ef8794a51302fc51952878bc60e9a942c1e7035d4a0e2b2829f25051f8e40587e2a1ab0ee486a52838c7e49ea940c5c30d8149fe1e38638a4fb160c1b2482d897a20b21bdc05b06f549ee352845b0cdd49e62b187f0a4ef1934142527580e6025a939c6ed0d0149c62bb867ea4df056c830526d8d4a2eda855c039215549ae1c28583225149a632280c9083542ae85581a4a4cf192c89f5265808615ec848526387fa4772930c3350da620d292fc03d06a249768de82a2a4b7065c0ca825a8ca3195432852598d1609ec16e82c08dff1b4c37f4fd99cde3f641588ee48d0700bc8bb8682a4af1a2424f86aea4ab05dc26952538e421cb4318520389b21b4439d818723960c7490143c1831202ac1e08528a4a30e3c89447438e8619cc36252058e764812927c74d0d89493627d924b8e9a14b2897c1250da60bea193c327225d492639d84d90a4d491e3a68403213149161958342a4871c8c832825ea4831a3c08182c4a47f0bbc91a523d84be46fc3919076a4771f1c41d52398f421e4a91bc57506ad45be8b78700a46b1d3c1a2523381aa00ba918c7c3106148be11782291bd1376611782291bb1382e70582271dd948b679382271c5d43168628c48a45748ac7f486a920b948ae35286ad1fd9204e34480d910ca1eac409852902d2120a837d06f0452089c7145229822a124a06cc6890d65035606c80d50305489e1cc85d298af315c1f28a3ea44b186c05c83d6a3f3040c8fc5223946a312c1f78c4ea443193433f45d5824e137c88045d38ba6150c2ea521f81ea03ec017521d807e026a90ac421091d48369069215189d47ee30d91faa4370b9483952198eaa14b290bc5eb041d485613a827315c22d54909c32b24230bb419e520d946a313c906827316aa46dc1368b8aa41b313c5db920d0eaa46d413a8ae0a41f47c40a6520d98960fbc5f887390f0a29ea904c4e324110f061e0882b8ff220aa905c27b0ecd48060819200a41344748b790d6a40f09d41398aa0a40b1494901d16f0df9480628983350d1e09ec16191ff8f8621d28bcc73b22f147f68bb825e899b0d2c1a484cca3f702e412f51f98d1e0b0a8e2c66b01ce3a623fbd1c50fed47de081868f21f947d636986d117ed070617183450e421c8c0e051f3a366053a8f8c7890f950116022809a8f0b139c3c251efa10a20ca0e0c1c104be05f416a51b7864246da8cbc0b9232d47b63ba87dc8247038409151eba10a1f528f4c04100ae00ba8f3d16f0a494796205847288ff1fa409386d102ea11fc25c51e386da0e6a8f0c03f013d477e8de8356a3bb1d4484c51b7a36e0d0a8d0c7472341472609291c8a3b704b4097802ea3b3042c24851c9862e47228ebc0f9023d475604b85fb0eea213a8e9c609078119463288732a3a3012483d51cfa10a1e628e6c7530685181e18b8606a397139c39d8526a36f080c38f8723061a05e48db51c98da60bf2844c51b21111f9e3f3882a81ef03dc079802ea38f1fec41c51c5902212128e1c75523694706210911aa37f096412f8615041d46f63d087dca37702c41e151b98ea646d2346c6e909a5048e091814c8c0f1b4c092833509ce1cec0c3850f104a209c3e286d910ae0bf417d814d029e1bfc37e887700e6177c31f80c50bee211c84687b70f2a07fc13f868d0c0e20d28dbc20304b946d61768344a3671e2c43951b183ee18da8d7c211048946b602c81cca2f345e429351ab8b1e07328d4c3db0d7d469e09984d0a34b16641bd51a381f2058a8d0c4fd0a59467e084811ea2b7010c8ad519d86ba0e428cdc05700dd) (ReplayFast.packedGroup 6 0x33b6021907a999349d48f69110993f146428e8fe48d5f1abc41bc861106d2ef6028858706d12026322841a8ec3202c3b04149a2b21ada003c1491afe36fc2ee80071b6e2ef46cd84b1088a1fbc4048dc30c7a10740078005075243848884809977a366c0038db7029235fc25884451b7e1fbc9688d37193e33247cc8d4b1a4233b23f7c5dd1012202c3f787d90752000c8884d4b993e33248c5817f0e5e07a41744d21993e33240038db7177a366c22281491afe12c46df856d0bba00f488887d30fae425440290f507524b4403b8d371a421934067828905fe356437c82330bf5327e0038db7177a366c22281491afe12c46df85dd0076031c88887d30fba4254402878125660ea4968841d01d203b464f80771a6e18ec31e81471a42370c6ac823d05fe4d241428ced05ca0a946a54bbd800e36dc6df851b0a320d2c8608d37177a332401d845f018a44443ee878101d203b40a28147053e0a6c64f8d591b8633b461dc23f26912ef628d85190696430469b80071b6e36fc2b681491afe177421980f508d610ec21c8dc31b5a18ec2a386f5256a0d443ec87d710a243d433885fb053a084c8e88cec800f47540038d9b08d2363c6644007829235fc00380771a42065c03891d518762ef46648dad08f635ac1a3805b243d2ef6003800f00064d543ee878123aa10ec07480ed027e05246bf80771a4201d464f8c3b0a3614746d6847b007e35ac02d8377219601b42a1909d10f208f467682ab1ab1001e9aa87d3212a475421d8dbf029235fc2ee83a9000e33246c78d9b177a36b26c7c03b26aa1f743c091d50876146c28c834b2182119c69b90cd1b852ef661d851b0a3a4cdc23d8d8f1ad60e5498c4007829235fc6df85dd26aa1f4c84a83a923aa10ec2b68c3b0e4a1cbc07d846908da366c6d686c11b861054209847b177a35ac00387950afe4d5e02d90caa6ab475421d8dbf0ada4d5299bcdbf0ada30ec20993370fa64d569aa8350a66f36fc2b681491afe177428d851d212a0e9c1dd8d6b22e6016c68590cb031a15fc3ca51d59b7e30ec39587250a2e14642808503027e475464f815b02be3324388803b266e4c9c8888c2f1b361f7420a878101d1475628c85170a0614046df856d029235fc2ee8075006e08bc8ea5355a56a36b2967cf99023a0b5295ac0af070635aa87ccbb314c6136c5d850cd818a0a7c0764bbd8a3a146c61d847b1ad645cc685818d100a18f40a48d7f083a1d5c02590cb06ee150c2bf806d023a1e548488d4b073e33b435482a7177942b606380e894bf0d648de92dc829305241108d9a888f088c95a42218a36146428e83b1075e00942aa843882cf4b3c3ee41498a3214740a48fe5193d05269a98d2102f602348568cc91b7e05241118a5f1b6e433411090f902ce0cac99f8dc30dea111c5b050f9a6a642b46648dbf0292297c6db822100921c9428c851d01fa00941db8545236a4242110cd210876088c2ef90f91b86088497fc84d0fb6446287cc725236a462a866cdbf26a6348411185df18761bb46d680370ada43ec23d80af1ad5297e8568cc90292145c28c8a5f02ba433428186ed087643e2866c5170a32141a52fcdbf26a6348411185df1ab2297c9aa843b08da370c88c90f72199297e9a9808d0e561c943888249848e4cfa0a4d3531a4201cc8568cc91b7e177c04685170a3233b42b78235006a4bfc1248a5f02924d5c28191d58dda36fc09f91d4a6af36fc11a814914be4d5628b85190a0105266ac8dbf011a1cac392817b1b6e1c540b3814894bf35646df82350e561c9407c935508da36dc38a81498df2052452f53559ab236fc39587251b861c4415686f716594bfe01a90ad199236fc11a856f26a6348403985df25fe04fc07c815d012e36dc3ba884f0bf608843768dc30cfa0474392872f0d914bfe01a8dbf046a15bc9a98d2100e6177c97f876f0eea1dcc846884f0f3e07fc2fb826b05454d4e28c851d011217b41db52ff806a36fc11a92910a2e146497f843b088a112c6db8dc326a31c3428252ff80e6177c01a82350ade44643e987dd211a1e8497f81fea697193414450ad9b7e4d2c01980c71b5a110c07490ad0fb244629a5c5170a3204fc0a281431b6e35649a58dc30e1a141a9a5c1451b6e04fc61d844f269e36b423d8d6b268a016c03680692196150c9a582b1212233b29a7c5170a324c6e3768506815f146c28e931a815b02b40578756a69b2144336534b8a36146401d857121721f743ec878110a203b433880c3018e18ec21c8d9aa69315ec88453478a36146499153458a36146428e837506ee153400e83b6a67300f492e835898774ce43988725268a18c461d53458a2e14749a1c61d080943e628c851d1fca0ebc31c8c9f0bae34846df82230ada43e488c53418a36146461b84d9187d4cfe02481b0a6734ce46c7533d8956205e40b87d494770f9451d533b8e621c9431853398a3628b428d851d26720f9461053398a2e146c61c533788c611346e193271b3530ee28d8c3a86630cc438a523b8dae48ec905533584ea09cc1768a98a667093c0de533183e2462a997c43b087e10cc64b532d8a36146431d863d192e4cae0688438a6530a6c64646578a36146406180c7018a325c6468657087110ce28d851908654c9e3259136886703442195325992e3234991c34b21814c8664991731911)) (q (ReplayFast.packedGroup 6 0x4bec1a146c98e621c9431880070ac6004419492b30d9208bc9ac8d77150a338431e862708962d741ac89a30fa61f5c3ca90f50bbe17e468c86f70472354a9acc0070ac617749ac8775109e1fc29acc0750a2e14649a6c097027e140a961c5170a321f743eb877526991b26003843b0d9208bc96146c98ac614dc2ee8d7b0c4e4464352838f0d921f52961c43b000e158c31392c322314d563cf87db06b14d4628b85190f3e1e6c3b9934da1ea025c2fd9337827e1bb4282532ba56635dc3cf87db223210fc6bd53018a2e147420252dd8ace4b7297dc15d0a2e14642369350a5bb0d5495ac38f071a362a959c46908654abe2f18794a3ab16142c1913799aa45cc66f4dc3871e45f263cc38f06a928e66da8d9708960d6225ad1ed06a90ca60088cbb065212d465e83bb197a001c39887250a3a28e2610c1910f2a191431f8cc108ce334225ac037000e159c1c283550fae43d428b85190a3a12d428086ed199a17749a185f2896b331401b80070ace0e141aa87d32126366c63c85170a36143428c851d1b861a9435186ab19a2119c660847b186e0dac6108c39096e12d4026804f077e20e40ba81891459370e01b80070ace0d543ea90851b36145c28e93430b51363e28b851d08010ca665d8d8f0a3a146c65b9173195a06340038d9b0ace00dc057832906aa1f6c66685dd23aa1e44376863b226e33042078dc28653001c65d80370ace10ec1ac83290dda33348eac7d721ea159c2ee90cd8c4e17ca194ccbb08760ca46668dc3997632dc00380af0a3a146c65b9173195a06346cd80370ace0d643ed87910c761f5c87a87d5210a189c2f993170b52197411a86a119a244346554dad8e1a1a026c7c007198a01d42b38037071e0d543e9909507520ca62ee8ccc802302340bd80110652331c0b18d8e9b37146c28e85850b0632b48b98cb69b1f334400387250a2e1cbc66286c10d4a363c53d84db1895363e28c8c449ad735ac35386a51a8d35ae6da86ad1a9d319e3528d7a982f145c28c8c171832303c26d80f914d92a1628d851d0b0a160c68091731abd1d8629d8537260110566b580c90ec10ca639780110e4a1b0420a800718ce0ca435386a5023a351a194c0370ace2a141ac87d5210a29fc1944c6f8a36147468391731acd319e0038c670b0a160c26f4c67800e36d401b8567150a0d643ea90850e5e1c9436083290d5a317608e8d4e950b11742288db494ff00dc2b385170a3214e42c2858309be29fc22e846f06b2319c63487d909b24d3253fc0370a361474219843b06b21f64428866d0dea1d6668691731add137e28d851d1a1e45cc6b94329806e159c28d85190652361c6da845106b21f4c84a84df0eb20d2c86084331a7a06443ca8c450a2e14741cf8c5d09b603e453f47598a3211bc6d184b118cd1b1e28d85192655137e28d85190a7618ec959932b1b450ca601b85670e561c9428b851908ba0d643ec8851087a11bc6338c6909b2136c3368c6f150a18ec31f863d0e260ca46db8d30887b11742b3851b0a320d2c86080d1087218ec2a3866d0cde1bd421e8cf1053a34e221ec0492122074c9288db0882b0044003851b0a3236ec2b28331082a10ec01b83590faa421421e8d99069643040688d351b4e10e431f838f0d4a49442a3917d03a60a743ac8cea887b00443638415886636646dd80070e4a1cbc3608da708821a9461943318a3614742c285831a1245cc6b44011800e004421e833109be10526bfc04b0a3614741ca8376882b00dc0038567264e366403a851b0a3214745418c2d185e307c4bb8359082610541cf87d30eae1e5402583631b852a0e9938d99087e369a26fc3310e56159c5418d8f1afd022e28b851909be022a6c7d32708a2365a6bfd3271afe367a541c44525f50cc66c193271aee35f4222872b0e4a145c28c8d8f185e30c45a584d909b630d41988a70887b4c9c046817b0a32331c65d8163198212c46cd8a83087a33126cdccbb198e4c9c66084b10e564bec28b85190117139462040118022331c65d808b199935ae25892d08d9342142d4408b80ea10ec003851b0a32158c2ee808b1982192c21c803706b2005c3e987dd0fae42543ba90f5075235ac1098235036232aa045c5dd08764acc84a87d32231004621d808d000e06040bd846b1b36022c6d686c9002236fc858c2f5221d00462b18073031e11ac21d90b11afe35dc6968645006e0d643e987dd100a00426bfc03706b21f4c3ee87d7212a1dd487a8d7ea163088c6be80370c4e4c5a6e1c57f219635a2008c46b1aee35ec21d80c90836004423d804b1abe432c1a38553243d36fe3268db7819e0a226d6cd191a3e159c01b83590fa61f743eb90950eea43d46bf8d229b3711ac21d86c9000e158c88c87d721ea366c6d38d7d071e17746d68ceb267e084c3f84dad9afa44642ee87d721ea1f743ba80370ac608d492f90b125e1366e88c87d721ea1f743ba87d3212a00dc00385631afe35ec1c78d8f1b3633840f0925e9b37001c398872b0e4a4cfc11c87151aa618c437c862718a1363e1098235267e33826bfc0750bba4acc1d48d6b042608d499f8ce49ad701d495746c9800e1c9428b851b0e5e14646c18db91b62367c2588567006e30dc6208359093a1f4c62288050d920bac9688f991a7135661c78da69a970b1c7cc4d3783e221e2690c57525b9) (ReplayFast.packedGroup 6 0x88417b86ed0e1e1c542bd918b267e08e488a81d304260c9c6458ca31b7e177c2b18627191a17d4423907d03e2323c0dd81e9191106ee2c2824f057606ea17bc22100220bdc2fd86cb0dde1c941a146ef8e4a46d48c846cb800e1cc40c087250a2e146464e8ca30dea1be46538c910af64cfc11c928504ba322c3188c89049e189c5c984d917291a1e143830e85ef088400880070e621c9431884470d0e0bdc3118c9c8d0f1c9428c8c750c4e328c311c23f06850bde109851b0a32188c3138ca30eb208fc11d8c9f1ab6348c6c18249031e0d2c86086c71a7218ec17b85670f61188e28b8519223d111e22385fb8e4a0d12223c04903e206a2124cd830962367a110c011000e1cac392851b0a3214746428d9b199a331c2b1822119a21c3c37a8fe5197617744c5898d188e12c466090c1196218fc2a090f5219908866638ccd0022321400387310e561c9428b8519269208fc38a86310c4e447a008c249198a09241108011000e1cac392872f088e334436086a50bf6331c38786f518a517ee6689353195e177c6cd8563069217ec21d851b0a3211cc88c90c10fa6308465845fba6a632bc2b18037015e1bbc22b8356888f004412480070442111c9a98caf0bbe088c0398563006e02bc280458188ce4c9a223c329049232ac2bd822100224d4c65780071b36158c1ce851b0a32331c2238cc10c9610e400b8037015e1a1c41981d32121111e1248cc7081611c41108329049232ac2bd801126a632bc2ef8223000e366c2b18037015e1b2c87d863b24e50926110832900224d4c003824919ae16046758ce9088e33d401b85df044601cc2b185170a320e3c22890fb06aa443c3e987dd05ea20143ba8dbf012e336427084e725a231942358ce48b034d4c66b85df044601cc2b1803719d20e3c2804249800e004411085fb13461bc495993530b02092421f8d1a84934d4c1248d270ac600dc1c783550fb221449a985170a321a9433686f70dda34540ae85068b03001c1108563006e00442fd86f1071e0d543eb90f50fba1dd43e9908d134613549a987250a1a1cbc28c818f00e6088c2ef824918da4b9c04990fb24ea17dc3ca86c1066a0bd48fa8125062e061430f86230b0205343c5887493471bc4959856326a614ec31d8037071e0d543e9908d134618f432282491a7a349c067930325cd268e2b1803726a6346c03982230a0343ec37685008de34acc3788d9726a618f41248db48de34d4c68e92b30ac64d4c0c785df1b2e09246da844b22321f4c3ca85850b0631ba124c08d04911bbe2ef822300e600dc96145fb800e4d4c2fd86ef1a3a00dc68f85630a3614741c7845106aa1f643ea8851210a1bc43b88d272316074c419926b0b0a345c8b98cf68ee31bd433646f1806e158c29c863b10661b1c0e98d1b231618f43b846ef8bf6001c9a986f10c761b1c37787712316074c31d86c70a72158c01b88331b2e19146998dbf1b4e11148584833871e49448f583548ee3268c6da46f18bf6001c2b187250e5e1bc4360877114fe0cc23b8c5df031e1b2c3ca8dbb1b4e1f4c22b91188de3462c0e985df0446158c01b86f10b0a160c637838f21b91bc62ef818f0ac620cc365908524a2369a365c0370bbe088c0c785410f2a1b2c3b887d324ea13a488c46ef8bbe063c2b1844706623664225863d22c64462343c5df044601cc01b85630a2e143428c851d21f631b41aa86f10dde1a1c3e987dd0fae42343ba90f525ce07fc93a929125d617dc19a84e109ce02a430f8c5b238e474a2fdd353000e17ec3528d1d1b4e111e22e92ff088d17ee9a980070bf634746da8223006e436c1bf8385268a359a86dc5df0d42158c87d8c6d0dda18ec88645fb800e1ab49a989a3231617ec0f88d128bf74cac99f82130af6001c35085630bbe436c33f867b08761bb42fd934d909a1f6c1a8532b871e001a86dc63b006e0e3c636c5df031e158c1aa87d30fae1e5487a859d0bed268e2b18d27006e0e3c1aa82230bbe436a3f8c66918d908860038567000e0044666832919e208846cf93531a461fc43ac85190a3a0ebc2eb8545006e268c3e9835484934bec12449a3831e268c10991d0a24718f433747598a3614742c285830eb1268e84687952246191431e82f51a7236fc6e347f186fe4d146b783891b6102be0578385196d1b2611a821d1a450ca600887310e4a18c40038a390f3643d411385690a2e146428e83b1075e00742eb854d2196101439887250c62001c28b851d0736419c3f88d908023001c28b851900220ca43648569006a089c51c879f0ee6268c9958d830a0601d409f8096a657001c2b48035044e28e49a6932a93471e7c3ed92b3087611b44d1534d8bba01d49a8843b26a947b63ee90e38f4228e601a8569044e438a4d1c357071e28e2364c03700220ca495980070e621c9439786c91346196c3188d831b3e33c431e91ed1b621b0422086a500ea15941ac838f22fa1f743ec877510a2024c04b866d063a48328f6c0492566367c2b282130352074c22583590faa42146d8851b0a3a1a94928926b0b0a1d626bac4051ae92a161dd8bbc8a03145c28c85010a0e10ec09f835923da025a4d1c01106521b2439289a31b8d1b261948011000e1b24542843b08da361c313822f262d2a1654285dd00ea158c28b8519045e1fc4426877326992a163928d871347)))) (q (q (q (ReplayFast.packedGroup 6 0x31bc2cd84df015e11643c5837f0ace00ec1ab87d5210a014c2a183310b5a074c43c46c38a3a146c8b98c6f0b36137c05784590f160dfc2b3803b06ae1f5484283951a060cc417b4531855633f226fc51d0a3645cc3c583951a0631bc14080530a9a166c06f86a7002208846108b9519aa343421f8327007a18946808229262d0a0602985530aa2153419887250a361cbc28e859b09be1594298828122e6016c3c58c6f0d820dfc1ca86a508ae340c3bf879d01be08843618cd518b600f414e917c8f3b137c63784570a62146c28c80af08e600ec860917d053e316a3bfc5170a3a315c63446c3802208840578b9519aa01040678327031600f40178d0106ae01f43e992af19ed14c628d85190c7a18fc61090c118b50a060dc8cdf031633fc02c84df0aca014c2a985510a9e1534198859b0a621b0c00880af03c22e540208281064e357c3ca85e31a2e01f401780c3019e31b462d46c38372337c26f82b1007215940f081a50f3a21444d145318aca215429882b1134514c63cb8cff0aca014c2a7859b015e078414082bd807a0692140c29d054e316c5d082c720e506e667f80530a8607a443c40538e4a1cbc2cd935719fe014c62d8cfb174206e466f82212162137c36182a9253d06e60298c5b19f62e84198856903c600f463786ad1065050601f807d0139029e226835880a74d5c67f805919020cc4398818102fe1434397819104f206e45d082d3039e07440e981e919be09742b4828f26a6357c29884df1b86031401c81a50f2e1e7c3db877f0ee61ec4610864504fe0a0463682bd172a089c03a8757012e024c0928141014e014a636c19100fa31b411e87b703221e5414085d72611370e67f81e919be15a40e981910662166c00880af172a1a9c03e8c210c8a31b46cdc159047a4872636d3531abe354411281a10f2e1e542ee8d6e8a632e84392872f0b36196c95041b9a6ae33fc5c985310372337c85884df053e33fc85884df0aca33fc31f8dc30f6e21544d1d27b18dd06e629880c5057233fc2b4829b007207840d281b90f2e1e7c26f87b70efe370c3228c210f6341fc99347598ad2078417b91cf034914c62cd8a7e8663166c2bf85850b064d5c63680af0662316c6cd811d17410cc62cd857f0b0a160c9ab8c6d0442268c05783310a6233ec5d0906103c61ec415084df087635446df8c6f05fe0e3c3ac8d17043e497a67dd35719f531b62c28583066215fc67f8c6d134607a443c90b10a8e137c15482af053e2e848578c5a98db0a6c1528c5b18da2e82858c1e924c9366e198859b051e0a446cd50af8e62060467f8d51058e0a1c142801f05fe09740e84c5b8a36147462d47b18662160c2c2859b002208840578b9513460a3c1508d2b0f623542830c3310b360a9c1548d9a8663160c2c2833118dd370e15c82c71a56031413f4c818a361474640917318f9366e11089a299f733fc636c1eb173b01643d243318b0a160c1988b9d09bd0cc619885830b0a14c428d851918da3084353864b1b3610e41c792be98db0e3c1988c6d0b3629fc29880c722a5322e0ad85028663160c2c2843b0662137c993843f18410cc62c185850b361104229845b18420cc495980ae98db160c2c28c6f18da308421f85850b062e842cd8c650442268c0f18c6f0a6231d601e838f252d31b62cd8c650442268c05785850b062e8463786ad0a6214e4353843309be10ec01e8dc298cb05fc06f811e98b734ac8b98cf89843146c28e8d0522e6358a5cec65b0b061614392872f0b362e725d0c51b0a3a35048b98cfa973b1b049368c6e972b146c28e9320972707ac89c4a7f823a02ba4d7c03d252d268e28d851d23a9262e0c78217049e214a4c1c07d04191ec6067815920c11e2e28d851d26311c460bf872f259d1bbe22290ae8d4f11ac219466d83c2001a057c0af19991506163828485ef15a40f092aa815f001c05782f6864f146428e807f076d0bde1108cab000e15a401e83550fba1e840f0928e8443088417b857b0e4a44541a142f7837633340dd8007015e06ec28e82210a3233447f28cbb0bba0bdc00385651b36150499d862713060c9a2a0c1bb0442334417b80070aca1cc439286310a3a14647f28cbb0bba366c313898323de16a2193c5410f2243d43ed85f30cca0d4217bc51b0a3218f431f8cc1264632c20ddc1bb0442056c39587250a2e1464281850708da1c4411f80a0851b1c4428342218376004400387250e5e321465185630442324c1468ca7265a0bdc3608c9b0d4a189c19342f7851a329c003822119264acc64b87250a361cbc3608c9b0d4a11ec2208c62851b4cc41464221851a328c00382212662329a110c51d0a3645cc64482f70ac64acc64b932d0dde088442a86a70cda1a9464d46a78a2e146437686f70a0a057464842f78ac610ec2368ca7263e4cb411087d306a108862c2818d0ac60882146c0071946158c0bf872f191e0bdc16a8c89031a16140ee828d194e1a9c996931d107a08863ca82210bba1bc6645935319291bbe2208c9a851b4acc64b851b0a3211b497d8f991922323414682bb17422e7c2068b9c8d97424c2d243278b064acc64b851b0876326c98f847b0b5226bc41e9093100a1d843ca42f7991e328c00387310e4a1cbc0f286310c4e07a48c586c3194e1a9c5804221831e158c94541bb8022001c395872502f6) (ReplayFast.packedGroup 6 0x340e48d33018a454c14d90b119d1072600681b900a60e142b393472162365c67480c722a60a940e48d46809b01346c743bd8392047a194c32919b61a9c0f5801700dd0ca614d8ce508f620220d2c0c7018a34c2027c2e5023d01361ed81b900a60e142b3803b06ae1f6440c87dd0f021f4c4029093001a0cc428681a509aa16041de836b095a12ac005804f009a1aac07481872162149c412843d06521064093876903c231ea21ec1b900a60e142b3803b06ae1f6440c84ab0fba1e0419887d321260dac00580e922a6037c006817f023e42c432d851b0a3207ac0e48af10502480c3868af8877b06942c081b900a60e142b3803b06ae1f54842800d0662145c28e847b0a024d0c2d641a58372014c1c2856700760d5c3ee878101be00340bf811f00da42c426f83bd0d4e030c07481a503c24ae421e41a580a606e42b3838500760d5c3ea9085066216b431381a4877b00340dc803b00a60e142b383570fba1e0426f90b10faa42143ec88190fa6201484980df0662146c28684710e220ca423d80c7224a0d941b584ab0832106c5408999015a1a8c02786d50c8a136c0e48c7f07791c4619885170a364944361cae7093a2ba226fc13f01d2030c06380c50d4e137c69846a78a361464320c64b08711406858832889bf193497244b78c9a19ea21ecc87028a33aa194c1e119c9069602983850ace00ec0dc83570fba1e840068cf1034a0a9414d8d4d039234e2140c28119b20aac694428185360a5c66e414783d201ba006cd07001a014c1c483310e4a1cbc2cd85670652051c11080af19aa062c21e8d0508664acc235843b1a121b041408c16887b11ec21f83570fa6424c40287610f2a18f43228d0f0e2233e20a3c59b0652159c0068053071231f419885170a36143428e81b906ae1f4c3ee87d9212620143c088511032051c684843d096e341423d841b083225a46038c1306d6190436a80ad009e0ef61c480e9224a1aac093818702ea1da441c8825077a149a25bc51b0a320d2c86085810d8510f628d8519018e0314682932319f1051e0298389001a146c5fe84d50b360ca402983890ace06e41ab87d910a21f743c080df0a36146423d8d05069643043538cf908ee031425b843d028e33f48a9829b1876335221ec0c501d1003602983890a3614642cd856709be10ec006834b218233e419483570fba1f643ea878110a2421421e80af2506343c2c08d09018a140425bc4b71911140628c800d0a360d2c8608cf909be10ec02983890ace166c19483570fb221443ea9085087a02bc9418d0f0c9610e40628581004a005c68487dd0f0203a48a9813f028e0a6c04d8cfd047e335225bc14501d110f619892b308d63424687828108790ca601d803d04423352006c4df0876159c02983890662341423d800d100e202c3f087d906d600041ab400d9a0a014c1ad859b073611ec26f843b0ace0ca4680838918fa0cc428b851b0a1a14741a887d30faa424c84a908506d60d943b0800d0012013c02683bf0f2a0ea432086d5096e10145168c390c3a06242d481750d5620e226fc5670652340402983890a3614642808c8909be342422883510fb221443538d0508f612c462f46a78a3614642cd834b218210cc9938cf90d4e02ba280c56700a6166c28d8519002200cc63c81b90fb221442808d050696430499386c399f21a9e9418d0e8a0311ec61644df8ace014c1ad859b07360e2419885170a32147420285030c3a04fc0ad80af037200ec1ab87dd0faa1e0484285a90502160407480c71a090ca602983890b360ca4686856326a633dc68685df193e32241118073002200cc28043298b36327c64480111a124d4c67b8053071206e42b3803b06ae327c3ee8c890eea051410c92748503343c3528d0683931c9402c81eb058e1e942a7828506860b1c0c081c8838f0b1c3d2854f0d8506e60dc846308b236d20dcc44d08764c9c22c8d96834f0a7c8a941a18a36147489b405389be069c637837f0372337c2b482810b36078402980af0d4e35bc6108229087e497a029c4df0372337c0f081a7007a31bc1bf81a11aa215a467f80530a9e11641ab8c750fba0a9414d87a11742316c3f582c7050a0bfc68b41a789be071c6c78d608343137c0e38d610a2e147420084df0372337c2b4822503c233fc0d381eb17420a840d08799210a0cc41bf85af0d5a31ba0d3c4df0372337c11281e1034e2e5401f856919fe016419885170a3601bc1bf8c6f007a0a8c3cf87990fb642141ab8af3225106e626f81b8838f137c0e38d510c561c941ed859b0e6218dc67f828100a6153419890b119be15a40d381e1044a2e541938d5f0eb202bc01c82ab06511d660c5851b0a3214743538c210eb22eec5e18bc703420e7c20992388eb30a541508c5b1a962e820e3c4df0c561c941ed859b0e6218dc67f828100a6153428c90b119be07843ac8011015e2e5435392fb064e30846b48d5f09622bec5e381c703d63e645d0828f18b51d6626f828119fe42c466f872507b6166c398863700b2014c2a7818100720ca414d82a518b62e8416381eb0d870a140e4c2ff03910ca631583310a2e14745dd8bc907ba1d620d3c28100a6153c2cd856906521b0c01c81a708764c9c610844318dd1b0e28d85190186031c21c8c2089bf146c28e91730f160e54681862b0a3a146c8b986c319aa)) (q (ReplayFast.packedGroup 6 0xb9408d806910da2ddc0c182550166027c67d92a115be076c75a822f1ba52746504827304ce09c44e852978a8a345c1b590eb23d64a5c504824d0ac24b3467d924925854b36398803f24922ddc08d81830166027a94bd28f252e4aec03e832324394b0e966822f2586374a966ceb52587076c6e152bb9e1e08bc6f041cd80c60732166c06105994ade78f821b1d894abe78e86271e3d4a8667d8627253f3b2c10c8deaa52f3c3c947822f0f6237828c1c0b3230528f6575826f14793756117821b1ba94a3e787821b1d812dbe394872316dd4a2e3458669262214a23f8c6670fe1473e345886696ef05e48e7825894132ddc4f0826314112dde132826f15592b3e50a826516ed2896567826f14494a16210846ea4e70a7c359526ba4e649aa93dc27b058549d681a8627206d044e30d8112a4e718ac3148e9aa4d73a243138e86a4cf1c8c8da520d8e6e199c35951ef817e37922e0c49d0b810dae1b58b52a38b3c740ed8eae8b8348345b1457d8bfa060a1b5c723068a47148f7837f06d617042df8399072e15f277dc2ff0f6115f635f85770ac21ca43988723226e15f43148f111df63c2c22b82e5023a21b471f8eab00760d5c3e990930b4a1274921c9fb04ea2a722bed1370d7e15dc2b087290e621c8c7958f1f1e023c3c22b82e5023a21b47228eb500760d5c3e990930b4a2ef424e83e713f50dae1b582ed24590dae12682ed23d615f41ca837f0ac21ca439887232486189c78e8eff0f3a0b9408e913710da390c759803b08b201442c383570fa6424c83e836b037a11ec24e82751e2a27ec4fa84670a59494654b827513e9490e8f583950e521cc43918f271e3e3c042c1879d05ca0474866886d1c8a3ad422c8051037a4b3421e522da45a09ac13a89e6a3df47bc8dfc2ed05e2174a089ca2b06ea007405b8113237e0c0c12c51ef85da47148f5872d1a8e47bc313924323a9492639487310e460b9443652438f3a046c89b8f1d0922127c91cd33513ed47be8f58d471e4e3c048f787290e621c8c54885a303b62d1475a82e710d948be1278a88859b0b340e7522d939e09b454451eba45a18a48f5522d9e4e18ac787520d82361242901c07b21dd47be1c48f1ea3d7189c78651d5952209d44f751c7952a471c54847e78fce14a28e9c7d321260daa8e7c303010a46fa8e5c303041d471e1ae8a98a38b1c8c87583449f77415474a829f1f75460e03e8258a2fb0c941445137a40e27fa897c16f029544963918344a21b1cdc5b6832f0141437639487230cce43745b650fb850a0a1c19180a296df13e43874b6196de48344ff4b5f964e2d843338b5ea1d707c444050dd8e1e436e0af80a0a19b09d42d189fea1831c8c39686c0a167129c0a4c1490a5142be1c18f20a13709d44e44b358d161ada04cc68b1669025604c8003012941fe1cb805b0f1941ce1f28b5a954745642944a01954609d4500506380fa027a830c29f22f539a629b92789bb7016c1bc4dc38b0a0e342d6883d108641f43ed908f06a9357e98783549a9700dc98b422b9a9608b41158dea9a97376c1178ef49a8f0f248594d0d8a8a150c6864d178e460d0a686c253039a0074106428b8a8e150c16387a5003e0a2a685c12d01b910560c884148d07496c3414813893a204a437c22310dd341e2b690fa9a0b159495d47718ad61dc2053c03b014d31e601b8c789a0700dc9704cfd855e43aa433c73710cd0f061f283c099f748bc9164cf989d247123c2c3150f09301e60b8c068fc315d43f0475989b61d62644c035256d10f62b3843c9903062c9824c7f8b0a4c3263ec03706b131ee2b6909a98eb158c9764c6f816e490a610c57518412ff61118bfc98db1d4c1a242e982120ba2634c317225d317e0c391ca98b71d1c4314853831e214a411c18b1045029602180a48377037c0dd4c5788d6499a006c00d1a15308601e8354982f09a413288de980f2224131888c97fb01cc2ef81fe979312f41da4bc780922f0e0ae80fc977716242c5873290cf128c4334afb89ea2bea161c68b05852e8603e807904b920ae293882b07852bee2108afa814b07d40524b95a0524144258904295f704cc2674af9a02a404c258900a95e31cb4394865922bd2ba62a885490b9528ae2c8837882271cb428d81130922017c0c143dd87ba28c41f08c2487bb0fac1ee8a2a87d32ba41f583e914652ba651883ed18912a065408e67052a3902540c2ab052e3b6a52fc585037928b6516829b05623eca516ce8b053a398a4d1c9a3053a0a6c73f49a39cc20ac47d5499993323f041588e6893330a7414d8e9c92d307d48ad48558b2e418c0e748338ca20a22388c49d0e210ad613d82b48c27184c2af48098e520f52403c0ab07ce18041e144c5810e13141da47e1807a297a3d8c07d041d1e763a793148eb3049c3ac477f830e05323b0c18907ca49223acc187029d1c4639f80d88a030eec61344df9b0e4d4c69344ad85620a7c66c443d870a460a20cc51b0a32136c61b43bd8a3629ca026c59b009a02bc194c11d0bf5072623d9268809b013406f800d02fe0ef2026c053039201340dc83850ace00ec1ab87d5210a003420c9153087a42c4194443d86620a6c17b8d2e8833030c35381a48653014c1ad859b039201341cd800d00b206e41c2856700760d5c3e9880519b203141488328839306e42b38053070a) (ReplayFast.packedGroup 6 0x49c37e91b3029948063358bb6a3ff3e1c10a8f0e8fef0d7434787f69f1f08541148f8ea3ab199c559516fa2de47528f3c6670cca2c9a8eacf0d03aa3d528d3c1e11e4145be0f081db1d5537ee10584539bf6114a27bc4f7234d459e28890c0a25f10043194aa5804a007c05d42d7822a0b5a501caa504de098c5014aa593a60994552512984d20f94588512593f609a458c4701a3ce1c02886c9e9151609a458350dd954227fc1348b1c939327241348a58a0e71cfc33384e718be0c748b74a53a0e616fa4e6c9cd14a52916581826f1489430619b923aa137459c293507384ea27a27cbc26704e6280a76ed07313f9273652e826f139927ce1f189f293b7276c1398a949bab44dc1388dd496df28b4315899993322dbc76e8f28945b28b47888e3f053e3b5a521cb0104de290a089d1250225285650a85be93af475413889d69dbb0a7c1588edc9417099c1398a0a940b099c1398a049df71b4441b47f78fee0f0a70cc4a72069380642b885e9a8f1d042944d0d8e82148a5b7c9991c85268e4d192a0808b152c0224b6196ee060a57dc03d06b12a6e06b818293ab38bc3158e208fcb4b243cb4045a4ce011233ac03d0ce91ec62c393068f4f12642d24675a4ba30820d3c07d243905a617281ce82330f6c84c4045834e011408c81d502d208a46fd82271a1a37ca0b4cb53023248b430d87230cea0d144e3827104ea27cc0ea81e103be151c39189e90f62196c2bb879d05ca44dc4f587a706861cf4345832506221ac4500886502d21eac4fd83e318bd1ec613a827103c207544f989e9138e077c391879d05ca44dc4f583430e7a1a2c18887e513f605a43d886b082d3219442e87890f7a0b04162829b02d205bc0a684d524311f96345873d0e521c8c0c383e30fca2804192870f13da135492c92310a4d1f963338c5f22b21ac23d8c6670cd228045b789f48ceb0464138922d0c3609d44f9851503aa1c8c2ff907721ce27b4500834513d21b4c39c86748f4f27a44f687290e621c8c4f5828504f621b479b4675866a1e74172913713d61a2c2e0d1ff24b1046691687230b822a7c6fd81191a1a2ddc1a282550e62116a2e0c5c10aee48b4126819b0ac22a4c1148dfb044e33ec686862b007a37cc71085851a8e38641c2805114be1e9c83e906f0fca1f6c41e85a506ae126489445c19a2e16fc54982291bf6089c2e082ff1c660a7470045c18a8e15141148dfb044e083c7198025053a0a2470045bfa1362aea08cc2250452089c70940458e460d140d3808d245a0b6468b8311008a04640f081d50b7e196c2bb87b1142a06742e08a5d0f3a0b945b58b330d1619d435887370e7e2db45b3870d243117062a385430646054c2e08e4f05363cdc17282848f63196c0ea81e106220b64046827104ea27a43d889c70f3a0b9489b89eb0e7a27523d8c9e90aee01142a485450a860cbc191815302be1ec4178867d0b82096472780b701660a6c01f802f1e6e036c23845c18e521cc4391872d059a095a2dfc11903aa078468b831105b202342df8a15033a170452e82f116d6443486e82e51666275634586750d61170618887310e461cb4197815302be0bc45b090dd007e015c924806f0a5a3d947b583970b822d9a2dfc11903aa078468b854704e209d42df80a08ceb219442e87890f7a0b04162829b02d244ba2dfc9e9245a0114197832314020bc489b866724920b947298f6d1ed60a1414d8629244e3eca08cd22d1a2e011408c85bf15762a7c11482150142196c1888545065e0c8c58187b11592396c36982f105360be458087c50e6e21ac37d45bf8232196c9168d17008a151484d85bf0452085413980a106220cbc19189e50f62275439c8e5b0da60a6c37d907505f116fe08c922d1a2e028430d8a950a2a273c84d831105b21ca439185ff065e0c8c0af8a01151e1ce419a86d30b7e481c33e82e5151a1a2c900887515321f3457d920b153516fe32d86750a5a2a5c9048a9c823348b468b80450a8a16fc55d8efb153d01163988159008a0464059807b03053bee114821521820ac414d8f971df63f0a860ce9f1cb60a743d882ff1cd516fe050909b1a2e151419181590f6216fc11482151cb60ac47cb45bf9a2e0564191832f21360b64916861b0a8e17fc54a929f140214542df913705ca199c39c8a8f050a2a34345827b24c23f0c42e86270d6116fe2a382e7050a28b420185bf21812856595826f14294a7e4e783e71529426e545827313a5275e548827313ad271e4e382712135271e4e38273149148b64e8922d153e27f41348b1a8f0b1cec3c251bf95762c0c5298cf915d544960e680630c3628aa75dc21b1d75069e0d39124a1f707940ec8eb29f8f1ef49204f23972e09945214dd593c609cc5804a099c1a08bc7f649dd84e609c44ee49df93b60f8c4ef436b9f8e3f5c3138fd480c301840e741a786d6345c50481a721d607dc2298d0d0e62274412a8b7708b7046c0c144539baa4a7a0d3ca091a2e0dac8df837f007e07dc2bb90eb0a92151c2a2856113a24a5c9248259256e0b9408e80b322ee43ec90e80c302be114c10d8e371d723b3422d81a688a73b7c7918e451e56114c0d352c3853e38da950cf031c760a7c7694b99973209945224a09a4ce282294bc7b106464272097c12f026e0cca504d2971a2e43ac1b587290e621c8c4e8861b0806))) (q (q (ReplayFast.packedGroup 6 0x126c35b8971093a25aa24dc49b137525c625386b6893726c424d89708d6f26b424f896e8767049c0928bf684ab1a245cf42538bca0eca02bc72300ae18641a1834505ca046c5c9825304b202cc8f08723013209541a24057a4ce0264398872313a2183c1a1834502361adc01f8057138e02ec87849c78e62241e03d80790305015e01f8731003a43bc02b46b7a4ce02644e8860b0e460d0c1a2811b0d6e0956875845284a71cc4129825516c123764eb8a248d6f1cc435b923b21fd017e02f83788b2316446ed488f90ae1e3a408c6d109c2049c4834529a28214a2403c4d917611e4e93088248d6f179c10546b38452089c6e7461784363af22f0cdd91c151706445827311f916fe2df82711429167e4e389cc8b1337545214483948a09c413989e4858b277451e40998f3a02620d5c1b52481043e2c485ce81331adc04c810f008a1c8c2ff8345236a0b6417281ab058a147c43190990f26183c29785e10c5a2a244ed8483093e27bc1348a908907167c54942c58e4646d430b82c50132043c3969125102212741e089da858b043c39191b5068a0b9430b804503560b6404c872d224a2044359873f0782276c08184831052183c39f85c1021e1acc345860d0396201c211859b166a21743de82c5036a07544f391291e15170654a85c1139d201e1ed862d0a52167c0c489ce8f27043c916409981321ade35b8b6b021e46e486e40998132185c3c9852f021e46e440384a509322d042f0c52f0c1a183c2f04793821e026430b91b9224214bc30680450ba20b940e581ab08462a4a359cb09151a09a44f545c183120f9429440998d66043c8dc90dd0e460d1417286b32372183c08785ff111e026487390770f26128c58c8b59153a2cc45948b6916720ce428a868b036a1cdc2e0479381321acc3918345021e182c83b820b21ce19f43c991b90c1a0b940e580450356237204cc6b3111e1c8c1a18311068a0b9416c91b9021e44944e4910d0e7e296425184e51492455c19280988b831b4c2e0488f821e46e440346b38d6e043c3918b1b16d62d9c5ae84a30e7e0d148da82d905ca2a7c5998b2b036a1a2c33486b310ca21743d587bd22ae496452e9077167521a65478b0e90230114305860d111e043c434881093b727dc54c82691629241e0a691b322552046306860b021e0114447881122bd237e0ea8e5291bb3e447908f6503aa48ba434c90904d22382408cc17120d201e54b8b128fe7049418991008f27479c5af8b2c8ed731a418b8125241d1c5e2c485ca8d731b640a646b78c3a185e0878723236a48b2309c6170c25196639b86650d65120e43084830cb6036230ac34b068e122a087d267021d17863968b1c89071a3c08187290e5a20443df848282270a7c76d410f8c22186430d80450e461cb4087837f0b9e1e741a2834302260b940d591d90bc2167c5a6849f16a917861bf8aa11532471c2f0849f202d17862d085a7153d167e39487310e4621b4211d1c503c2108a241c48323f2102c2cec2790cb1108e0ea8f60821f184430d87230bfe1cb430a88df0f3a2c441a282e5021e2c5c296842310c61d7c1e084ed15261ae44fe8b5b16662db452e8b6316ca145405583370d161cdc3688185024e040c87e44238e460d0c308810f162e14b435f804503561e7458886190b9a1cb45868a930d722cac33482830b3a12642118b628b3b469c82a4423872a4762087c0450e460d140d582e505b218443ce8b110c32173430a861b0e5a27cc39f8717161a0f04087842313fa2ccc5b18189093a14a441487bf10c249040ed8b3488471cfc16c8275219a48e44f5849d0d6e3c7442e81d51f8d043e30d861113e6185454f89db139e2a6424e810e8783108c88d410f951a1a2c19b818911ba184454f873f0a1e18ec12685ff078214a441488250f7e21843f98835166a1acc40385e10b3e167432d8793021e1dac54c87b124811c5e588873f094621a44fe8b2b0e2e2cca434cb11163e128c39f8275219a294c4f58b350cd21a2c43288690f56271c68690e709c6280258fc4a30e7e273c2df8a8d0e2f062494546b984ea27c235ac6b90e2e1ad2141c70d0cf9043e39487230e5a108c58f848f0cb2212c0be810f04b20d0c17f828291bf275c5a146158c22185430c804511be223c13a891b123a449a447c88f111a157a46fc8df11c2449a35bc275219a27dc34486b6963f108c24549f39dba4a7c13a89f2962f490c5b34b11a26e2daa586d25116b92c2e7c7928e960f037c8f245238176060a131c6670e7e148a022c04516162c1c131826f0c22281a583c045161646e4583826513b12c1e3088aa695df19a43338aee95132a2458c8b1116122c1c58f8b0d0a2a0cdc34587370cce169c90c86b109da2c5a5afc66916bd2c5e77d8b16a24b449454e4b1d8216376c2484b0b808a46e43088b0f15262a3e13489f0813320a443086690d662c2c04c45239616148a524d0dd221a2a5c4e480e722d204944f68269151d27264e48a48961720a4413886110ae1acc38c912a952f27d41348a9694b3143c39185ff16262c745848b07094619a439f83370d161acc432885d0f5620d48ab8a5920ee439c58586d3163d48ee040820c975730746088669175548c662986691771403e81a8385201d47fe269817709253e3e11491fe8fef3e3c95b40b18162040c3fb52098da2) (ReplayFast.packedGroup 6 0x83a096cc210d260fc2060c52f018243a489086110ea607f41fe812d04ed05a605b8168825b017c80e824d025a3cac01e857503ee0b9408e90571d3e0e0c22c835723261f4c7b6907d03aa1ec2096c239033d03063a981fd07fa0304096852c872308e42bc82e684ef07dc12d82e52325017e3c6858d00be018c85140c18ea607f41ff83fd04ee2d244f88b3d224243a40cf839105b207dc17882e515262c945aa8b2f2432075434580c114b60cbc83b875f16ae2cdc5a59259094a428432c4391a0fe2cf48578f0284ef43a48908213045e08a40cf8ded21b614b20cfc1f3213d03063a981fd07fe2cf41ed859b09aa448416c90e90c22145c17682f105ca2d540cf80c104b6097402e81b78b1e073a0cfd12105ca2cbc1788b5505da2a4c592818505b243a427c832509de0e445a58b4f04f61752060cb2f0d162a4c59280ab030a04fc2b6831116ae0ccc39b830506061ac442a886510be1e243bb87fb10ae048c060912b006e023c38d85db0d9e0f0c0db83831ec904b63e7875303fa0ffc26a90e922421844126861d04260cb48db924510060b9c0fd82390d0a067c50f82ed05e204b4563419fa1d20c44890819f05e213545db8a3518a606148e487cb0f121fcc61984ed0975067e26a83110d4220342fc884f0f6a09dc0e986b50876067a342d1210ea607f41ff90e906222f943428a6885cf096c12e805d03da163c34882e7039d2f9689082f114f51a162cd82d90d421a44851817d016e1e345358a7d14c61b4c39b912b10e2218435892570d0a1244539480384261354188861d0af216e42de824503f61ad421d84ed033e200c5348a6314f629d4369912b025641d417e480397ce12ee09286d3239220343e58c45146a1e243f48185029e352c25d419f97722b8c2fc884d0fb6444488c819f1bd91ad62cd84d50622200c5f386b5176e298c4068bb88d6b135418882d917ca29ac53e8a7b094a1b4c35a8e0122552f9e5638a1f025b04b45f84be581ce13545f28c53146a47240c287cb0f121fca5f2c4d50622203460284a5023a3a5a406c7370da6472483a86fc900730d45d68a7117ce30cc36991c920ea44aa3e7d0e90c222e840af908a8d27200c3eb46498c92191c399469183da4582141c6bd0505119634986910abd04b6096827517dd04b62978bdd0ea242641ed852d1a06448416c82e507222e8c5e78bf30cce1a2c39b86b11a1a21945f387cf02590e463a8886317ce0e443348ba2872314bc5ee875110c62f9c2528d030d6a219408c87cf0a5e2f743a8886317ce04b62528d030a5e2f741c8835b025a498c8ec8be5233a2fa2096c7210a5a135484c83db0d0a340c0e98517174634345f386691bae2f7425286b510ca1f3c4068dd924c62f941c8919d06b62fa40858699091a102c23280e714d213c421b8017025a466a6eccbe717ba12945d1866903a61a842e99055050643a26ebc72121320ffc6eacbef04ea287a686c4d50ebe218c2768a6917e62fac39b8667063a1b443588e010df9340e2d185a717de14bc5ee4cfd85d644ca644c36d216a05f41eb4c79a5e2429c9744c179b920a7c6eb4c15a5863ae2609c1590e2904461a3805b00ce0442606c75524892bbe5778b6a97ef44145dd4b9f8b4626625b6d25b005e45dc02c825e96d72edc576866b16092da60ea81df1e7d09860ca826096cf0064010806e8c8311dc320847096cb40c482c84b120992d8e26e840d209510c6325843096c30cb486c41ad8b6a16ec0d64b5f8e521c7c31a404d809a001a5aec74d213103c62ba844d018e42aa075c0f1000a03aa5adc5dd045249e25acc56718f12d362b68d02968315ac67e4aa18aea2a8259dc60923752a6e2b78c8889ef1b7427b43c18d320f020e6c599039911fe288847e8bcb179454d8c19092a305259cc03b262d0f261e48a2a966b4d342f94b339002212254dc5e509462a6a2f2cc0d181e127460543af8bca0eba598c38f07064042595d00103b63d1258fc383071e0e2c8084b1da2da116421f8e908d971b2c3e94b1b8aea00f48724593a0123d2c0eb8ef68397164c0e54b1980ee4a1a58bd1bd1a412c5639880d508692c4e028913c961b34842ba803d23bd2c2673a844b1ce12a8e063844d22a52a862b685671e4d2a7e231844d1fbd028e00b80a2953b18f43384a9b8932304a54cca99087e115c8274a99a0ae112c82249e58332279254bc03b08c6432254ad2bb0452388411392ba951f136c617477f824e136c3bf4a8d8aea19d2544cc5f10fa47224e7c135139d2976213850a8bab0c4c3b391f10ba914a624e86890a511c4639f849d15461c424e3c7310bce08444e3808103051f3619a868b05ba09ec43a87c30f9a2966161816f05f5294e279870e9493199425184e3240909060cb81930481291602881be94871e0442249e593ca00ba0a4c73f0d1212740a44a3d87ba288a512c6670cd229021f5c1890e7e0fac8594a15803600a404e477d8e521c8c3be43f987f24262500c019004e02724fecdef049e37da4fbd0371e1615b433a49f38e521cb48ff49ef870a4aa24f3cfcb070a3f8a4f2c73101a62a6a4e3c085138d1f9e3f3839093bb16844cc49cf939e134a4edce45053e3b7a4ebc29d1cd5273e26884290a15273693a862b0c52414a4e4cf8d049e3d7a4e3c5e7042125c62c28f4c8d6f065c0c982448937)) (q (ReplayFast.packedGroup 6 0x1f541c390b906a2433c2258031006e32646bc834900fe339c6b28cc31b2a064c068805b005d0e1e1c38684874b0e34002856507e636ba1d1c2a91a0902d628a850f07460fc440087ec81074254869404b800a02d42b0804b0106105c22e83f3074a0d4220bc56107e636921d2c7d5100236bc043c5150a1e18941f840838096001405a85610a2a143c041803707e60e941aa4083800a02d42b080830896105c40587d906a1020e00280b50096021c2b085150a1e0fcc04183a521710fce289850f08ae1a941a888170951020e2b085150a1e020c1a883a58faa20041d240838a2a143c04183a587e218946d740838a8e15142b085150a221ffc40090950faa0d5400183a50105021e2b085150a1e328431283f110021f541a884571931020e1f98cb9105a32fa025c005016a15840258083010e0d9e22b8daa810f1454287836706a1020e2bc856101061f4c610835108ae339a041c8050106112c20b4083809642541d185470ac2020c1f98351010e1f621f9c43b08ae11746d28d9525b235e2043c8211032144c28784ab010e36946ca8d7908d24b62041c04b0af214542878083195242e41b3c7d5100218a41f840878a22143c2754083809618a4096404b8ac21ddc01e877907e6308409687d30fba42543d090931b3a012c0418ccb04e6208a041c54b0a921454288850d008203440178071074a360404380832175012e28a85130096016c1b38d6c8ef3112c3bc4789a31e0d5a3bbc7771b791de61ab918f082f1444289863d082d1dde2bc8cee816b02d438dc38d0d9f0e2c6d5469b80fe00ba349c07d005d02d62bc854b0a92151c2b0850d07160e046d78d6519ce41fc02d803d0d26365434d8359217210ec22e8cc3227e369402080d1098200bc05a90ba8d37016c2a585490a1a1f4c3ee90950f420e8c6bc83cf0d36330c02080d1005e021c85d469b8a9615242868c81193200fc03f92328d271444289844b0c7a1a4c88844eb8dea13aa349d18f082d0e8e28a85110bba0e8a342c5150a2649f2002cdb30d0a001466785130a1e116499e87d08cb3034401746458d2a446a1f9c5150a1e308434983f2800b1a140028cf30aea14542878c21025a1f5440083f304e609d433a412d8a2a143c09640058a2a1444289850f0326012432c8ca50d0a1a6c6e085670c560fc43ff88012126425440287d506aa000c0029087074a35c46c2834700b601fc01780d1019e368469d8645083d1a6e3428659194a029428a850f042608ec6928dc50bbe18a42b685f716660fc232cc6590d0b0e2c6d94659817e00dc28a850f07e620043ea90cf1b89194e322827e8b6715d496d450990f2131e2a191ac828f010c02c8146892328f460083e517f1055e04492f680c7018c0ab43b38b7216cc2af4391802e4b4a013c019004e027a0b4ce15070a389a02fc75300be45fa0abc59906f1033634d849080bf1844890851721d2033429783912432436c0ab8453098e030435d8753236a017a060c305242d017e28b91210c2243a429783912432033486d815708a6131c931906f0ea60ecc02f86590182496c173820f05ea0c9418183050afa2eec05b85d10a9205a421d86530a122b448ea8ad28ca7194c1378a228ca710ec8378509a43e1424018919a8a1314241c186530ef21aca329c2271bfd14261c18ed30ef238ea0b4d06f0ebe05a408e85090a830e0c4d14509976e12941378a1282d32dac57784a5156d055e3a985170c22448487480cd243214bc0b481570e0a1ccc35d850904ee07b4167886c84ef1844851827704b514263a991b505cd131e05980850af90b9e2a685450ba1055e0b4921921d2033430891210a5e145c3a9833302ae13c42be80b305ce096c263820e85cf07b412882e6898f1d4c2a685450bd61aec8da85d082d3145c308912121d2033432c80c1064a05a412d83050d762d54592866716ad05a68748517224217f40b4830304a2060a0b4c58f03da18440b4825c87670ecc17f830104b609745dd81ed016e1e921d9c65110661504142802504b60b2c10785eb0e6503363a991b501990bf63288284819b1d4c92290e9065a1844890852f24c6017c90c86590a2e0bf42fe858f019a14241d9816903050ece2c785fd0982131c24687330d760b3c8b085470d3d033689085fd248a46dc874832d2432145c27682e7040a09440c1813d019a035423942e78b1e097417380b72206073c167873285fb18443a9924521d246dc196921909aa1964060831104b607ec38d85b90d0a13b41d982fd0ca628445d88ba323921b3c36881270eed0ece17e866723ea194c51a8bf1188a47241d986cf0eef1f2c06f87e908e6102c25c42fd94fa311c51b8bf3030a049436b82fd0f961e243f4814d160e12e2342c6850d2248c238dd1210e360bc490c90e9065a1d4c9228509224214bc32c80c10a2e17445dd84bf0eee30d408e916c8eef1a44342475f97561a445d38667181d1c6e8748753236e0cb4890852f2432145c27682f117ee1742367c185024a483c8e443918722067a35ac6b5134e2714334893e8d6b1a444d28667126915f62be90a28d231994900465394c6199c53d464f8ca6193c3994685986a2eb43338c328cb3448430885170ea6192432c86bd0aee49c4431867a8cb31d4c8bf40c18ea603048bf45d58166097225dce1d1c5a1bbc71242778166) (ReplayFast.packedGroup 6 0x18ac398872507b618dc0c681a319d6147483c85430a8a4d5c1938d690a0235f20c6c725034633ac311817782e60b04003862b0e621c941ed8637251232720b9c2c1000e35641b38d8d0582001c2b381a319d6088401d83550fae43d43ec88510fba1dd43e9836f1afa05cc64e81771a3e01dc1b84177834633ac110800704764d2487582c282e70b040038567034633ac110803b06aa1f4c3ee87750fae43d41b78d7d066206ec03a8173009a36ec0bb8db90bba1e5423b897682e7068c67582c1044200ec0b9818d0eae35fc0288d6886e3068c67582c1044200ec0b980070662159c0c785e30eae1e546bf81771ad236ec028804c86df42340d18ceb0582088401d80070ace4d4c64f836f1a3e32746dc8bfd252209b4963436fa6a6327c68f8c9d044636e2161cdbb1a9205dc1d142c1834625a467542b5831a2c4a0d1c575007a068c15a80070cda0a8c3cf87db1ab20d5215ac5170a3a0ad41cc8400856b14741618519056a3f946be42b58582363428e907f1ad215d401e81a307760d5433a87d30fba074c84987a1177a348468480590b1e077c6a4811d0f4a0ad466342c3993a00d40d182c30cda0dbc1cc8d8d0aea0d9c1bf83570fba1dd405f8093252201d468f93531af90dbe6c785170a3a363416084908587327401a81a30aea0a8c3cf87db05860d9e21d8367150636ea1b3c4571b4d0b0e88c8db8858314746c692b50702001c83f8d68856b0a6c69a41a3845236e20b9c0c7018a05ca0bbc63f0c7a05ce69a93471b3105c639d87008273406c2259012825b100402f840282531f94151410185ba09ec34586d30e6e199c09687b910ba21ac15a82b3241a1ac437e86fb007211542b181010f9231a417d82f902e204a42ef821f0f9a187c07481a30ef5040633386d30e6e09ec16e812d10d61bec37e84d50d16217435885630b361ee415a920d056600e406f87bf05820b0c0eb858501fe05cc08087cd0bfe187c0bb813906170bb408f4139a43204e20bbc45509ce129c0748a430b5904e657e81358ea618c2096c7bd0f8a296208cc4e7030e4812087c6190e6500161ed86bf0009034609c8134819b00fc34d408786564732002c005021d01fe8f986fc800b00141b7817707b60334096807f0a1e3002002c0cd025a0f6c03f81770a1e021c0668721025a0464068800523821d2c3a28678825b04b40bbc755019905b60f785d2823312a434283db019a01fc1f640d1819a1d5428784690232033438f80050c96034426781770e42144c287848f187104661ed852b01a3034427683c102590346068812d019a0014383874d0cf9034606680050c961c8488d40cd800a0f6c08c830b019a192c32380d102da1a64247416d800a192c286868d0c91034600280cd0c960c2c28683db0c920f3424540cd86160464002850f07b603342bb836f23c63002066c3db061605b406881190a1a143c4bf80cc81a30d2c1a48347074903363098367019a0e1c2af83ab07aa0344399436f800a15dc38d430b823204b209dc13b0dd20c2a1a0c2f1068105b608c84a881a31c9c24383ce810f0fa4600404b908e4b1a002c0d107b642641ed84ab01a20dbc0258515183e145400280d10e9a1d1c043804b87b605b403f80d10956012c276928480ff1c8c3908c8880970f6c02584ab02da1c8430a836701a21d443a685cb00fd0d9e2a7855306e6033203fc04b01a21d4425583db000a01fc0b687230e9a0d9c2758bfa86cf0f5c1e8836d06e6172c1b3416d81a2144c0b683710e9a30f21b8c3db213203420b6c0d107b64264002816d0cca03442898747187d05b606884ab07b605b41b7c4ed0a5505b62898c2c81a303440b6836f000a01fc1cb836686df0f6c0878005095605b41eb80d107a20f4c396817d216a04b20b6c10f01a212ac02585130a1e0f6c2138429068e0db41b8836f135631841c3846f08e60f3c26a84f309ea037c6398a8702da0eb428785131356487a0b6c5130a1e26ac0b683f307aa2fd439686130b3a1daa214c42707b6043c2878513091630e2213c10f0956012c28685130a1e0f6c1a585c5085a26ac6308429084e184c1e883ad099212f48f484768b8b043c06885130a1e0db461c442d885a10844cf80cc826b04d401743d788ae112c22e8d95097a3692087c5150a1e3092068c5150a1e0344604810f0a1e14540688c090d9e376c068c50f01a23002066c61307a20f5c1d5817d019a157a068c0d1021f0e2c1c08d6481a313ac096837301a2121c255834b0096143408785cf0b8a17440fb8c6c8b8b1d2c2e2873316ce0e1a2e7c5cb247e173a087c7230c1e043c38b81f70d891b862c6837a81a3034409646cf8b1a13aa34cc17702fa202426940d189560f6c24580d10e5a1ca41e69255091d034608583db09160dcc1a384ab0096143c24787270d320f3c1ea83ab0abe25b427583db0916012c24784ab07560d1c287897f01a10f3e0bc83cf09a5122e246848b02fa1cb41eb468d8a22143c2898c710e5a446a342c5130a2230da275c07f0d9d12ae8d484a887db1d4428884ab17fe14441f68a2e8957144462144a98a1e11a62888c40882f05e426943f382761a321d2c9f307a10e1e37086e50abd04b6289850f187103462c586990abd02d63a28634810f30ac3328c2880ff00141d286250aca0e34043812d016a0fcc3ff88012126))))) (q (q (q (ReplayFast.packedGroup 6 0x4fc3148a33017e4ae46f44117872e01c4002809503aa076434285e8815b11643424095800a0e541cb807122de036c3148aa108460dfc759822918421f5c87a85f70bba194c04a843f08b2114422b8f5d1c9e3d9c2148f6a812b00141cb80711d66173406d8229072a45bc1bf8c210fba1e84690862915421f5c87a92c71e5e197c7a385f70bba194c2eb853b0faa20043e988050cba0224411829b1ed63cdc32682ff051221ec89680c31eba08f420e8df1095e02fc97983b6800b076c03881e106fe0e5c211839522de2a8406d80951d6e334c0f285e90c5200140568ea7045a045c1a887d30fba1f543eb88050f02421487a85f70bf231d429b853b0bb6176437686f30df216a475886a10d4619f441d846708da206c7568e35018e107401d905f01d102b61cb807103ca17a40f081db084602b408bc4590cc102b6188837f00e20e5c211839522de2a8406d809503c2076c66981e50c5218cc1ad8351022e2ed43eb90f50faa200484287d3000a17dc2fc8c750a6e14f42ed85d90b521aac351871d10761fe43dd8857056e0acc37e803b018a14841f880ad0789045e1bf839700e20e548b780db15420d443ea880103b607842118629042609bc117821b07ee374c7508521007e045c758409583b6078431484570d4a05dc1a887d90faa1f5c428908521ea1dc42d480951d6214dc7539279042608bc10d8dd31d4200fc08bc15f2139036e06d81db03c23ad206dcf2703aa3da204ac22d0eb901c61cb8117072a074c1bf888110f2084c2b0857b00e207940ed80951eae3d6479d8f530c4e04743528e4b00760d5c3ea87d7210a43d42d485370bed025603881db03ca074c43c857b0ac222041098397022e0dfc31580951e823db47b1811d0d4a394401d83570fba1f643ea877510a242142d485390cde0abc7a49191047237cc32c8f30812b01c431581db03ca074c43c857b0ac222041098397022e0dfc1a887d50fae421487a9279258e17e429b85a901b608ec11c8623012a00dc1b986f7229a04747a140db9e661a94796409583b63d2c3528b2a80e3074c43c857b0ac222041098397022e0e541bf80711ed63da47aa862906a21f5c87a92c70bf23cbc37b82391e8d01c60e988790af615844408213072e045c0c9839506fe016c1a381d900e240ec81e8fd5023a3a1c01d83570fa61f643eb908d10a243d404a8ff70dee2d041578c7b2066191c075901f01b6050c0668e1e812b464411c8e1f05f63e12038c1d903a621e42bd85450ac2150c4408213072e045c021837f00b601c404a862906a21f4c3ea87d7100a200487a85f90bee4b1c29d85dd023a18a47bb8feb04721bdc34d4095872e04742e2407183a621e42b0837f072e045c02d80431102150c2a2857b00e23a6c01d83570fba1dd43e9908d20ba084c0c983470836401c15780951c5e08ec7c9824f10a640bc95f80cc8837084c8c882391c5e19647c940718426064c1a3862906a21f4c3ee87d50fae20143ba880121ea4b1c2fc85f70a76177430c869b232208e46fc8f83017e00dc04983f5001e01c41dc802f06fa0edc23c842f08363e2234dc193068e3df47f9823b0112384401780bf01860fd41dc837d076e11e4217841b1ff9186610986f71d3a3e5411d8e31012b02fc0a18094822f074c43c857b022e18647b58f6503ca11647a1811d1ca518660ec81db0c32047434d411788ae1b3c0ec81db022e047436246cfa2d63d840f2811d1e791b1622b84631d291a6e74e845920a9188e0ed86231bdd1a662858507097a11ca346c9cf0a0d19b610c866c8d0b0474721466d806e1962330c11d1c69197e155865d823a393a32cc0bf2521194e32981e103aa3d42329cf0703b63aa2323d03d1d0e3ec42b8917a8c471a940ed8df48c3f076c6f446199fc6115c7f546138ace16146af45e98b9a3a940ed8eea8b9b07845b445c59fd2076c7a041a3a06a068c7a9459d8476260a295c7d50fae421487a8e690b590dce2b380bf06e5058602d834702c1149e58d8c2104e22c5a280c575135d13ce0e6884b232e42fc8b944eb830e136c293406182120182075d15101d50b5e34e82d6886f119c21b44cf83b6189c11782fb0f5a1ecc95e44c3849a2ff21dac5e909860ed2031c3c700c513260ab9197076112d602887650f5e0bea255c1cf2262017412e44a9a1c6211221bc64b097a10da245c29d055a0ac472f4487890e0a6c1558fa6890f39e414a8e6c88d31a5c67e414f824a0c5c0a743418e9e0d0222ac015007e010c8d7442da22619ea214c4bd18ad0bee1278bfc85f3153c2a385d0857f0cb48e6416f84f620a441287bf0f8a0bec17c816f03f60afc0d9825a884f11dc5e4847287db010432c43d787ca317a1eac6df21d90f4e1969134879f32ac2568cf4879b0c5408043ad953e2c221d5c0c90ca50e962a4855911de26244bc8987131a25f42d186650cf22d921b9c38d06e50e8e2b685670ae241721c3c43f08ae38921b9c4b501290dc62a685450b990dbe2a885490b990d9e2a9854b0b990c9e2a685450b9509860cb826082c3476c0b041bd8eb606f2161c3c720fd0b062b792b11535068e2c285ac81631824058418d8f3a0d143a985d282ef14ec29c81770b52197432f8b3482ef14ec42188410fb643d41a886610be505ce0d18ceb0e4a05cc0f8834482e705dc0b982c1000e) (q (ReplayFast.packedGroup 6 0x1b401540ad86560cf2030cba1243900ae1ca86bf072e18cc02d834700c200140018017004a00ac19e879d020e0d1408f87210e9203dc07a91330cfa04bc190859f015a2b0c4f08b0115fa2c0c55d8aeb030a0b748e740ad815a481c4f1412f8c66068c05689e3176e29545828aff159604361f7878480c30184066c721068901861a2805b0b32432c0e683470e461d240668015004a02cc341833d00c204bc0c140cd80d2016c2cc90cb109607340ca8347005e0434065811e812b01b404a407f817e01fa04ac09500860e541cb863300b621e444085430af6198c19e83d304720c841a287210e460814002825b019a02b40b04205868e073403084f30d06033c08f40cd800a44cc0d140ad939a0dac356922b0d5218a481e409583e222040f8809505ca212a04ac095047e08ec0668d1704b50256056809483b347ec31c40ad83e20b9442580ac812b016c0f8811b023a03341ca83970c66465c12388790a86151c1be86bf0f3a0b948db832d10960a14002800304b2068c0bc89cd01ba109404a40cd83e207340028395072e03320d1cabb16062b2458083cd15850586557826d13c5045e251849515ed03363198070815b07c443c85431102030c11d8239072a1afc001802b004a005c1cb8633000a0d1c083811d21b21e741a181610e421c8c038863304be42f42478425085e14148df89cd012b2b5c57084a315b9020e11c90ea80f30e1c711844b1c5501ae01b83550faa42142d685b10b0a01ac117852a80d70adc7b14003800a0dfc035856700f2045c31581a3015a02540ec835106fe00140358117034602542b380ad0c56033403c84510006379c75881771b86093c7634003819a115c22c843f06fe045c0d1800500d6159c03c862b015a02540ec90cf000608146e98ded1bc637242c2843718ae16b46ef84af010620f2102c0cd08b210ec08b81a306fe00140358567015a18ac03c8177040a177c10d9279108e2124846907d210a01ec2d88e350d5a04747524205a4de38da0ecc7d50a56421410d85ad0b0a374c0bb8ea0834701ac08b862b00f2159c002837f03463ad42c285ad10861f6c0f28deb02ee3b2c1278dc2834701ac08b862b0ace00141bf803d18421f743ea87a1210a28e43f585ad0b0a37cc0bb8f30822f033403c806b0ace00141ca839706fe045c7878f57007a16140ec85ad26160dac10287dd0f4228e415181a313a908162b3835708b2047474441d9872a3c3c01e856706fe210c42287db0f42081415181a382ee2c2a08bc567000a0e541bf8627022e3aac2c285ad107a210c846907d0fb601ec760817703ca378208bc5670159033603c806b0ace00141ca839706fe273406690371e16068c114803d25e903361cb8395139a01e40358567000a0dfc0668f1f1ec600f42c285ad03b2211471487a102ee1fdc15140cd8ace00141bf80ad012a3abc6f28dc3049e05dc76240958c4e159c117852b03c901ee10d811680f301ac03c8005072a0e5c3198627012901e61a3805b0326010c017806b0ace00141ca839706fe01e47ab90370b0a01ec15985af107a210c846907d0fb60814066807d20423e1c4c5824f1ff2423c61d835708ae40fa159c6ad0d4a0dac061903e80f701ac1ca80791eae161481b834700b6064c021802f0ace0e5c319800506fe16b442187db040a01f48c1807b1f0e1ab41278fd703e22ab2102c56703ca388203dc06b000a0e5403c8f570b0a159c1bf85ad107a42341a3805b0326010c01783970c66033403e918320423e1c4c5824f1ff22ab45cb8c3b03e2198a03cc34700b6064c021802f00d6159c002839706fe18ac102800d1ec60adc2d888430fb607946f9807b00f20aca15bc6ad0d4a3d040618f6c85671f4485d8e50840b01ac315834700b6064c021802f0ace00141bf85850b5a210c3ed81e5040a01f403d80791b860d54127803b1cb6348c85d42058ace0dfc2c285ad10861f6c714837f06a21f4422b8dcf1c6601b48c541e5806e0d520ecc4a905ed05de0cb805b068e00fc3494117849e177c52f800903fd030e0f8926480d700141cb837f00d6066c2ba80c319f619d2061c39700d600141bf805b068e00fc08b802f032e030a08bc07d018715d40568f93042a19d2056c2290ce901ae03580ac80e3030c56f406b80d60d1c08b80b300e2064c021917680e310ec1ca83970c66016c1a38f1d23d601c421f845908ae3c547218f290c9601041f681970a96246c94a8242822f01ac1cb805b068e097c12c8197022e3c74038843f08b2026478a8e43040a0fb208bc19700b60d1c021802f040a03a6022907a80d7001402d834700d6064c021802f015a45dc12f8259040a015a056c0ad000a01b4061caa704da2762056c395072e18cc002809580da2b7a035c395072e18cc1bf91eb1e4e2a841a887d721ea01ac038cf2700b60d1c10d8cfb1d9200fc0bb406b872e0e54786805b068e17dc96385dd1d923c1c0cb8089019a00bc6f4806b017e2782002c395072e0dfc02d83470c6601c4211916f1542036c3148005012a07640ea85e9015a0d443eb90f5022e00ec06180e9007e4a246f440e981b62a84074821b19f63b240bbc07d032e00ba074d317258e194c7648197011200ba061c39700e2045c01d837f072a45bc06d8aa10846001404a81d503b217a405683510fba1e0431980c301d2) (ReplayFast.packedGroup 6 0xa6c7df42578622225c44d8101112504b63ce812d04ae0b36036836e84af22e409688b504ae168c036888a84af22e41668257243222c212bc8a90ab215241a582572092112c33f9058859b22d439e82b3114e180428a834b243222c4237865b059a080c45542cd86920d2c24e8689172a36a435783f7115904b6159812d11722ba490c88b5113e168445383df1162101c70c425789ca135c4438115115904b6011801b247e01ba095c12d21ce04ac91f8437059904ae1d281150ab2008c01485570aa204ac3088753010e41dc12b412b822a0acc1a3834b09420cac92291b721d21cd4390874f095223c447e890511ea23b447c89010a2a02ac30087610da20cd40958189104a1eac41c87690d1203fc24988f2895309d44c344a1894212a4137891c895309d425044a58be2244a250c5c111c110de2ac8549069619ec23743a5859a0cf42ac85490052155c00d834b06460cac107907b246a19ec23a815908a6244a167c32f22690b3625083a5022a156401180290aae154487382cf0c221d4c83b834504af083c3758277059a09740e781790302095a167d0e7074a128408a80230aa20b3c0e7883f086d0b3e1d28029247a155c25084a50646083c167825a894b00a400d809f1dc50b3e167809889430e9408a90e7247e10da242d17f03da09da21bc5590a9219e4014801b06920d2c04f897912fa26344c4891309ba199482d822f09750e961959211074910be26c897c874b49143a790e7010e04541a4834b06de0e92096c0290036027409644298ab215245b0867a87ef1b3426542cf84de170209ec02d004600a42ab855104ee083c09e81cf233206040be834504af0b3c12b436b86920d2c97e412d825a23bc1e282b312ea04b446483f7130e0f9c8db842f12a626341b5921913010fde442861d00be1d4c0fe898107b610a410991b712a610bc1fb898c885f152400d832d2122092a214c8ef078b09bc489412d85660f144c386110ea620bc8bf85c70259108e1f28a8887ef317c3c28606878b0f141fb441b8e920c941a143f7931a1d248da43c5878a09cc48943c5856646dc4a9897511920f9c8e1898106d71e14498435b86b6138427389b486b7234c26c88d085af0b5c27484e713410b5e46684e311a50b562788114856f0c5c37f42b38c360d1c1a480b907b1091e34a861484070d1c1a592e283470d2c25084a5092e26ec32289ac831b07d48c541338c1e0f4208ac1330999036e768834280830bac8cf40038082000c42580bf8ea600c6172834480070104001803123f641fc8bf8751225d013e8d291fb2631010600180410f3a174a020c0030062063405f878b00b60d6c02791fb01b64c641bc8a2b02f205f42a7859504b6466c00b8041048e080c14482d70406153c2a1879d16c2068c33d82b30eaa101c8338b6f02290ace2a785430f3a2d8433d82030a9a043c92286eb091e485425f82b2848f000c3c5805b0062036c0bc919b008200fc00b91fb1456096c1bc85950a9e02cc0c6879d05aa0a1c123810f01820d0a123c54f0a861d543a4840720ce19ec54a8a2d151504561238ab8809f016c001806f008246944258115009d091e4e98abb15662edc0c483c4840b07341568486839b073472382991c71073614b82af1dc10636021919481b747ec515825e817f000c05f91a51096045402d806f0082013a05fc03100061e2c02d91fb1456097c0bc919b007e108c1238403017d01c677981db1d4d00c6001805b039a01bc038818d13a248b43ce841b008600fc123803101b6092c12283f706424a342a682b70ca6376c13a83b918f106360018205031a04d205fc0bf22dd0ade1098043007e091c06d8aa1048a115494685d70a9a194c2fb8ddb00ea0adc42340bf871602fc511418d80060634001820500e2016c0378043007e00541b5879d05ce0834229886886d7010c01f80150f16092c122836b0d76106a038c79d000601c4916805b00de015c021803f002a04d4173820d08a62a4a1bdc32b04950b5608482e506f60b52038c00300b601bc20d8071040a04d220dc03f05ce0fde021824b064211521bdc5950d3a0dea1f8c2e522b90f163a085a1094e1f9a1dbca4f14ae0f345264387958a0f345694373855603c21b6c4e7030e45e21b5c5eb060a084217bc5cd21f617a215bd09507720e9a159cad715c62ad467c8a50848f091c0ea861e848f37c40f08dd2840b183c2c84177920e148a0b0c57524bd04be74b8e41053a399a07bc589162102568f78f0a80571a5c3a14005a3f6094c07b400380da000c0158095072a0e5c1bf811d02ee00140b0812e83d7151494e41778b3200ac1728b9282c32a848f589cd24d6116492f4003812a0e54109800316162a541c88176800701b4001802b072a1afc172884b000a47ec097827313bd04be1ca83970c66001456f4003872e0e54319800300da2742001c395072e000c4e6809523d600ac097800515420dfc92f8459023a49aa001c02b025e000c00282d9072e025455083950c660dfc1ad806d023a2ab44e889e10d7e0b943ce8abb15fa2b0c580873f0d1607ac0b0820515ca0db457a8103090a205440787c310ba49cc8fc420587ca27da0f5c73f031202a41ad84a3093a2bac57a842506da11c457284d50c120f9441541618cea3902097c1eb039903de31c825a81eb3c4c2268e408057))) (q (q (ReplayFast.packedGroup 6 0xd2c61087dd0f42348415082ab01933f6c08e8e8c812b01dc498818b0ab200b41a3834906960a8415682ab012a2a047398e7d0aea308414482870fa61f6c1f99229058e424c4be897b1c9a104c2c38bbd073e1e4204ac5590a920d2407c811d040625e47f3897b0d02103427b897c80ef01dc04a8ef106923c142ac85491e3e15b42ee83551a0e1f5c37686f721ea3c842fb867b255e1af415b40958076390408e833c80ef01dc7628029012a00dc01d8de51b36390204ac37b00ee3b141a38efd06963c4c1a48f050052155c04a823d1106083410782b307e60bfc48a89191db60e841cf80c8812b0d247828de500ea0dec1a987dd0eea024c04a896706923c141cc8f1f255e4c5a1bdc02d00360d2c21d913b01ea03f40ae8f1a80ef0d247828559005a01dc2f1837b0f5e07fc88b82f505120e921b1c02d00362f0a064c0c906a61f4c84a88050eae0e9c1b19268874b09340118551049e3abc06681d086f70d2478285e300ee0d2c789802d0fb642041d484b11e360d6c1aa8351006e10ec07a926f1bc90dbe014801b25490d6e2b68f1e867f0d241a59023089a3a0a18fc26d00622422169c03112490ade188874f067d09f6846911684ef152400d909084c700c449442578aea0a8a0e6c6030c0205be49482b312e9053e0a88356829b161c522413d869645b4099ce97089a411a096c47d097104ae1a38349026503fe41c847d090242a425c40db868e0d2430783fd07a1026e17280cd01230bfc19e407189de0daa018c12b1146024401880ff013601c449e80db04ea239a06dc8a300e224f426a90e7247e24fc5db868b01b609cc48540db8e720acc49986010a2a46dc606892f1272498441290d680e3228c26a8349069601c409680db236e0cac05690e7248a0b6438f87230e9e4bbc09e9211120904f609e83cd242223b209ec9bf137625848fa90d7062a05ba06dc0710ab20ae4016828706b62384873923f1242247c1e6890f0646036a096c5590a9213ec27e8c0d0d0225e44c3812d094a2632096c34b153101c615c85490ab200b414388a300e20674096832b015a49143a7811d21ce19ec2458486825b09d448e407180460ae42a881d3039e15640168287025a056c0af85490036074c84885590052027c92290e70e9e0dbc33d81cd00e104b60e9854900364244451837b0789026e45180ff11ae026c13a88c082430e642034101823a266204dc2ed114603fc46b82b311960f9c46284d50a9200a42ab801b0202236c20d83d3041e41ec461809b08a5040689088d306960d1491f833d0e42236418882dd04c6127488d88ce81ff0ae407f810123722302080c7530aae021c83b8c6d04ee12142ae40ff8ea6008c2ab855103a6073c09680230aa2074c0e790a300be228c15988cb118a234c1f2805f11a647341888c6d05b205f426a879d11b203fc13188db16c204f207fc3470696127424688ce8063024409588a309aa15240148557003600c407f8101029a057c191832b041e41ec2298120829b152400d814d20f6048417285590a922544496831b06820bb433d894f11d2199c0ce8ef6829b156401691b706860a240a6874f181a021c12b814f05ca252a12bc2e5128d053e86b882710ae0b944a88941129e1b4c18a912a829b0334496412185ca2432080c0ad0a92006c83d8559005a00a42ab833d02be0c8c107828908a6033448640ff8ab200b42a4801b068e0d2c46388c5245207041728c6d119e424446080ff236e0a2406640ff91ae236c1a3834b118606742f88f011e2e11ec78f40318e92439c01888c6812304ac12b8091236e228c15980ff0156265c4aa879d020224cc1e6899481ff02448db88a309aa03fc080c559005a0a244a180cd85ca042406682d281ff0acc08091b706920d2c19b80ff0242049c092895b12c62554269879d0d9a1c7c4978961063a1cdc345912b05ba199c438886b10c220d435886010b3645fc4af4101868e0d2c289851525c6263a07fd1b7030a0acc18f88310f3a053407f8103029e0f7c3ce83a5062e09f4080893307ae24e213ec9bb07ae26520a7c347069612344ac414d8ab2152433d83370ed205d43c187c10f96053c4b1892f063a44040a6895701be453a0a7c14f127e271416e927a829f21cc19b82b3049a1b4c18b814f239231a413d827d12662edc39b868b056e21dc43a860510dd0c7e19b91b7030a1db407f810307be1e7418f893712b20f344d843df840626ca1d2c79d020603fc8748311063e24dc4ac810113610c7e1a3834b0919024648988a305660d6c02f83a5012209bc47c409189aa024413788f0812302440c283e504de0d241a58905063e317c41386d9029e1d6447683f311e90e968dc835b914609cc4c34257827e04ac014801b16c2026c12b85490052155c00d907b0836083c2294257914604fc09e8749236a247413a88e0827b31b43a48557027a106c242413d8e9200a42ab834906960d0c1928705041e04f420b9198825b021c83b8276825704ac09680bf112e095c3ce88b90d1604b402f88b10e7e0acc45385150ab200b41a3834921ce0dac44388ad09b64734188917d064a224c44d827b21823ea41df8fac84af04b43a98343117a1e7445c812d00be22c43a98559005a152400d834906960c4412b83f3236e41dc456835b110e224c143867b20f6061c33388111e4a) (ReplayFast.packedGroup 6 0x1dd487a80930b5642441a381d303ea07a4313826d202e1ec47b0412380f201d401b8077068e406409183550fa61f7483e87750126038c0e981f503d2414c7b1806b04da1ec2091c34720320e1407ac96920a503c61c083bb03ca438497440e384ee01da048c131061101e603b8549003601e4848404b90a64234025407980f201b403b81f112220cf40f48549222a08e44fe82d280f301dc0f881f5068e05a406480791fde0e14800407980ee152488a40778052006c1a58077012201e407a80e303a6048c1c280f11fb63ba4704929906de3f141b9818a81e3074c014801b068e0d2c0fb811d017a05a48218e95253203c4155900082470d1c1a590131dfa3f2c163811d1fde0dcc73e40f580f201dc1bf85490aa20d1c1a581231dd202f40fb85d1023a1af407a914f12f1048e03b837f0046006c8688575006e01dc1bf85590046152400d82570f3e1f6c63e843b00de048c08e82f30cfe04f2091c01b00ee0dfc011806f00f20d1c4f381ef0245062e73981f71d2904e68078381071a405a071c37f0046006c03740bd9dfa0e1478e4097868e0d2c09c83852086112c82a407985b2032405e8079056e14d405e8091069600f40ef82a30f2e1e7c3b987db012e1bb41a690030e1a415c31e9044812f14d4048834b012e3fec31e8246812f14d41ac90950a7e14ec04884d500ee00a400d83470696062c80992991c4601d41d383a9012e024c1b081270daa12e40c28757103e038c8b2418b8c7a025205ec09106923c147f88575007a077c151879f0fb60d6421d8363067d01e616c80c900ee0dfc1a381bf00f20b5c05e8efd05420e1413e8f1c817b00dc0c5857503be0a8c3cb879f212a1e543b987db01790b5e04883130aea00f416b43138052006c77892991bc90b5e376809105ae0c4c63d90f7069b31ec1ac884f05421e840ef82a2862700a400d92991c510b5e03b8023068e3bc47f78e0f0316077c1c0838505463fd48008797103a1e540f785871e8901e60df82d90192024403b8023068e0adc0c58575007a077c15187970f3e42543ca87730fb602f403c8fef1c1e0e041c285871fea40047a281ef103901e6014801b06b24a6421d85590a920d2c3408078858f00a400d83472532385205ec09109aa01dc1a3834b00ea025c04983a9074e06141f080bd024e0d7c30283c320261fd405386b8856f024403b837f0052006c1a38efd1de20e1478e82a12532379413ec27d1e3d0a861bd8ef084fb00dc2a48551262e18742e741bf8bba3c7c04882d9019214cc01e81df05461e7c3ed8931054e06fc123c09506b106fe16c80c90bba06fc8da88ee812b10ec2ac8549012a1a041b19004837f1c2c80141238046006c03781f90f3a31b457440c986220cf2048c01b00ee0dfc011806f03a602441a3834b024644ec222845d08be0d341a79013208e3a3406482a3070a1e5c821907d03de3d6c0288587037e0ae415d8f991f69048e00d807706fe008c03781d30696048c0b88f128247006c03b837f004601bc0e98349024605c47824123803601dc1bf802300de074c048812302e315d499c412386fe008c00d806f03a60d1c77e83851e3a07bc75781231bca0d6c0b841238962048c1a5847101f228520b8c3471dfa161c0288559005a00dc03a8c7d082a1f4c76d907d050e0ae40df412386920d2c4ce836b022a132c4d3871f0a5a0b5a048c07706fe0d1c78d9015070a414401e8575068e405401180290aae006c03781d303ee07bc1518fe11ebe1e5c0288587025241f412689c9037e084415d80911f71046607c8470812b15642a4843b0d0204f203bc077069602541888913126205c4464827d0cb6091c4c082a10876046423880df02460cb44c641199302196c464831106920d2c386898d0a0e04641f986d312a50a8646489310ab200b42a4801b12f203f434080e709ca1c34749424784fa05c4464893106221564016854900360d241a5824712f203f434080e700e21c347498e8d0dde3a0a123c65b1192259c2ac854906960a8423884d509f213b44c6867b12fa1444368812711460614451824712f61d3429783f90082261c4ba8943223a02ac19b8103111d0a862ac854908da450c925867a84fb05c4498834b04fa0a8408e8472854300b400d897901fa04f20b8c32b1225048e0c383490696139c39d811902e2410481392090a4a190c3f7841d104e1b64091427d8ab200b41a482a1054e0a3c7de902d0512308417a82ff0fa609f47c842a18ab200b41a482b70512308417a82ff0fa6423415042b79f420a747f342a19f9e445c7ba409580ee025461087dd0f4234843eb90f50f0200f415b82c705424012163c5590a920c4c4c686810cf649344c082c7022a10bc7ff42c7887604fc1a58ffb08da42b473b42b79a4215640168549056e401418986810cf626341cf846d1cee0a6c1528fa5058e3f121cfc8c91ffe139c925898086270d247f886ed18f6400a15bcd2105430a9c4118fc5023a39da04ac077012a0adc4988a8d21b20aac15682a106260e7c236811d1fcd0e7e0e982ab0542008c2a485511502453c73984b70f4a1af472681d71d290c4e2ac802d0a92006c07e86811d2d0ade4988095056d0b1e175828681930d2c06442b791920c74189898d07aa254a04ac07706920adc04a8c210fba1e8469082a105563f3c08e8e82856f)) (q (ReplayFast.packedGroup 6 0x1c44cd846f08e2196c06f893700ea26b40c380ab0ce626cc273873b063a48244d483f312b236fc3b5914504f62512055c02b119e01c44cd8075135a061c1a5802308e224dc06f846f0ab215244d8867b09361cfc1b589a9024e136c055909b06322d8448b40ab87b6032409580aa80eb0d2c011846f0ab215249258c5b0cf501c601180e3243226b2015c023069600ac03a80db13363a3c03a802b0046492c06d807100da26b408a89a91336135c07f894511e624dc16d811d00460d2c21f8fdc81ff01b408140db8046492c015811501b625e424a8497136a24e44b7840d00da03fc081c469006245d207fc8f900460d2c4a382db01fe04747ee40ff8696047483440db80460d2c747802b12f101d603a897a815348644d040958152008c2ac85490696126458e89bb228619e203ac02b0152008c08a85590a920d2c33f8979093226ec4db9143138a1ad45b1402b80460d2c08c402381b600ac011820300ea1e744dd8499134200a400d8095013903261a380c8805703fc1018075093a00ac3ce89be8057080c03a849d00561e7406d820300ea22c424e88b881ff008c014801b013a057c8e640db804615642a4834b01b6056c27d91a1025a25e203ac07501b72854011407581b6008c0af89ad00ea0d0404a4075868201d206dc02302be43a204ac5590a92056c27f8094815722ac1f2898e8153125424e89a480eb266c25189b080e3266c0d1896a80471e74011854900364244038851f040601b424d40719302008c2a4801b23864242020c24b048a0c84108402b84da00c43ce892a8047008c03a8981093a1e744c44023824601c403a80410a5e263401182791146261c0e68739015625f436880a90a261354015897909f623240c2812708fe03fa015c07100ea0104297898d004609e44518987039a1ce4055897d0da2144c26a8499131200ac8a2834112860c44347918d223902ae054851306920d2c1f984ed05aa254c4bc88c9066a04943698499030a26248a291f7128502a605580a902dd01c603a8041004609e426a91a10e8e01c427c83f90a26228c4be88c912f225d40c28127093202ac4c4914512860cdc081876d103e216c4a983250681010603a802312ce125c02084f912f1010613c8967093e135409884fb09da23244c4897d131a45145ae894307b6228c08183370da2049c0c2813d12ea0acc06d8929130e180c0548739008104f60c28103066e049c28980ab06ba1db43fe8b3b04c504c64b3849712f104b63408b1c82470ce413140e38946062a015c66b1261008e01580750932008c4bc40c9859a0e6a011c02b00ea008c07186a10ab213e44c680c908da24c433390f3243606fa071c02b00ea12744c040c98ab2152404ac67b229d01d6101897a8057008c01540418a2205d43c78839103604b2015c3411311008e10180c912f215642a4802b0d42008c8a7870d0cf5008e0ae88c9126211b401580c900461544018804103a204742ac802d050e0d1c1a580750d523cd46fe8f9b1f3e3b3c0288587070604f423d91d280eb156401682871f4606fc16e8944808300b406f83110ab20d241a582e5019a0a248be807513660fcc4d48811030a22aa015c02b023a00ac8a7870d0ab21524178867a805724c40648559005a0d241a580e302460a1c14483f300ea26c40158697008211b4927850680eb1564016828905fe0bd41438549068e077c38680950cf604c403a82010432079470282a51b9508661a383491cf60a947e442019ee20a9472b413d8aea31f203ac02300360d1c1a48e3b1df23afc6ee803b00ea178c10c82010f5e1f6c1a98b5906fe3bfc03781ef08d104c61a5847b026204f41a4834b054a373474081e51cb1077e2ac802d05120bfc17a83490696077c10e847b204a389478c81e51f1508761a38349201a386c7818f8103cb01d401a8575043a178c123835883bf0d1c1a481df03ca15cc1538fc91c0a3dc403a8c7d043a178c123d2a30fa507961a383491df23afc6ee857118fa1f4c8468219222d077e1a5847b02620a9c09ecde31d86443c78b413186920d2c7e68ee71c0e3dcc03a821d0bc608041c190df1841048e49883470696062c091813108da06fc153813c837f0d1c1a58fb708f63eaa0c5c79d1361038e498831109aa15642a4815d09f613d427f914f0cf6196c0718123136626b44d4873b00821b444a286fd10d61f14905832312b1038e2ac802d01c5048e1a3834b024604c4152813d9f3611ec7cf4131868e0d2c76c847b1da5048e1a3834b1cca11ec73040f585d61a5c92740e380820a1a064c43b005a006c1a580c917862c72064c43b0ab215246d6409782f61cca04ac46d06c501e62ba82bc80ef01ac1098549003641ea035c0770a92006c848834706920254805807703ea40a41c2856703d2074c03c902b0c4e01aa04ac077012a15b42b380f4812b01e403a8077005a0d1c1a4834b024604c407181f503e207a409e80c90316211c42690950fb6434c63e843b012e02541c2901315f23fbc0538bc71cf9025632d8349069640045ca870d0129062e03b81f50bba31ec2d59279063e09b4018879d0852248c495866720a904f62ee807900ea00dc1a3834b012631e43b78775212a1f7442790d318fa49e482190171ec2103c208835f056904c603c8075006e01dc2a4801b06aa1f4c3ee87d720fa) (ReplayFast.packedGroup 6 0x12cc39e86010d120a6c68c883b1a5a1f1c17f876717d909f613085190a3a3f9413e85211af509f628c851d1fca145c6ba42778a3214747f28517218a447c12585f118560f8c6ba426184ae145c28c851d0962310c6208c23169e0f8c1308c4704c717c42028d9084c3135439580c90141095e6cf82570e561c9426a87150e1e30ec67280c901460964192934b053634c212cc5170a3243e212bc5170a321474862911f049617c461583e3080a3622125cb4f09b22d5a0b2c4d502f6146404581650496090c6cf82571b3e135439587250e1e368c37a84611869095e28c82431876339422f82291695092e04585190a3a3f9426a872b0a2e35dc2248c2f186213640648c34848f368c1588ce4848712c42248c2e841b146465d86ef198106660908cd119560a746584121895a34f414d8cf482330f8c53c84db1885022e28c808b02321394547411994ea135c53841158a2e146428e8c23184a136c5374103824232f2045c51714ee145c0458c30820310641de40ff93b60ac44eb40b5810a116a005c579001502662bb86bd096d00864038bb280330064448802104d2009a010c021004e02641368019237224ea04cc01911210086472801981322d9c010801907f6183c31a8753004102668dc8021816a0084459879d116e03fc080888906ce0262080c0ff004222cc3ce88b7016a06640c9810100da04744ee889c820307dc07fc0210f3a152c2a980ff262601b42e540ff8326065407f8888813306640c985a302010086010802704da02644a440218f3a0084013826d04ca26f448d832d064227041e6895c816b0084013855b0a9602d408a826d04ca040c48d41158042009c2ad854b1166099c4468103865a1e7433d40b58f3a006430780210ab6152c33d80b50e120fec31891b5048502d62ad854b016a19ea00cc103130a228400c8115114200644b983e10a5e259208ac97307ca25fa081c01911420f9c4b940198032045408c8899041a040c45d80271122026444a83cd116e48fc13588888207040c446420d84ce009a08cc02704da006208ac019004e0454136802704ce223208ac3210041006600c820d0229006608c8018841b0064010832b02331d4c8da81188033008401388b300322354132832b1235006600c89b911660084013826512360cb419089c112761e144ae4019804e00644598247138209a4890820d11f60bbc171895d137a25241e6893a841b008401383210419091e00c88b3004e040c106c265123500668dc801883e70e0c70b41af811217b410640ed83122922005c1f3035d0006000800b01d9090e2a9854b0ba10746392872303064194084810717420742120c5710cde4b2c42c421d83ce0a2c848401b803647f210cc01b07d9034600d80d0840b006c5b642038036476a100c01b08c906b600d81ac83cb006c4f241df80362bc20e6c01b243d06fe00d915e820f006c083402f803600ba0dac01b0abd06ae84f86308347282c791417982f241b20cbc63909920ebc2ea418b982e37b20bcc227045238ca0bac03706a503c62b680f080eb1a2c03a416f8dba294a09ec03d0b6504ce1ee8490826300f412b412b83d21422011c07d0045049e10988dc81fb084c2df402d847a4a5a015c73f1025008686c9211023200ac2ad81990326152c1a0809906ce19ec010890311fe2394333802d0526047407e40218a96156c33d81990326049c1498021023a270c5cf89c08043009c0cc8193032a0a4c08e82050b26199c24580211299049e013826b127504666038026813306640ca83f0804306d475340198042006408c402d8332065c18a831d11d600b445f402b8ea6491401540278132249c09380270266101204cc92702de0264095817507ca04cc45940998262249c04c925b24ce222204cc16f0262249c0cc8195032e496c8c382590e461ca40bc830f027a23ec475834311ca0264922832d117e1e14481413d827a249a0bac127032a065c8c3899282df009c493813111ee04f6933925a826706540cb91868263249c0ca8197230e249c0938131026604ac45983e5132504ce0ca81d3032645bc3ce83668263009c4dc8275115d04ae0138927024e04c409588ae8263009c493812707de0f9c4c8412d9dae3b941488e3e82570f8c45241278172186c130409984e60262013c927032e496c0138a010326049a013c7230a5a064c0cb8027024f114c35b8098804f064c0cb9293004d048e30b8ef4823314bc037411594021ada081c32d0326065c12140ff86ce0bda07ec1990326121c77b40e385e219f206dc4fb02c5032619790ec8157163c0f7913881532bcc361409f8b0a15a40eb85ae812b0fbc4f84091a2da2c74099407780361b8c37383b28057280412040298e964a02011c23d0181006e0118029003600ac109809f00ee41ba03ac5a705be0faa038c2d9068901ae2b3843d0b06458a018ce371caa0a7472e402d86460242015c06b0047080c3ce802b00460d2c016846f08e215642a4867b0e924612016c071093200c401180a8805700c4038802b005a006c4dd8075134a03f404a403180e200ac01185590a920d2c24a849d0f3a269446c846f08e2037c5db867b06d626dc018831121b100c63bf87870f7e1d248da803112561564016890122ea02ac4a7810905ca0b448be913481570b6c0d540718056008c1a4834b119e)))) (q (q (q (ReplayFast.packedGroup 6 0x16ba0cbcd9f02fe35ba077c03b01de441c1a9417f88f616920b5ccd519e2337c6438ce519d2446423d86ca82cb146428d81992646091c66041458c7a18fc0a28ce482c717742ef8ce126a6335a0acc51b0a3234b49918d768297146c28c8d392646367a03ccafb237a01e20a2d34719b104666c38d270c4e086c025c24f009504566e38b391b0d040e3c58d668203076c00340d98a2e146c0548aec819334b469783bb1a55028e0088c968117326c1138ce8805734c423d8d2a804300843928343248a0cb413040218a2e00ac5d985170a3200ac6208b5109aa146c28e80212646022c051933f269206c4080801514ee0ec40a281148147146428d80212646145c0158c4116a214740518fe5049208a406c408b8a32146c01093230a2e00ac6208b5109aa1cac392851d0e1e040c626811901463f9412486f51b0e12c46d1402189aa1cac392808b0e1e0984081802101920466223847480431c9439584d501161c3c0818261004205ec064811902c647442a386c682331cc439291090af218c2045c51b09aa05ec045811925361a9c1c881628233135404581010a2e14640158c4116a20464051c0a302964d4c3648cf10446335a0a5c249046a036208cc4d50116040428b8519005631045a8851d1fca092406c8233023212c46aa8d3102b20a6c66041199aa634b40ac829b1975028e6518c87192e087c25886f08117145c28c802b18822d4428e808b04c229dc33b80a3267e4d2483d8145002a005c1d886a7022b32542588c968147145c0158b510a321474051811526a63f9422940a38056145c53b808b16a211ac35380a3028a04646434145828a059208cd3291909045628b8519005631045a8802101b206748dc8adc820305ec99f934902c5036667084b119c9032607c81988057036408c810100560324010873103021c9428c851d022a296c528860914c209640cb81ab04be06740d98ce1077e0682080d1b900410366010808b020206a428c80d90116135428e820d029605ac1318ce526a63f942228cf119ae321c1118b4a82d7146c28c8433268e10c41e7414b82f6427c88581bb02c500ae28c814b02f61354015816b01b209dc106828b213e05fc0b1843304c633946439353088a335c5a5822319e1083610684d7169e067456d420d9696067456b417f89aa1cac39285190a3a3f94609851b0a3205fc0cc827d264608320bfc519264e098c106829b02fe49c43268d31048634b20bfc17f0d7a047a13ec51b0a3206649918263048e0ac413e428ba676008213ec2431b0d09de0158101004206a603687310e4a145c28e8133080246c46a1414b8056046626a817b234603e428c851b07221902080c17f05b20b3c8eb810281f7007403740d99762135c5d6402b81920084045826101b229ec01591b904b20b84528402b81920ef4010808b04c2036453d86890e7e146453a8a5b23720964528819d00560c441928a6922ce299c172888119b500ae130811509aa1cac392871313960f9401540d98e5e0362064c51909b62d3c09f808b083209dc010817f0e5e03648dc8259188a2b6c24e819d019233a4875811e819303ec0d48ce880431cbc28c802101be032409f81150116098412c827d0232040426d818718862d3c18c80d902963114008859b00e205220a5c1870e5e146406c8c45093a351c41386d9029604945f583251aad09f639285170e5e312406c8c4b04fa001c2d191b515b909f628b8c490e5e2d4418c860101b2312c39e851b18721a2428c8c410bf60bb4172800b15ba2f5c0ce916719ba0c945f64271853a336a081c5170a3205ac6208c4d09ba30c2064c0c90205098e28c8ce50dde3382064c02109aa1cac28b851904c6310407c8c3109ba0324626426380421354395851901f203240b5c16b09c6135c623416b986a136461741038e4a296c53c8271236a2942010c4d502f614640108163022a098c08c810314f21cac130872509aa0454300874100561c4c28c8a750202022c286872f02d60c9453483350dae03642948a7a82d706244e540d985e21d0a015c51914ea0404130808b0a1a196c3398a7b093a1a24038802b0e220364259816b106d01c63928070820713540bd802102c6098c080851904c2040c04584db028a09f43398c45093a326a13ec4d502f600840b182610e561c943874263820613540bd802102c6145c53b81451892328c1318627000d098e26a817b02c6096428b8b5102fe029408f81f7190e067456e42618a2e1464125c24b189a31042708a76849709dc53e84d914e9040e05784d502f600840b181150a2e146428e824b0232040a125c021190a145c5a88165845e3332010c02102ca135428d85190146190404541658e56135406440218042333428b85190a3a447c862824b0be230ac1f184051979008626a851702ca4d1c1308021218a2ecc69c827d05364d24678402189aa059413093470042098c145934904ad0a2e28c93470a3604848848547072210e213ecd39053e371a131c51909aa0594130824b2682145c88f851d0a421274131817f18a60bc408f427789b6139c62340218a2e14640108bb884c31cac392870f07221a9a12bcd33053633a20b2c5190a3a3f9426a872b0e4a145c28d850d02ca095c1308c831b0609dc3878715187619cc1888ce104fa30e45a88c25188231246258bb3043e) (ReplayFast.packedGroup 6 0x6040f88969010634dc006825d098d00ae9a38d108017022c0d981810e62097c01c802b008e17ec39285170a361cbc0f889690106001c360800b0c62076c1278aad155e2aac5548627093a36c2005c5fb007206c4015800b0e4a146c39785191a3a344499181f112d211cc00386c103b60362045c5fb007206c4015800b0a3614640458d3d26464522045c5fb007206c4231827680d700849a78172807317ec01c806b023a3312035c08b007201ac01585fb0a3a0ca40cc816519a232ac057844120fe029c65b8cad00a2161c239809f007a474c91b408b8bf6047401c8cc5005614740b280af08f641fc65b403980d600ac28e80df048e026401c907f08e6022c23d8d730562337a045c02b00d6091c22185170a36147462a8c61013e302c1cc8a3b0115027e28d851718c217ec25382f118c5022e015808a807300e43988725013e0f6c31b806d0a2e1474833409f8056145c28e806d2676101c0454039807202660158db5056233a201cc0390e4a00ac39786c101be01ac23982608117364c1588ce2807300ac09080470bf606040e98101001a01640e3402b808e17ec01081730b021c3408a802b0072022c04c8007009a0cc404f8ce519d2113401d856706ae1f4c3ea9093210a05fc66f93570a86053a04fc0c30bf5022e005802b011617ea01cc02b008e00840b9870d0bf6002c01c838f000e0264045c0c319b100e601585fb018633a2015c02b000e00e41bf8385071e040a01cc02b009a001c0eb81190336045401081730b0200e46cb844d0116058201cc02b009a001c0eb85690232045401c8047004205cc386858108b20d5c0b087d30fba1f5484987a1210a027c3508143096e150c9ab8197046a325c0bf8c92828700ac026800703ae04640058c8d153634e2015c1150072011c01081730e1a17ec2c0800b0a3a1af42bb8283013219ec21d8d311a66069431d857503ee41fc17c802b06fe4b0208cc271008d0456023802102e61c3497d85fb001602bc04c8cb0808f17ec08c8143008e0aac53f4047822a046402680070286075c023806b1aaa098c6ab8d5b08860e3c11481608287011c0a18cf0829f12dc350819c8287011c08a8ce9023201340358ce5000e0e3c2b381a90076110c1ab87d3212605fc66f851d0a364c641ca8ce30fae43d466e81630c4a17cc18d85f68233011c0a1811919d1050e0bd804702ea050c21d851d20fe01ac0c88039055635546a8838302fe15d40a7419199ca337c678838302fe15b401d814e82f717ec02381750502029c2988cd482eb04540108173028611b421d851d20fe17ec023806b001632ac6628cb7198232c41c1803d0aea0d5c3e9909302fe029c6564143822a15dc2fd86bd008e002c9108281023a32c208cc115004205cc08c846d1aae0aac66241198aee17ec35e800b244234ca08ac047022a33d46ae82ab0652334208ac115008e33741588262822b011c15682af065232aa053c1ed0b1e2e72035c02102e6102c2c092b302c9011e005802102e6011c035858100e34d1c69e406b808e17ec005806b018634f2035c96900e201ac0238221014e00cc0a185fb036207c406188811a4e45241098cc91b8d029e003872b02f601c418680470bf614740f880c3008621e4653821d0ac215146e3800d1fa20462038c0470bf625a4003822101864d4c2fd81b103e222048a482131b8e189c08a406b808e06442fd404792d2088415780a71922011c68a818f00d5011e02385fb0e62060411d907b221615140f3825f0b3901ae4b48221055e05d428c851b0bf606c4038932312d208841578d55089e18f400381f110f2150c03593571aa1029e28c851b0bf606c4038932312d208841578d55089e18f400385650662029c68a818f02ea1e543e991191ab505d62ef8d5a814f146428d85fb036201c4991896904420abc9a98d531aaa001c2b280a70fae43d40f888810426430c6ad4071801634a41578cb0801701c40ba8299052e0a5400581bd19b607264b482208017334467a800b037506f6061811d195506a601081730a2e146411080af002211b46458c8682eb09e403881a9053e05d469f82810323030c6ae4175835231940d4829b01be09e4010817302ea001c0c881990b02013412b8ce5088606f466f802102e6160467284430e1a0cc428d851d26ae4c642a1854f06fe00ec2b383570cf61f5435090850b5e074c00141bd8712090a0c8c1a902ea001c198829f018a0644398818103e2030c0418879232209746938543194e04ac039803b26ae343c6b9824f03b601440de417592d20a6c06f8279004205cc28e81990b021c3414186bd0aee095c672843b0cf609c464381f720fe0be466f837f0392202c3ec817484e300840b9870d0a2e14640af8506835309e4038802102e6098c1388cb3015e09dc0cc8cab0b021c3414186bd0aee3314660843b0cf600f42ba82790a3a07dc83f82f903520dfc13e427792d202ba138c07104e209dc08e896919b5002e6a7800b19e909f63c481c884ef0a74010817325f601c462e4271804205cc97d8071037604741388d4e84c732d4038811d1a7d098628b851b01b202a408bc11715fd0686672847b0341096667290c71955092628d851d0b1a0df2121c47b02fe1f8c934421fa646358a106cba1005d06c600581ba83570cc497c41a9996e0a6c695419d83b6)) (q (ReplayFast.packedGroup 6 0x5cc01c8007015e088419892b5256633841a887d3212601ac02983bb06ca0684674406b808e0f6c01c8007256a000411083510faa421419880af19d24c2c08e8cda80730004023851d20fe01ac1c0803880d7147483f8c9f007e0004023800b0e6201ac0558145057201cc66f8ce1195602641a883bb0fa61edc84a83ab1632336466b80cf00fa0812039c14503de1cc40c0908304b901ae28e907f000201c40358039996e00e466f4071800232b466a8039831a00e2035cc9f12d2011c670835102a22a1201cc02102e6056c39587250a2e1464052823f051900360008c85001a321c4b481ba801b0034651402b80f21f8457d838107761f5440080a6801b00f42ba802102e6000464292b3192e002c28b851922221f843ec823310a2324497d815d001a329a000c00b00760004063844d01b2059c1a9400180561474000907f01b200ec023800b004205cc035856d219e1f4c84a8073007216046b18d77077617741d3800f01be11648a9403980e600ec06c806b219e1f4c0158d871b4600e4038407380760364023806b219e1f743ba802b073a327c03984df0cda329a039cc9f26a600ec06c804700d6433c3ee8775004205cc2c08d1b0cda325a035c02b004205cc0398dc680730314023802b0a3a000483f8d730776036400590930f6e4254542806b1a1e00e413f40738b02367a035c53b0a72022a01cc2b9015500ae049802b013e052a015c57101b200ec23183570fa6425428e800120fe146c28c8073012600ac04f8039193e4c9201cc04707b6146c28c8159163203241dd821e8057036401c80930ae2036401d846306ae1f6442887d3212a424c28e800120fe011c005802b26a605642ee806b0ce214e407583bb01170e9c004836880d7024c03980d908c6002c01081730dee022c035813f02be195c07740738ae2036401d846306ae1f743d08001190201cc04f80930a3a41fc02380a326a60564078896919bd028e4b48cd6813f036401c40938ae2036404f402b8056346a039c57101b200ec23183570fae43d43ee8775014601cc3b1822304ea024a000c0a30076011c1ed80070ace4b743ee87d90fae1e0442890f500020e749a98c9f022a07740eb80c30cb6118c08181008187159c0238143029e04846e38d4d018633c20a7cc87191e030c653414389be344c0618cd6822b000464f839d008e0f6c01d800725ba1f5c87a8567009a04546e38ca709be04863128762822b001c0dc804d00a6000464f9353008e0f6c01d92dd0fae43d42b380a30242040608085a30d4a36c468e87631935040602383db0076001c96e87d5210a159c19880d9001616a412086250c7e052a000c04707b600ec00392dd0faa42142b3833101b200046c186250b5204040268c671b0d040600381db0145000602383db0076001c96e87dd0f021f4c84983310146036400581db00a606e41dd800106d1028e05180d900760d4c3e890b9089a037e01081731b6a16046cb40a38202037c4b480a281bf1f5484280d9008e001c19885672555028e3ee8781014600ec06f800b004205cc67a858119ca113412c4101822a25a406c80a30ae2196c3ec88510fba1e040818ce5268e040208ac0d90faa421408a80eb0ae2011c9568006822b15c4023935700b609242bf92ab000d03ae2b8865b0fb221443ee878101b2040c6b19347007234aa06cc0470a36147406c40a3808e146c28e80a301b30dfc1c0838b2632359a051c00b1635011e02380d906fe028a06cc047001603646c58399000e159c0758d97154600840b98cc50022088464d8ce902b60452090c44b0ace10f43ee87d90f02214408140eb808e00840b992b301d63312081c4630076037c005802102e6145c28c840b216e2a74239933681d700840b98581268e36d401c8d3281b3011c051cd8f1b15011e0518103008e048423d8d89008e0e0c01081730b024acc9a38d931a5e00e465e40a38e621c9405186312601028e010817301464acc05780070ace011c1c180d88147028c0a780070ace011c090847b0706002c010817319ca00f408a813f02b602bc22c80ea822b002c01081730a2e146428180a10876084c58640a3808e048423d802102e6028c05780112566325a051c0470706048423d814f01460594003800b087a1f64428814302ea33d4352811482eb011c8f6843c82cb001c01081730b0201340b18ce4829f001c023812108f600840b9822108b210f43ee87d50f0242140a78581009a030c63f8d44829f088422c803b000e002c392872f0d82053c6d1934725ae34f20a7c00b24d9050e0108173192e16049a38ca725063232023c14f000e0e3c2b3805302863584023816319be4c04110861d00760d5c3ea908518fe06ac6a080c31ae5050e0a7800700a6159c1c7878b072a050c0b18ce301b208820b1c00b03ae14020a7c51d20fe3584081c51d0732145c2004047804205cc023843f0205051602c81ef2355028e0108173008e10fc22c85810145050e0108173008e10fc2c08d888243002c28d8bae823312242d54115828a2a5a081c5811ac5040601c8cd881b3002c0108173154636242c093471b2600e469740a78a4e09bc1fa409f80162a8a04cc02102e633949598caa811735549a38d28808f00840b9845908ae334421f92b31b4500e62b89060801b4c6c54e400b801600e402385fb0e62) (ReplayFast.packedGroup 6 0x141a057c01104260c9c6fd40598aee016433d406b80b201ac23940a9a1121a7a022c57922290046022801104260174916406180ae18c2022c0450426017602b8134808b1e7400882130152068c17691b50e421d2403080af03d20ba4022805d19da0b74333857b141102be17685e1029633ea04dc5eb013502a600880a78206084c01f801903460bb48da874900c2017433380a705ba011408480710f4603aa053c1030426029c0578c3b01523de410a8eec815308a475d40a7a13a01f4191820881472e3c5c08b91079a2dea04dc305041502665f08bd301822ea2022ca05008901865cc827304ce283202ecf97159d011650e826516f9001e05480068023084c02b821300220114440825d0166084c8f084528043096c12e805d0041004e02e81ce80230114109800300ae04d4008809b05ca03348969121068a1c848998251014e425c04280d7040a01a401f804302b100461098057002604d40228003002201bc093803f008602f2008c2130f3a015c0098135008a000c1268027020601a407b888100220c8c873820301fa44b42418667013205440bc80f901b607ac107839b01660452008c2130f3a015c0308045026a167c07b8069049a009c0818cfb01fa013c1998749068a0234837811b023a1a940a1817901ce1c0c162801116ee097c00d80b301ba083c212854d0145013e07e879d042603dc0348057002609340138103064a0bfc10383030906054410281070cce073406e8179023e119c19d842d0a86013a009c01d0025008601081ce808b46e402240138026043a062c12f018a044c79040bd817a03a4113838f03e503a61c783831dfd033e0c480ed0e32219a060c3cd1831020e5208a13147e286c1e68a20809f09340138207060a00bc00680dd084a10ac34f40458426013c0228082815f3dec10d8fec8107010c0f480e904b50116027824d004e040c10980832242033c8fd8043018241ec022817d016602dc2a1857b064a48fc1a2872100da0de42039067061608640e6848f015e179409f9038822b425c20240cf83d2013a041c04f0106040a022c24d004e41ec2a28045019e083a060c04303d2048c83d40a3804a041406080dd001a01ac34f404f849a009c081821305da07e489081c5038601b40a7815b22420564229824d004e040c10991b500ce1d2408a8333225a028c0279096822b09340138207060604520adc03f240607448da4159880e419c54a41518cfa04fc0bc40d181a213420a7c0b904a2101c8338b0a82971ab483741438d6637241178e44817b05a411380bc827f04fc0a18a3f04e631aa0a1c14304e61fc45e04143944a284a09fc691027e291c1398c76827f19a43488bcd04e6285a091c04504bd040e908810304262202090c08101750456083800a8207045404c8102821f007c1024103821e040c091411781aa38fa08ac22b021f089411482151efe089c04c8e128207085c1168eca8203159c6af40f1823601c2000c081000103be00c80eb820e047a06fc7210e5a18d206cc5dd254d035615282a91e2100d601a92f0819f009400d40cb808e0a1a064ca03221901de03b800c818f1d4c02540c5825e0ac414d8fbc8187030c152828f1cc5030e737829b1f3902d601c802e815f2cc480740a78212002a051d08900ce080a04fc10b023d026601f821320c5024e042800a8003000405a408d80020bf2045c00102ed01e6000810e80e700042be40718002241a035c0010c9d0166000864880a700048cd404d80022152025c0011775011e00086508073000406a402b8002032a010c0010b2d0046000886c801b0004399400b8002060a003c11715d9000628e802102e6011c0008007011a00dc008907f001600e40158cab19be4acc1c080f1001a433c670816b0fa64d4c0a2908d0986335a01cc00b0002001c008896919e100ae00081c8801714740008007002241fc0238037001615d40158cb707020d543ee87a1044e3482015c007001600ac11387e0805700840b992b30aea001c01b800b01b20d543ee87a11a421f7c118802b25f6355c21f8d54805700840b992b31531001e0008007005632149978c9a80570004023800b0a3a327c015907f007232ec65b83810776012c58d8c210fba1f543d08801014e3482025cc9f000232ec0238cab014a07d484180730426333465780710ada18a40254039804205cc28c85170876322a015c43b000200840b985170a32322c057400d8002026421f8ce8800f011c1ed800b004205cc0068c9f007215d401e802b2566014c00392b502c6140491b804d03c61f64428811d1a8a353c6b5912280a7011c28e907f00a60e041c58d6680a7147483f802102e6327c01c802b256600f401f800b0e62140491b87d30f6e014c6b181d519fe065402c80ab028a0ae41d5806b1a55014e01c803d246e1f4c3db9093004205cc64f802b2566014c6bb80791a0205fc6bd4079804205cc9598c9f1aee00fc0058731032a0164055814505720eac696806b819e0832029c039007a48dc3e990952126002c5868213004205cc64f802b02b600fc02383bb150a2c64029909d19ed014e01c800b161a084c64f802b0e6206040a2825d004205cc0ad81a6805715d40008047001614740578cbb20fe00ac65b4039800200e42b3856d0ae2001c6668cf103ea462c6e34039993e000402383db0042))) (q (q (ReplayFast.packedGroup 6 0x2d347de4005808a3ce41278f6f049a018c7d78005047a06ba031cfc300c63f0431380451e7200dc77080a58ade004408c80f880c7011479c824f1ede01f401b8ee11f8615bc00880f90f3643d41cc91e1047a00147d785ab0c3a09b4008840913e208f48744045808a3f040698fc3006e3b840228fc103c215a4008803d02621e7c3cd87990fb643d484285ab13de3ebc7d58355008a3f041bf838d00c63eca022c0cd015500de05a80371f8608e47b785df047e380c4b48fc1099e039c79c8847025642342614037816a00dc701910b008a3f0c1d181d31f8207a479c80110c4e161405e86130b5a20f4420908d20fa43d4847807b0b5609340614037814a3f0401b888103d2074c7e18f390c4e02f430940b5816a0cf2069c6271f8502d605a89691f8102d60f880dd00ca3ef40218fc3032602d479c8d370a8603345c940b580063eac2c186270ac6034c02881db255220f4846909320fa01ec1b4817f0f623dbc1dc8fb7049a02d206ec1f100063ef406981471e7225a47e081db1599034e1c18faa81873ebc0d78f6e817b0e3c7de40b38da60c5c1b640b1807600dc6e840a981e6342a04bcb0f16a609b44f8400b8016034a037c04303ea465200ec05b0269005600e8015046d005e00b801f00dd015602a80ba8127024c4b8901680d72cbc5928b5516ae0f3459b402d88ee11cc0358507097e108401640938b06161c7b04077954e2b3456a8ac101622b6202ec0c3025901365ec83cd17dd00a608e802900ba013403b405d8052006402e80778ea600a40a5405d8d7e11dc043882f0c66182c30685bb016606d2026c77d105d00a6014839900b900a600c80290efa0cb40498134805301342e18028809b11dc239808707fe141c25f842101ba1a643a9821307b6187421d837f003246d48e682e5009a0c840548077012e04845db407780ee04fa014d253005102a631685bb0b6a0ffc23b847300d61a6428381b50152108406a40a98b6a16ec0598507015202f2009d1990026096a0aec50f0a26145462c415b9dde07847f54097812e02e424e8be914e61e1461f40b38166142a027c5b9009d01ee0ed807a81531b7405440d58bce0352027c74b009d04865d9849d175d02d600081210169016e02d839507910566345825482af07649464155876e295209bca11176a09b45b9409797ae312c5f683cd1899002e16482cb026e025c005415387d241ac6014151898a002a09bc00b060e04da069c0d3050d022e0aa808a8287050c2fb4093835a452a040c0810125053e1ba83770a9a4b7a0a5c0570c6903ee55e8ab11572238c07d8a4a800b022400241498bbe4b120a1d0f706a904fe55a8ac714a22b8c3c28adc81f7181c07d413d8b1e12aa09bc0d3051100c6018813705360ac47b7412388ee048c239413b82a6002a09ccabf070e2b4209bcc151d9904be14d82b11e71049e2a080c481af38f4784829f1da9034e06b80d30015048e2608438822b045436d8a3307ca309a059c0b308e5043e008810e82272ed450883ef176500160028112822f10d4048400d84a60ed40064115946230941f38c48812b2d4c04a8b508227055c09d928c821f27c4549827516a5041656f89d907de2b72081c26904ea2e2203bc103020a177403b4105a0a6076c7b141039e9e076c81440fd80224af2073c01124f1012602480e680f3195403c40fb830e21fa07cc011027903de1cb86e081df08d416040ed87ca052205ec019017903ae5ba82691425008e0118fd881d3005407d40c1974a030460040e79b6e151c84840dd8a16141c2608472804b009409b868681b71cdc33386b08133026460d40d58aaa17ac016c02d001902f60df80bc818f29b460e878517c503066028bdd0f0a29aa05cca7b18a61e145f840a98a1612fc23940a7938e0912042c611039501e6180828480ef15b49a685f680e72c7c09c403983ca00bc01c81de809f080403b402d8b161a7a011c11701aa0a9c745401b8b16163c03c8023230d00461098103002201cc053879d06e2036c0168453010a015c4e880190036013c04d800b010202dc10781cd064a0542027c02d01b641bc03980a704261e7407b80110bc20d143548749230205e200dc2130206004403980a70f3a0dc406d802d08a602142e9805713a2006400d82e50136002c0278081041d006e1a2811f18de01a40828109003500b60088073014e1e741b8821300ae27440818ba10f460374172803f015600b412d409b82fa17f412f40738426015c3a9863500220e6404d80a70022084c08180db01ce114c3a983450f3a017c173808500e602e4060409b81ce036c109879d00ae1d4c31a80110206029c05f84530136031c006839905ce0be491d80850151039e008821300ae1d4c31a8399014e040c109803f2406014a042c0852395037601f80ee803706dc00d40a78022029c06e81ef23f5037607380db01ba00442e491b9248e056206ed1c301b9039e1098057014e0064008810317421e8c96a8067020d037605391b90022036c06e821300ae029c8dc8011020607bc01f806d04b60c9c01640dd83de01b48fd815881b7084c0528010815f2f5c5ea8bdb179e299c2118a18814f470c3ce8011042602948dc810300ae029c22981af00da0c9c057815924760c0c1ec90890dc1029e8dc80a6818310040998a94817b17bc0da40b394ba) (ReplayFast.packedGroup 6 0x2a9458a4007810603ac13480a2800b02fc8e6832118da000409a875322fe046c3ce91b90c66183c0428003023a002c00680091a6e151c14282bf0cfa021c109805b07b6001c2978017000a00d45738aed093e01da003c67d0c3a001c04980fb15de05547dd8027203603941c28100801704d4307875322fe002c006c071007e015409d809c801704d43a9917f00c2182c190800908aa499469b80290a8e005c091805280130c84053400595220afc19080368007000492991d9000200743194001817e47343a991b918da1e740018009000a0c84043800d000208f400586110036004a006cbb70b360b648dc87530cb64624071805905f20f042ff86110c1e14bc0ae8159001a29945e58a17177e2f140c280ec801b1cdc358885d24c20032000c001000646e402f800a801b2dc45588269141d002e55a8b7304d22842000c0010f3a000c5db91b9017e2e9455a8a11173601d45d94001873200042dd87530c6a182c0fe91cd000a0c846368969023611540328038800346e43a986350c1618340fe80050f3a31b42e88579048a00040204005802200243ce8003176e47341888c6d05b21d4c59689e9000a14bc59480cf164e002c30880590051002e00191b9019100163ce8003176e02fc59089e923720014545400980062d840088b24800b2c8c03a8b2900be0322001cc6d023a47340058b6123721e743a980030e0615dc02585d10732052a001cc6d239a002c5b0832523721e743a980bf029618b400180150102026c08580d50415000e00590e716c231b48e6819f0ea60c9405f814b0c5a02340088a5b00121bb48dc861d027a00c4050800d001e0384002800313450056107839905cd00160c7800d000a003c072829b03163adc795808f0969003600880ff0ad6177c2fa8847109e42343da8015001a0a7c14e8e34802b0bec07e81d503150036751812f1c9100268e6800b16c20c9487383110f3a1d4c05f83db0c5a02340088a5b13da27fc4f5827b001219a44fa8c5b02de27ec4fc873f241621f4275400b92d231b408e8753001a18b48dc91cd017e31b400a808d00f2032c005804705fe009400f802101760fec00b4015a372000c3ce8753001a18b402c8127001a00541cc843b0f3a1d4c006862d00b21d7c0078459018900563ce8753001a18b402c801107b646e48e680bf18da1874017802905ce00540168667144e2b445a282690642021c5c180c700be0262016c0110ea62d1c5148ad3010e09a45c2805f005900560088005001e0a6c01d8f2b262e035c00a8426805f1e740068011239a02fc1cc8b3f1822303c5e88321079a2f7a006d1b90f3a1d4c05f8c6d214a25a408e91dd001a0be400b9189050e04cc516400d8ea642948ee8c6d023604744b4863503fa1e7400c85bb00d201940df80390c961934216800d01e2022c845400d8ea62d7c85280df003200f4017800d01521a3201cd0a503fa18d401c80f1007b0204122814a8073006402a8038806f04e455940358876045a013c035004e391c0078e9d1d2e0e3c0088a8c806b003c74e802703c2391a013c00f1d3a009c1c78e96804f009c440806d004e015c008800f006a04d45a14035801e3a743138e9e804f00440078e9d0ace3a7c3138035016208fc11d8e791cba009c9634035801e3a7474f86270ace0044021819306aa050c3ea87d70a6e175c2ef85dd210a43d42d68e5d1d0a17e40ed80890472394c73c81070df204ac74c825102a1009e423908d20fa1ea403d824d0256394a007c00f12d2391a007c011006a003c0138e8b000639fc9128381028a237c54640358aea00f40138e8b20fe39fc1c080351d0a0d543eb90f500223a7c31485aa806b009c745907f1cfe0e0401e85751d160d543eb90f500223a7c31492c70c723972007ce9f03de394c07c879f0fb600f40138e8b001e3a5a013c03703ee3a5c0138e7f013e03da013c03703ea391c0f78e5301f21e5c84980350706009a01bc0350f3a489a01ac035017e02aa01ace9f006a39fc316862f0c3a394c01b80451d0a02940274045873218bc3168e9f006a39fc72980370ada0114027d15b1c8d0116074858700a2004400c81d5007a04c40948797049a093c8498e5d0bda08440278e9707062b443d38160806f161c02880110c3a074c0fa81f70b6e16f47238e75026202943cb8e8520fa053499982bb1cba00240239146806b3a7c30e839900de000c1618e4703de3a140528e52804f0e64204840307722ef472980ab01ea05b2007c38b219d002e023800a8013011479c80371dc2002461087dd0f4203e2004c0051f660e2c7de4005808a3ce401b8ee1000a1e5c07c4005804e3ebc00280371dc23f0c2b780451e720754008908d20fa20143d88fab24fe0f1c7b7803d0bbe2ff403d81ff1c063f04004800f1fca0e4c09484af029e14e423c841f1f6e12f47df8fbd08a205c2013c0371dc2011479c80f9006a380c00280271f86011479c80371dc2075400887970f36423483e90f510a61ec45ad8f6f1f563f0403e814101ee41fc00183cb022100d67e185dd006e3b842b780451e7207540088a9b01de1e5c3cd8627212a43d47e0839921a9001601b8ee11f8615bc0228f3903aa00440028e0315361e7c3cd877321ea018c7d780d90069018e01b8ee11f86011479c81d5000a380c54d879f0fb6093c7b7927f1f56)) (q (ReplayFast.packedGroup 4 0x54c20480c1000e00ac0394007804649dc02e4005a36a1c8c908823903d2096a000c003002200143508001000e003c087833d015a46dc1e983450e42004c6ea800d00160b841e68667001245c4084913310f600548588969047208fc0248fed1fd6009c7bd8e0d075a168c0198148802b00542a38db7023d00568aa84b702b5004e082813e801f4484003c0070002001400182e5021e46dc5b08009001600341e68dd4801b28dc13a8c5080172ed413a8a1080132f6413a8a18800f0014001801115262d8417291b715c62b0456383cd156900163ce8ae1146a09d40008c4e8007000400180051466040c56f800718a204dc0058c490012484c53c400ba47e44848748c4f05c60c84026400980121e74627400989ce1cec18e81850cce48441908bef0da6049403f8784800f2d840014005800600140038b611719001e0028a0704ea2a9c0018137000e484c5304007800e2dfc1909210800f04345c3923f22422e2c17183cd16f10016001826d04d6276400289cb000e0c841968a1f026e28dc00482ef05c628d41e68a1880134484518878500da054a003c26d04d648444ec4005a426000e0088096800300043a98061017e47343ce91b900021d4c8bf81350c1e000c636811d0236002c00682bf0642002433e8d370a8e00140038091006a) (ReplayFast.packedGroup 3 0x41768001237200048da87492422470c3ce80030382004400291b706462d545a9809516a22cbc5ab8b2514b641cc34582dd18be189c8ac80da800b00048da87490f3a000c0e0801100d600048da874923861e7405680051896488c05c8bb6800b02b400091b50e921cd48e18003038200145da8b9b1772044c5d98ba314c61a2c28780b318be18843c94005800a000400191b520e202b43a487230e3e470c0e0801904be096c8fd8157016e07ec08a8405015e019c102868d01a20b741258fd2800b000c0008005236a41c405687490e461c848e181c1038a01b403381ef040a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29391 : (runProg 6 (evenMask 217) (s29391,get4 s29391 0) p29391).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [17, 18] [30] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h34 h38 h68 h72 h76 h88 h90 h96 h102 h108 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u76 Z790 76) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u98 := (R u34 Z1712 34)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s29391 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3690,(R Z7724 u108 108),(R u1 Z3 1)⟩,⟨Z1048,(R Z4798 u72 72),Z1048,Z1048⟩,⟨(R (R Z2078 u72 72) u102 102),(R (R Z5757 u38 38) u102 102),(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R u63 Z2814 63),(R Z6969 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3886,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1260,Z5172,Z1260,Z1260⟩,⟨Z2199,Z5918,Z2199,Z2199⟩,⟨(R Z3016 u90 90),Z7146,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 Z524 15),Z4248,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1480,Z5310,Z1480,Z1480⟩,⟨(R Z2395 u102 102),Z6264,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3203,(R Z7263 u118 118),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4608 u38 38) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u34 Z1819 34),Z5447,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u49 Z2596 49),(R Z6623 u118 118),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3420,Z7460,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3746,(R Z7801 u118 118),(R u65 Z26 65)⟩,⟨Z1085,(R Z4842 u72 72),Z1085,Z1085⟩,⟨Z2110,(R (R Z5790 u38 38) u102 102),Z2110,Z2110⟩,⟨(R u24 Z2863 24),(R Z7020 u118 118),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R (R Z4014 u38 38) u72 72) u102 102),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1299,Z5206,Z1299,Z1299⟩,⟨Z2253,(R Z6095 u118 118),Z2253,Z2253⟩,⟨Z3071,Z7173,Z3071,Z3071⟩⟩,⟨⟨Z618,Z4312,Z618,Z618⟩,⟨(R u96 Z1528 96),(R Z5327 u90 90),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2465,Z6340,Z2465,Z2465⟩,⟨(R u127 Z3249 127),(R Z7286 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z886,Z4660,Z886,Z886⟩,⟨Z1886,(R Z5516 u90 90),Z1886,Z1886⟩,⟨Z2664,Z6671,Z2664,Z2664⟩,⟨Z3496,(R Z7573 u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3795,(R Z7833 u108 108),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1123 u88 88),(R Z4888 u72 72),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2139,(R (R Z5807 u38 38) u102 102),Z2139,Z2139⟩,⟨(R u49 Z2926 49),(R Z7048 u108 108),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z375 u4 4),Z4124,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨Z1363,(R (R Z5238 u38 38) u102 102),Z1363,Z1363⟩,⟨Z2328,Z6148,Z2328,Z2328⟩,⟨(R Z3118 u108 108),Z7195,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z682,Z4424,Z682,Z682⟩,⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),Z5376,(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6460,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨(R u63 Z3272 63),(R Z7341 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z948,Z4726,Z948,Z948⟩,⟨Z2001,(R Z5569 u90 90),Z2001,Z2001⟩,⟨Z2689,Z6707,Z2689,Z2689⟩,⟨Z3578,Z7631,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3860,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1181 u95 95),(R (R Z5093 u38 38) u102 102),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2155,Z5839,Z2155,Z2155⟩,⟨Z2971,Z7098,Z2971,Z2971⟩⟩,⟨⟨Z465,Z4192,Z465,Z465⟩,⟨Z1409,(R (R Z5283 u38 38) u102 102),Z1409,Z1409⟩,⟨Z2358,Z6204,Z2358,Z2358⟩,⟨(R u127 Z3162 127),Z7226,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z718 u80 80),Z4508,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1772,Z5402,Z1772,Z1772⟩,⟨Z2541,Z6576,Z2541,Z2541⟩,⟨Z3323,(R Z7389 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u24 Z983 24),(R Z4781 u72 72),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2037,Z5668,Z2037,Z2037⟩,⟨(R u49 Z2717 49),Z6910,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3644,(R Z7678 u108 108),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3701,Z7731,(R u1 Z8 1)⟩,⟨Z1070,(R Z4810 u72 72),Z1070,Z1070⟩,⟨(R (R Z2082 u72 72) u102 102),Z5764,(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R u63 Z2826 63),(R Z6977 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z3982 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1286 u90 90),Z5193,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2230,Z6040,Z2230,Z2230⟩,⟨(R u63 Z3024 63),(R Z7156 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4256,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1494 u95 95),Z5314,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R Z2399 u102 102),Z6280,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3216,Z7271,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4616 u38 38) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1826,(R (R Z5478 u38 38) u102 102),Z1826,Z1826⟩,⟨(R u113 Z2621 113),Z6632,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3456,Z7476,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3760,(R Z7809 u108 108),(R u65 Z30 65)⟩,⟨(R u24 Z1089 24),(R Z4867 u72 72),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2116,(R (R Z5794 u38 38) u102 102),Z2116,Z2116⟩,⟨(R u24 Z2875 24),(R (R Z7029 u108 108) u118 118),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4024 u72 72),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1304,Z5216,Z1304,Z1304⟩,⟨Z2263,Z6103,Z2263,Z2263⟩,⟨Z3087,Z7180,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4336 u38 38) u102 102),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1536,(R Z5336 u90 90),Z1536,Z1536⟩,⟨Z2479,Z6408,Z2479,Z2479⟩,⟨(R u127 Z3254 127),Z7291,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z911 u90 90),Z4676,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R (R Z1896 u33 33) u38 38),(R Z5547 u90 90),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨Z2668,(R Z6677 u108 108),Z2668,Z2668⟩,⟨Z3506,Z7601,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3811,Z7837,(R u65 Z69 65)⟩,⟨(R Z1127 u118 118),Z5057,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2143,(R (R Z5811 u38 38) u102 102),Z2143,Z2143⟩,⟨(R u113 Z2943 113),Z7055,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4156 u38 38) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1370,Z5255,Z1370,Z1370⟩,⟨Z2339,Z6160,Z2339,Z2339⟩,⟨(R Z3122 u108 108),Z7199,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z691,Z4458,Z691,Z691⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5382 u38 38) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2528 113),Z6480,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z7351 u118 118),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨Z964,(R Z4752 u72 72),Z964,Z964⟩,⟨Z2009,(R Z5581 u90 90),Z2009,Z2009⟩,⟨Z2693,Z6884,Z2693,Z2693⟩,⟨Z3593,Z7652,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z3868,(R u76 (R u68 Z182 68) 76),(R u76 (R u68 Z182 68) 76)⟩,⟨(R u24 Z1188 24),(R (R Z5129 u38 38) u102 102),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2169,Z5848,Z2169,Z2169⟩,⟨Z2981,Z7104,Z2981,Z2981⟩⟩,⟨⟨(R Z481 u12 12),Z4204,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u76 Z1428 76),Z5294,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2367,(R Z6216 u108 108),Z2367,Z2367⟩,⟨(R u127 Z3166 127),(R Z7233 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4565,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1788 u33 33),Z5414,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u49 Z2545 49),Z6588,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3327,(R Z7395 u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z4785 u72 72) u90 90),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2047,(R (R Z5674 u38 38) u102 102),Z2047,Z2047⟩,⟨(R u113 Z2743 113),Z6914,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3658,(R Z7685 u118 118),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3719,Z7779,(R (R u1 Z18 1) u33 33)⟩,⟨Z1075,(R (R (R (R Z4817 u38 38) u72 72) u90 90) u102 102),Z1075,Z1075⟩,⟨Z2090,Z5773,Z2090,Z2090⟩,⟨(R u127 Z2841 127),Z6989,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z261,(R (R Z3994 u72 72) u90 90),Z261,Z261⟩,⟨Z1291,Z5198,Z1291,Z1291⟩,⟨(R Z2240 u108 108),Z6060,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3045 127),Z7162,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4276,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1500,Z5319,Z1500,Z1500⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6300,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3225 u118 118),Z7277,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4634,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1843 u4 4),Z5493,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u113 Z2632 113),(R Z6648 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3464,(R Z7482 u108 108),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z35,Z3764,Z7816,Z35⟩,⟨Z1093,(R (R (R Z4872 u38 38) u72 72) u102 102),Z1093,Z1093⟩,⟨Z2130,(R (R Z5798 u38 38) u102 102),Z2130,Z2130⟩,⟨(R (R Z2907 u88 88) u118 118),Z7035,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4036 u72 72),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1308,(R Z5223 u90 90),Z1308,Z1308⟩,⟨Z2300,Z6120,Z2300,Z2300⟩,⟨Z3093,Z7184,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4388 u38 38) u90 90) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1546,Z5348,Z1546,Z1546⟩,⟨(R u49 Z2509 49),Z6428,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3260 127),(R Z7305 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z915 u90 90),Z4688,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1919 u102 102),(R (R (R Z5554 u38 38) u90 90) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2673,(R (R Z6684 u108 108) u118 118),Z2673,Z2673⟩,⟨Z3525,Z7615,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3823,(R Z7843 u108 108),(R u1 Z104 1)⟩,⟨Z1167,(R (R Z5064 u38 38) u102 102),Z1167,Z1167⟩,⟨(R u34 Z2147 34),(R (R Z5815 u38 38) u102 102),(R u34 Z2147 34),(R u34 Z2147 34)⟩,⟨(R u113 Z2953 113),(R Z7066 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4172,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1388 u95 95),Z5275,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2345,Z6168,Z2345,Z2345⟩,⟨(R u63 Z3127 63),Z7216,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z702,Z4468,Z702,Z702⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u38 38),(R (R Z5386 u38 38) u102 102),(R (R u34 (R Z1733 u33 33) 34) u38 38),(R (R u34 (R Z1733 u33 33) 34) u38 38)⟩,⟨(R u113 Z2532 113),Z6500,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3298 127),Z7374,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z969,(R Z4769 u72 72),Z969,Z969⟩,⟨Z2024,Z5610,Z2024,Z2024⟩,⟨Z2697,Z6900,Z2697,Z2697⟩,⟨Z3620,(R Z7668 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z194,Z3876,Z194,Z194⟩,⟨(R u24 Z1195 24),(R (R Z5158 u38 38) u102 102),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R (R Z2184 u98 98) u108 108),Z5853,(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨Z2990,Z7112,Z2990,Z2990⟩⟩,⟨⟨(R Z485 u12 12),Z4224,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u96 (R u76 Z1439 76) 96),Z5298,(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨Z2378,(R Z6228 u118 118),Z2378,Z2378⟩,⟨Z3191,(R Z7243 u108 108),Z3191,Z3191⟩⟩,⟨⟨(R u15 Z734 15),Z4584,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1798,(R Z5419 u90 90),Z1798,Z1798⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6599,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3375,Z7425,Z3375,Z3375⟩⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z4790 u38 38) u72 72) u102 102),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2051 u38 38),(R (R Z5678 u38 38) u102 102),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨Z2768,Z6929,Z2768,Z2768⟩,⟨Z3668,(R Z7707 u108 108),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3729,(R (R Z7789 u108 108) u118 118),(R u65 Z22 65)⟩,⟨(R u24 Z1079 24),(R (R (R Z4829 u38 38) u72 72) u102 102),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R Z2105 u33 33),Z5784,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u127 Z2850 127),(R Z7007 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z273 u38 38),(R Z4002 u72 72),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1295,Z5202,Z1295,Z1295⟩,⟨Z2245,(R Z6083 u108 108),Z2245,Z2245⟩,⟨(R u127 Z3056 127),Z7169,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z594 76),Z4296,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1517,Z5323,Z1517,Z1517⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6320,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3237 63),Z7282,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4649,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u68 Z1863 68),Z5507,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u113 Z2636 113),Z6660,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3489,Z7567,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3773,(R Z7826 u108 108),(R u1 Z43 1)⟩,⟨Z1107,(R Z4880 u72 72),Z1107,Z1107⟩,⟨Z2135,(R (R Z5803 u38 38) u102 102),Z2135,Z2135⟩,⟨(R (R Z2911 u88 88) u118 118),Z7040,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4044 u72 72),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1341,(R Z5231 u90 90),Z1341,Z1341⟩,⟨Z2318,Z6139,Z2318,Z2318⟩,⟨Z3097,Z7189,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z659 79),(R Z4408 u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5359,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2515 49),(R Z6444 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3266 63),Z7331,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z926,Z4710,Z926,Z926⟩,⟨Z1977,(R (R (R Z5558 u38 38) u90 90) u102 102),Z1977,Z1977⟩,⟨Z2684,(R Z6696 u118 118),Z2684,Z2684⟩,⟨Z3563,(R Z7623 u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3848,Z7850,(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1176 u88 88) u95 95),Z5073,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u34 Z2151 34),Z5824,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨Z2961,Z7076,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z450 65),Z4184,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1394,(R (R Z5279 u38 38) u102 102),Z1394,Z1394⟩,⟨Z2351,Z6184,Z2351,Z2351⟩,⟨(R u127 Z3151 127),Z7221,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z714,Z4492,Z714,Z714⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z5393,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨(R u113 Z2537 113),Z6524,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3318,Z7382,Z3318,Z3318⟩⟩,⟨⟨(R u24 Z975 24),(R (R (R Z4775 u38 38) u72 72) u102 102),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2029,(R (R Z5622 u38 38) u102 102),Z2029,Z2029⟩,⟨(R u49 Z2701 49),Z6905,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3637,Z7672,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3882,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1235,(R (R Z5162 u38 38) u102 102),Z1235,Z1235⟩,⟨Z2189,Z5882,Z2189,Z2189⟩,⟨Z3012,Z7127,Z3012,Z3012⟩⟩,⟨⟨(R u76 Z498 76),Z4240,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1469,Z5302,Z1469,Z1469⟩,⟨Z2386,Z6244,Z2386,Z2386⟩,⟨Z3197,Z7257,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4596 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1814,(R (R Z5434 u38 38) u102 102),Z1814,Z1814⟩,⟨(R u113 Z2571 113),(R Z6611 u108 108),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3412,(R Z7432 u118 118),Z3412,Z3412⟩⟩,⟨⟨(R Z1018 u88 88),(R Z4794 u72 72),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2061,(R (R Z5753 u38 38) u102 102),Z2061,Z2061⟩,⟨(R Z2777 u38 38),Z6943,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3684,(R Z7716 u118 118),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3691,(R (R Z7725 u108 108) u118 118),(R u1 Z4 1)⟩,⟨Z1051,(R (R Z4799 u72 72) u90 90),Z1051,Z1051⟩,⟨(R (R Z2079 u72 72) u102 102),(R (R Z5758 u38 38) u102 102),(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R u63 Z2815 63),Z6970,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3910,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1282 u90 90),Z5173,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2212,Z5922,Z2212,Z2212⟩,⟨(R Z3017 u90 90),(R Z7147 u108 108),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u15 Z531 15),Z4250,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1481,Z5311,Z1481,Z1481⟩,⟨(R Z2396 u102 102),Z6268,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3210,Z7264,Z3210,Z3210⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R (R Z4609 u38 38) u102 102),(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨(R u34 Z1820 34),Z5471,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u49 Z2597 49),(R Z6624 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3451,Z7465,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3756,(R Z7803 u108 108),(R u65 Z27 65)⟩,⟨Z1086,(R (R (R Z4859 u38 38) u72 72) u102 102),Z1086,Z1086⟩,⟨Z2112,(R (R Z5791 u38 38) u102 102),Z2112,Z2112⟩,⟨Z2870,(R Z7022 u108 108),Z2870,Z2870⟩⟩,⟨⟨(R Z298 u102 102),(R (R (R Z4016 u38 38) u72 72) u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1301,Z5207,Z1301,Z1301⟩,⟨Z2254,(R Z6096 u118 118),Z2254,Z2254⟩,⟨Z3079,Z7175,Z3079,Z3079⟩⟩,⟨⟨(R u15 Z619 15),(R Z4316 u90 90),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u96 Z1529 96),(R Z5330 u90 90),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨Z2475,(R Z6344 u118 118),Z2475,Z2475⟩,⟨(R u127 Z3250 127),(R Z7288 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z887,Z4661,Z887,Z887⟩,⟨(R (R Z1892 u33 33) u38 38),(R (R (R Z5523 u38 38) u90 90) u102 102),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨Z2665,Z6672,Z2665,Z2665⟩,⟨Z3498,Z7577,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3799,(R Z7834 u108 108),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z4901 u72 72),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2140,(R (R Z5808 u38 38) u102 102),Z2140,Z2140⟩,⟨(R u49 Z2929 49),Z7050,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z406,Z4128,Z406,Z406⟩,⟨Z1364,Z5244,Z1364,Z1364⟩,⟨Z2329,(R Z6151 u108 108),Z2329,Z2329⟩,⟨Z3119,Z7196,Z3119,Z3119⟩⟩,⟨⟨Z688,(R (R Z4436 u38 38) u102 102),Z688,Z688⟩,⟨(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),Z5379,(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96)⟩,⟨(R u113 Z2525 113),Z6468,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3291 127),Z7342,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z949,Z4730,Z949,Z949⟩,⟨Z2002,(R Z5574 u90 90),Z2002,Z2002⟩,⟨Z2690,Z6708,Z2690,Z2690⟩,⟨Z3579,(R Z7632 u118 118),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1183 24),(R (R (R Z5106 u38 38) u90 90) u102 102),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u34 Z2156 34),Z5841,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z2972,Z7100,Z2972,Z2972⟩⟩,⟨⟨Z466,(R Z4197 u90 90),Z466,Z466⟩,⟨(R u96 Z1425 96),(R (R Z5284 u38 38) u102 102),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2360,Z6208,Z2360,Z2360⟩,⟨(R u127 Z3163 127),Z7227,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z719 u80 80),Z4512,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1783,Z5405,Z1783,Z1783⟩,⟨(R u49 Z2542 49),Z6580,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3324,(R (R Z7390 u108 108) u118 118),Z3324,Z3324⟩⟩,⟨⟨Z985,(R Z4782 u72 72),Z985,Z985⟩,⟨Z2038,Z5670,Z2038,Z2038⟩,⟨(R u49 Z2719 49),Z6911,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3647,(R Z7679 u108 108),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3703,(R Z7771 u108 108),(R u1 Z9 1)⟩,⟨Z1071,(R Z4811 u72 72),Z1071,Z1071⟩,⟨Z2083,Z5768,Z2083,Z2083⟩,⟨(R u127 Z2834 127),(R Z6980 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z244,(R Z3984 u72 72),Z244,Z244⟩,⟨Z1287,(R Z5194 u90 90),Z1287,Z1287⟩,⟨(R Z2236 u108 108),Z6044,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3025 63),Z7157,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4260 u90 90),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1496 u95 95),Z5315,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R Z2400 u102 102),Z6284,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3219,(R Z7273 u108 108),Z3219,Z3219⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4617 u38 38) u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u34 Z1829 34),(R (R Z5479 u38 38) u102 102),(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨(R u113 Z2622 113),(R Z6636 u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3458,Z7478,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3761,(R (R Z7810 u108 108) u118 118),(R u65 Z31 65)⟩,⟨(R u24 Z1090 24),(R (R (R Z4868 u38 38) u72 72) u102 102),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2119,(R (R Z5795 u38 38) u102 102),Z2119,Z2119⟩,⟨(R u24 Z2878 24),(R Z7030 u108 108),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4028 u72 72),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1305,Z5218,Z1305,Z1305⟩,⟨(R Z2264 u12 12),Z6104,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3088,Z7181,Z3088,Z3088⟩⟩,⟨⟨(R u15 Z634 15),Z4364,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u96 Z1540 96),(R Z5337 u90 90),(R u96 Z1540 96),(R u96 Z1540 96)⟩,⟨(R (R Z2502 u80 80) u108 108),Z6416,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨(R u127 Z3255 127),(R Z7292 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z912 u90 90),Z4678,(R Z912 u90 90),(R Z912 u90 90)⟩,⟨Z1911,(R Z5550 u90 90),Z1911,Z1911⟩,⟨Z2669,(R Z6679 u108 108),Z2669,Z2669⟩,⟨Z3517,Z7604,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z88,Z3813,Z7839,Z88⟩,⟨(R (R Z1128 u88 88) u118 118),(R Z5059 u90 90),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R u34 Z2144 34),(R (R Z5812 u38 38) u102 102),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u113 Z2946 113),Z7061,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4160,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1371,Z5256,Z1371,Z1371⟩,⟨Z2342,(R Z6163 u118 118),Z2342,Z2342⟩,⟨(R Z3123 u108 108),(R Z7200 u118 118),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z692,Z4460,Z692,Z692⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5383 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2529 113),Z6484,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3295 127),Z7352,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z965,(R (R (R Z4759 u38 38) u72 72) u102 102),Z965,Z965⟩,⟨Z2010,(R Z5583 u90 90),Z2010,Z2010⟩,⟨Z2694,Z6892,Z2694,Z2694⟩,⟨Z3595,(R Z7655 u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3873,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨(R u24 Z1189 24),(R (R Z5148 u38 38) u102 102),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2172,Z5850,Z2172,Z2172⟩,⟨Z2984,(R Z7105 u118 118),Z2984,Z2984⟩⟩,⟨⟨(R Z482 u12 12),Z4206,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u76 Z1430 76),Z5295,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2369 u38 38),Z6220,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3175,Z7235,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z729 15),Z4568,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R Z1789 u33 33),Z5415,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2546 49),Z6592,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3328,Z7396,Z3328,Z3328⟩⟩,⟨⟨(R u68 Z1004 68),(R Z4786 u72 72),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2048,(R (R Z5675 u38 38) u102 102),Z2048,Z2048⟩,⟨(R u113 Z2744 113),(R Z6915 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3661,Z7686,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3722,(R Z7782 u108 108),(R u65 Z19 65)⟩,⟨Z1076,(R (R Z4819 u72 72) u90 90),Z1076,Z1076⟩,⟨Z2095,Z5775,Z2095,Z2095⟩,⟨(R u127 Z2846 127),(R Z6990 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z3996 u72 72) u90 90),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1292,(R (R Z5199 u38 38) u102 102),Z1292,Z1292⟩,⟨Z2241,Z6068,Z2241,Z2241⟩,⟨(R u127 Z3049 127),(R Z7163 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4280 u38 38) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1506,Z5320,Z1506,Z1506⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6304,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3226,(R Z7278 u108 108),Z3226,Z3226⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4638,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1850,Z5500,Z1850,Z1850⟩,⟨(R u113 Z2633 113),Z6652,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3465,(R Z7486 u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3765,Z7820,(R u1 Z40 1)⟩,⟨Z1094,(R (R (R Z4873 u38 38) u72 72) u102 102),Z1094,Z1094⟩,⟨Z2131,(R (R Z5800 u38 38) u102 102),Z2131,Z2131⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z7036 u118 118),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4038 u72 72),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1310,(R Z5225 u90 90),Z1310,Z1310⟩,⟨Z2301,Z6124,Z2301,Z2301⟩,⟨Z3094,Z7185,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z648 79),(R Z4392 u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1551 u90 90),Z5349,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2510 49),(R Z6432 u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7306,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z917,Z4692,Z917,Z917⟩,⟨(R Z1920 u102 102),(R (R (R Z5555 u38 38) u90 90) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2678,(R Z6687 u108 108),Z2678,Z2678⟩,⟨Z3546,Z7617,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3830,(R (R Z7846 u108 108) u118 118),(R Z113 u4 4)⟩,⟨Z1168,Z5070,Z1168,Z1168⟩,⟨Z2148,(R (R Z5816 u38 38) u102 102),Z2148,Z2148⟩,⟨(R u113 Z2955 113),Z7067,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4176,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1390 u95 95),Z5276,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2347,Z6169,Z2347,Z2347⟩,⟨(R u63 Z3128 63),Z7218,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z705,(R (R Z4480 u38 38) u102 102),Z705,Z705⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u38 38),(R (R Z5387 u38 38) u102 102),(R (R u34 (R Z1734 u33 33) 34) u38 38),(R (R u34 (R Z1734 u33 33) 34) u38 38)⟩,⟨(R u113 Z2533 113),Z6504,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z7378 u108 108),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨Z970,(R (R Z4770 u72 72) u90 90),Z970,Z970⟩,⟨Z2025,Z5613,Z2025,Z2025⟩,⟨Z2698,Z6901,Z2698,Z2698⟩,⟨Z3632,Z7669,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3879,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1198 24),(R (R Z5159 u38 38) u102 102),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R (R Z2186 u98 98) u108 108),Z5859,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨Z3003,(R Z7113 u108 108),Z3003,Z3003⟩⟩,⟨⟨(R u76 Z486 76),Z4232,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u76 Z1440 76),Z5299,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2380,Z6231,Z2380,Z2380⟩,⟨Z3192,Z7245,Z3192,Z3192⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4590 u38 38) u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1808,(R (R (R Z5422 u38 38) u90 90) u102 102),Z1808,Z1808⟩,⟨(R u49 Z2550 49),Z6600,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3378,Z7428,Z3378,Z3378⟩⟩,⟨⟨Z1011,(R Z4791 u72 72),Z1011,Z1011⟩,⟨(R Z2052 u38 38),(R (R Z5679 u38 38) u102 102),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R Z2774 u38 38),(R Z6930 u118 118),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3680,Z7709,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R Z7790 u108 108),(R u65 Z23 65)⟩,⟨(R u24 Z1080 24),(R Z4831 u72 72),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R Z2107 u33 33),Z5785,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u127 Z2852 127),Z7008,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4004 u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1296,Z5203,Z1296,Z1296⟩,⟨Z2247,(R Z6084 u108 108),Z2247,Z2247⟩,⟨(R u127 Z3061 127),(R Z7170 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),Z4302,(R u76 (R u68 Z599 68) 76),(R u76 (R u68 Z599 68) 76)⟩,⟨Z1518,Z5324,Z1518,Z1518⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6328,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3238 63),(R Z7283 u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z864,Z4652,Z864,Z864⟩,⟨(R (R Z1865 u98 98) u108 108),(R (R (R Z5512 u38 38) u90 90) u102 102),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2647,Z6664,Z2647,Z2647⟩,⟨Z3491,Z7569,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3774,(R Z7830 u118 118),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1108,(R Z4883 u72 72),Z1108,Z1108⟩,⟨Z2136,(R (R Z5804 u38 38) u102 102),Z2136,Z2136⟩,⟨Z2912,Z7044,Z2912,Z2912⟩⟩,⟨⟨(R Z349 u72 72),(R Z4046 u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1343,(R Z5232 u90 90),Z1343,Z1343⟩,⟨Z2319,Z6140,Z2319,Z2319⟩,⟨Z3106,Z7190,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z660 79),(R Z4410 u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u96 Z1645 96),Z5360,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u49 Z2518 49),Z6447,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3267 63),Z7336,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z939,Z4716,Z939,Z939⟩,⟨Z1978,(R Z5563 u90 90),Z1978,Z1978⟩,⟨Z2685,Z6700,Z2685,Z2685⟩,⟨Z3564,(R Z7624 u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3854,(R Z7851 u118 118),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z5079 u38 38) u102 102),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2152,Z5828,Z2152,Z2152⟩,⟨Z2965,(R Z7080 u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z452 65),Z4188,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1396,(R (R Z5280 u38 38) u102 102),Z1396,Z1396⟩,⟨Z2352,Z6188,Z2352,Z2352⟩,⟨(R u127 Z3152 127),(R Z7222 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z715,Z4496,Z715,Z715⟩,⟨Z1765,Z5394,Z1765,Z1765⟩,⟨(R u113 Z2538 113),(R Z6528 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3319,(R Z7383 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u24 Z977 24),(R Z4776 u72 72),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2030,(R (R Z5624 u38 38) u102 102),Z2030,Z2030⟩,⟨(R u49 Z2705 49),Z6906,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3639,(R Z7673 u108 108),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3883,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1236,(R (R Z5163 u38 38) u102 102),Z1236,Z1236⟩,⟨Z2191,Z5886,Z2191,Z2191⟩,⟨(R Z3013 u90 90),Z7137,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u76 Z500 76),Z4242,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1470,Z5304,Z1470,Z1470⟩,⟨Z2387,Z6248,Z2387,Z2387⟩,⟨Z3199,Z7258,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4600 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1815,Z5436,Z1815,Z1815⟩,⟨(R u113 Z2576 113),(R Z6612 u108 108),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3415,Z7433,Z3415,Z3415⟩⟩,⟨⟨Z1023,(R Z4795 u72 72),Z1023,Z1023⟩,⟨Z2062,(R (R Z5754 u38 38) u102 102),Z2062,Z2062⟩,⟨(R Z2778 u38 38),(R Z6944 u118 118),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3686,(R Z7718 u108 108),Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3697,(R Z7726 u108 108),(R u1 Z5 1)⟩,⟨Z1052,(R Z4800 u72 72),Z1052,Z1052⟩,⟨(R (R Z2080 u72 72) u102 102),(R (R Z5760 u38 38) u102 102),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u63 Z2823 63),Z6973,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z3938 u38 38) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1283 u90 90),Z5176,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2214,Z6032,Z2214,Z2214⟩,⟨Z3018,Z7151,Z3018,Z3018⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4252,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1482,Z5312,Z1482,Z1482⟩,⟨Z2397,Z6272,Z2397,Z2397⟩,⟨Z3213,(R Z7267 u108 108),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4610 u38 38) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u34 Z1821 34),Z5472,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u49 Z2598 49),Z6627,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3452,Z7471,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3758,Z7807,(R u65 Z28 65)⟩,⟨(R u24 Z1087 24),(R Z4865 u72 72),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2113,(R (R Z5792 u38 38) u102 102),Z2113,Z2113⟩,⟨Z2871,Z7026,Z2871,Z2871⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R Z4018 u72 72),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1302,(R Z5208 u90 90),Z1302,Z1302⟩,⟨Z2256,Z6099,Z2256,Z2256⟩,⟨Z3085,Z7176,Z3085,Z3085⟩⟩,⟨⟨(R u15 Z621 15),Z4332,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u96 Z1530 96),(R (R (R Z5331 u38 38) u90 90) u102 102),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2477,Z6347,Z2477,Z2477⟩,⟨(R u127 Z3251 127),Z7289,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z888,Z4668,Z888,Z888⟩,⟨(R (R Z1893 u33 33) u38 38),(R (R (R Z5542 u38 38) u90 90) u102 102),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨Z2666,(R Z6675 u108 108),Z2666,Z2666⟩,⟨Z3500,(R Z7583 u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3800,(R (R Z7835 u108 108) u118 118),(R u65 Z66 65)⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z4902 u72 72),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u34 Z2141 34),(R (R Z5809 u38 38) u102 102),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R u49 Z2932 49),(R Z7051 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4136 u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1366,Z5248,Z1366,Z1366⟩,⟨Z2330,(R Z6152 u108 108),Z2330,Z2330⟩,⟨(R Z3120 u108 108),(R Z7197 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z689,Z4448,Z689,Z689⟩,⟨(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),Z5380,(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96)⟩,⟨(R u113 Z2526 113),Z6472,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3292 127),(R Z7348 u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z950,Z4732,Z950,Z950⟩,⟨Z2003,(R Z5576 u90 90),Z2003,Z2003⟩,⟨Z2691,(R Z6711 u118 118),Z2691,Z2691⟩,⟨Z3589,(R Z7638 u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),Z3863,(R u76 (R u68 Z176 68) 76),(R u76 (R u68 Z176 68) 76)⟩,⟨(R u24 Z1185 24),(R Z5114 u90 90),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2159,Z5843,Z2159,Z2159⟩,⟨Z2977,Z7101,Z2977,Z2977⟩⟩,⟨⟨Z476,(R Z4198 u90 90),Z476,Z476⟩,⟨(R u96 (R u76 Z1426 76) 96),Z5289,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨Z2361,Z6212,Z2361,Z2361⟩,⟨(R u127 Z3164 127),Z7231,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4554 u38 38) u102 102),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1786 u33 33),Z5409,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u49 Z2543 49),(R Z6583 u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3325,(R Z7391 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u24 Z988 24),(R Z4783 u72 72),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2039,(R (R Z5672 u38 38) u102 102),Z2039,Z2039⟩,⟨(R u113 Z2738 113),(R Z6912 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3649,(R (R Z7680 u108 108) u118 118),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3713,Z7775,(R u1 Z10 1)⟩,⟨Z1072,(R Z4812 u72 72),Z1072,Z1072⟩,⟨Z2084,Z5770,Z2084,Z2084⟩,⟨(R u127 Z2837 127),Z6981,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z247,(R Z3986 u72 72),Z247,Z247⟩,⟨Z1289,Z5195,Z1289,Z1289⟩,⟨(R Z2237 u108 108),Z6052,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3036 63),(R Z7158 u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4264,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1497 u95 95),Z5317,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2401,(R Z6288 u118 118),Z2401,Z2401⟩,⟨Z3222,Z7275,Z3222,Z3222⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4620 u38 38) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u34 Z1830 34),(R (R Z5480 u38 38) u102 102),(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u113 Z2623 113),Z6640,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3460,(R Z7479 u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,(R Z7811 u108 108),(R u65 Z32 65)⟩,⟨(R u24 Z1091 24),(R (R (R Z4870 u38 38) u72 72) u102 102),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2121,(R (R Z5796 u38 38) u102 102),Z2121,Z2121⟩,⟨Z2891,Z7033,Z2891,Z2891⟩⟩,⟨⟨(R u15 Z315 15),(R Z4032 u72 72),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1306,Z5219,Z1306,Z1306⟩,⟨(R Z2266 u12 12),Z6108,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3091,Z7182,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z645 79),(R Z4372 u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u96 Z1541 96),(R Z5339 u90 90),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R (R Z2503 u80 80) u108 108),Z6420,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨(R u127 Z3257 127),(R Z7302 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z913,Z4680,Z913,Z913⟩,⟨Z1912,(R (R (R Z5552 u38 38) u90 90) u102 102),Z1912,Z1912⟩,⟨Z2670,(R Z6680 u108 108),Z2670,Z2670⟩,⟨Z3519,Z7608,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3816,Z7841,(R u1 Z101 1)⟩,⟨Z1129,Z5060,Z1129,Z1129⟩,⟨(R u34 Z2145 34),(R (R Z5813 u38 38) u102 102),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u113 Z2947 113),(R Z7063 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4164,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1375,(R (R Z5268 u38 38) u102 102),Z1375,Z1375⟩,⟨Z2343,(R Z6164 u118 118),Z2343,Z2343⟩,⟨Z3124,Z7201,Z3124,Z3124⟩⟩,⟨⟨Z694,Z4462,Z694,Z694⟩,⟨(R u34 Z1726 34),(R (R Z5384 u38 38) u102 102),(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨(R u113 Z2530 113),(R Z6488 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3296 127),(R Z7365 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z966,(R Z4765 u72 72),Z966,Z966⟩,⟨Z2015,(R Z5585 u90 90),Z2015,Z2015⟩,⟨Z2695,Z6895,Z2695,Z2695⟩,⟨Z3596,Z7661,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),Z3874,(R u76 (R u68 Z187 68) 76),(R u76 (R u68 Z187 68) 76)⟩,⟨(R u24 Z1192 24),Z5155,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2181,Z5851,Z2181,Z2181⟩,⟨Z2986,Z7106,Z2986,Z2986⟩⟩,⟨⟨(R Z483 u12 12),Z4208,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u96 (R u76 Z1437 76) 96),Z5296,(R u96 (R u76 Z1437 76) 96),(R u96 (R u76 Z1437 76) 96)⟩,⟨Z2375,Z6224,Z2375,Z2375⟩,⟨Z3177,(R Z7236 u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z730 15),Z4574,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1796,Z5416,Z1796,Z1796⟩,⟨(R u49 (R u34 Z2547 34) 49),(R Z6595 u118 118),(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨Z3345,(R Z7397 u118 118),Z3345,Z3345⟩⟩,⟨⟨Z1005,(R Z4787 u72 72),Z1005,Z1005⟩,⟨Z2049,(R (R Z5676 u38 38) u102 102),Z2049,Z2049⟩,⟨(R u113 Z2745 113),Z6916,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3663,(R Z7687 u118 118),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3724,(R Z7787 u108 108),(R u65 Z20 65)⟩,⟨(R u24 Z1077 24),(R (R Z4823 u72 72) u90 90),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2096,Z5777,Z2096,Z2096⟩,⟨(R u127 Z2847 127),(R Z7004 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z271 u38 38),(R Z3998 u72 72),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1293,Z5200,Z1293,Z1293⟩,⟨Z2243,Z6072,Z2243,Z2243⟩,⟨(R u127 Z3050 127),(R Z7164 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4284,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1507,Z5321,Z1507,Z1507⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6308,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3227 u118 118),Z7280,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4644,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u68 Z1851 68),Z5503,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u113 Z2634 113),(R Z6655 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3467,Z7487,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3767,(R Z7824 u108 108),(R u1 Z41 1)⟩,⟨Z1095,(R (R (R Z4874 u38 38) u72 72) u102 102),Z1095,Z1095⟩,⟨Z2133,(R (R Z5801 u38 38) u102 102),Z2133,Z2133⟩,⟨(R (R Z2909 u88 88) u118 118),Z7037,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4040 u72 72),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1311,(R (R (R Z5226 u38 38) u90 90) u102 102),Z1311,Z1311⟩,⟨Z2312,Z6128,Z2312,Z2312⟩,⟨Z3095,(R Z7186 u118 118),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z657 79),(R Z4396 u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5351,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2511 49),Z6436,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3264,Z7320,Z3264,Z3264⟩⟩,⟨⟨Z922,Z4696,Z922,Z922⟩,⟨(R Z1922 u102 102),(R (R (R Z5556 u38 38) u90 90) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2679,(R Z6688 u108 108),Z2679,Z2679⟩,⟨Z3551,(R Z7618 u108 108),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3842,(R Z7847 u108 108),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1171,Z5071,Z1171,Z1171⟩,⟨Z2149,Z5817,Z2149,Z2149⟩,⟨(R u113 Z2956 113),Z7069,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4178,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1392 u95 95),(R (R Z5277 u38 38) u102 102),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2348,Z6172,Z2348,Z2348⟩,⟨(R u63 Z3136 63),Z7219,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z706,Z4484,Z706,Z706⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u38 38),(R (R Z5388 u38 38) u102 102),(R (R u34 (R Z1735 u33 33) 34) u38 38),(R (R u34 (R Z1735 u33 33) 34) u38 38)⟩,⟨(R u113 Z2534 113),Z6512,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 (R u96 Z3300 96) 127),Z7380,(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u24 Z971 24),(R Z4772 u72 72),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2027,(R (R Z5617 u38 38) u102 102),Z2027,Z2027⟩,⟨Z2699,Z6902,Z2699,Z2699⟩,⟨Z3633,Z7670,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3880,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1201 24),(R (R Z5160 u38 38) u102 102),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R Z2187 u98 98),Z5867,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3005,Z7117,Z3005,Z3005⟩⟩,⟨⟨(R u76 Z489 76),Z4236,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1447,Z5300,Z1447,Z1447⟩,⟨Z2381,Z6232,Z2381,Z2381⟩,⟨Z3194,(R Z7246 u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4592 u38 38) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1812,(R Z5424 u90 90),Z1812,Z1812⟩,⟨(R u49 (R u34 Z2551 34) 49),Z6604,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3380,(R Z7429 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u68 Z1012 68),(R Z4792 u72 72),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2053 u38 38),Z5694,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2775,Z6931,Z2775,Z2775⟩,⟨Z3682,(R Z7713 u108 108),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3739,(R Z7796 u118 118),(R u65 Z24 65)⟩,⟨Z1082,(R Z4835 u72 72),Z1082,Z1082⟩,⟨(R Z2108 u33 33),Z5788,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z2859,Z7015,Z2859,Z2859⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4010 u72 72),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1297,Z5204,Z1297,Z1297⟩,⟨Z2248,Z6088,Z2248,Z2248⟩,⟨(R u127 Z3063 127),Z7171,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),Z4304,(R u76 (R u68 Z605 68) 76),(R u76 (R u68 Z605 68) 76)⟩,⟨Z1519,Z5325,Z1519,Z1519⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6332 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3247 63),(R Z7284 u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z875,Z4656,Z875,Z875⟩,⟨Z1871,(R Z5514 u90 90),Z1871,Z1871⟩,⟨Z2652,(R Z6667 u118 118),Z2652,Z2652⟩,⟨Z3493,Z7571,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3793,Z7831,(R u34 (R u1 Z45 1) 34)⟩,⟨Z1110,(R Z4886 u72 72),Z1110,Z1110⟩,⟨Z2137,(R (R Z5805 u38 38) u102 102),Z2137,Z2137⟩,⟨(R u49 Z2920 49),Z7045,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4048 u72 72),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1344,(R Z5234 u90 90),Z1344,Z1344⟩,⟨Z2326,Z6144,Z2326,Z2326⟩,⟨Z3112,Z7191,Z3112,Z3112⟩⟩,⟨⟨Z669,(R Z4412 u90 90),Z669,Z669⟩,⟨(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),(R (R Z5373 u38 38) u102 102),(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96)⟩,⟨(R u49 Z2520 49),Z6448,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3269 63),(R Z7338 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z940,Z4722,Z940,Z940⟩,⟨Z1983,(R Z5564 u90 90),Z1983,Z1983⟩,⟨Z2686,(R Z6703 u118 118),Z2686,Z2686⟩,⟨Z3572,(R Z7626 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3858,(R Z7852 u118 118),(R u65 Z126 65)⟩,⟨(R (R Z1179 u88 88) u95 95),Z5085,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u34 Z2153 34),Z5833,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z2966,Z7081,Z2966,Z2966⟩⟩,⟨⟨Z455,Z4189,Z455,Z455⟩,⟨Z1398,(R (R Z5281 u38 38) u102 102),Z1398,Z1398⟩,⟨Z2354,Z6192,Z2354,Z2354⟩,⟨(R u127 Z3153 127),Z7224,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z716,Z4502,Z716,Z716⟩,⟨Z1770,Z5400,Z1770,Z1770⟩,⟨(R u113 Z2539 113),Z6532,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3320,Z7385,Z3320,Z3320⟩⟩,⟨⟨Z979,(R Z4777 u72 72),Z979,Z979⟩,⟨Z2035,(R (R Z5663 u38 38) u102 102),Z2035,Z2035⟩,⟨(R u49 Z2706 49),Z6908,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3641,Z7674,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3884,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1248,(R (R Z5164 u38 38) u102 102),Z1248,Z1248⟩,⟨Z2192,Z5890,Z2192,Z2192⟩,⟨(R Z3014 u90 90),(R Z7140 u108 108),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R Z510 u90 90),Z4244,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1471,Z5307,Z1471,Z1471⟩,⟨Z2390,Z6252,Z2390,Z2390⟩,⟨Z3200,(R Z7260 u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4604 u38 38) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1817,Z5440,Z1817,Z1817⟩,⟨(R (R Z2593 u98 98) u118 118),Z6616,(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,⟨Z3417,Z7441,Z3417,Z3417⟩⟩,⟨⟨Z1045,(R Z4796 u72 72),Z1045,Z1045⟩,⟨Z2064,(R (R Z5755 u38 38) u102 102),Z2064,Z2064⟩,⟨(R Z2779 u38 38),Z6959,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3688,Z7720,Z3688,Z3688⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3699,(R Z7730 u118 118),(R u1 Z6 1)⟩,⟨Z1063,(R (R (R Z4804 u38 38) u72 72) u102 102),Z1063,Z1063⟩,⟨(R Z2081 u72 72),Z5762,(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨(R u63 Z2824 63),Z6976,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z238 65),(R Z3980 u72 72),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1285 u90 90),Z5179,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2229,Z6036,Z2229,Z2229⟩,⟨(R u63 Z3019 63),Z7155,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4254,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1492,(R Z5313 u90 90),Z1492,Z1492⟩,⟨(R Z2398 u102 102),(R Z6276 u108 108),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3215,Z7269,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4612 u38 38) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1824,(R (R Z5477 u38 38) u102 102),Z1824,Z1824⟩,⟨(R u49 Z2610 49),Z6628,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3454,(R Z7472 u118 118),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3759,(R Z7808 u108 108),(R u65 Z29 65)⟩,⟨(R u24 Z1088 24),(R Z4866 u72 72),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2115,(R (R Z5793 u38 38) u102 102),Z2115,Z2115⟩,⟨(R u24 Z2872 24),(R Z7028 u108 108),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4020 u72 72),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1303,(R (R Z5213 u38 38) u102 102),Z1303,Z1303⟩,⟨Z2259,Z6100,Z2259,Z2259⟩,⟨Z3086,Z7177,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4334 u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1535,(R Z5333 u90 90),Z1535,Z1535⟩,⟨Z2478,Z6348,Z2478,Z2478⟩,⟨(R u127 Z3253 127),(R Z7290 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z889,Z4672,Z889,Z889⟩,⟨(R (R Z1894 u33 33) u38 38),(R Z5544 u90 90),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨Z2667,(R Z6676 u108 108),Z2667,Z2667⟩,⟨Z3505,Z7587,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3810,(R Z7836 u108 108),(R u65 Z67 65)⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z4903 u72 72),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2142,(R (R Z5810 u38 38) u102 102),Z2142,Z2142⟩,⟨(R u113 Z2940 113),Z7052,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4140,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1369,(R (R Z5249 u38 38) u102 102),Z1369,Z1369⟩,⟨Z2331,Z6156,Z2331,Z2331⟩,⟨(R Z3121 u108 108),Z7198,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z690,Z4456,Z690,Z690⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5381,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2527 113),(R Z6476 u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3293 127),Z7350,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z952,(R Z4751 u72 72),Z952,Z952⟩,⟨Z2004,(R Z5578 u90 90),Z2004,Z2004⟩,⟨Z2692,(R Z6712 u118 118),Z2692,Z2692⟩,⟨Z3591,Z7642,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),Z3866,(R u76 (R u68 Z181 68) 76),(R u76 (R u68 Z181 68) 76)⟩,⟨(R u24 Z1186 24),(R (R Z5118 u38 38) u102 102),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2168,Z5845,Z2168,Z2168⟩,⟨Z2978,(R Z7102 u108 108),Z2978,Z2978⟩⟩,⟨⟨Z478,(R Z4200 u90 90),Z478,Z478⟩,⟨(R u96 Z1427 96),Z5292,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2364,(R Z6215 u108 108),Z2364,Z2364⟩,⟨(R u127 Z3165 127),Z7232,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4556 u38 38) u102 102),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1787 u33 33),Z5412,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u49 (R u34 Z2544 34) 49),(R Z6584 u108 108),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨Z3326,Z7392,Z3326,Z3326⟩⟩,⟨⟨Z998,(R Z4784 u72 72),Z998,Z998⟩,⟨Z2040,(R (R Z5673 u38 38) u102 102),Z2040,Z2040⟩,⟨(R u113 Z2739 113),Z6913,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3656,(R Z7681 u108 108),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3716,(R Z7777 u108 108),(R u1 Z12 1)⟩,⟨Z1074,(R (R Z4814 u72 72) u90 90),Z1074,Z1074⟩,⟨Z2089,Z5772,Z2089,Z2089⟩,⟨(R u127 Z2840 127),(R Z6987 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z249,(R Z3988 u72 72),Z249,Z249⟩,⟨Z1290,Z5196,Z1290,Z1290⟩,⟨(R Z2238 u108 108),Z6056,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3037 63),Z7159,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4268,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1499 u95 95),(R (R Z5318 u38 38) u102 102),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6292,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3224 u118 118),(R Z7276 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4628,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u34 Z1832 34),Z5492,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u113 Z2624 113),Z6644,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3462,(R (R Z7481 u108 108) u118 118),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R Z7815 u118 118),(R u65 Z34 65)⟩,⟨(R u24 Z1092 24),(R (R (R Z4871 u38 38) u72 72) u102 102),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2122,(R (R Z5797 u38 38) u102 102),Z2122,Z2122⟩,⟨Z2902,(R Z7034 u118 118),Z2902,Z2902⟩⟩,⟨⟨(R u15 Z318 15),(R Z4034 u72 72),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1307,Z5220,Z1307,Z1307⟩,⟨Z2295,Z6112,Z2295,Z2295⟩,⟨Z3092,(R Z7183 u108 108),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z646 79),(R Z4376 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u96 Z1542 96),(R (R Z5343 u38 38) u102 102),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R (R Z2505 u80 80) u108 108),Z6424,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨(R u127 Z3258 127),Z7304,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z914 u90 90),Z4685,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z1918 u102 102),(R (R (R Z5553 u38 38) u90 90) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2671,(R (R Z6683 u108 108) u118 118),Z2671,Z2671⟩,⟨Z3524,Z7611,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3817,(R Z7842 u118 118),(R u1 Z103 1)⟩,⟨(R u24 Z1130 24),Z5061,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2146,(R (R Z5814 u38 38) u102 102),Z2146,Z2146⟩,⟨(R u113 Z2952 113),Z7065,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4168,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1376,Z5274,Z1376,Z1376⟩,⟨Z2344,Z6167,Z2344,Z2344⟩,⟨(R u63 Z3125 63),Z7215,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z695,Z4464,Z695,Z695⟩,⟨(R u34 Z1727 34),(R (R Z5385 u38 38) u102 102),(R u34 Z1727 34),(R u34 Z1727 34)⟩,⟨(R u113 Z2531 113),Z6492,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7372 u108 108),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨Z967,(R Z4768 u72 72),Z967,Z967⟩,⟨Z2016,(R (R Z5589 u38 38) u102 102),Z2016,Z2016⟩,⟨Z2696,(R Z6899 u118 118),Z2696,Z2696⟩,⟨Z3613,(R Z7662 u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z3875,(R (R u68 Z190 68) u72 72),(R (R u68 Z190 68) u72 72)⟩,⟨(R u24 Z1194 24),(R (R Z5157 u38 38) u102 102),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R (R Z2183 u98 98) u108 108),Z5852,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨Z2989,Z7111,Z2989,Z2989⟩⟩,⟨⟨Z484,(R (R Z4220 u38 38) u102 102),Z484,Z484⟩,⟨(R u96 Z1438 96),Z5297,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2377,(R Z6227 u118 118),Z2377,Z2377⟩,⟨Z3185,Z7237,Z3185,Z3185⟩⟩,⟨⟨(R u15 Z731 15),Z4576,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1797,Z5417,Z1797,Z1797⟩,⟨(R u49 Z2548 49),(R Z6596 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3372,Z7422,Z3372,Z3372⟩⟩,⟨⟨(R u68 Z1006 68),(R Z4789 u72 72),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2050,(R (R Z5677 u38 38) u102 102),Z2050,Z2050⟩,⟨(R Z2750 u118 118),(R Z6927 u108 108),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3665,(R Z7700 u108 108),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3726,(R Z7788 u108 108),(R u65 Z21 65)⟩,⟨(R u24 Z1078 24),(R (R Z4825 u72 72) u90 90),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R Z2104 u33 33),Z5781,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u127 Z2849 127),Z7006,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4000 u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1294,Z5201,Z1294,Z1294⟩,⟨Z2244,Z6080,Z2244,Z2244⟩,⟨(R u127 Z3051 127),(R Z7166 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),Z4292,(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨Z1510,Z5322,Z1510,Z1510⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6316,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3233 63),(R Z7281 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4648,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u68 Z1854 68),Z5506,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u113 Z2635 113),(R Z6656 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3488,(R Z7488 u118 118),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3769,(R (R Z7825 u108 108) u118 118),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1096,(R (R (R Z4875 u38 38) u72 72) u102 102),Z1096,Z1096⟩,⟨Z2134,(R (R Z5802 u38 38) u102 102),Z2134,Z2134⟩,⟨(R Z2910 u88 88),Z7038,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4042 u72 72),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1314,(R Z5228 u90 90),Z1314,Z1314⟩,⟨Z2313,Z6136,Z2313,Z2313⟩,⟨Z3096,Z7187,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z658 79),(R Z4400 u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5354 u38 38) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2514 49),Z6440,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3265 63),Z7329,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z925,Z4704,Z925,Z925⟩,⟨Z1923,(R (R (R Z5557 u38 38) u90 90) u102 102),Z1923,Z1923⟩,⟨Z2680,Z6692,Z2680,Z2680⟩,⟨Z3553,Z7622,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3847,(R (R Z7848 u108 108) u118 118),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1174,Z5072,Z1174,Z1174⟩,⟨(R u34 Z2150 34),Z5821,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨(R u113 Z2958 113),Z7073,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4180,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1393 u95 95),(R (R Z5278 u38 38) u102 102),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2349,Z6176,Z2349,Z2349⟩,⟨(R u63 Z3140 63),Z7220,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z707,Z4488,Z707,Z707⟩,⟨(R u34 (R Z1736 u33 33) 34),(R (R Z5389 u38 38) u102 102),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u113 Z2535 113),(R Z6516 u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3317,(R Z7381 u118 118),Z3317,Z3317⟩⟩,⟨⟨Z974,(R Z4774 u72 72),Z974,Z974⟩,⟨Z2028,(R (R Z5621 u38 38) u102 102),Z2028,Z2028⟩,⟨Z2700,Z6904,Z2700,Z2700⟩,⟨Z3635,(R Z7671 u118 118),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3881,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R u24 Z1204 24) u32 32),(R (R Z5161 u38 38) u102 102),(R (R u24 Z1204 24) u32 32),(R (R u24 Z1204 24) u32 32)⟩,⟨(R (R Z2188 u98 98) u108 108),Z5872,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨Z3008,(R Z7123 u108 108),Z3008,Z3008⟩⟩,⟨⟨(R u76 Z496 76),Z4238,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1452,Z5301,Z1452,Z1452⟩,⟨Z2384,Z6236,Z2384,Z2384⟩,⟨Z3195,Z7247,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4593 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1813,(R Z5428 u90 90),Z1813,Z1813⟩,⟨(R u113 Z2569 113),Z6608,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3397,Z7431,Z3397,Z3397⟩⟩,⟨⟨(R u68 Z1016 68),(R Z4793 u72 72),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2056 u38 38),Z5700,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R Z2776 u38 38),(R Z6941 u108 108),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3683,Z7715,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3741,Z7800,(R u65 Z25 65)⟩,⟨Z1083,(R (R (R Z4840 u38 38) u72 72) u102 102),Z1083,Z1083⟩,⟨(R Z2109 u33 33),(R (R Z5789 u38 38) u102 102),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨Z2860,Z7019,Z2860,Z2860⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4012 u72 72),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1298,Z5205,Z1298,Z1298⟩,⟨Z2250,Z6092,Z2250,Z2250⟩,⟨Z3068,(R Z7172 u118 118),Z3068,Z3068⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),Z4308,(R (R (R u76 Z614 76) u80 80) u108 108),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨Z1520,Z5326,Z1520,Z1520⟩,⟨Z2454,Z6336,Z2454,Z2454⟩,⟨(R u127 Z3248 127),(R (R Z7285 u108 108) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z878,Z4658,Z878,Z878⟩,⟨Z1885,(R Z5515 u90 90),Z1885,Z1885⟩,⟨Z2658,(R Z6668 u118 118),Z2658,Z2658⟩,⟨Z3495,Z7572,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3794,(R Z7832 u118 118),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1119,(R Z4887 u72 72),Z1119,Z1119⟩,⟨(R u34 Z2138 34),(R (R Z5806 u38 38) u102 102),(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨(R u49 Z2921 49),Z7046,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u24 Z369 24),Z4122,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1362,Z5237,Z1362,Z1362⟩,⟨Z2327,Z6147,Z2327,Z2327⟩,⟨Z3115,Z7193,Z3115,Z3115⟩⟩,⟨⟨Z671,(R Z4420 u90 90),Z671,Z671⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),Z5375,(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨(R u49 Z2522 49),Z6452,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3270 63),Z7340,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z941,Z4724,Z941,Z941⟩,⟨Z1989,(R Z5565 u90 90),Z1989,Z1989⟩,⟨Z2687,(R Z6704 u118 118),Z2687,Z2687⟩,⟨Z3575,Z7629,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3859,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1180 u88 88) u95 95),Z5087,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u34 Z2154 34),Z5838,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z2968,Z7096,Z2968,Z2968⟩⟩,⟨⟨Z459,Z4190,Z459,Z459⟩,⟨Z1403,(R (R Z5282 u38 38) u102 102),Z1403,Z1403⟩,⟨Z2355,Z6200,Z2355,Z2355⟩,⟨(R u127 Z3154 127),(R Z7225 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z717,Z4504,Z717,Z717⟩,⟨Z1771,Z5401,Z1771,Z1771⟩,⟨(R u113 Z2540 113),Z6572,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3322,(R Z7388 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u24 Z981 24),(R Z4780 u72 72),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2036,Z5665,Z2036,Z2036⟩,⟨(R u49 Z2707 49),Z6909,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3642,Z7677,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3885,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1259,Z5170,Z1259,Z1259⟩,⟨Z2193,Z5902,Z2193,Z2193⟩,⟨(R Z3015 u90 90),Z7144,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z512,Z4246,Z512,Z512⟩,⟨Z1478,Z5308,Z1478,Z1478⟩,⟨Z2393,Z6260,Z2393,Z2393⟩,⟨Z3201,Z7262,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4606 u38 38) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1818,(R (R Z5445 u38 38) u102 102),Z1818,Z1818⟩,⟨Z2594,Z6620,Z2594,Z2594⟩,⟨Z3418,(R Z7442 u118 118),Z3418,Z3418⟩⟩,⟨⟨Z1046,(R Z4797 u72 72),Z1046,Z1046⟩,⟨Z2073,(R (R Z5756 u38 38) u102 102),Z2073,Z2073⟩,⟨Z2806,Z6962,Z2806,Z2806⟩,⟨Z3689,(R Z7723 u108 108),Z3689,Z3689⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29391 ok29391)
