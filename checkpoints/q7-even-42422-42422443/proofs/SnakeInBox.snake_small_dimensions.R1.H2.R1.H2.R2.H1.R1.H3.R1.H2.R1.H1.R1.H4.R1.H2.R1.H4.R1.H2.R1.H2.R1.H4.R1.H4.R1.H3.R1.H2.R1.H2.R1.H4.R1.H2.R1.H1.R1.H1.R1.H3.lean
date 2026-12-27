import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s25400 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16107044931) (lf 57349) (lf 57349)) (node (lf 1035927981128999074) (lf 136353267253326) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 134704470319253) (lf 115461539381304) (lf 134704470319253) (lf 134704470319253)) (node (lf 8121147509) (lf 5369266232) (lf 8121147509) (lf 8121147509))) (node (node (lf 86321394720907) (lf 8265105194513416765456) (lf 86321394720907) (lf 86321394720907)) (node (lf 133602945163411) (lf 8855392024062220468288) (lf 133602945163411) (lf 133602945163411)) (node (lf 16980353237) (lf 1062972121699680338) (lf 16980353237) (lf 16980353237)) (lf 2023663)) (node (node (lf 14295474325) (lf 7896161310237346398232) (lf 14295474325) (lf 14295474325)) (node (lf 35738222026781) (lf 1004400582834143244) (lf 35738222026781) (lf 35738222026781)) (node (lf 16577781927) (lf 765693307493105684) (lf 16577781927) (lf 16577781927)) (lf 3178801)) (node (node (lf 86441664369572614215221262) (lf 95668786282536) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15839346828) (lf 90166933577764) (lf 15839346828) (lf 15839346828)) (node (lf 7584161873) (lf 945846088681275428) (lf 7584161873) (lf 7584161873)) (lf 3375457))) (node (node (node (lf 1409392645) (lf 1117015860944044099) (lf 1409392645) (lf 1409392645)) (node (lf 10994520702000933650442) (lf 136355548954736) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6510272537) (lf 945860937725395004) (lf 6510272537) (lf 6510272537)) (node (lf 8389615675) (lf 1098999263142838328) (lf 8389615675) (lf 8389615675))) (node (node (lf 11745239183) (lf 8043483061248158040088) (lf 11745239183) (lf 11745239183)) (node (lf 134152365310100) (lf 8855401038958056620110) (lf 134152365310100) (lf 134152365310100)) (node (lf 8657838161) (lf 6051198665889813790732) (lf 8657838161) (lf 8657838161)) (lf 8657838145)) (node (node (lf 1253401) (lf 9150593950447406153752) (lf 1253401) (lf 1253401)) (node (lf 1581247) (lf 1099000914021089292) (lf 1581247) (lf 1581247)) (node (lf 8255266859) (lf 81370840432660) (lf 8255266859) (lf 8255266859)) (lf 3309881)) (node (node (lf 2214830097) (lf 9150368779262130241576) (lf 2214830097) (lf 2214830097)) (node (lf 1513271052884099088) (lf 91265841004582) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16443662515) (lf 846767996390572070) (lf 16443662515) (lf 16443662515)) (lf 3178861))) (node (node (node (lf 1253509) (lf 8855193839290336739344) (lf 1253509) (lf 1253509)) (node (lf 96218744414351) (lf 8855419035764380090414) (lf 96218744414351) (lf 96218744414351)) (node (lf 104576584825608357357895706) (lf 120952655151172) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68726792364093) (lf 129749620490308) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5570453523) (lf 105563317338136) (lf 5570453523) (lf 5570453523)) (node (lf 35737953558553) (lf 9150566961834990714964) (lf 35737953558553) (lf 35737953558553)) (node (lf 1892581) (lf 747674510937079820) (lf 1892581) (lf 1892581)) (lf 3285391)) (node (node (lf 14698127515) (lf 119857237147676) (lf 14698127515) (lf 14698127515)) (node (lf 680003) (lf 122605479264276) (lf 680003) (lf 680003)) (node (lf 1639378441600868458) (lf 7748398213060121411620) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3162443)) (node (node (lf 12953329809) (lf 9150666016837537234984) (lf 12953329809) (lf 12953329809)) (node (lf 133604958691475) (lf 105014769516586) (lf 133604958691475) (lf 133604958691475)) (node (lf 136905641320661) (lf 93463052222506) (lf 136905641320661) (lf 136905641320661)) (lf 3219847))) (node (node (node (lf 11476770955) (lf 8264925050528321617936) (lf 11476770955) (lf 11476770955)) (node (lf 7583834129) (lf 8855392018564662329398) (lf 7583834129) (lf 7583834129)) (node (lf 68725987057693) (lf 122609103339594) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513900345131196) (lf 1062970465587101788) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10182981046451145187346) (lf 8043600154838469885976) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 67624059232299) (lf 8855446081551400173658) (lf 67624059232299) (lf 67624059232299)) (node (lf 7315693637) (lf 1062926485121990668) (lf 7315693637) (lf 7315693637)) (lf 3359007)) (node (node (lf 85837127663781805736230924) (lf 9150512887853136592924) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 99740291233317385788735498) (lf 122606552809508) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194319) (lf 846766896878944292) (lf 16175194319) (lf 16175194319)) (lf 3227987)) (node (node (lf 10773348921001831055364) (lf 116560715481146) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 51132995624981) (lf 122607492431922) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147447) (lf 1062947375842525234) (lf 8121147447) (lf 8121147447)) (lf 927831143637172248)))) (node (node (node (node (lf 90119) (lf 927847087293972544) (lf 90119) (lf 90119)) (node (lf 31338833174565) (lf 131955623329876) (lf 31338833174565) (lf 31338833174565)) (node (lf 134154714497172) (lf 12818645048) (lf 134154714497172) (lf 134154714497172)) (node (lf 66528306077753) (lf 129749620391992) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9731940485) (lf 8855419019271705673744) (lf 9731940485) (lf 9731940485)) (node (lf 12685041813) (lf 8855419045659984740416) (lf 12685041813) (lf 12685041813)) (node (lf 9298167940976811344028) (lf 122610311299164) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 1958079)) (node (node (lf 1677910035) (lf 9150539907251877609496) (lf 1677910035) (lf 1677910035)) (node (lf 12953559227) (lf 105012756250636) (lf 12953559227) (lf 12953559227)) (node (lf 66528037642341) (lf 909808493555810324) (lf 66528037642341) (lf 66528037642341)) (lf 3162419)) (node (node (lf 1564833) (lf 113260972589096) (lf 1564833) (lf 1564833)) (node (lf 44535523139599) (lf 1098983323445657636) (lf 44535523139599) (lf 44535523139599)) (node (lf 140753663541484) (lf 765703200681836582) (lf 140753663541484) (lf 140753663541484)) (lf 3539297))) (node (node (node (lf 4630683653) (lf 6420151563962208682000) (lf 4630683653) (lf 4630683653)) (node (lf 129205167055019) (lf 7822239238048180518958) (lf 129205167055019) (lf 129205167055019)) (node (lf 8120868889) (lf 122608163815484) (lf 8120868889) (lf 8120868889)) (node (lf 16980598971) (lf 103359462277180) (lf 16980598971) (lf 16980598971))) (node (node (lf 13892968591) (lf 9297861658262689251352) (lf 13892968591) (lf 13892968591)) (node (lf 31339772698647) (lf 8855419053356566134862) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709958095008) (lf 8707529812508821061644) (lf 123709958095008) (lf 123709958095008)) (lf 17249050817)) (node (node (lf 3825410069) (lf 9298275989428408090648) (lf 3825410069) (lf 3825410069)) (node (lf 1581121) (lf 1004393986301149204) (lf 1581121) (lf 1581121)) (node (lf 15906726091) (lf 1098959680724336660) (lf 15906726091) (lf 15906726091)) (lf 3375425)) (node (node (lf 4362346521) (lf 8265006128515753967656) (lf 4362346521) (lf 4362346521)) (node (lf 50033618231379) (lf 1004418176765280294) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315699) (lf 1062940778772856870) (lf 16846315699) (lf 16846315699)) (lf 3309933))) (node (node (node (lf 1384593) (lf 102264245534736) (lf 1384593) (lf 1384593)) (node (lf 1071961176664260750) (lf 9298239972726016966702) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9224371956933029675162) (lf 6980100164) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852565098911132447113276) (lf 1098993765584617540) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14161191059) (lf 119856968712216) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136281) (lf 9298167936022699835476) (lf 66524279136281) (lf 66524279136281)) (node (lf 1925351) (lf 765688907835981836) (lf 1925351) (lf 1925351)) (lf 3178765)) (node (node (lf 14698111115) (lf 138548935098396) (lf 14698111115) (lf 14698111115)) (node (lf 11953940565910645915652) (lf 81370840555540) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16980484331) (lf 801730897383931940) (lf 16980484331) (lf 16980484331)) (lf 3293515)) (node (node (lf 303139) (lf 116559910174766) (lf 303139) (lf 303139)) (node (lf 1089990970954121427) (lf 945860936517435434) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 139104933028069) (lf 93463857627178) (lf 139104933028069) (lf 139104933028069)) (lf 3539325))) (node (node (node (lf 11476885643) (lf 7896071233846752313360) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 9150593966940080570422) (lf 1466419) (lf 1466419)) (node (lf 123709890978005) (lf 122609640030288) (lf 123709890978005) (lf 123709890978005)) (lf 1056863)) (node (node (lf 86321931657363) (lf 8043618169236979400728) (lf 86321931657363) (lf 86321931657363)) (node (lf 94905178124558541550665754) (lf 9150666047623862812768) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6778560549) (lf 738671706507608084) (lf 6778560549) (lf 6778560549)) (lf 3195173)) (node (node (lf 121506572181645) (lf 9150539909450900865052) (lf 121506572181645) (lf 121506572181645)) (node (lf 15772377291) (lf 122606552907812) (lf 15772377291) (lf 15772377291)) (node (lf 16040911055) (lf 90165322743844) (lf 16040911055) (lf 16040911055)) (lf 3211609)) (node (node (lf 1026913085091496068) (lf 138550948364346) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 6241820741) (lf 122607492726834) (lf 6241820741) (lf 6241820741)) (node (lf 16712130803) (lf 909824988243640370) (lf 16712130803) (lf 16712130803)) (lf 927831143905607708)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080977171206242382) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999399) (lf 131955757547606) (lf 57728185999399) (lf 57728185999399)) (node (lf 16577650899) (lf 129749620613176) (lf 16577650899) (lf 16577650899)) (node (lf 8121032761) (lf 120952453726264) (lf 8121032761) (lf 8121032761))) (node (node (lf 1171471) (lf 9298167898639304491024) (lf 1171471) (lf 1171471)) (node (lf 16443138197) (lf 7896161339924160348238) (lf 16443138197) (lf 16443138197)) (node (lf 778327) (lf 129749620686943) (lf 778327) (lf 778327)) (lf 8658067569)) (node (node (lf 5838921751) (lf 8855401009271242670104) (lf 5838921751) (lf 5838921751)) (node (lf 12953559197) (lf 945860934504169484) (lf 12953559197) (lf 12953559197)) (node (lf 13282160193960349040680) (lf 1062930883168108564) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3309875)) (node (node (lf 1564827) (lf 131952670539816) (lf 1564827) (lf 1564827)) (node (lf 13893197967) (lf 860285396503117862) (lf 13893197967) (lf 13893197967)) (node (lf 8255348851) (lf 846767993437749286) (lf 8255348851) (lf 8255348851)) (lf 3309923))) (node (node (node (lf 1351813) (lf 8855121781696298680336) (lf 1351813) (lf 1351813)) (node (lf 1053944579064422562) (lf 7896071250339426730030) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1549304248956272664) (lf 1099000917242314812) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16846250171) (lf 1062952873401057340) (lf 16846250171) (lf 16846250171))) (node (node (lf 5436088337) (lf 7084306412609045069848) (lf 5436088337) (lf 5436088337)) (node (lf 93696104730989123407757334) (lf 9298167932724164952142) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 843877) (lf 7453223273088327909388) (lf 843877) (lf 843877)) (lf 17248952545)) (node (node (lf 87971199107220) (lf 8855193845887406506012) (lf 87971199107220) (lf 87971199107220)) (node (lf 141300197728417) (lf 105013293023252) (lf 141300197728417) (lf 141300197728417)) (node (lf 15772246187) (lf 747687703466000420) (lf 15772246187) (lf 15772246187)) (lf 3522881)) (node (node (lf 6510092321) (lf 8265096200508301541416) (lf 6510092321) (lf 6510092321)) (node (lf 102158438002440724053245970) (lf 1062954526560845862) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528306159701) (lf 1098969576328790054) (lf 66528306159701) (lf 66528306159701)) (lf 3178869))) (node (node (node (lf 1006739467) (lf 117657408552976) (lf 1006739467) (lf 1006739467)) (node (lf 3154452497) (lf 9150422830154240180278) (lf 3154452497) (lf 3154452497)) (node (lf 53332555817045) (lf 129757338239044) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304224719085) (lf 134148204068932) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14161436819) (lf 138548666662936) (lf 14161436819) (lf 14161436819)) (node (lf 66524279021593) (lf 8855419057754612645974) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990819) (lf 990868890009927692) (lf 1990819) (lf 1990819)) (lf 3178773)) (node (node (lf 33537319477269) (lf 7822239228152575868956) (lf 33537319477269) (lf 33537319477269)) (node (lf 1892567) (lf 1099000914557960212) (lf 1892567) (lf 1892567)) (node (lf 1135039063399416036) (lf 90164517339172) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3490127)) (node (node (lf 1351843) (lf 138550143057966) (lf 1351843) (lf 1351843)) (node (lf 1089990970954113170) (lf 122606955855914) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16712114389) (lf 1062942977796210730) (lf 16712114389) (lf 16712114389)) (lf 3473791))) (node (node (node (lf 1155085) (lf 8043708236831480463376) (lf 1155085) (lf 1155085)) (node (lf 11289920813158002606098) (lf 8043744288718243676218) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 14832853205) (lf 14966128720) (lf 14832853205) (lf 14832853205)) (lf 2105591)) (node (node (lf 14295408787) (lf 8855301930079440338968) (lf 14295408787) (lf 14295408787)) (node (lf 138001394393259) (lf 12818645087) (lf 138001394393259) (lf 138001394393259)) (node (lf 134156258156708) (lf 747678905762365460) (lf 134156258156708) (lf 134156258156708)) (lf 3326245)) (node (node (lf 8117288054694580748428) (lf 8855401011470265925660) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 129206509461643) (lf 90166329475108) (lf 129206509461643) (lf 129206509461643)) (node (lf 1974385) (lf 1098968476817063972) (lf 1974385) (lf 1974385)) (lf 3391835)) (node (node (lf 88859811120685952419553314) (lf 119859653066816) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 5704818709) (lf 103360468844600) (lf 5704818709) (lf 5704818709)) (node (lf 16577880279) (lf 1062947375842918450) (lf 16577880279) (lf 16577880279)) (lf 11677319203)))) (node (node (node (node (lf 1204363) (lf 1080980469741125716) (lf 1204363) (lf 1204363)) (node (lf 7046897705) (lf 138553095848026) (lf 7046897705) (lf 7046897705)) (node (lf 6510272597) (lf 105015977476156) (lf 6510272597) (lf 6510272597)) (node (lf 16712122612) (lf 990907372917112888) (lf 16712122612) (lf 16712122612))) (node (node (lf 5301723147) (lf 7084252369413516525592) (lf 5301723147) (lf 5301723147)) (node (lf 16443023509) (lf 9150539936938691559502) (lf 16443023509) (lf 16443023509)) (node (lf 1827031) (lf 134148204068959) (lf 1827031) (lf 1827031)) (lf 8658034785)) (node (node (lf 12282159251) (lf 8855419023669752184856) (lf 12282159251) (lf 12282159251)) (node (lf 532543) (lf 122604942589964) (lf 532543) (lf 532543)) (node (lf 7449976939) (lf 945837291111743508) (lf 7449976939) (lf 7449976939)) (lf 3522871)) (node (node (lf 1826959) (lf 7084333443002902364200) (lf 1826959) (lf 1826959)) (node (lf 62127843434513) (lf 91265840906278) (lf 62127843434513) (lf 62127843434513)) (node (lf 7718199347) (lf 91266444886054) (lf 7718199347) (lf 7718199347)) (lf 3228009))) (node (node (node (lf 2617368583) (lf 8855139796094808195088) (lf 2617368583) (lf 2617368583)) (node (lf 1433647) (lf 8855392014166615818286) (lf 1433647) (lf 1433647)) (node (lf 67626206978123) (lf 6375997508) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727732084845) (lf 111057654333508) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1204243) (lf 9150341748868272947224) (lf 1204243) (lf 1204243)) (node (lf 1107989974220161174) (lf 8855401042256591503444) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 942183) (lf 738667311682322444) (lf 942183) (lf 942183)) (lf 3162371)) (node (node (lf 6107144219) (lf 105563585773596) (lf 6107144219) (lf 6107144219)) (node (lf 1153027620231151776) (lf 81370236354580) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 68727060930661) (lf 765702100364902436) (lf 68727060930661) (lf 68727060930661)) (lf 3227973)) (node (node (lf 15100813469) (lf 8855401018067335692328) (lf 15100813469) (lf 15100813469)) (node (lf 133605092925651) (lf 105014769418282) (lf 133605092925651) (lf 133605092925651)) (node (lf 13724918087124272316500) (lf 9003001991155533185062) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3309941))) (node (node (node (lf 2885804043) (lf 136349106503696) (lf 2885804043) (lf 2885804043)) (node (lf 7583686673) (lf 8265006136212335362102) (lf 7583686673) (lf 7583686673)) (node (lf 51133398294557) (lf 111057050402890) (lf 51133398294557) (lf 51133398294557)) (node (lf 139104664527037) (lf 1099008059235991632) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 15944596496389) (lf 8855220865286147522584) (lf 15944596496389) (lf 15944596496389)) (node (lf 33539064487979) (lf 9150593984532266614870) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852597349) (lf 1062926485121695756) (lf 7852597349) (lf 7852597349)) (lf 3375389)) (node (node (lf 51131384569869) (lf 8855301932278463594524) (lf 51131384569869) (lf 51131384569869)) (node (lf 12175328519692063694914) (lf 1004396186398179364) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449927727) (lf 990882084149461028) (lf 7449927727) (lf 7449927727)) (lf 3244369)) (node (node (lf 1351717) (lf 123157516910646) (lf 1351717) (lf 1351717)) (node (lf 7852433491) (lf 1099000916034355242) (lf 7852433491) (lf 7852433491)) (node (lf 16443547861) (lf 9003074050948594499626) (lf 16443547861) (lf 16443547861)) (lf 927831143100301328))) (node (node (node (lf 1206973497100812292) (lf 8855391997673941401616) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 16308953267) (lf 9298276008120105762874) (lf 16308953267) (lf 16308953267)) (node (lf 139103322218709) (lf 134155384815696) (lf 139103322218709) (lf 139103322218709)) (lf 2056439)) (node (node (lf 117108257235077) (lf 8043708241229526974488) (lf 117108257235077) (lf 117108257235077)) (node (lf 9224227824150620029082) (lf 1004392886252634124) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047274535) (lf 8707610881700160389140) (lf 7047274535) (lf 7047274535)) (lf 3244331)) (node (node (lf 778273) (lf 8855446047466539712540) (lf 778273) (lf 778273)) (node (lf 15906463885) (lf 990896932388569124) (lf 15906463885) (lf 15906463885)) (node (lf 62129722695761) (lf 90166933454884) (lf 62129722695761) (lf 62129722695761)) (lf 3178845)) (node (node (lf 127005338443943) (lf 138551351017536) (lf 127005338443943) (lf 127005338443943)) (node (lf 64327672045589) (lf 6375899192) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577650871) (lf 103361072824376) (lf 16577650871) (lf 16577650871)) (lf 14227767363))))) (node (node (node (node (node (lf 90117) (lf 16643981347) (lf 90117) (lf 90117)) (node (lf 1035927981531652258) (lf 117661971955796) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 134705007206549) (lf 122609640030264) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121147497) (lf 115454224400440) (lf 8121147497) (lf 8121147497))) (node (node (lf 9731940491) (lf 8855401004873196158992) (lf 9731940491) (lf 9731940491)) (node (lf 133603213598867) (lf 8043744292016778559552) (lf 133603213598867) (lf 133603213598867)) (node (lf 14832803997) (lf 1098993770618060882) (lf 14832803997) (lf 14832803997)) (lf 2023647)) (node (node (lf 14295408773) (lf 8043735262827291246616) (lf 14295408773) (lf 14295408773)) (node (lf 68723839311931) (lf 105012756152332) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892519) (lf 8707628896098669903892) (lf 1892519) (lf 1892519)) (lf 3211569)) (node (node (lf 1319067) (lf 100066832859176) (lf 1319067) (lf 1319067)) (node (lf 15839494284) (lf 122606553202724) (lf 15839494284) (lf 15839494284)) (node (lf 140753663541484) (lf 990882084955062308) (lf 140753663541484) (lf 140753663541484)) (lf 3408225))) (node (node (node (lf 2483134469) (lf 1117024657037197347) (lf 2483134469) (lf 2483134469)) (node (lf 10994736874783047434250) (lf 138554572243056) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8120885273) (lf 1004418178241675324) (lf 8120885273) (lf 8120885273)) (node (lf 16980599027) (lf 129749620686904) (lf 16980599027) (lf 16980599027))) (node (node (lf 13892722831) (lf 8264843990133075312664) (lf 13892722831) (lf 13892722831)) (node (lf 134153036398740) (lf 9150548944137946316878) (lf 134153036398740) (lf 134153036398740)) (node (lf 106390194929471084095471648) (lf 6124985642184786214924) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 17249050873)) (node (node (lf 1677910037) (lf 9298167903037351002136) (lf 1677910037) (lf 1677910037)) (node (lf 1564859) (lf 860277698713649172) (lf 1564859) (lf 1564859)) (node (lf 7181262891) (lf 1062930883168305172) (lf 7181262891) (lf 7181262891)) (lf 3359035)) (node (node (lf 4362346525) (lf 7084369471799921393704) (lf 4362346525) (lf 4362346525)) (node (lf 12396716473473078771728) (lf 122606687125542) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16577880275) (lf 909818389160558630) (lf 16577880275) (lf 16577880275)) (lf 3195245))) (node (node (node (lf 1384581) (lf 9150341744470226436112) (lf 1384581) (lf 1384581)) (node (lf 131403384971431) (lf 8855446057362144362542) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510733439179) (lf 122610311200836) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658419772) (lf 134148203872324) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10134659219) (lf 113259898847256) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023607) (lf 9298140914424935563348) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925349) (lf 8707610877302113878028) (lf 1925349) (lf 1925349)) (lf 3293443)) (node (node (lf 12550627475) (lf 123155772080156) (lf 12550627475) (lf 12550627475)) (node (lf 1459221260487139394) (lf 1004418175557320724) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1639378441399517284) (lf 8117333094534983532580) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3195211)) (node (node (lf 15100813457) (lf 100067235512366) (lf 15100813457) (lf 15100813457)) (node (lf 133605361377491) (lf 122606955561002) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712114419) (lf 93465468141610) (lf 16712114419) (lf 16712114419)) (lf 3391869))) (node (node (node (lf 13624254603) (lf 8855220860888101011472) (lf 13624254603) (lf 13624254603)) (node (lf 1369155863667130408) (lf 9150539923744552026166) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 68725718556701) (lf 1098989367538212938) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872513900345000124) (lf 1098999263142936668) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10182981044251920580612) (lf 8264961083723387158552) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 32439015923739) (lf 9150593986731289870426) (lf 32439015923739) (lf 32439015923739)) (node (lf 7315693605) (lf 1098955282677825548) (lf 7315693605) (lf 7315693605)) (lf 3490079)) (node (node (lf 86322065875085) (lf 8043735265026314502172) (lf 86322065875085) (lf 86322065875085)) (node (lf 14698537163) (lf 860290893927120932) (lf 14698537163) (lf 14698537163)) (node (lf 16175194287) (lf 8707709969688055742500) (lf 16175194287) (lf 16175194287)) (lf 3277139)) (node (node (lf 1315106069256880132) (lf 123157785346106) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 64327135158341) (lf 122607492530226) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986896951) (lf 846774593460338738) (lf 7986896951) (lf 7986896951)) (lf 1008895936929988632)))) (node (node (node (node (lf 155655) (lf 954876381639639118) (lf 155655) (lf 155655)) (node (lf 57727112241189) (lf 136353669906516) (lf 57727112241189) (lf 57727112241189)) (node (lf 1098999269653364884) (lf 6980100152) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8121131065) (lf 134148203774008) (lf 8121131065) (lf 8121131065))) (node (node (lf 10537279629) (lf 9298140877041540218896) (lf 10537279629) (lf 10537279629)) (node (lf 16443220147) (lf 8855446067257749012544) (lf 16443220147) (lf 16443220147)) (node (lf 1826911) (lf 1062972122370768988) (lf 1826911) (lf 1826911)) (lf 9445859000902036996286)) (node (node (lf 1677910023) (lf 9298113859841822457880) (lf 1677910023) (lf 1677910023)) (node (lf 12685107357) (lf 76972189843468) (lf 12685107357) (lf 12685107357)) (node (lf 66528037642281) (lf 81369229623316) (lf 66528037642281) (lf 66528037642281)) (lf 3195187)) (node (node (lf 1826977) (lf 116559507521576) (lf 1826977) (lf 1826977)) (node (lf 100949364644900102929465358) (lf 1098968476817285156) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17181843694) (lf 765703203097755686) (lf 17181843694) (lf 17181843694)) (lf 3162467))) (node (node (node (lf 4630814725) (lf 7084234350616960499728) (lf 4630814725) (lf 4630814725)) (node (lf 129204361715851) (lf 9150404811357684154414) (lf 129204361715851) (lf 129204361715851)) (node (lf 8120967193) (lf 1062954528037240892) (lf 8120967193) (lf 8120967193)) (node (lf 16846315739) (lf 103361072889916) (lf 16846315739) (lf 16846315739))) (node (node (lf 1187857) (lf 92369177608216) (lf 1187857) (lf 1187857)) (node (lf 65424767508519) (lf 9150566958536455831630) (lf 65424767508519) (lf 65424767508519)) (node (lf 1153045214564941984) (lf 6125057699778824273932) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 17249018097)) (node (node (lf 3825475609) (lf 92369446043676) (lf 3825475609) (lf 3825475609)) (node (lf 4362575929) (lf 860280997248581652) (lf 4362575929) (lf 4362575929)) (node (lf 15906726059) (lf 6272640672762163413028) (lf 15906726059) (lf 15906726059)) (lf 3408193)) (node (node (lf 6509830169) (lf 8855301938875533361192) (lf 6509830169) (lf 6509830169)) (node (lf 63228026216531) (lf 1004423674323501094) (lf 63228026216531) (lf 63228026216531)) (node (lf 16309182643) (lf 1098969576328691750) (lf 16309182643) (lf 16309182643)) (lf 3342701))) (node (node (node (lf 1384601) (lf 105562780467216) (lf 1384601) (lf 1384601)) (node (lf 1071961176664227982) (lf 7084387493895012302902) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9224371956933029609626) (lf 14966128708) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792886373586534460) (lf 120953259130948) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14161207443) (lf 123155503644696) (lf 14161207443) (lf 14161207443)) (node (lf 35737953443865) (lf 9150666041026793046100) (lf 35737953443865) (lf 35737953443865)) (node (lf 1990887) (lf 765688909446594572) (lf 1990887) (lf 1990887)) (lf 3244301)) (node (node (lf 14698373275) (lf 7084333436405832597532) (lf 14698373275) (lf 14698373275)) (node (lf 11953940565910645915652) (lf 122605479460884) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175177957) (lf 801730898994544676) (lf 16175177957) (lf 16175177957)) (lf 3359055)) (node (node (lf 319523) (lf 123156980039726) (lf 319523) (lf 319523)) (node (lf 981902380739747986) (lf 1004418177033715754) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16980582645) (lf 93465468239914) (lf 16980582645) (lf 16980582645)) (lf 3359103))) (node (node (node (lf 13624369291) (lf 8265006115321614434320) (lf 13624369291) (lf 13624369291)) (node (lf 63225878470707) (lf 9150666024534118629430) (lf 63225878470707) (lf 63225878470707)) (node (lf 15101305051) (lf 120952655151184) (lf 15101305051) (lf 15101305051)) (lf 1007711)) (node (node (lf 10268876947) (lf 7822284261949826400280) (lf 10268876947) (lf 10268876947)) (node (lf 94905178124558541550600218) (lf 9298240000213807661152) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16443613413) (lf 7453223277486374420500) (lf 16443613413) (lf 16443613413)) (lf 3227941)) (node (node (lf 121508719730837) (lf 9298113862040845713436) (lf 121508719730837) (lf 121508719730837)) (node (lf 14698504331) (lf 909832139095752740) (lf 14698504331) (lf 14698504331)) (node (lf 16040911023) (lf 990882084149559332) (lf 16040911023) (lf 16040911023)) (lf 3227993)) (node (node (lf 1368103) (lf 113262583201856) (lf 1368103) (lf 1368103)) (node (lf 7852499029) (lf 1098976173398679602) (lf 7852499029) (lf 7852499029)) (node (lf 16712130791) (lf 97863514849330) (lf 16712130791) (lf 16712130791)) (lf 11275624488)))) (node (node (node (node (lf 1138821) (lf 1135020366734786638) (lf 1138821) (lf 1138821)) (node (lf 3825541157) (lf 136353804124246) (lf 3825541157) (lf 3825541157)) (node (lf 14430134423) (lf 129757338239032) (lf 14430134423) (lf 14430134423)) (node (lf 140754200477940) (lf 6979977272) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1140973575) (lf 9150666003643397701648) (lf 1140973575) (lf 1140973575)) (node (lf 12684927125) (lf 8043735292514105196622) (lf 12684927125) (lf 12684927125)) (node (lf 778319) (lf 129757338239080) (lf 778319) (lf 778319)) (lf 8658067553)) (node (node (lf 10268893331) (lf 9150548914451132366872) (lf 10268893331) (lf 10268893331)) (node (lf 16980123837) (lf 1004418175020449804) (lf 16980123837) (lf 16980123837)) (node (lf 13282196222757368004648) (lf 1098959680723943444) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3326259)) (node (node (lf 1826971) (lf 136350717116456) (lf 1826971) (lf 1826971)) (node (lf 1071978770998050958) (lf 1004400584578973734) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7852679251) (lf 91264028966950) (lf 7852679251) (lf 7852679251)) (lf 3342691))) (node (node (node (lf 10000375941) (lf 9150269686876188377104) (lf 10000375941) (lf 10000375941)) (node (lf 1053937981793255562) (lf 8265006131814288850990) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1549304248956256280) (lf 111057050353732) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 16846119099) (lf 1098981670956892220) (lf 16846119099) (lf 16846119099))) (node (node (lf 9731956877) (lf 7895963151853741735960) (lf 9731956877) (lf 9731956877)) (node (lf 135801968418983) (lf 9150666037728258162766) (lf 135801968418983) (lf 135801968418983)) (node (lf 876645) (lf 738667310071709708) (lf 876645) (lf 876645)) (lf 17248952513)) (node (node (lf 1269787) (lf 95667980976156) (lf 1269787) (lf 1269787)) (node (lf 106115624304800) (lf 122605479067668) (lf 106115624304800) (lf 106115624304800)) (node (lf 9224444023324234301610) (lf 8117315080136474017828) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3547567)) (node (node (lf 10805813401) (lf 8855392010868080934952) (lf 10805813401) (lf 10805813401)) (node (lf 102158438020455122562727954) (lf 1062972118746890278) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727329415253) (lf 8707809049979369701414) (lf 68727329415253) (lf 68727329415253)) (lf 3195253))) (node (node (node (lf 1812045835) (lf 119856431841296) (lf 1812045835) (lf 1812045835)) (node (lf 7583686697) (lf 9297996782744185028662) (lf 7583686697) (lf 7583686697)) (node (lf 68725987057755) (lf 134153237332036) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224719069) (lf 1062960569982255178) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 7748434236364146507923) (lf 7084333434206809341976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11511056563710617518104) (lf 9150566962934502342742) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1089999768121016482) (lf 76972793724940) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3277077)) (node (node (lf 33537050976269) (lf 8855256896282189807644) (lf 33537050976269) (lf 33537050976269)) (node (lf 15436792014) (lf 860278799299035172) (lf 15436792014) (lf 15436792014)) (node (lf 1957999) (lf 909817289648832548) (lf 1957999) (lf 1957999)) (lf 3539279)) (node (node (lf 1368227) (lf 105565330604086) (lf 1368227) (lf 1368227)) (node (lf 1744981) (lf 1062954526829281322) (lf 1744981) (lf 1744981)) (node (lf 139104664461525) (lf 1098971775352045610) (lf 139104664461525) (lf 139104664461525)) (lf 3506559))) (node (node (node (lf 15944059559947) (lf 9150512881256066826256) (lf 15944059559947) (lf 15944059559947)) (node (lf 11289920815357025861650) (lf 9150566947541339553850) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16980353243) (lf 129749620613200) (lf 16980353243) (lf 16980353243)) (lf 2105583)) (node (node (lf 86321931657349) (lf 9150449835259330035736) (lf 86321931657349) (lf 86321931657349)) (node (lf 138001260109995) (lf 860268902083624972) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892455) (lf 7453232284685629177876) (lf 1892455) (lf 1892455)) (lf 3162407)) (node (node (lf 8117414157133615939732) (lf 8265123215508996046876) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1053962173398212746) (lf 122606553006116) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 62129856946281) (lf 909817291662245924) (lf 62129856946281) (lf 62129856946281)) (lf 3440987)) (node (node (lf 88859811084653856798556166) (lf 123158187999296) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7852433429) (lf 122608163455032) (lf 7852433429) (lf 7852433429)) (node (lf 16577880247) (lf 1098976173398753330) (lf 16577880247) (lf 16577880247)) (lf 11677491246)))) (node (node (node (node (lf 1335443) (lf 981902377450422358) (lf 1335443) (lf 1335443)) (node (lf 11342766245) (lf 131956428636256) (lf 11342766245) (lf 11342766245)) (node (lf 8120885333) (lf 122608163520572) (lf 8120885333) (lf 8120885333)) (node (lf 17181909238) (lf 115455700910136) (lf 17181909238) (lf 17181909238))) (node (node (lf 5301723143) (lf 7600761203478323494936) (lf 5301723143) (lf 5301723143)) (node (lf 103366039732372) (lf 9298113889528636407886) (lf 103366039732372) (lf 103366039732372)) (node (lf 1827023) (lf 134155384815720) (lf 1827023) (lf 1827023)) (lf 8658034753)) (node (node (lf 14429642899) (lf 9150566928849641881624) (lf 14429642899) (lf 14429642899)) (node (lf 516155) (lf 1062954524816015372) (lf 516155) (lf 516155)) (node (lf 8255283307) (lf 81370840334356) (lf 8255283307) (lf 8255283307)) (lf 3178809)) (node (node (lf 8191210140627507527822) (lf 7895990182247599030312) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 62128917192721) (lf 122606687027238) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577896691) (lf 1062940778772758566) (lf 16577896691) (lf 16577896691)) (lf 3260777))) (node (node (node (lf 11342585989) (lf 92368640737296) (lf 11342585989) (lf 11342585989)) (node (lf 3154468903) (lf 8265105211006091182126) (lf 3154468903) (lf 3154468903)) (node (lf 51133398212635) (lf 14965932100) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727329366109) (lf 115454224498756) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1543675923) (lf 95667712540696) (lf 1543675923) (lf 1543675923)) (node (lf 1107989974220062870) (lf 9150548947436481200212) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 942187) (lf 8707601870102859120652) (lf 942187) (lf 942187)) (lf 3219847)) (node (node (lf 10537361555) (lf 113260167282716) (lf 10537361555) (lf 10537361555)) (node (lf 140750441922720) (lf 122605479165972) (lf 140750441922720) (lf 140750441922720)) (node (lf 13429788193594314408036) (lf 765702101170208804) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3260741)) (node (node (lf 10805780625) (lf 9150548923247225389096) (lf 10805780625) (lf 10805780625)) (node (lf 118211795902611) (lf 860290894329774122) (lf 118211795902611) (lf 118211795902611)) (node (lf 13724936101522781798484) (lf 1062940778773151782) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3252619))) (node (node (node (lf 5033517067) (lf 138548129792016) (lf 5033517067) (lf 5033517067)) (node (lf 4362412049) (lf 8855301946572114755638) (lf 4362412049) (lf 4362412049)) (node (lf 68725718605853) (lf 122609103142986) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104664395965) (lf 9003002015344788996178) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 46731190542357) (lf 9150368770466037219352) (lf 46731190542357) (lf 46731190542357)) (node (lf 33539064487963) (lf 9298167937122211463254) (lf 33539064487963) (lf 33539064487963)) (node (lf 7047258181) (lf 76972793921548) (lf 7047258181) (lf 7047258181)) (lf 3391773)) (node (node (lf 85837127663781805736280084) (lf 7822347314543632957468) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12175256455500754599946) (lf 860285396368900132) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449731119) (lf 90166933258276) (lf 7449731119) (lf 7449731119)) (lf 3260753)) (node (node (lf 1315073083908046852) (lf 131953610063926) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 5704933397) (lf 105015306289202) (lf 5704933397) (lf 5704933397)) (node (lf 9298276040563618513108) (lf 97861098733618) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 1008895936393117712))) (node (node (node (lf 1206980094371930122) (lf 9150539902853831098384) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 12550824083) (lf 7896134310629814681664) (lf 12550824083) (lf 12550824083)) (node (lf 123709890928797) (lf 1004423677276291154) (lf 123709890928797) (lf 123709890928797)) (lf 2056431)) (node (node (lf 14295441557) (lf 8265069170114444247064) (lf 14295441557) (lf 14295441557)) (node (lf 9224227824150619963546) (lf 860278797688422412) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1958119) (lf 9002758786880050085908) (lf 1958119) (lf 1958119)) (lf 3260715)) (node (node (lf 221207) (lf 9150593952646429409308) (lf 221207) (lf 221207)) (node (lf 15906611341) (lf 1004423674189283364) (lf 15906611341) (lf 15906611341)) (node (lf 7584194665) (lf 1062939679261327396) (lf 7584194665) (lf 7584194665)) (lf 3244381)) (node (node (lf 127005875314855) (lf 119860592590926) (lf 127005875314855) (lf 127005875314855)) (node (lf 64327135043605) (lf 14965833784) (lf 64327135043605) (lf 64327135043605)) (node (lf 9150697582724241866934) (lf 1062952873400696888) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 15033720928))))) (node (node (node (node (node (lf 155653) (lf 16644333688) (lf 155653) (lf 155653)) (node (lf 1384489) (lf 119860995244116) (lf 1384489) (lf 1384489)) (node (lf 134155184283858) (lf 122610311200824) (lf 134155184283858) (lf 134155184283858)) (node (lf 8121147449) (lf 120952453627960) (lf 8121147449) (lf 8121147449))) (node (node (lf 10537246859) (lf 9150548910053085855760) (lf 10537246859) (lf 10537246859)) (node (lf 8929061901273685835922) (lf 8265105220901695832128) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 139103053717661) (lf 1098993765584724050) (lf 139103053717661) (lf 139103053717661)) (lf 2023615)) (node (node (lf 7822122132367603810436) (lf 8265096191712208519192) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 68723570860061) (lf 122604942196748) (lf 68723570860061) (lf 68723570860061)) (node (lf 66528037642343) (lf 801722104512135188) (lf 66528037642343) (lf 66528037642343)) (lf 3244337)) (node (node (lf 1319063) (lf 102265856147496) (lf 1319063) (lf 1319063)) (node (lf 1695823) (lf 1062954526426628132) (lf 1695823) (lf 1695823)) (node (lf 140753663541484) (lf 1062939679261524004) (lf 140753663541484) (lf 140753663541484)) (lf 3473761))) (node (node (node (lf 4630618117) (lf 1135043453861691459) (lf 4630618117) (lf 4630618117)) (node (lf 10994736881380117200906) (lf 138555109113976) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8120967253) (lf 1004423675799896124) (lf 8120967253) (lf 8120967253)) (node (lf 16980599019) (lf 134148204068920) (lf 16980599019) (lf 16980599019))) (node (node (lf 11745222795) (lf 8855139800492854706200) (lf 11745222795) (lf 11745222795)) (node (lf 1499191) (lf 9298122896727891165262) (lf 1499191) (lf 1499191)) (node (lf 141302345474209) (lf 666609714423037964) (lf 141302345474209) (lf 141302345474209)) (lf 17249050865)) (node (node (lf 3825410071) (lf 9150666008041444212760) (lf 3825410071) (lf 3825410071)) (node (lf 1564855) (lf 1004392886789505044) (lf 1564855) (lf 1564855)) (node (lf 16040960235) (lf 9002956945263654748180) (lf 16040960235) (lf 16040960235)) (lf 3522875)) (node (node (lf 6509830173) (lf 9150404808059149271080) (lf 6509830173) (lf 6509830173)) (node (lf 1513271053890756624) (lf 1004413778718703654) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16577880243) (lf 91264834371622) (lf 16577880243) (lf 16577880243)) (lf 3244397))) (node (node (node (lf 11342651537) (lf 95667175669776) (lf 11342651537) (lf 11342651537)) (node (lf 855780147877691534) (lf 9150593962542034059310) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 138003542139091) (lf 6979878975) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672658288700) (lf 990907372917112900) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10403094675) (lf 116558433779736) (lf 10403094675) (lf 10403094675)) (node (lf 31339772715033) (lf 8855446078252865290324) (lf 31339772715033) (lf 31339772715033)) (node (lf 1990885) (lf 9002758782482003574796) (lf 1990885) (lf 1990885)) (lf 3318163)) (node (node (lf 14698111123) (lf 131951865233436) (lf 14698111123) (lf 14698111123)) (node (lf 1459212463387459588) (lf 1004423673115541524) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1639378441600868452) (lf 765702103586127908) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3244363)) (node (node (lf 15101075617) (lf 102266258800686) (lf 15101075617) (lf 15101075617)) (node (lf 120410953375891) (lf 1004413778987139114) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980549875) (lf 1062942977796014122) (lf 16980549875) (lf 16980549875)) (lf 3416479))) (node (node (node (lf 11476787339) (lf 9150368766067990708240) (lf 11476787339) (lf 11476787339)) (node (lf 1369155862459121680) (lf 9298113876334496874550) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 12839492374438441861204) (lf 1099000918181838922) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445872513899808129212) (lf 1099008059235991656) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10182981046450943836164) (lf 9150404799263056248856) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 67623924949035) (lf 9298167939321234718810) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852564549) (lf 9003074034455920082956) (lf 7852564549) (lf 7852564549)) (lf 3522847)) (node (node (lf 88521223348365) (lf 8265096193911231774748) (lf 88521223348365) (lf 88521223348365)) (node (lf 15772278987) (lf 105014366863396) (lf 15772278987) (lf 15772278987)) (node (lf 16040943823) (lf 9002857874867945439268) (lf 16040943823) (lf 16040943823)) (lf 3293523)) (node (node (lf 11342749829) (lf 131953878499386) (lf 11342749829) (lf 11342749829)) (node (lf 46734814781461) (lf 1004418177570586674) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986798647) (lf 97861904138290) (lf 7986798647) (lf 7986798647)) (lf 1080953530968047640)))) (node (node (node (node (lf 155659) (lf 963883580894396494) (lf 155659) (lf 155659)) (node (lf 3825541159) (lf 138552693194836) (lf 3825541159) (lf 3825541159)) (node (lf 134155184283796) (lf 14966128696) (lf 134155184283796) (lf 134155184283796)) (node (lf 8658034793) (lf 111057654333496) (lf 8658034793) (lf 8658034793))) (node (node (lf 10537246853) (lf 8855446040869469945872) (lf 10537246853) (lf 10537246853)) (node (lf 12013838485) (lf 9150666030031676768320) (lf 12013838485) (lf 12013838485)) (node (lf 794719) (lf 1099000919389798492) (lf 794719) (lf 794719)) (lf 2105473)) (node (node (lf 3691192343) (lf 8043744270026546003992) (lf 3691192343) (lf 3691192343)) (node (lf 16980091067) (lf 122604942295052) (lf 16980091067) (lf 16980091067)) (node (lf 13282196226605860044900) (lf 945837291111645204) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3227955)) (node (node (lf 1269911) (lf 119858042454056) (lf 1269911) (lf 1269911)) (node (lf 12322920488879407095822) (lf 1099000915631702052) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 17181843692) (lf 801731996895559718) (lf 17181843692) (lf 17181843692)) (lf 3195235))) (node (node (node (lf 1155205) (lf 7895891089861657165840) (lf 1155205) (lf 1155205)) (node (lf 129205167022219) (lf 7084387489496965791790) (lf 129205167022219) (lf 129205167022219)) (node (lf 1549304248956272724) (lf 1062972120223285308) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16846315707) (lf 103361072988220) (lf 16846315707) (lf 16846315707))) (node (node (lf 1140973581) (lf 6420223625954293252120) (lf 1140973581) (lf 1140973581)) (node (lf 93694038668630720082395158) (lf 9298140911126400680014) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1153045214564941984) (lf 738667308461096972) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 17249018081)) (node (node (lf 10268893333) (lf 6420223628153316507676) (lf 10268893333) (lf 10268893333)) (node (lf 8657575993) (lf 1004396185324437524) (lf 8657575993) (lf 8657575993)) (node (lf 16040943787) (lf 747687701855387684) (lf 16040943787) (lf 16040943787)) (lf 3440961)) (node (node (lf 4362346513) (lf 9150449844055423057960) (lf 4362346513) (lf 4362346513)) (node (lf 102158438020456222141603906) (lf 105014501376038) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2007157) (lf 91266445082662) (lf 2007157) (lf 2007157)) (lf 3285391))) (node (node (node (lf 92369178460292) (lf 113259361976336) (lf 92369178460292) (lf 92369178460292)) (node (lf 8781505959233624260750) (lf 7822257256844736544822) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9224371956382669815962) (lf 129755190755396) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067245805) (lf 1098999263142838340) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12013756563) (lf 131951596797976) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023593) (lf 9298239993616737894484) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990891) (lf 801717706465624076) (lf 1990891) (lf 1990891)) (lf 3293453)) (node (node (lf 1286173) (lf 8855220867485170778140) (lf 1286173) (lf 1286173)) (node (lf 1761487) (lf 1062972117538930708) (lf 1761487) (lf 1761487)) (node (lf 16980517101) (lf 801730900605157412) (lf 16980517101) (lf 16980517101)) (lf 3440975)) (node (node (lf 352291) (lf 131953073193006) (lf 352291) (lf 352291)) (node (lf 1089988771796639890) (lf 1004423674591936554) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 136905641205973) (lf 1062942977796112426) (lf 136905641205973) (lf 136905641205973)) (lf 3383707))) (node (node (node (lf 13624500363) (lf 9150449830861283524624) (lf 13624500363) (lf 13624500363)) (node (lf 11289668611578869858322) (lf 9298239977124063477814) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 139103322218715) (lf 122610311200848) (lf 139103322218715) (lf 139103322218715)) (lf 115457138689183988937637950)) (node (node (lf 117108257235091) (lf 8043645190834743672856) (lf 117108257235091) (lf 117108257235091)) (node (lf 103916399648939) (lf 9298276029010826690656) (lf 103916399648939) (lf 103916399648939)) (node (lf 15906676901) (lf 8117306064141126238228) (lf 15906676901) (lf 15906676901)) (lf 3260709)) (node (node (lf 121508719730829) (lf 8043744272225569259548) (lf 121508719730829) (lf 121508719730829)) (node (lf 15772246155) (lf 1004413778584485924) (lf 15772246155) (lf 15772246155)) (node (lf 16040714415) (lf 90166933356580) (lf 16040714415) (lf 16040714415)) (lf 3277145)) (node (node (lf 30239724216359) (lf 116561118134336) (lf 30239724216359) (lf 30239724216359)) (node (lf 6241820693) (lf 1099000916571226162) (lf 6241820693) (lf 6241820693)) (node (lf 16712130775) (lf 945853785262669874) (lf 16712130775) (lf 16712130775)) (lf 11274838056)))) (node (node (node (node (lf 1204357) (lf 981901277938794580) (lf 1204357) (lf 1204357)) (node (lf 7046766629) (lf 123159932829786) (lf 7046766629) (lf 7046766629)) (node (lf 16577650839) (lf 134153237332024) (lf 16577650839) (lf 16577650839)) (node (lf 140754200477940) (lf 129749620490296) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 3154255887) (lf 9298239956233342550032) (lf 3154255887) (lf 3154255887)) (node (lf 16443220133) (lf 8265096221399022469198) (lf 16443220133) (lf 16443220133)) (node (lf 1843423) (lf 134148204068927) (lf 1843423) (lf 1843423)) (lf 8658067521)) (node (node (lf 12282175639) (lf 9298122867041077215256) (lf 12282175639) (lf 12282175639)) (node (lf 16980091037) (lf 1004423672578670604) (lf 16980091037) (lf 16980091037)) (node (lf 13282196226605860028456) (lf 846758100785922068) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3359031)) (node (node (lf 1237135) (lf 138549740404776) (lf 1237135) (lf 1237135)) (node (lf 62128917192783) (lf 91263693422630) (lf 62128917192783) (lf 62128917192783)) (node (lf 7852679219) (lf 91264834273318) (lf 7852679219) (lf 7852679219)) (lf 3178857))) (node (node (node (lf 11074117765) (lf 9297843639466133225488) (lf 11074117765) (lf 11074117765)) (node (lf 1053944578863022218) (lf 9150449847353957941294) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1794139) (lf 122609103093828) (lf 1794139) (lf 1794139)) (node (lf 9298289549712696230074) (lf 9003074060844199149628) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10805715085) (lf 8264898033328603856920) (lf 10805715085) (lf 10805715085)) (node (lf 855784546461073558) (lf 8043744303011894837332) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 942181) (lf 7748371178268217606156) (lf 942181) (lf 942181)) (lf 17248821441)) (node (node (lf 1946378251) (lf 100066027552796) (lf 1946378251) (lf 1946378251)) (node (lf 140750441922748) (lf 860290892853379092) (lf 140750441922748) (lf 140750441922748)) (node (lf 1941613) (lf 747687705076613156) (lf 1941613) (lf 1941613)) (lf 3178821)) (node (node (lf 10805813393) (lf 9150539916047970631720) (lf 10805813393) (lf 10805813393)) (node (lf 102158438020456222074355730) (lf 1098983323579875366) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727597867093) (lf 9002956955159259398182) (lf 68727597867093) (lf 68727597867093)) (lf 3228021))) (node (node (node (lf 2885787659) (lf 123154966773776) (lf 2885787659) (lf 2885787659)) (node (lf 4362461201) (lf 7822284278442500816950) (lf 4362461201) (lf 4362461201)) (node (lf 53332555816989) (lf 134148203995204) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224653533) (lf 1098989367538286666) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1220629) (lf 7895990173451506008088) (lf 1220629) (lf 1220629)) (node (lf 11511308769138242404392) (lf 9298140915524447191126) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1876069) (lf 76971183210508) (lf 1876069) (lf 1876069)) (lf 3293461)) (node (node (lf 51129237020685) (lf 9150404801462079504412) (lf 51129237020685) (lf 51129237020685)) (node (lf 1663051) (lf 1004393987374891044) (lf 1663051) (lf 1663051)) (node (lf 7584211047) (lf 90165322645540) (lf 7584211047) (lf 7584211047)) (lf 3178833)) (node (node (lf 1400995) (lf 116560447045686) (lf 1400995) (lf 1400995)) (node (lf 6241820755) (lf 1062972119015325738) (lf 6241820755) (lf 6241820755)) (node (lf 16980549861) (lf 1062942977796407338) (lf 16980549861) (lf 16980549861)) (lf 3539327))) (node (node (node (lf 15944059559941) (lf 7896161305839299887120) (lf 15944059559941) (lf 15944059559941)) (node (lf 12550856883) (lf 9298140900131284402234) (lf 12550856883) (lf 12550856883)) (node (lf 14832853149) (lf 129757338239056) (lf 14832853149) (lf 14832853149)) (lf 2105567)) (node (node (lf 10537345173) (lf 9298023787849274884120) (lf 10537345173) (lf 10537345173)) (node (lf 7010609527555859234970) (lf 1004384090159480844) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7449944167) (lf 747678907372978196) (lf 7449944167) (lf 7449944167)) (lf 3211559)) (node (node (lf 8117414157133615939724) (lf 9150566931048665137180) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15906611403) (lf 945860936114782244) (lf 15906611403) (lf 15906611403)) (node (lf 7584211025) (lf 945846087204864036) (lf 7584211025) (lf 7584211025)) (lf 3490139)) (node (node (lf 88859811120682653817520134) (lf 131954281152576) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 64327672045637) (lf 4563918904) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577781975) (lf 103358656905272) (lf 16577781975) (lf 16577781975)) (lf 12886237248)))) (node (node (node (node (lf 89070240874628) (lf 1008923975214694486) (lf 89070240874628) (lf 89070240874628)) (node (lf 11342758052) (lf 136354475212896) (lf 11342758052) (lf 11342758052)) (node (lf 5839167513) (lf 103360469008444) (lf 5839167513) (lf 5839167513)) (node (lf 17181909236) (lf 1098993765584617528) (lf 17181909236) (lf 17181909236))) (node (node (lf 5301985295) (lf 7822122132363240767512) (lf 5301985295) (lf 5301985295)) (node (lf 134153036513444) (lf 8043744299713359953998) (lf 134153036513444) (lf 134153036513444)) (node (lf 1843297) (lf 1099008064269221996) (lf 1843297) (lf 1843297)) (lf 8657969249)) (node (node (lf 14429905047) (lf 9298140881439586730008) (lf 14429905047) (lf 14429905047)) (node (lf 516151) (lf 1098983321835044876) (lf 516151) (lf 516151)) (node (lf 7315742795) (lf 1062930883168206868) (lf 7315742795) (lf 7315742795)) (lf 3211577)) (node (node (lf 1318945) (lf 8264925063722461151272) (lf 1318945) (lf 1318945)) (node (lf 1513271053890756686) (lf 860290894061338662) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16846332147) (lf 1098969576328593446) (lf 16846332147) (lf 16846332147)) (lf 3309929))) (node (node (node (lf 1187973) (lf 6420223621556246741008) (lf 1187973) (lf 1187973)) (node (lf 3154468879) (lf 8855401021365870575662) (lf 3154468879) (lf 3154468879)) (node (lf 67626206978075) (lf 115455096930372) (lf 67626206978075) (lf 67626206978075)) (node (lf 68727329366077) (lf 120952453726276) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3422724115) (lf 100065759117336) (lf 3422724115) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 8265123246295321624660) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876611) (lf 9002749775282748817420) (lf 876611) (lf 876611)) (lf 3252619)) (node (node (lf 10537361547) (lf 116558702215196) (lf 10537361547) (lf 10537361547)) (node (lf 565315) (lf 1004413777510744084) (lf 565315) (lf 565315)) (node (lf 13429788193594314408036) (lf 7453250307880231714852) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3293509)) (node (node (lf 12953329817) (lf 8855446054063609479208) (lf 12953329817) (lf 12953329817)) (node (lf 133605361361107) (lf 1004406082405629994) (lf 133605361361107) (lf 133605361361107)) (node (lf 13724936103172250566740) (lf 1098969576328986662) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 3449251))) (node (node (node (lf 9597722763) (lf 7822203192758487072784) (lf 9597722763) (lf 9597722763)) (node (lf 7583834153) (lf 9150449851752004452406) (lf 7583834153) (lf 7583834153)) (node (lf 68725987057749) (lf 1004418179181199434) (lf 68725987057749) (lf 68725987057749)) (node (lf 139104127525053) (lf 1062964968028962898) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10182728842672787832836) (lf 7084369463003828371480) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 67624059232307) (lf 9150666042126304673878) (lf 67624059232307) (lf 67624059232307)) (node (lf 7047258149) (lf 1062926485121794060) (lf 7047258149) (lf 7047258149)) (lf 3490077)) (node (node (lf 85837127663781805736280076) (lf 7896134290838605381660) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12175328513094792527882) (lf 1004400584444756004) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194347) (lf 1062939679261130788) (lf 16175194347) (lf 16175194347)) (lf 3293521)) (node (node (lf 1315106069458231330) (lf 136351656640566) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 51132995625029) (lf 122607492333618) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023543) (lf 97861904039986) (lf 2023543) (lf 2023543)) (lf 1080953530431176720))) (node (node (node (lf 1206980094170578948) (lf 9298113855443775946768) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 16308986035) (lf 8043708263219759530048) (lf 16308986035) (lf 16308986035)) (node (lf 16980386013) (lf 115461539561554) (lf 16980386013) (lf 16980386013)) (lf 2056415)) (node (node (lf 10537312389) (lf 8855364980474223640600) (lf 10537312389) (lf 10537312389)) (node (lf 9224227823600260169882) (lf 1004393985764278284) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040911015) (lf 765693304271880212) (lf 16040911015) (lf 16040911015)) (lf 3309867)) (node (node (lf 221199) (lf 9298167905236374257692) (lf 221199) (lf 221199)) (node (lf 15839494346) (lf 90166933315620) (lf 15839494346) (lf 15839494346)) (node (lf 8657969261) (lf 1098968476817162276) (lf 8657969261) (lf 8657969261)) (lf 3277149)) (node (node (lf 819750800968704162) (lf 123159127523406) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 134705007206611) (lf 6375997496) (lf 134705007206611) (lf 134705007206611)) (node (lf 2039929) (lf 1098981670956531768) (lf 2039929) (lf 2039929)) (lf 16107044899))))) (node (node (node (node (node (lf 286725) (lf 16643981379) (lf 286725) (lf 286725)) (node (lf 2751782949) (lf 123159530176596) (lf 2751782949) (lf 2751782949)) (node (lf 120960574963860) (lf 6979838008) (lf 120960574963860) (lf 120960574963860)) (node (lf 8121131113) (lf 6979878968) (lf 8121131113) (lf 8121131113))) (node (node (lf 86321394720901) (lf 8265123208911926280208) (lf 86321394720901) (lf 86321394720901)) (node (lf 12685041829) (lf 8855401031261475225664) (lf 12685041829) (lf 12685041829)) (node (lf 16980353181) (lf 1099000918718709842) (lf 16980353181) (lf 16980353181)) (lf 1958111)) (node (node (lf 1237015) (lf 8855392002071987912728) (lf 1237015) (lf 1237015)) (node (lf 68723839311901) (lf 860290892316508172) (lf 68723839311901) (lf 68723839311901)) (node (lf 66527500754985) (lf 81368424316948) (lf 66527500754985) (lf 66527500754985)) (lf 3326257)) (node (node (lf 1319055) (lf 105564391079976) (lf 1319055) (lf 1319055)) (node (lf 61028331806795) (lf 1062972118612672548) (lf 61028331806795) (lf 61028331806795)) (node (lf 16175186156) (lf 1098968476817358884) (lf 16175186156) (lf 16175186156)) (lf 3514795))) (node (node (node (lf 2483200005) (lf 83572547584016) (lf 2483200005) (lf 2483200005)) (node (lf 102816082649227) (lf 7084369475098456277038) (lf 102816082649227) (lf 102816082649227)) (node (lf 6510256153) (lf 105015977771068) (lf 6510256153) (lf 6510256153)) (node (lf 16980599003) (lf 1099008059235991608) (lf 16980599003) (lf 16980599003))) (node (node (lf 13892706443) (lf 9150287705672744402968) (lf 13892706443) (lf 13892706443)) (node (lf 31339772796967) (lf 8265123242996786741326) (lf 31339772796967) (lf 31339772796967)) (node (lf 140752589668572) (lf 666609717644263436) (lf 140752589668572) (lf 140752589668572)) (lf 17249050849)) (node (node (lf 2214797333) (lf 9298239960631389061144) (lf 2214797333) (lf 2214797333)) (node (lf 1564847) (lf 860278798225293332) (lf 1564847) (lf 1564847)) (node (lf 16846266603) (lf 1062930883168501780) (lf 16846266603) (lf 16846266603)) (lf 3350935)) (node (node (lf 2214797329) (lf 7896071247040891846696) (lf 2214797329) (lf 2214797329)) (node (lf 1728595) (lf 122606687223846) (lf 1728595) (lf 1728595)) (node (lf 16846315731) (lf 91266444984358) (lf 16846315731) (lf 16846315731)) (lf 3260781))) (node (node (node (lf 1253521) (lf 100065222246416) (lf 1253521) (lf 1253521)) (node (lf 1071961176664260774) (lf 9150666020136072118318) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9224371956933029675210) (lf 12818645060) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672121417788) (lf 115455700910148) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12013707411) (lf 117657945423896) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136297) (lf 9150593983432754987092) (lf 66524279136297) (lf 66524279136297)) (node (lf 1876131) (lf 765688907030675468) (lf 1876131) (lf 1876131)) (lf 3326211)) (node (node (lf 12550627467) (lf 136349911810076) (lf 12550627467) (lf 12550627467)) (node (lf 1459221259480481796) (lf 105013293416468) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175177963) (lf 8707628904894762926116) (lf 16175177963) (lf 16175177963)) (lf 3260747)) (node (node (lf 8265006124671490523280) (lf 105564793733166) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 133605092909203) (lf 93464864358442) (lf 133605092909203) (lf 133605092909203)) (node (lf 16443662549) (lf 909820588183814186) (lf 16443662549) (lf 16443662549)) (lf 3506557))) (node (node (node (lf 13624270987) (lf 7822284257551779889168) (lf 13624270987) (lf 13624270987)) (node (lf 1369155863667081232) (lf 8043744286519220420662) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 12839366271999406669852) (lf 115455096930384) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 1056891)) (node (node (lf 10182981046451145187332) (lf 9297978751853001097240) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 67623924949019) (lf 9298276025712291807322) (lf 67623924949019) (lf 67623924949019)) (node (lf 7852564517) (lf 6272631656766815633428) (lf 7852564517) (lf 7852564517)) (lf 3178789)) (node (node (lf 103914386137229) (lf 8855392004271011168284) (lf 103914386137229) (lf 103914386137229)) (node (lf 13893197963) (lf 90166329376804) (lf 13893197963) (lf 13893197963)) (node (lf 16040943791) (lf 909817289648930852) (lf 16040943791) (lf 16040943791)) (lf 3178841)) (node (node (lf 15369314469) (lf 136351925076026) (lf 15369314469) (lf 15369314469)) (node (lf 64327135158293) (lf 1004423675128807474) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986667575) (lf 97863514751026) (lf 7986667575) (lf 7986667575)) (lf 10940022812)))) (node (node (node (node (lf 286731) (lf 1008919577168183374) (lf 286731) (lf 286731)) (node (lf 7046766631) (lf 123159664394326) (lf 7046766631) (lf 7046766631)) (node (lf 1761367) (lf 129755190755384) (lf 1761367) (lf 1761367)) (node (lf 8658034745) (lf 115454224498744) (lf 8658034745) (lf 8658034745))) (node (node (lf 702640716170477700) (lf 9150593946049359642640) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16443138213) (lf 9298239982621621616704) (lf 16443138213) (lf 16443138213)) (node (lf 778331) (lf 129755190755432) (lf 778331) (lf 778331)) (lf 8658067577)) (node (node (lf 5838675991) (lf 8265105198911463276568) (lf 5838675991) (lf 5838675991)) (node (lf 139100906021021) (lf 76972189941772) (lf 139100906021021) (lf 139100906021021)) (node (lf 108807751488355205487820840) (lf 81370840236052) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3277107)) (node (node (lf 1269903) (lf 123156577386536) (lf 1269903) (lf 1269903)) (node (lf 12322920488879339945998) (lf 860280998456541222) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1990771) (lf 801732000116785190) (lf 1990771) (lf 1990771)) (lf 3228003))) (node (node (node (lf 1220741) (lf 8264825971336519286800) (lf 1220741) (lf 1220741)) (node (lf 837765199679471754) (lf 7822284274044454305838) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1549291054145634328) (lf 1098983325056270396) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16846250203) (lf 1062952873400860732) (lf 16846250203) (lf 16846250203))) (node (node (lf 5435957261) (lf 6715371531134182948888) (lf 5435957261) (lf 5435957261)) (node (lf 93696104730989123407855638) (lf 9150593980134220103758) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 140752589668512) (lf 738667309266403340) (lf 140752589668512) (lf 140752589668512)) (lf 17249018049)) (node (node (lf 10805780629) (lf 7084306414808068325404) (lf 10805780629) (lf 10805780629)) (node (lf 96718788228421268288241696) (lf 1004400583371014164) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16846250155) (lf 747687702660694052) (lf 16846250155) (lf 16846250155)) (lf 3506497)) (node (node (lf 6509830161) (lf 7896161319033439420456) (lf 6509830161) (lf 6509830161)) (node (lf 102157552558725185994768402) (lf 122606687420454) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727597867123) (lf 1062940778772955174) (lf 68727597867123) (lf 68727597867123)) (lf 3482023))) (node (node (node (lf 1138699) (lf 116557896908816) (lf 1138699) (lf 1138699)) (node (lf 4362461225) (lf 8855274924974350483510) (lf 4362461225) (lf 4362461225)) (node (lf 1810525) (lf 129749620613188) (lf 1810525) (lf 1810525)) (node (lf 139105067180253) (lf 129749620686916) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14161240211) (lf 136349643374616) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023577) (lf 8265123247394833252438) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925283) (lf 76970377805836) (lf 1925283) (lf 1925283)) (lf 3326221)) (node (node (lf 33537051025429) (lf 6863008536317934354460) (lf 33537051025429) (lf 33537051025429)) (node (lf 1892559) (lf 1098959680724262932) (lf 1892559) (lf 1892559)) (node (lf 16980484325) (lf 846766893926121508) (lf 16980484325) (lf 16980484325)) (lf 3457359)) (node (node (lf 417827) (lf 136351119769646) (lf 417827) (lf 417827)) (node (lf 1089990970819895442) (lf 105014769811498) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 16712114405) (lf 93465468338218) (lf 16712114405) (lf 16712114405)) (lf 3441023))) (node (node (node (lf 7453250302387237781643) (lf 7896134284241535614992) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11289920815357227327522) (lf 9150449853951027707962) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 123709890977949) (lf 6980100176) (lf 123709890977949) (lf 123709890977949)) (lf 2105595)) (node (node (lf 10537312403) (lf 8265006119719660945432) (lf 10537312403) (lf 10537312403)) (node (lf 138001394393267) (lf 14966128703) (lf 138001394393267) (lf 138001394393267)) (node (lf 16443547813) (lf 738671709728833556) (lf 16443547813) (lf 16443547813)) (lf 3309861)) (node (node (lf 6936696433977169445004) (lf 8265105201110486532124) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 129207314800843) (lf 105014366961700) (lf 129207314800843) (lf 129207314800843)) (node (lf 8855513644349823500462) (lf 1062939679261229092) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3359067)) (node (node (lf 56628540137479) (lf 117660629778496) (lf 56628540137479) (lf 56628540137479)) (node (lf 7852433477) (lf 105015977410616) (lf 7852433477) (lf 7852433477)) (node (lf 16712130743) (lf 990889781536456754) (lf 16712130743) (lf 16712130743)) (lf 783718705078321192)))) (node (node (node (node (lf 1335429) (lf 1008922875703066708) (lf 1335429) (lf 1335429)) (node (lf 57728185999397) (lf 131956025983066) (lf 57728185999397) (lf 57728185999397)) (node (lf 1108007568553951382) (lf 134155384815672) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140754200477940) (lf 134148203872312) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 5301739535) (lf 85772107743256) (lf 5301739535) (lf 5301739535)) (node (lf 16443220117) (lf 8855392031758801862734) (lf 16443220117) (lf 16443220117)) (node (lf 1827035) (lf 134153237332072) (lf 1827035) (lf 1827035)) (lf 8658034801)) (node (node (lf 14429659287) (lf 8265123213309972791320) (lf 14429659287) (lf 14429659287)) (node (lf 1135012671898730652) (lf 76972794044428) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1925227) (lf 81369229721620) (lf 1925227) (lf 1925227)) (lf 3424567)) (node (node (lf 1826967) (lf 6715398561528040243240) (lf 1826967) (lf 1826967)) (node (lf 53331750412305) (lf 105014500982822) (lf 53331750412305) (lf 53331750412305)) (node (lf 8255332403) (lf 990883183661088806) (lf 8255332403) (lf 8255332403)) (lf 3211625))) (node (node (node (lf 11074183301) (lf 85771570872336) (lf 11074183301) (lf 11074183301)) (node (lf 8633913991695749628042) (lf 9298023799943902789678) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51133398278219) (lf 12818448452) (lf 51133398278219) (lf 51133398278219)) (node (lf 2072701) (lf 111056043720772) (lf 2072701) (lf 2072701))) (node (node (lf 87970662170764) (lf 8855193843688383250456) (lf 87970662170764) (lf 87970662170764)) (node (lf 1107989974220161190) (lf 8265105231896812109908) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 876647) (lf 8117306059743079727116) (lf 876647) (lf 876647)) (lf 9482761497348356702400)) (node (node (lf 3959660571) (lf 102265050841116) (lf 3959660571) (lf 3959660571)) (node (lf 1153027620231151776) (lf 1004406080929234964) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 68727060930667) (lf 8707610890496253411364) (lf 68727060930667) (lf 68727060930667)) (lf 3195205)) (node (node (lf 12953329821) (lf 8265105207707556298792) (lf 12953329821) (lf 12953329821)) (node (lf 120410953392339) (lf 1099000915765919782) (lf 120410953392339) (lf 120410953392339)) (node (lf 112434676557187077582389332) (lf 8707854085975643488294) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3277173))) (node (node (node (lf 5033271307) (lf 131951059927056) (lf 5033271307) (lf 5033271307)) (node (lf 7583834159) (lf 8043645207327418089526) (lf 7583834159) (lf 7583834159)) (node (lf 68725718605909) (lf 134155384815684) (lf 68725718605909) (lf 68725718605909)) (node (lf 139104664527069) (lf 134148204068944) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 15944596496403) (lf 8264925054926368129048) (lf 15944596496403) (lf 15944596496403)) (node (lf 1531963) (lf 8855446079352376918102) (lf 1531963) (lf 1531963)) (node (lf 7315726437) (lf 76972793823244) (lf 7315726437) (lf 7315726437)) (lf 3326229)) (node (node (lf 51131384569877) (lf 9297996768450533867548) (lf 51131384569877) (lf 51131384569877)) (node (lf 58829979639883) (lf 860280998322323492) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211023) (lf 945846087204667428) (lf 7584211023) (lf 7584211023)) (lf 3211601)) (node (node (lf 1466531) (lf 117659958689846) (lf 1466531) (lf 1466531)) (node (lf 5704933445) (lf 1098983323848310826) (lf 5704933445) (lf 5704933445)) (node (lf 16980549845) (lf 1098971775352242218) (lf 16980549845) (lf 16980549845)) (lf 10939924496))) (node (node (node (lf 9887580933094851559428) (lf 8043735258429244735504) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12282388627) (lf 9298167921729048674362) (lf 12282388627) (lf 12282388627)) (node (lf 15101305045) (lf 134148203995216) (lf 15101305045) (lf 15101305045)) (lf 2105535)) (node (node (lf 10268876933) (lf 7896134288639582126104) (lf 10268876933) (lf 10268876933)) (node (lf 9224227824150620029098) (lf 860277698176778252) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7986815079) (lf 747678908983590932) (lf 7986815079) (lf 7986815079)) (lf 3162411)) (node (node (lf 270363) (lf 9298140883638609985564) (lf 270363) (lf 270363)) (node (lf 14832722061) (lf 1004418176631062564) (lf 14832722061) (lf 14832722061)) (node (lf 70926084186217) (lf 990882084149657636) (lf 70926084186217) (lf 70926084186217)) (lf 3539291)) (node (node (lf 100617059377319) (lf 136352327729216) (lf 100617059377319) (lf 100617059377319)) (node (lf 51132995510293) (lf 12818350136) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781943) (lf 103359462211640) (lf 16577781943) (lf 16577781943)) (lf 14227767331)))) (node (node (node (node (lf 1089541) (lf 1080987066810892384) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 138553498501216) (lf 1400875) (lf 1400875)) (node (lf 8120967255) (lf 122608163618876) (lf 8120967255) (lf 8120967255)) (node (lf 8389615707) (lf 120953259130936) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731956875) (lf 7895909108658213191704) (lf 9731956875) (lf 9731956875)) (node (lf 134153036513428) (lf 8265105228598277226574) (lf 134153036513428) (lf 134153036513428)) (node (lf 6510321745) (lf 1099008066416705644) (lf 6510321745) (lf 6510321745)) (lf 8657969217)) (node (node (lf 963870386017198226) (lf 8855446045267516456984) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 516143) (lf 1098955282677751820) (lf 516143) (lf 516143)) (node (lf 7315742763) (lf 1098959680724041748) (lf 7315742763) (lf 7315742763)) (lf 3277113)) (node (node (lf 2214830105) (lf 8855220874082240544808) (lf 2214830105) (lf 2214830105)) (node (lf 1513262256791076880) (lf 105014501081126) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16443662547) (lf 846767993974652966) (lf 16443662547) (lf 16443662547)) (lf 3342697))) (node (node (node (lf 11342651525) (lf 7084306408210998558736) (lf 11342651525) (lf 11342651525)) (node (lf 7449468967) (lf 9150548926545760272430) (lf 7449468967) (lf 7449468967)) (node (lf 104576584825608357357961242) (lf 122609640030276) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329235005) (lf 6979977284) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5570207763) (lf 102264782405656) (lf 5570207763) (lf 5570207763)) (node (lf 35737953558569) (lf 8855419056655101018196) (lf 35737953558569) (lf 35737953558569)) (node (lf 106994141370981130044981282) (lf 747674509326467084) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260675)) (node (node (lf 12550643867) (lf 117658213859356) (lf 12550643867) (lf 12550643867)) (node (lf 614467) (lf 81370236452884) (lf 614467) (lf 614467)) (node (lf 1639371844329750628) (lf 765702101975515172) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3342661)) (node (node (lf 15100813465) (lf 9150593959243499175976) (lf 15100813465) (lf 15100813465)) (node (lf 120410819158163) (lf 93463052279850) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104933028083) (lf 801734199140040746) (lf 139104933028083) (lf 139104933028083)) (lf 3187075))) (node (node (node (lf 10403029131) (lf 7895990169053459496976) (lf 10403029131) (lf 10403029131)) (node (lf 7583637521) (lf 7896134305132256542774) (lf 7583637521) (lf 7583637521)) (node (lf 53332555767837) (lf 1004423676739420234) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445872513900345131228) (lf 1098993765584797778) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 83418980732527781374738436) (lf 7822239225953552613400) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 33539064422427) (lf 9298239994716249522262) (lf 33539064422427) (lf 33539064422427)) (node (lf 7852630117) (lf 1098955282677628940) (lf 7852630117) (lf 7852630117)) (lf 3522845)) (node (node (lf 85837127663780156267462668) (lf 8043708243428550230044) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12175328519691862294538) (lf 105014366765092) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194343) (lf 1098968476816965668) (lf 16175194343) (lf 16175194343)) (lf 3162451)) (node (node (lf 10773348921001831055364) (lf 105565599039546) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 64327672045651) (lf 105015306387506) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147495) (lf 97863514652722) (lf 8121147495) (lf 8121147495)) (lf 10939990040))) (node (node (node (lf 1206980094371930116) (lf 8043744265628499492880) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 102816619585683) (lf 8265096213702441074752) (lf 102816619585683) (lf 102816619585683)) (node (lf 15101304989) (lf 122609640210514) (lf 15101304989) (lf 15101304989)) (lf 2056383)) (node (node (lf 117108525670533) (lf 9150512885654113337368) (lf 117108525670533) (lf 117108525670533)) (node (lf 1548349) (lf 860280996711710732) (lf 1548349) (lf 1548349)) (node (lf 2023655) (lf 765693305882492948) (lf 2023655) (lf 2023655)) (lf 3326251)) (node (node (lf 778267) (lf 9298275991627431346204) (lf 778267) (lf 778267)) (node (lf 14765605004) (lf 105014367158308) (lf 14765605004) (lf 14765605004)) (node (lf 7584194641) (lf 8117513238520078680100) (lf 7584194641) (lf 7584194641)) (lf 3318163)) (node (node (lf 1035923583082487970) (lf 131955220676686) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 121510330785941) (lf 14965932088) (lf 121510330785941) (lf 121510330785941)) (node (lf 66528440393833) (lf 111055641018424) (lf 66528440393833) (lf 66528440393833)) (lf 16107462768))))))
set_option maxRecDepth 524288 in
private def p25400 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f043b447578f821d5a38ec7c10e391c0e3e087028f171efc3c546b98f7e1ae23afc7bf0ebd19b63e8866c8f971f5433647938fa619b23c8c7cf0cd91e3e3e5866c897f1e3c25f478d8f1a12fa3c5c78b097d1b963c984be8dc71e4425f41818dc60602370c6e503011b1e370818080231b1c00846c38d86004235fc6bf00211ae635c801085d30c6c17442eb86360baa21fc48f087d0e3e249838e871b124c1c6435b867e0d6a1afc33f06bd0d6619f835887670d041d9420184360802752c4971d4912be24a84ae934b086c4d24f1589323c5279bc1d51e6d36ae1918daa9e0306bc7804f118a463c42782c1c11e093bc62d58ef09d6b0cf475a44ab837212aa771c4971dc53a9e1938ea69d3f0c8c74f4247864e091a126c327049908be0ea822e84670754119423183aa08c2223c497088d0ade19282b685770c9415d42bd864a0af217ec32305f90bde19182f685eb0c8c17a420383a6080a11ac1d5046907f60e981fc882f126420b42b5864a0ad215cc32505710a160eb8284846f075411b433586420cd2199c3210665113624b844c8893125c224444b892e112a254c4950951129e24a84a6895b12542564f6f89da3bb2792c1d51e493abe24c8eae9d7f0c9475f4f6d8ac6162a7b5c2711df203927b4c7b10b713d9e0648e9d1e2a3bba7b2c02906911ef60728f0b06911c5e3de87169ec33d842dc4f638b720d247b0c73d0f713d7e05e8f389ebb06dc19c4f5b837a0ce27acc6d50f713d5e7a981fe9eab140c1a94f53814a00721a4c33d06913d4619285ef022a0ae268cc3d907e60fbc68c4f4f864e0284753420183a200c410084c103d13d3609b815a9e9706943c4815b0dbf1ccc36f4f4984520bda7a3c425083626da7a2c429084a106c4874f438abe15742694f41864a045415a48af9e823d0c45882c3115d3d0e16782c913453d0616882c7059a237279fc7090e69347e68f83db1c913ce619e802901c63c2c1a448e58b563ce2165c2cb11c93cf679a89469e7706fc0984f3981a20f3279bc53109a53cd64fb830113cd0be619182f8934b00c402646ff8a3e015425f82230f261c9c37f42cb9e6a0b2c16089a49e6b26b41628a5c91cb239445c82bf11e539ae73c8e6b07522b62799c0c9079d3cc628082009e5f00bc0264f2d850a0074113814705f53cae24b84990791140628084fd0d1509c60e782709e53096451a4f2781920f326d5c62905f133166d5802519890cde19081bd06260cda17dc32305f53c96298806d0469092e193824a9e470c840db83329e43136c2894f1f848e3c762b5856709a50d1619e83449e37073402a8224895f1ac42574f198cf219bc30d4f178d22191278ac117082d3a2619f85231d123c42789c02506953c460e6805b04490d2e270834a8def138428f833d039a015401282250dee0d2a39ec77f0e791b563bf86d49e1f0b442dc4f0d867a055475a861d1e171cfc36bc7270dad3c262818ee89e0f1ad40e283389e0b028405b4f038d2a0cba780c48d0d3a0e6c2514eff83820ce277ec33d09c20d1a746c4df1d193bee271851f039a015475d82231d221b9a77cc7090da1188e31186a30d153bde24d849906a53bce35a8ef29deb016c11147098f7e1c22779c495038a12ba778c0d107a10abe18e82ae9ddf02a41a94281803a39fc14082b89ddb00d40f44eeb87760f1454946db8f0618963e286da8c47189431184d283d307440f441ff83a607fa774c1d304010cee19086af06753b9e190833a9dcb04e42204e9b893602a474d439387260d4a771c62b077a1122770c0331d3a0072255c49508f612aa76ac4bf1daa150a30ec3fb017a03920f0c4dd03c1186630e86710c313b7e3d286ea9dbb18ec2a14edb8cba0c5a76cc51f1d713b5e25f8ed58f421efc3c541dd8392077275dc1c91d753b4e2bc8ed18a3a14fa767c0c70039078e0e481e29d9b147c29f4ecb8c7a1502764c1b302613b1e1a385431d8b1ce43d2c7bb0f493b0e31e85ba9d7b15ec28846f79d7a1bda760c21503bd3afe2fc811d05711d063a08ebd8f7e1cd235ec6bd0f4a3ae275dc02303c53ae62bd853e9d6f04bc096819a9d6b139401483fb06953ace1f380bf01c93ac627381e29d5f17e408e84169d5b1bb4369c7ad0da53aae0c3818504961a0415d4ea98a56134a753c56304953a9631384488b1b01840474545892a12ba2a0c545096615022c3c5870ce61632751c51d0a853a862dc84b90a253a7e31882f69d33001c0028e989d3b0314061819a9d3715b41c94249864e092274cc59504e13a5e24d83929d0f3a1c37b4e958f7e1d02749c007000213e40f94d3d8a3e147469e4e918f7e1bda747c0070006147c1114e8d8c7a150a3cbc11703351d8e28f851d1b8d1b0636087628d771aec3cb470f8d821c3a745c7450f761d82744c35d0d8b1b1437e4e878f7e1e8237ac7c10de91d262768e4e848b0c9c12246c58d8a1d22379c7bf0de53a1638686f98f761be2741c4f90a253a0608d801c9cff046400e4e7d8226007219cc321067139ee24b8363072500ee01d801c9cf3109c2128419122539de1ea83e91c0539d62c0857f1c4539ce0c3818f02e9077e0e481de9ce319dc337813f05f139be2bf85811c6139b62bf85811be1219612b826110c939ae735842508362b3a735cae308322b4a734c33d07e20d12733c1b1065d) (q (ReplayFast.packedGroup 6 0x3c3e16182c11eb10b162ca80bd058a09c438887090daa1ec478780e2858b0b141638f5981c63d642dc505b972e2ed433b868506422eb430a82190c1226b282cc2d91739415e26b8eb8a0ab015403e4f1b8a3e3c6a829c6cb0dd5414674b8352a09f412c0ef504d83c2412e377873d068d4126030822e8a1f1ba435d86eb0f4a13742bd850e9d5b038c75681e08a1f14fc25b850ea08f009c0718ead03bd41162cc80c10761410e2cf8f32a0830c9419381fca07f0c6c310878e8e2b1c54394503d83aa074c123503b8d663c7a2d4c6ab0b0916962d485a4a07318843235037804e076a81ac6730a8940ce0e184aea063061c74b502f80620072816c06700ba0e02815c08b036a05d2814c1bd0665409e3568616813f027c00e5025826e408e31082e8a043070c2a242b18bce0444158501f83820cea809c30513c9401e0e080a12026401a80ec46102b9406e3389014a03313a41a44f91860a3e4280bc21904263612809c1c11e0a01840ea90131dce19c404490159cfe007413b82b8a0270124782806103aa02840e09013067219bc339824b005a3ba400e84c9046a050c13d82f8a0270124782806101420c247d1823509923ba2770c06103aa3b82808c9db201f0b2408685e1056140368068e230c163992806c6070c22389a805c42308522ada4ebc941143211544a4494188a611844a048a988a622a2087c10d021e275a067c0cf0196066a804cf95022a0a240985007849240163398ee6a007116c1af50018c3e115c78b447b837211ec2544ffd827e0bea767c369089524a6337858a890f24a4229891a811b063c243830f011a36aa559c27b1b5521ce4398ae911260e5c559487390e60e6c1cc8aae90e7223c1ca88729ce73ff4510408d830e39cc0b9808d1d9d3ffe0308ffa9ffb28741cd88589fa33f441a34ffb8a5608ca07cc13f1b5503b607680f900393fe6016808e9fef0edc20b4fef8ada3fba7fac245044e39fa13fc27f1ea51e163a787849fe7097c4c947198e321f2a7c6c6931f193fc67a9824a9fdf02a41254fed9d363c947b84feb86d605242254fe988ee12a27f3c3630cde19cc225818f1d2d29ce310861f14e53f967738fe38ce219cc7eb4f91826e18847c8815c9fc3136c1a34fdf806616327eec7c90c893f6e019808e9fb31aec3c64fd583ee091c12286811fa93f5e0fb824b1fab065415d4f7181523dc27e9c73f068d1b0e36186fc9fa3144c7e7c6bb0e6d3f361bd84ac9f971dc43c14f998dba1cba35fcf990691042e13f801c8213042c08482710e1e1afa175c13705d53f2609d813d00393f1e0a1819a85d70c141754fc58be21a2a2d2c5a50d153f0e2898fc18d761ba27dfc5950f153ef6339824a9f7718c417d4fb9826e0c040ae4fb788c23ed634984a29f6719ec17d4fb1826e0bae31082ea9f5f14ac118479789321e5a7d6c6b30b153eae3db872a9f5303cc074801c9f131ad478f414182823e2207fc08d01fe05c27b3c69d1ece3c027d3c6bb0f453e96353847d1ee93e8e122824b0ace08d27d0c54d0b0d3e7e2748f9d80563e6e1a181df1f331bc439f4f979cfe0aea2acc621026e0c6c2308693034a12343c087830e4618943db82eb05d2056c0ae86470c8a3aac02a851f0b2a02f429f87a11d221c243c5822304e217942ac878e9f2b045415c4f938e121e2c13885e50aaa1e3a141c62d02860a0c17e4f918c8e1f2636f87c89f1f045415d4f8d9ece128a7c5c61f08813e261b1844a9efb06947be4f8786c63a6a7a4c08b016d18ce0dc8f488297052c319844a9f0b036c0ad4f83814209227c0c54f1eff174c32f4f7d9e021b6c0ae4f7b827205727bcc0a11ee53dde2278f75838612b27b9c56304913dc62b682489ed31d7c7b44f678c8e1edc3c14f57837e15127a4c47f09593cc639e86e29e5b06dc7734f1f837a3b9a786c1810f253c0e2728f629deb187c3df4ee58ac2162a76ec0291ec53b1e2b182469d631c943c44eab8c8a137c3234ea9864e3d9a744c1d71e591bfe0e686fe85030c941404e6b867a3b1a734cf451cd5399e1938f1e9a3f074c79848af83a63d5a3eacd191a3d1f4e0ea8ea88fa3137c76e47cf864e3d223e6c05b1d110b2e45782ca8f8b0c64781434b867a0d2a3e1c0291e191f062918ef48f7f123c77247bb83123aaa3d7c0271d611e1e27381e283c307240f0461d805218723bfc5eb0c2509b60e7826c83b707240ed4225839a0892111c1cd04450d8619f83608947123425142b1863a0ac20fac1cb03e907c60e581f083e7072c0f9435d867e0d72156c31d055908860e6822084e7073c139426f839e09ba3bac3191ccd0cbe18c832e868f0cf41a34733805239a21a1c33d06850ec61a083b0875b0d041d643b586820ed21d7c341075d110624784408717124c1c546e18e661b82398c7330e611c9639987248e331ccc38c41818f0e060236ec7870db91d463c387508e4f1e1c3ba40118e4e0042383c7270e0d1bc639386f08d9f1c9c36747138e4e1c4a361c77f0d851d763bf875c8d9b1dfc36647658efe1d923a7c7af0e9d1ede3e287c28ee31f143b8478f8f9a1e3a363c7cd0d8d1dbe3e6876e8e971f343a547238f9a1c8a38ac7cd0e291eb63d687b68efb1eb43be476d8f5a1db238fc7ad0e3d1dee3dd877a8eb31eec3ac47458f761d12382c7bb0e091b2e3dd86ca8ed3) (ReplayFast.packedGroup 6 0x175c18b42e984e22e743884209964e082435f848516ca2bdc5ba82e917120a441458b2316be2d8c2c883e5057e2d5c1f3816f06460c9c190823b065628b4517894b060a175c51b43e7964600a40a687bc85d308242428af705d20afc5ab42e9841212145b286bf15ee1ed483e8b2300520c8c192828501722c9c5ba83e30b262bfc2dc8a2b1d6a2e1439f83e70dae0394071819f05d22d7a3dacb2716ea0f8c2c984cd046e2d5c3da8b85144e28ae1bd837916f22dac02d8523086e0ecc745835e944f133411b8b57164e2dd41f18593000a4224591828916be2d8c515873b0f5a289a515d09d16e9289e51385b88f7308ec11147b5899a08dc5ab851f164e2dd41f185930f722c8c1448b630c7a16ec3da87a51d191ee65938b7507c6164c76187b90b7618dc19183210c7a18ec5b1816d82da2de2242c485051a1afc5938287145628d45fb8b3118022c0c5f74a3594560a1c242828f051a1afc5938a351612306415f8bdb178128d651a8af3166a0afc5ed8b2a946b19dc29a867f0cc228d45888b03160d2c4619082bf16222eec31e832b13f12c4605f859307f600a40b78327064208ec5888f0f138d2c46192832713852c0e1f38aff9d861ee251acb1118420afc5ed8bc894570a1c1478b1d185e305415f8bdb17ad1216147820918122d1c2428b1b181e0a1c61582bf17b62f4a242c48516060a1c583905d17b62bfa4eec6150c123cf2242d05d0b5a2c9c19186770d0a0c841468287090a2cac5e48bb9177600a44998eb30c2a2f3c3048f3492671b4c39d8eb4890b16b40b78323064e0c844ee8b3117de0fec11d89c9138e2714205830306022744242893293bb3dbc5ed816f047616b433b83250d0a0c9c1908615184e182451a89dd14552d1e626905d17820a1c60c878797b62fda35fc20902de0c9c19086bf09ca137c5b28c4d050e417460c8bf70f0e2f0235fc2090d7e13845a38c0982de0c9c1908b89193a0a1c82e8c2f182a1e1c5eb4b4789b60a3c5bf46bf96ca0a3c629420983b2420c64186bf186e2d1c5938c7d07ca00ac0b78209181142861a4909f9d8a14fa84ec3e30691422e015904e8b2302e484542e98b5a2c9c1348323064a0c8416482cf1496295409b840b089e057436c872305d240942c885ba9d871cf475a4c83986e311a1f3c3e70b263b0a35fd07d099a0a2435f8b0917ee08dc5e08c1917b705bc19383210f0f08ec19589c68d7f0a44593826919062f6c01586bf0f0d289e0b7832706420cac11d8a2701f628ba5edc02b02de08245ed509b8476098a11bc323064e08da104c2091f35320e1f783d71905413630485b8986f30dc015816f0416413261bc16f0416077437486bb02de13e41058c36a1330c8c193852b046d1f4628f87d0a12f0064142509583ba3b7e76f853ea1271e7c37881dc986f30dc848c5810a21423e09480e2926f0b6449b416fa09605ba7d3cfa70a7d234e12c826111a50f362cf83cca11b0b044234bdb982a0a445ed508b817e0c8c1928b27050a16846415089817a02fc5ad8b2716e9421e1649085859e274a742c323064a0c9c7428230a107420c26e84db16c9420e62384e916fd42064c08255130d41fe0ab80e4a0fb0c8c192907b818e0a1283cc26104b228ba83bc3e507f60fdc5ba8b8916f241d62cf907389d6195c2ed507188860f22837c3fb1ebd41b62cf80c908020f3211bc061046d41ae02a8078a0d30c8c193853100da08da833c52306b941962158acea0c713747e1cfc303c141862108ae2a0b7139c0ef488f884610ac4404885910a20cc210888ea0b3124c04e81809d5b02f4756504b864a0c9c824c5030405325e82486110c16325a824cc090c0e3052742c4c904052e7e0b3866282df05bc5cf4bb5815e01e25d8c02b09d22ec25a9c6e70dde1bac74a86cd0f4a0d7403c83990a7d05be0b78b53172f13a40158b9697631afc0f14bad8af214fa0b6c16d062d2e7639e8348972f412c0f14b91860a277a513c325064e0c8451382c911a52e3e2cf85da964f0c8c1928afb81a216ac1424a6f83b6414c03c4937800600141128e8504e524d654682c914b505be0b782bf171e2e5c1918677064a1a141908bad126a2c9c14c828d05262ed430a8b91173a182479e82d914a203d453782c1119d24d65cb8935126e0a541958b9c926f24d45d68b970cee1a145da861509b2182449b8b97064e0fcc1958b9d050e2e442ca8f590b721ec43848e9913bb0b0446789cf008a095442c4937976a05bc5cb867f0cee3dbc5cf8bb100520fec7ac8b91050e2e74330863d144924d60b78035126a07a4277905a926b24dc49a816f057e2e3c5cb83230cee0c94342832113be274c16489f70c2a0a3c14a9059172124de3448677064e0c8402289c7109609642c589f4926b0c8446042bf86460c9c824416f82de0a545da8b97064a24d449b8bad0c12277483082bf119e012c4c94937852a2ed45cb832113ee18245d6493582de0a5433b86850c2905be57d8b97064606240c8832506422e748318299164e05bc0a98935126e24e416183031e7a172c4a4506395f62e745cb818903220c848318b2702de054c1958938a0c72ed45cb86770d0a2eb430a860906460c8479e906101ea233a830c3250642417e4fb82c113b9417619183271f5d3d662ca80bd1e1e09c438887090daa1ec407182cf0b71))) (q (ReplayFast.packedGroup 6 0x18fc4818c2902020c4420588ed1de20b0c15c88e0890f322424a8497090e227444fc8a1113e245c230891c913f115422d8922913b125424b85d70b8a3cac63f83d51206241422a889c890f3034644867d032e19d40c581930d06125c44f8c29067205d40b98101052229a415c82f918fe121c332837918c20f5421b8902890f125c24388ed11d20c0c48e489f832e12543418497062a0a2c18882b9090e245c47088ed123a0b0c22e891b0ba2240a243c495092e121c49188ef11c6115c16189050ba22482243c45308a223d4473890b05861744243488188a6234243ac4950932125c43a8881121a243c5888c8908aa114c44f89150bae19f433a83150cc52c4e2728f38962321d4625849911020f4c60686750d06186c489860b19362c2620183fd169631fc0148b07817e2976399894f929e1cfa440c87501f62c1243ac8751102322452e8b0514d231fc1ee8c4a960b065c0c5813094bb125424c8497121a1144487488191022972581c2991705220643a8c4b15e62d2c3438675092a125c44085830a9a299607a8488910331c424c849b14ca220243ac4991202126424a8ab718e2011c43a4b01885e2bfe3b4873690eb126424d8a91072e21d257ec6870cea1612579c3fb07ca326c53bca7518fd220624a849909362a7c56b8399008e2202532ca65072a0e6c023886e94cb126424d8aa1072e011c4414a638d0e19d42c54a5d8d0e19d42c5849b093223dc24a890f12220e546384209963229dc5328afd15e6298c58c84db0412297257ec3d307ae29a45894a6396320a645314af394ca2c6426d8b2107de181c57e8f6300562bcc57c4afd8932125c2c7859316262bde06483d095e7136c1468b05160208642ca8a5d0b721eb43cd4a6596322bd401484db07e20d2439b86bb14ee299452e4a778c222c12534c499092e29a253ac59f1e5529a606483ca94cb08645824a63842a2be2530cf5515f9297626d849909363d547418afc94ab114c4b14a538a3a13848504a518b2e18841394a4d83a6074410e48a9861a36aa450c8a11152228a525c6ab0c3528d61a18a2f9f9e1442516c4db111f18441088512910b223c4424a2b8daa1d940718423076128a602b851d16a5289e3b2871093d33b5c5d6499784a2077a4abc60708592556303850c92a33f040ef494f8dae038a46fc5d50cc101ae035806d05f51ef62218f328f6b00ac80c47a7860a16ea0b6c16d17811c3636387288cff03042cc83b28b2308ec3e043e7a0b21e4a174c00d04e50afe274802b068d08de53a8a7708aa255a104c79d0e7a0d0a0c8c7ad0f4d062613987130dc905b611d816e80b30c1c4f4403984122d940b68b5e8023072c02c8039002105b657b8189046e06441918321057e2c8c1fb816c857f0c8c1908167062d08de11b8b5b02de0a9c191832506422d8c14d82bf16ea03241f382e916ad0f9e01981d505ab018400e42bf82de0a9c2cc80c104e21c2c38e820d06560b520c8c23716b605bc1538323064a0c8415f8b6305360a740c885cb16ea294452e83dd06022de40b4895483232d8c5ad8323064a0a6c14e85cb14a2064416c909916ad0afe15f82970b96164211bc5fd0b220f9c5ad816f054e08dc15fc3ef171108de5c283d303222dd42cc80c107ba09c45bc870d02d21e9415f829716c619fc16c8b57046e130c35fc4cd0bb519fe19183250642292c5298307129d0afe2708637057e2d5c239c51f0a8506465c283d30cfe19dc0c880c90b3e0f3c2398b79089641a45ab86bf052e199235fc323064a0a5c5b1864105b2294a239c59f01920f3c5c283230d1219dc192829716c611cc5b785db098608dc5bf858316ae15e416c8a4e8b230f4c59183e507f60fdc5ba8b8916f2164432d829a8b23167c5ad816f054e07ac19283270bb6130c5bf823704222d5c10e823b132d0f9e2fe83d307ce41dc59143e796b60c8c19083e717120fd45bc81691db60a721f3d09916ae05bc1538323064a0c8414b8b6305d30b641958a4a83132d6c0b782a715ee062425a84e109ca2e145c4909916ae0ba41f38485164616445ba80c11455121605e802901c63be413843e782de0a9c192832121090ba684c8b5706460c8417482d916c6196418b8297029a2c8c05e80291ed50ba6191832514a21744526418996b605bc1538af706460c9419083e716460ba4090818914aa29341678a63090a0a5c2e58b6306062992242cb5b02de0a9c0198b89053a16542dc81670f62041438480b904e106265ad83e7164605bc153848517121afc5ba818916dd1afe2ca816f054e03043de8270890b05bc153840116ea03043da42e9964605bc15382e901822dd45b785910d7e06265c4867703120c9434283ff16f212b430b860b093e29a2174cb2302de0a9c46f82e917121ed424242e982de0a9c2ca82e891bf05bc15386bf0f6a2e242ca8e990f7b1c243d8860b0b711ed62008b750b3209c479f83428d7f19dc1928685090a2e2430b860b14c512161918325064212122c8c323064a0c84200848594aa237c526829701ea2d8c180895087cf2bdc5ad8029017a05bc153820d07ce053407282bf0da22d5c3798709047607c425c827087cf2dbc5ad80d502de0a9c19186890cee0c941908485170a16242bf83e714c112165ad80d502de0a9c1918325064e0c8484c8b57047628a41f3c29b0542) (q (ReplayFast.packedGroup 6 0x1cd4384873f001e2bbc24c848b092e31fc7788be90b2a00445a58a6907fe16e46448c9b0b2a003c211842b092a12642dd845b020225ba008c5950dae139419e861d017a16ec2dc819f02722944139827108b610fc182810d0ee61ddc38b87250dc2403c0088fb081bf003c33a849509321a0c24b861301be418456940df892a126424b842320c9003e0b58c6101be1474625800f19120eac63f843707ba0f841fc8c9b0b260ecc006800506be1d041a543f9875631fc0078c8902d6318421b8c4b07ba037c1f0867f17d222841488b4a87c314743b086c10e8a1cec1af800306950eae0078c8901be312c24c84971de22fa41d58b4b00520fdc05e894f06950eae4918486801f0f840078c7f07fe0fe45a5400f82d631841d5800f10ea1cd41f080df1896138428e833f11422d2c2018c9b0b261e2c48ec4f31ded22762618234875721d439a8e9507c20f4c06f816b18c214741af889d16960fe41d58c7e87f3312c01488750e7e1b5c1f083d30932125c77883f917d1227649983e090eb0f841e980df18961f8e270834287c3037c62584e10a6a126424b87e307c20eac63f8a6907962d2c05c8f388757037c62584e110ea0eac44e87350685227606f8c4b09c205ac630851d067e126424d8f55175e3bdc0e584f30f151f8e6258af3169629a41eb8c7e8f870fec1f187e316950f8624d84971526125455e86870cea31c42c187c281bf312c1f083d301be2c646498499092e22745a58029123a3bc45f480bd14b924761bd8406913b24cc1f043f9817a038a1f0c0df1632324c24c849707c231fc53483cb14ea2d2c05c8c9b06f632241fc8b1318951f0e1ca8abe87c3037c58c8c9302d6318424a849706f6322421b83d50f85037e649816b18c2227448e8c891896009406f8a7518fe10dc1f083dd169629d463f83450e6a1d7c148867f17d1037e6258025123a322424c849707a6258c63f8ef108022fa45a580bd01bd258e243891d01f60e9c20343e180e2062c0c9849701aa05540b8843707c2258a48ecc4b123a2d2c010865712d60f4c1fe8b0718fd25ae0108495092e1224579814d0da71b4c073491d8cae121c24a84970806299244ecc9b123a322444e896b14d231fc2c98487092a125c625802509ca0f8c1a4873b0f5a16ec31b8a6492d72274499c0fb090d227664d8499092e2d2c010896b12663bc45f48c4b017a2272499cc9b169625ac0108c7f017e038c4998c4a92d70fec625492381f629a248ec16b089e245e038837e8f872af424f8c7082d7126424b816b18fe1f0c5a580c907a2240e2658ef68f87240c58c8499092e05ac63f8ef117d2126c48b8c930a520dd41b98c4b191200643e183d10b3e326a48bcc4b12062c640108499092e05ac63f8ef117d202f424d833d123a0dcc00c89170795247619e89031632008424c849702d631fc7788be9017a1334795891787a6253c78949038932125c0b58c7f1de22fa405e837919260ddc6448c4b07ee138479c416b8936125c0b58b1900c60dcc2648ef691eb125424b896b15861154564416b890e22845a580f5090e22845a588f51926240c0b58c89122e03ec43a8497123a0a4c614491d8c8205644b583a912ed245e4508b4b11ea05ac481867d0cea196e149866482d7121c4508b4b11ea324c48a8bd11206147c1a0891702d6247431b865b1936137c2a18c4b0f520f8c39e8f12923b24545e8851f0682073424a8499092e126c24483d30806312c64d84e11e26164c39a878b09e60d4a48bcc93122a2f4428f8c29122e24741e984031896326c7898ec51d19245e33e867505321982481c91517a2121c4508b4b11ea324c28f8b8309c6008c48189170c6e39ac6254917922e03ec48ec495092e299248bcc29192601c433e86750316064c644866502ea19040ac89489207121c4508b4b01ea008c47a8c9309c624545e880550a3e240c36486cf0d9a3a443d586ef044614fc12981de922b125c24d890b80da14c41b94903804623d4649906b18960d0424a849712060f4c1ee83e31912326c32d84889207015428f802309c63c4c39a873f1d221bc44cb822291eb125c24d852906ea31c41b98c4b1912013c01283dd068a23a639f86cf1769037e0aa80df0da71b4c39d8344914303545828486913b253c75a4487890e228453b86830cea121c30d889c9143121c33a86831142184c5a5889d0fc729a463f448787a621d4625848719361f8c27288e9083e0d0c39d87ad0b72126424b83ab0b2a31fc7788be891d3121c64d86830cea184c24a892111cf182c60644879896121c1e98b0891c71b4c39d87328137026404d86b891471eb42db489d90ea125424c84971cd22272450cc9b10ea19d424a86830c260fcc44ec909083e24123f1c495092e245c43a86750d06184c3f146439f56190a440c499092e3bc23f1c41f1235121e644867d0cea1a0c24b8c0d090e1854440865f0cc60c5418987e3113a246c22a88a6913b3034243860b19351f8e33e81970cea1254341849711461f8c48b892111de116416182cd120a238c45a8f810a920ae415d827903f707ec26948819912125424b889f0cea1a0c2438615193630340cb8499113a2204491892108ae18fc4828c2902020c4420588ef1de20b0c15c88e2913b322424a8497113e19d434184870c2a326c60681970932245c48e891b08ba) (ReplayFast.packedGroup 6 0x1e9439f86cf0e6a3a4419e84bd089e19d42458683092e073402a851f0532141478d80791cd6415429f878b0c260c6c16b8a73026e0c140d085730aee13dc0ad86df0f9512f64b484bb097a1b2c2c985990532265a365c4d7004a0d1c39c87a5175a31a225ec969097a30fa35ecbc3114230fc0e6851f068227a461d45438a3e015401285428b6f003c48a89170d962f0c0128bcd09ae0fa41a3873b0f5a1af42db829917b116de31d85b68d7b163c3bb8bcb0532164c35e46cb801e2454365858f0eee1f443d446cb922e003c26b867d0cea1a0c14c865f0c26209436588750e491b2e19e851f039a1b2c3c58c8d0e6a0fbc78948258a3e073426b88a11886315c31d88251da9265e1468bec8d97009419e851f039a12fc3c58ed50d961cd482a84631e251f4628f81cd09ae265c19e87d10e4a31ec1f185931e623c4a4cbc51f039a135c61f88a118860d0431d85931da9245e0078607122d1f4619e83f50fa23b147894917801e24543d4c2990d79141628f81cd09ae0cf41a387350e721e2c3d285050a7d1af626b8c5717b200941a3851f0d7a1ce231bc487001e2d345c387a909b218da3d4c7a9004a31423d4c00f090e1ea2473c8e70b711ea65a68b8718a21ea46408299193e164c1f18f6311cf182460947a994d21ddc62883d30802163c26d80250ee6327a287c3a9152912f62cc859317c20a4462b44878046003c26e816b092e126c1f086ef0d9a1cf4243852906e60d1c0278bb51875121e00783e10dd61e9426e816b122a121c5968ed91699121e48a86870cea161400783e10dd61e9437786cd0046137424384bd17aa1ea483544bd892a125c2bd8eb90a82286c50b851f08a62f32243c6870cea161400783e10dde1cf410a802309ba25a424383d308060d2462b8c510c0e143a243c3e10dde1cf401184dd097905ae48b88e7090e05aa3d4c0af18e9121e2438023001e13744b483e10dde1cf453184bd868e12f461f4487801e0f4c201802309ba121c1a4873f0de20f82243c02309ba228462b82150c0e3f0a0b5c91711ce19d40c5816b004a2da4149833914c61ea4201848718ad1ea64b48c3f001e12f60388199031630ec05b8581015e126424b8a7682d7245c4738969001e12f40b587a91902164c1ec8c510c0e13647b148e9852630b23d4c91711ce05ac33a818b0f522da41498339090d1ea64b4800f09b219f40c988e905260a3417c8ac107de0d2439a873f0e761c2436787ad132e1ea403c4ac1809e25ac56047a9815e31a460f8be30b261ea257bc0c104e523a600784d912d22ddc5b683e300ae0d244748b729583015c02a8bc48f5316ec060830504e5121e1498c1b0b5a003c33a86830c2a2fec195860913ed05ae48b88e7097a1ea40078ac1090e05ac6324af3971a2bbe1498c30890f121c560cb690532315a243c057001e136c0b58c7911d20d1a0b5c4db090e05aa3d4cb870c6f0a6464f44bd91ce245c00786870cea14d42c284bd0c6e0f4c2018c650f52315a31bc969158215ec31b4ac196ee0a6464346378932125c5048a110752285a25ec6870cea14d42c2800f122e239c4b484bd0c6e31742bd8071033212640c5849718b602dc0578a768c6f16b400784d70a3a18dc36787ab1d7118de02b86750a6a19f424a849700fa05342448661052618da2a1c495092e1cfc39c86cf0a8512f600783d31582135c25b84bd0a3a30d42bd8f130c0e0eac39b4ac1922e239c1e9800f09ae25a45608c5d186a0d04561c57b213e3c4a560c6830b5a19d448b88e70c260f4c34385350b0a003c4b4833f0f52135c61f88a10b26181c75c857b0f42208c3c547a98af6294a31bc00f09ae2dcc76987a90e7a0d1c5b445438f4a01f42a1814d0c6e122253bc87911120ea44414a658bc21e3a528cc870c12300a4cbc07d20aa013c02b8bc512d714ac11a416b892a125c32b84030912053403e805702d525a61ff8a6892c713e47aa8b54929f073c3c585990b2a2d0c1fe8b5092670a1c14a8b2f16a2073c7df48e79676003c24d84991eaa2ca449184db004a0d1c39b86bb145a2cca0b8c17111cd248e24c849b09f2240e7aa8b2891cf2d445a28b3b07ea003c33a84950d06125c309840d0c0e2b04563845512d1228e3038611182d228624c849b09f210ee7aa8ba2887310ec21c8f0c90eb009426d8495092e12e427c87c310ea0fd4202834915822b1c39d8453114521d60128a6907a63d8a3e1c49909363d545db47778932125c57b47738c0e3d8a392c499093613e47aa8baa8cff009403e84878d9e3f4a1fcc52b0aa10f8626e8eba87571aec286416b85322db2008c4370e6a1d7c33f829116b9003e62583e10e7e1bc400783f9170600ac008400f82d6003a008cc4b09d20eac008800f0242065c33a818b0d060a5c14885d103be303419c82b9040a0b2a1fcc29900210f8662583ab07a600441a2873307c10ece215900a8757312c1d58b9717050eae00883ab15e60eca1f0c02b16062d2a1d9c29916950eae34186750756125424c800f2016186c56343ab801e19d424c8683084210ac30d8aba833f10ac55140118022312a0b5cb4b0252303206fc9031e55004664d801107a61f0a008c01100562e0c0148b4b193613941a1873b0f5a303430585b90b2a0a345f440119936239c64d80110b263c0a008c0df193613941a4873b0f5a)))) (q (q (ReplayFast.packedGroup 6 0x126424d87c309b218dc7aa8ba30c0e0fbc37280d5000e160c5aa46e58f860fbc31b8edd067d18de24c84970b2616542c88ef10c6d1b8e10d803103d11b7e05f83db211d1b2e26e821512a20e9a35ec249040518de24c849b0c6d196e01483490e6a1c2405e8271201e3ce22dbc02701c5150e27c865b0b22150c1eb88a08a8713e42bb85b7000e150c10b84b11f3a228232dc5b7000e150c19f84f90aee184425884b9090e29a43e188a107a6160a2dbc4f90932125c24d85b7017e02f42c88ef10c6f3d545c945b7832e062c06a813109f215dc09486830cea186c308849512421264489841909623ce445045918932126c7aa8ba88b0700ac7b145778932126c7aa8b9a8ae7126424d8a608a87126424d896282eb07342c84011867e001c0ac800f090e05d45bb8af906f20dec5b68b6916f6136c1ee801106851416030823287572a4c22e8aac82eb14140ba83ab067e003c26e8487114230fc5d18bfb05222f842cc80c1054e09c4385870f0dea1bb40fa800103bd14161d5800f097b13748454487880229a21d5c215001d0e9e26e821521210d0624b849b00c60dca19fc007164a003c59d820989ba00ac1a3873f0de23b02003c00f000e082411b8923067e13dc5a18b3b09b60dec5a68377167a14741a084ef051e2cbc59981cf0b320304372871304e23bb4153821b16510cfe11b8b51046e0e9c00784d912460824003837706f62cf459d8b4d16820cfc28e8579097a1e3424383aa897b126424d81cb1205121e25f86e30f4a1cf429d85b506850e9e24c84970b2616545a18ef1165d08de104800706f6003c0038209046e25a41d38299090e320464f83e30b260d0c39d87ad11cd121e0078209000e08dc1d386870cea160c1bb89690d06185448e8487097a19d43418615041200d400784950932126c4518353098221cc02481e8897b31a42c98c78890f0cf425e8c7918ca15e428e8505090e1e32282c8a3104512f62bd833d12d212f41f18a5118ba208c286851d1fb112f61a18737090f1aec451850c874f1a1c33a858306ee003c11b89690d0631444508bfb187e30d461d85790682147414c861518ae18242c988230f161e54286423789ae136c628420982b205c20bac49b09323d520b8c2091619001e33e8675000e05c432d8171000e05d414c8237193e32343208aee846f08dc31d863f11d108de645863d052630920bac171000e1a1c33a8585001e1a0c14c8615144615ec64f8c130c1228920b8cb45000e2d340b88b510c7619f433a865f169a003c34386750b0a15ec5114171801e001c5a684d7168a248c33e8675092a062c0c98497051e0a5459782f902e62cdc3328b330672073c32083a7046e2d0c16c83410b322cb448a8b3d0a3a3b52003c159000e2bd41bc8f6f167a08140b88175090e2d44007867d0cea062c0c98683050e05cc59b82fb16660ce44ee4487801e2d4426c8b2d0a46073419f8923165e16543c686bb16661824289417582b22bd41bc8b3d02e22cb429181cd067e003c491867d0cea062c0c9828f052a2cbc17e8173166e2ccc19c82d9074e2d0c0ba84db16750e9e53a85d10c223cf20bac0c10b3206220b8c4ed0cfa064c2958061046a05d417c828f02e105d62958061046a1a1c33a830d02d505c60308ffb0a5619f433a86631eda1542003c4ed0d0e19f433a8293000e14ac14c866302d7162c2a8400782e20a4c00786750d060cf426d820902d60de47b78007000a0a64146861502ea317c5e68725184a32345f385230b2a0b640c441759146081414981930cfa0bec0ec817515e62f645f682d913cd05d626d83f506861cec39b87ad0d763a820b8c293032619f417d800f0cea1a0c5e18c4318360a641468c570c2a198c5f08bfb0c7e0b643048a7882d7003c7f082090e6e3dbc35d8299040a05ac3928c05191a1824790416b9146136c79084b909f21f0c1fa8f6282b3003c24b849b02d62454243817106ea14a41b9804f097a05d40ac8b59179a2f0c1498fe1074e2ef20bac071001e1a1c0cc8675092a062c0c98497004a2da46218c3b016e162c14980af0b022224446817508aa20e20acc497093614a41b9804f06ea003c0ac8b7318da30ec1498fe1183e0e9e39f86cf0a0905661ba800f02b20e9c7f0415980e2062c0c98b6918860a4c60d817502b202bc0388199031602dc41b450582b201f225ecb2d16822cec26d8025068e0e9e39f86cf015e41aa0b8c4bd0c6e05ac038800f0316064c1d3817116a22454596851f1246135c28283d30932125c59d8409067a3c4c7788735129e2cba282c915165a135c59d80250a860fbc1a443a782d6245425e8b2d001e18dc26b83a709ee2d0c2828b3b004a0f5c2a183488a0b13dc5a18341122a2cb428f84d707a62b0c59d44f787fa29d21d3c487097a2c9431b816b122a2cb428f800f1246135c24c8497074e2d0c7788a75165e0f4c59d833d1e261bdc39a82d90a090e9e25e8b45074e101c1ea8637097a13da282c933166d13de00786870cea12542c18505168112f631b848702d6003c25e84f68a0b15e424f8ac489ef24545ac851f09ae2da401283470e721e945d68b72897b003c31b84d702d624542db8969097a1af4007816b0c6e16dc25e8969122a13dc28283d71795141648a829917b2135c012877289ef003c31b84d7004a05ac2db83470e72) (q (ReplayFast.packedGroup 6 0x14dc26184d50aa638947038d0f1bbe02b42d7833d00523ad40e780bd162208d439a8d99009e1c243c586b903de09c2168c2c905a2260a056cc071c4a302c7038d0f1bbe02b46e142c783121d2417184ef0d0219cc30a81e7050e2d4c5b28b5f16c63e545ae82c70586261a5b2c57f1c252d8e455825d11812d7e16782d1130d2d764e9825d13052d6e030824496b32304130882696af3fcc42c4b37966e095c12e8980966f261c12989c68e930624171857b03ce1d22596c1eb03ee40423a4c4ef0d0219cc30a8a211322142c42b87491627011c466474989de1a0433986151442264410c850b10ae2d544fa869b041e0bfc0d4832f0e5a1c5c80789db050e148675f84231421142e339825b13ea3bcc7738507943606f4162c42b1199062627782e30ce61a040c486151c460b145108b13059b0b3416889f51e3e2332162c4ef0d0219cc30a8e650e9213540f38e230ce6141c5aa8293050e349c6f8802907f60b147ac89868a0f19cc340857d1dce06140de8e2305260a1c6938df1057200a41fd82c51306264c16488aa85cb213c13089ec83130b8c2858b57009219cc5ab8b5513ea13bc340861514421a6c18c87fd100213542a98991041e086459b850705260a1c6088e091c4e2c646888de11b8a165459680bd0a420b940c44b5783ce19ec34386730d02264459b828715b23e544d24b47814615ba285c4ef0ce61a0430a850b16aa13bc0f38b4696ab07047734b478b022d1c5a9c9f704ba264a285c4ef03ce142a5a6c9f71697098442c450b8d0219cc30a850b201a264a5a3ce150c1239625a2c859168709644e74b418032023a586cb0d04b2095c4254b0d938e098442245d584c2216a285c25f0a162162171c6730baa2c3419a82e3166a27d46b0832b1ab52cf608e81f705752cbe0fb8f8e85c719cc19a867b0d0213bc330861505c627d45118a21165e0cac31e8e24965f37e41668b1383ce2642171c673165e19cc27782e3066a18f4712832b09de2c4a597c1e7165d01fe12f883680f701fc001807a966b15fc6bc4b2f932a073412e8eff13f11c3e1cb89fe8afb15f4425825d107515f612f8261130d04fe09f82f885c715fc71641cd932a097c42d40ad817a165428f81cd0afa15fc1fd8029067a18ec31c8eb50e6a1cfc3848f930f161b5c38782730f021b642f2861d01c60b8c2518793021a05740c080ad10a92c4e4fa89f90afe38b431e8e56961b17547188b0d0ce60cd4711832b0d0219cc30a900d13ed2c362778d848bff028412245d5965e15ec339833513ea17fc2778b331a9e2cd410e84c10cf619cc2ea8b1314462c34101830704863ff44a24b3589de19cc19a89f51666353c33d86871322083c6968ad91627130c33985d5161a09d45894b3389de08644c8821d0b9e288416182cf119a276c02281f70f1f215c34ac255139917fe2bd8673066a27d433d85530d02198430a8a23144217fc1958b0d0c7a0c1c6af894503ce3ff44c88b19041e36722ffc57b0bfe26440f38d650c12353a2ffc695063215ec10c825b17e237f442b85ff0c72011c3c788cd0e5206a43e24b2f8ce60cd45978d631aba0cac4fa8b318b0235ea597c1e70d0219cc27786150cf6198419a8b2f16622ccc59a8b37841e08646cd4b35930e264419585811c292cce33d8b1905f6051c0a1902e96632c34598850b04ba27da598c987132a0c0c4c24b2f9c6a37ec304821913252cb62ca83fb00523c0c2ff87190cb52cae25b9056965313e428887950f3a1bcc39e8e93068d2c9e057885696470094517ca2f068d2c662608b18964302f43874b1d932a24ac18389869637096c4fa4b0d9446279458683031eba27d258cc24303fd2c4e33d82f705f2090c03482329623090c11848df8cf619cc46f4b0d928a404c51143939dde0e4a584c4db1fa12c1e2719094925319ec494410b83ae042a582c4d920992c0e26d8f9c95f300941a34af589ae2eb2579c0271d592bbe0d2901c95b3410468f4997932e1f5a481cf4512052b0e01181de9583009c0ef4a7989b63d92516c4f9145929de012834894eb135c76940ff890603fa539c4811f011ea61e987a894c30c148124a53834a3eda0a0c47502811f3e31887ce94a30cf478947c1839a1f023d7c1c90f5d1dd63508774846f035411b49e98802410a19bc6a9066d27762438bae9363373c11d8dac935f060c0c780b6932f09443f549638fea093c3f5494f80aa147c111493389a20072491c4611ecd0abe2f082ae8f0b018402e8248871b128c3c2838c923b1a8c30d438f837212a204ec09d0ab60e3a48bc4f903e5244e3bd8760920739e44908e79083a2b62474c56509a5239e23583631fce12b40c18187089619ec74b48a1812e0e642ab838c90eb16842ed482580c208d232fc6730cf6197a411c6af1e3d1f460e180b68f87174430c47a987b60fcc1f88c5714ea30fa3c6c1a502b51dce0d2815c8e4b068c7dc471384c2215204dc09701361b2403c470f8b2a09c237bc0bf017a2f92372c9af083e26c231bc499092e16462cf83d08aef13bc776457389de1b8a21dc499093610ea243c49909363d545d38581093612647aa8ba3090e0cfc1f884db00520d2439b86bb0a8614343088576890f126c24c8f55174e2e8c31b8ef7099203542438159000e00442c8857316aa2ecc1eb8341005615e45298ba48c6f) (ReplayFast.packedGroup 6 0x2640dd84c10ce6076434084f1043a0cd47738203030a2c420ddc329040a135411c82630e061ba40ee409980fe026405641b180fe02b404c89f510ae09540d889cd0096233410281d909aa422c044821d048607dc6e082c113b506c610281d909aa422c2788e4f1666382204cc0990afe15ec10284d5211638fa04cc20509aa422c72085811c9d022628f853f0f421eac74886f11d1e077a03fc07f011202640e08b2c82fb2dac50941778e061ba40ef409b83460c1c3e24099815a0264109808900fe19ec339809b13ea093c4e680a10fa2286c0d886a1008e02dc1c08383119a06d41aa844f128a109c5048a7308e2288c50b83070c3e0cbc3df87710e55026e33d867304ba2cdc2b680a113d61f444f9869d072a011c05b8381070623040ce81b506aa113c49c84a3084e1e044f6876f14e611c44fc8ef513e10266044807f015a07242a981e30ada02843e8898f0fda26444c389890d3a06c41ca817705fe011c05b8381070622ac0da8355089e24ac25187810f061d2c312838b02fa02643b9878d0046035c04d417780fe02240f180a10fa2263c0bb80b70cf619cc0dd81b511562c742138b9a82ef01fc04481e3014205dc4c8856d131215ec3e8898f072a38b20f1cb37132105de03f80a10ada022405684d51322262405b81c3131e0e5466e8e410046413a0b0c1b5016d057e011807b20a6077a09ac42b13410226339808916aa01fa045c823128d022603f8b79015a058403f867b0ce61a040448a1b01162474539817a811727d41278207042601c426a8a2302ee0bfc3ba872f0dba022c4a2831708c22bbc16b815f026a009c0f186e70dde3a4439e8221068e370458c8d92811309744f9825d166e15b44f58395040e084c041808915b236520bdca09084a28820bbc24f139a1a840d88a2300e219ec0458945060e1184197872d0e5e1c5c36e872515de27940bd813305f20bec044826916320ab44ed80b504fd058603f867313222d540b08fa500fe02b44c8867316aa058459b81d9132a022c4958b1d02ee0c5c3398b55130e068c0e180a1132201c43448687010602247ba8b5d08ee11ac36e898b15b226343e390010bfe3b842d683e385da0a820bbc9911cde19cc4c381a31eee01c47ba8b5d08ee38a423586d90dba262c4c6876f0f8e400430f813907c610fa0b0cb370ada26244c3869f00e2263c0d8816102ee24ac32f85d30f0618943928985061a237a0bbcb37014213040da8081010e200446f830f1dd23e8a0b0cb370ada26244c78395130e06c434f80710aa62654045892b163a118452987830c4a2bbc0be838c82bf057c0bb81608cbf19ec339844f08be2cd22e9c3950946197c22f85d313152d767ba846b089e3dec4c6465f872a128c529844f0cbe2652424c8491cde38b2424c57b0b0238ba400c6890d0e39fc0cd813b003901fe056807f163615b42be81c90ce6215c4ff83351de63b9c50d81b7072e07364a282ff10020c2418989e514461564529407f96ba2c6c2b682390afa19cc12f884d173a01fc19a8ef31dce21540ce839505fe0c241898849039a04dc310846114a63e343c087830e4618941758efb15dd2e762be86731e592d7658d856d0afa19cc19a8ef31dce06dc17f8b1b047215f41848313132201fc41d8b5d131e26140e6846114a604dc31087811efa3d9c3918efb05d52e6e539898a97270ffc20b4b5d90760e644c4407f80fe24aa58dcb5d1322215c12889cc8afb15f44c88b1b10ad2e267aa8eef04892ba6574892508422b725adc06d07012b6633d86870ce61a0480a8ad8968f39d470a857b1c252cb626184c11e0a2d1c05b4ac5916e270421189b8906b22dc4d984271379142e28589251596109c5744749814a2d6a38ac69b03521d22285c50b123e1094483450b885610a4562427f84fe06547fa427f8d121a1c340819b04fe0af219ec835085221f2171c471076e1012168c57b1c810b3616685810afe349a166cd230af63482056c2e305fe02b416882cd0092012c10e8857119a142c4fa8ef314360cf4290c42b1441142e0d38255139a07dc4ed82c1067a288434d871516590b363398991059a2d5442b833d0a162882166c673132227d412d8857067a28841668047119a19ec3438d5b041e34b456c852105162e1e3038d5e970b10ac50d4b839de6286a5bcc67320412dd64658b6f883e231a5b6c85504be263a5b5c42b0846283a509c8cf143a10845094b659316097c4274b5d96ba094c12f884496bf22ec12988aa96bb20ec12c8980966b3dfc4c54b31904e096445d4b1185160ae2532c827117e234444b88cb124718844914983961a011446082571175141e28389f68e93403c38ac715065d1ae616188bc8c732d3402288ce8a0f095c4e7433d8ce61a042e7861485a302b40c442c7885640844f9418983122cd46c241898af62cc2056c4ef015a062433986810c2a3bcc773850714410626056874903120b8c4fa84ef05fe19cc34081e705260a1c4c8861514421a6c1668e251816381c6878ddf07f62824163832f0eea068c50d84ab12890b1e01483fb141202f42ca869b0632135433d86730aa61ca41a48a730e6a288c384863914ca09c2056c74903120b8c16386731dce06f40c2819d16aa3bcc27786810c2a0bfc0f38293050e0c241898b570572073405682d103df209c12f88aa815b))) (q (q (ReplayFast.packedGroup 6 0x288c4a28a17060e1f1409c870c8c2f19cc34086168a43158c2908a1b0ad719cc39545218ac61ffc78e86730d02185c2b1852082f7158c0838a0902f6041c2b186390d0201fc3ff856b1e3918e62b181070ce618e47ab88cc8db309f417c46398ac6041c2148a2082f701fc083817b0ac61ffc532417b8ac605ec50d410783de0124083456b8b86409a083c1070ad63bcc3a6456b83de01242b581070ce618e47ab8b588c7315ac5a681070ce61dba2b5cef3020d0b960fb86d8820f0b940f7810713e60124389443d80660412172c133087a041c0f782e50ad618e420f8045118d1b6613c82b68ad72d3420f89ef04c22142172c43d020e07bc02485670ad601fc3408b4d16b21b64212898d05c91d362b3856b00fe19cc3408b110db329cc13087f509a510f6099810703de012436c4269a10e417a087c1d70b56134a083c133020e15b40f782e70ce63c7c21e88cb13fa276450e810f04d21a5c2f0831d092619cc78f88cb0aa6025c0d3833506220c4c1848943143e278c31081371e1910f608386731e3e284c08386731e3e2dbc08386731e3e05f2173cfe5055f07dc3dd4107820e04ce33986810c35041e08386810ce63c7c03f8a6b119e28741c583b9082e061477341078ada07bc09985fd020d04ce09989fd073209a2099c39507360124426410783de1a0459e86731e3e15b408388cb13fa27644c4813304d3012442a41338bc2043418e84930d2e19ec2a98097034e22843a687530e9e1c5c370866d055e04cc173826913c60c2417c410780fe07bc5358681167a15b4024848d0d2e19cc78f85530d022cb41dc8417020e063421588c3117a209c18e85e1035e025c450838d0ea61d3c22786e10cda3b8c21e88c8965b2b641c588c494d719cc78f85670ad62cb4535880509a52cb63fd84d294d73c7421587de8ffb09e415c41ef8ac607bc2be80470ff9262e13c8f948ffb158c0f7857d16f2158c0f7857d0bfe01fc339868113161ff44668a1b1e3a10ac30b8a208ffb262c2b181ef0afa17fc03f86730d022d8c3fe825d13e63c74215861713ed1ff64c78a6b163a17f42e087fc963b10ac4c94b19884e286a4c5c98b0ac607bc2be85ff00fe29965328f1c9317158c285898b03de2d8c12e8b53085227b2589c2791d7d2c462e186149317263c4c58427115517fe0ea81d30bfd07be80381ee95b310a421288ca83df07bc4d0c6731e3d26361dc8f1483df3bcc56c86730d0226340f786178b82185a0f7c56303de268256cc5630ace15ac03f8a6b14e6097c3ff8f1c94e71f5c2694a6b8fd63c720f7c56303de10ac4ca498d8ac626844c68563084e07ba532c5c30cbd27c61dc8eae83df07bc46649e586260cd24d0cb6d143526565ab8a20931b2d945044985837e12ba491c923131d1f2642c8255139d15be2b7885482b719143e4815a9283264c4fb824f139d248e4e5824f13e51dce18389428e5b1cb43b9483b9156093c45d47fd8ce61a0430989928ee735e41038dac8e5b08541078d308d3322ec12a88c08adf27cc12a89ca858f10ac5128a53128d09462a58586839b0734128884b049e2112128c83b039b420412d8251138d06ae13a8ebe80ff01fc2c3854b00ff19cc1638f1f00fe06ac466407f858e19cc78f82c70ce62d540d582c700fe14d433983351de60bfc1848313062229920d5c2c71de61cb4163807f09da13ac29a84c70986130433d86730d02197c3b981cd0ade2c6c50d8a21043a06ac34c83351dce010c18483130622060c0c38203202a08c41b3806f00e20dec22589e5144625144a08f90839b1dcc50d8773058e1cb42b68673066a0c443fe88df03991dce03f84eb0cbe1cb43b98b450fdb10ac2f3477380fe13ac32f872d0ee6248c3f68205130a262650e82c913b1261627684d5130a26223f6cb570fda263a491c72d058e01fc29a8673066a0bfc1848313062210ac42c89e7144a248c4a349899c02422c6aa47738e5a01fc27684eb0d3e197c5ab87ed0ee5261e7a584a290030e6c40049858b02381c8458d5a91bf1c3c42b4801872a21323f6c25f0f5710ac42a472d8ce62d541634719884226ea32fc6730d0218522f3c85504b2272a158c31d0bce1c6415842c7858e197c2be8b130cbe078c2be80a100fe19cc396807f09d619cc34086150f551efe0da8f488f570b1c2908a1a8f1b11ac253477183061122350c2cf058229aa32fc2c700fe13ac3398681009623343098a21085610a450d872b14110b1e03f84eb0ce61a04350865f058e1a842be804716c609743b887738856263a3b8c6a10afa078c050807f0ce61cb2163c6a10afa01fc27586730d02011c5b1865f0ce60b1a395c477094d1a8603f84eb0ce61a04309804b0e561a843398b59169a1dbe21484a708ee0b92395c6a100fe130c26086730e5615bc050872d8fa20dec7ba472b838619cc0518fcd016d1a8603f84eb0ce61a0402486a10e2618540258b590db310ac5a646a180962d64339868113e610ac30a8b4c8d3f07dc10e469584ea22a232fc61516a5174e23c84ac89e32c3421fc8570d2a27d20f1c1e3166e27d412789cc823f00ac1a440999d3a047a03fc4c70132012403f438b884e10ac50542ad8bb213c213fce7f05720886066819a839326c42bf8dbb047637520ddc9f304ae272a0d8c9c7059e22ea056c11d0575026603f80ad0362) (ReplayFast.packedGroup 6 0x123464c84db068e1cdc3ab8b6c86b7015c1ad4b6f82aa119a1d7c48f092202fc1d74037806e31525b6c58107392dae064801c96671ac42534b1f965e0e7a01bc037171613a4249848d057e2c7c39b8757073e097c8454b1f8926123459940378926123c248848d03a200dc5b58b1f1932136c2c0839d0eaa1d5c74a875f0e6e0d1c001800506b6318c031801d0192031c6428beb0b320ed25b5c02509261234057839f0eae1cdc7f08c9896cb166413846a98d520cd25b1c51d06bd2d7619285ef0d152d5e81884a896a706fc2544b4d8d663db259ec3bb1ea52cd659a82468b47169c2d1868a966f02941244b35814a08d2599c2bf165e0e720bbc17704c52cc61d28b2f8eb21ce2596c0ef01fa3d4a2f5c5eb0bd2134a58ec6af1e592c462b08b038d62162a433c6ad094d04f609e899f108209544d5485d90ce21724ccc52906e520f627f868a827b04f41308257107904f64cc8259107d03ce07980e9064e3d4c0cd813d1f512bde81e801c908726b4421826113812ba610382131b312b5e0e9824c8b2310342c884068d7f13ac35f8550958f213c4f6826114112b0e23f838e8983130426485509577149c2a84a8f890e003a498c1bf125f1ab42a240e78d56162a070c0e7000a0382496c92d1262095c49748ef8432083c6c944fd848613f2129c25311dd28c62748a30930705a44c146178be2185a4f2c6a913c91ff62f987fc85cb17cc1724a8b89c62b0a543c6ad2041262e2f9898a827f18b409f498d8be22632056c5f901590c3e28181fe81f30c3c07c4439891e10e2515c0bf1455042608681089427197432b82a282fb284c0be8b7494ff14ec501cec5068524260188a3a8edf242456343b387661dba4dbc8c5140e108450148c78832109c46348ab885622aa45ac9bf136e108c45a47d58faa34641f883d71a4929ce1058b0294d73c941bf4a65831a1122524c465147f1dec39c407782aa03940068076947713b40f449a9931e2c74455425384a6093c12e8a4291df23bc4d448b3916e22c412b88ac8e331c6445c841f11651c6621587189473016c8334a3789ca361a519c0bf07ca3ce24acc2a312b20a72518c4e109b63612500c4dd09c613a472744fd89fa07fa4d0c20b20c5260e01983ff10a1094e5458253146523be4de8257133923ae121852c87f700a41fd8f02911b16ac446426984d223022b5c56b11e11ae613486b9119d1a6634c88eb11dd2566063810491d71094475490995761084484490587663d143b7c76f120907ee2e9811d015a1ff40fd494b94a63ac417547259f321c9249ac18d032a01bc73e4869926a0984434494188c63e12433d07910ce2a0249ac86904aa2922433c2551471217642e886690f3384c3038e1690bb21e412b885c91a70a6c14e85c70209223606883ce9107256412c894a8ea309d43a882f890d32a3c12c8a3690cb13a4845438d8d260e3242fc88310d2217a430c86510c1220e441825904aa2a1a432c86504c2260a441ca3104c228f2430c861111921a64348257110521965458255148520ae4158865151a0954523486590ca3ca2415c935112520a64a088d31056095c414498384b228ca4a0c8f11062095446c486b88e20f44204486190c2095c435493590ca21b2491c421147d247e21584231475221609088849203032420248e98b2a2bda464cd0f0b02342a461c69b065d21460648104909b2ba4428884d123d2146215842315ad213620f8910907713ec1a946a18d4224d23f6c3bb082d1eee344867b0d0e19cc3dd47c580be01740cd452d8a5a08ca3ddc50104051dbe20f89008ea3063415c474d84060872389c01902091a66215842914fd154e0c285528ad70b241678a5a858f00d42c6413f861609f409f41bb8ea21cba083c133020e012c0dd4107858e06ec0838047039915664e18255108d0b1e4d081bb8ad606ec46682c7020e156481985068ad7041c2b581bb14420b1c2ac903307cd15ae163856b0d3111e623c84a68e1b11ac22446998ce6041c2ac82c7204210a4347c9ed1392095442745e1885228222accef3058f041c16385590bc22304024883a8bc3156416381070bc201244a04639830a105a2f0c559058e041c2158049124515663398b55058d154e0ca80b6858f041c163856f07ce10ac283c699104d0f9e3e489f6858f06ec03f867307ce2884403880310b2233c50e856114020e5c7738335036e0bfc4a385070626279c5128559058d0f9e0dd810700fe19cc2a986810c72286c42a89cb0ff6232c2b081a7063e3d0c4fe84931dce0cd40c281b71286141c18989e3143e04dc34786210ffa276408685e107cd18e61c581bb00fe19cc3408ee7030a10ac46687df1e86107c46386178772105a283c6730612141c2b4c1830671141e33d82f903ae09f47a1415b88c6056a1c5c507119e0e2c50e450795b22cb450341bb8ad2041c0dd85711306078a0ddc133037512ae2928550837712ac3399021020e15a4283842b0375174e0e981d7056d15a6255867316a912ae09984ab020e14867798b0c8957041c5a28673161a3c7c3f68b3083df15a4474417b84b22712083c1ef0092041a088cb191199041e2b68563020e27fc249807f0ffe3c740f786730d02215c04b817b0a42233478f8b2f13ea276c18c81ad131a2844088861714420b0c20f8a1b037e12b42e984ab08d2)) (q (ReplayFast.packedGroup 6 0xb8c4ae4449889219bc253481b88da3a92329c545095224bc32984690bb51dae0a48aa88eab00b45c545b58282124c24689fc877b28fc23343ad852a0a3c17c436f8c5607bc2254141869a1d541d685b506de19cc33780370b5a19ac0bf81790cd21244246876b1fce0d8c0a0865308e23a5c1de896f0bb62b6c55b8187032a41b43578131150a0b8c48747bd8d561a942ed476b875a0dbc01b84eb0ce619bc1b181411d2e0e0405180a71ff11d5647383ac8c8715fc32188c28dbb0c1c3ad462f83820cca1d6c48f09221234317849106de1ac4247834d15a215fc01b86dd09d60eb236ec491091e206c1b786a70dba17f42da8673006e176c23b87bd0eaa2d5a36ec36f069a123c248848d159e1ab456946b588ee070c25446478c8e0b3c16188e08c8f23b41648a568b6b0dbc32386b50d4e1ab42da80370b4219c42d6866b091e05e43348491069a2b545418ad30dba2d4c227876b0eb60b0c7ca8a668ed7123c24882ff060e0c0c4b68e7114e11d6e3228fab11851b76248848f15a62434248848f006e10a42e38ab48c8f16d42478491091a18be1a68ace8b6b00dc2cf836f0ce619bc1b183bd8dba3a5a1d6c58119210dbe1a6836f09221234507436f869a123c24884a711ce191c23e8ad485c70c1c1714359898e13442ed42e388c63f744a041ef89d6255a01bc3ad03de1e3417181ef075a0d6401b84930ce219bc1b783a3077a12a40c1844b08920d441e1876b10162a521dec3ad08d607ba1d1c4691fee061425442e383de0eb4249849105c60e8c35688e715450e8e0f7878d07590b8e0f783ad006e124c24882e3074616d41de84a70a8a11b40c38e7b15490ef601b83a30b6a07bc1d6849309221a9c31743a383de3bcc1d6849309220dbc5488a7b08d2129c25486b103862a84130886e86df07bc47383ac85c707bc1d686730f1907be1d180370eb60b8c1d68491091a07bc1a68913156d07be17183ad06b21244246834d069e207455b862b077a07bc269836f1d2e063c238844a9553051400e4a9586d2134a3b5c3ef07d60f64620844318790b8e249848d09222a7c1d682e30ed5244e23884048ed700dc1d18493091a1d6c54a46dd831e0e4422643ad9226123c2488af1075a2b5436e8ad30d5a191a36ec491091e2bc41d68ad50dba00dc2da8ab508ee10121d6caf10dba00dc3b58815069a0eb240ac92f0bda18e23b5c8150dba105c0c2892f09522bc401b8477069a1daa40ac493091e19c434084a70a8a061c40a8e9710ff11dc54948158ce2129c2fa85ed0be22bc41ac803708ee123c3b588150ea91b76247849112262aa436e8af115a91b762488aa9091e00dc48986470d5a2b4c2da8ab50d622b447798a8308ee12a40e1826110fd191e7798491091e2a0c3358669094e4084319844f10fe25b41838b0b0dba1f1c32382610a6a161c5684b0b891e12447ab890d02fe05e44a0872b15692aa64898037069a10445548b0b204e1daa585c91315e31a9c23e84a688f31a9c23c4aa98926244c1a6848f1fd2070c4388ef314fa1cac358886784c22aa23dec493091e12441a8834f15391dae249848f075a2a4a3adc3ef18911d561b284d28c5f239c55243ad8926123c1d6462b8c5618bc26947438ac23a5a389c017003604121f9c0130e250eb655585b515590e8e01b876b074612442468c3d0c0e0f641d6842c874700dc1d1876b0af21364249848d0c0e1d0c1ce875b0eba1db43ce850d0a2a13e4102875507e60fac1e98c3318822ce45d087bd088603247848b1307951dae26c8af0874700dc26c83a315e2313a218c035011d0e8e01b876b10ce10c41ba83a309b22bc41f58c4088631364248848d06fe181c5788b0b18660d6c3a3876d0eaa10c41f983d902422ce461e802f10a211d423f891290cf13641bd8af1163d1dae01b83d310cd0e8e01b84d915e21d5458583a30ed52bfe3be846690cf124c2468aff0ea91d9e2498491091a2a8c4338a9e888f149c2948446875b1d9c1d649578a52134a3b4c02506b61d041a347598ed21eca1d1c759092612342c080af07450d86249848f00b6148c1b049138926123c248848d159e0d345534161810205823a1c493091a2d3c1ce87570e851d56248848d12ad122e74a8b6286b32d24245875506b20dd4619435989da2d9c1ac8c488eab2d242458493091a313c5b68b790eaa244a5bcce95169e0ddc6194b6d8916313c5a48037098a124c2468381189215e41ce875b0eda1ef6248848d0c0e10b41e983f307b22ce43de8c3c9693122c624848b006e2c7e62084930922123430383eb085a2bfe3b5875916d90d66249848f091a16041ce87550eba3a543ce8359096e0e9a245c03709161354578c491091a0fbc303834315fe10b21adc493091e0d6a245c03709aa122c1f78493091a2bc41a14b1787fe3cca578c7370eae244e2bf839c8f5f123c2468b788917122c48982bf0e7e1bc43d78b49005e0afc39d876d092212341f7842f024201341028864922732442768b80891702ac26a8493091a122c58f8346875b123c24885930759122e0148025003e131c2458af1162e2d2405a80b31d3a020c00e463b891e12442c983df0c76244c1d6463b891e123431d83df08c92e2e031801c96f318ec23247678ebe1d9a5bac05d00c63a5a5a7c493091e14741ac403798aa00dc5a780290926) (ReplayFast.packedGroup 6 0x15c44058d83093e13ac5bf800f00b6152432685c50ca2175c08384a70d16205c27f84d280b71fa42c085711016360c24f84eb00b6007c0128029197233bc1bc8d7307121afc2a880f10802133c6c08447003a10dc0418852871309640558571020e1afc29080f10f0a2bda02dc5811b0615c42758575068a1cd439d87371d2a1db43ab880d1ae6016c1cc8a3907f2351202dc49f16fa0e7c1c283890aa2130428b852b06a63514207805b085e0d7c095812508712036294855090171fa432b86bf10130ff42018d8119de00a447186de8fd3084c7cf47e187a60f5c1f487e10f7e361a3f0c7bf1b0241d46c147bf84262192167c57f0312405c432408d8afe16040468e75201a393c14c828f1a4e39b41f88129017a3ce425a8485054a0a9c1008dba811b0b3c04687bf00922422364c02500aa01e436486cf1d221cfc11184b3068d1efe276803103d2012c3df408d8b02381c276803103a215c421584291212012410d81071b321f84669808d1b86091c11d85218a42272a046c0611ffe14ac154858d049602342a847e189da16042b880af004a0d1439f86cf10aa213c835847907f2370a167c4ed006207a43058581009601243df82cf085610a416481290f920e6405782590f1a0de41bd87e91de61f845038295052610323f4cb0d1d3627aa3f0cef3066a27647f189ca8f932154779884a8f7f209c1cd826111963bcc460478f815e1e366718299194d1e1e6eb82991a011d0e6de8da105321d0c67b4767861e3c247b88ebf1ea91d0e1f880290e661cfc36b80e301c202f40a98ccc8da70a3c1468d2919c6394471983f10052054c369470d9e16038237fc1bd201240a236ec0ed0261161654389310099138e2b0883a865b028412540a381461d0a154c52b104905b608a8ee880a7041c2c2405195161bac38286ef0d9a1b9c37984e3004602bc2bf815f00f20994133816d00120144029823f03460cb425b851b03ea0aa41558f0c8db30d047aa46b987fa0f3a350c4ef03d1110e16b8316879f167c22183ce8cd707dc125415d826e0c140ae46698d5e3d6a0e2c979107225340e282551105081e4448255151102262718207047615fc044465385b208ec4e2464787ea29da321c23b129d179624c8fc48bc702843df45c18e461184310813705d60c1481f90391d562bbc2f185e50dfd105620a83528b6b1a8449245b3805e2daa251c5f304f20af2220c4a31f9611022d8c6b3066916be31686d88b3b1acc2acc1070b1514ee1888f228a1b172c30c44cb8bde186a263c67905f1026604c819a86b30dfc4cc838286530d6414e4269865209a2261c4e909ba381a23ec4db146d11b612581e28893075456b43419d5e3c22110c32502320884191c5ef057101f613b82b4804300840a9807c82db138c76f8a8a808b0d043448677089201142c4846c808b0d045fb816d06460c9419389c30582011445d446d86822fdc0b68323064a095c4ed804505822332191c689064e0c84586846d0b521e3a0b6c16f06460c941938321138e274c0b682a7046208bc5ef84cd212d11b619283270f920b0c2ac44498d1219dc19383210b12078a1a0c34120ba1e1c5e04341983241740b6816f064a0c9c4e1844917ee0a1c1a04449889205bc0f5821c889305bc623820f20ba05b4193898086830a9c5ef432986521ae20bfc4bb097205fc28685af0b6229fa0bfc4bb0f3a1e6439e87a5068616cc29d4179801e31b40bc8b7b0d0e066433a84950316126c2c5858102fe086c024824b1dce237c430417f82fe0e0c0bc8b7b1dda130c1a0837c82ff31b400785810d0e19d42c5817916f600c40cc8a3b04362eac125817f1ffe2f34171c23b139905fe0c5867503321a1c636800f0b02162c58a80b7164d05e65cb8c4282b717342e084d282833d0c2c5411785163afa01bc5b51de6050401b85ad0cd6124c247817f02f219a42488449153a29f4236847d155a131c2a2892f0ce22aac2658a9308fe257c18382e302b623e406a81171e75132e2278ef314fa16b423d83fd1d5e257c78a86470db911f623e85b4898f06fc47c81b912be0b8c43f446d8926050424785b51de629f425484a703861ac44338870889316d401b84cb098e13ac3218653030606fc38684a7089219bc225846d078a1672386c46b0b69194e32985b48c8716d4321865388d612a2321c141092616d4237849112ba060c0df889b0c862054224896108d210a44ad4643892216d42378141092625741e2846b006e132c2da84eb098e129c337844b0b3b1d541c144cb8b6a11bc0a08037092612442ce84cb0ca606fc321835112b9190e1a8846d8b6a11b47798141006e16b4335849302fe05e4334849114f62a9447b830705c62a4423484a70ece1ac41678643154116762da846f08da3bcc0a080370cd6124c0bf81790cd212443c6859d0b3e1c3453d895d0fc211a43b884a888df11bc1c747e1954a2a442d6846305c60c1c47b89311546262c3ad82c314bd1c3601b859b0b3e16742da8417031a1c323c6c5b508da3bcc0a080370b5a19ac249817f02f219a42488653037e06e440d878d101a204c3f487e110120edc171880a8f1b00dc2da8653030611b431584d30f1a11a4767446d8d4e11b4253478d806e16d42ed86ad0f19206e32981b9037e060c77985ad1036112423485db102a2a4453d8aa511ee))))) (q (q (q (ReplayFast.packedGroup 6 0x182c41f801d0f8a1e3c72b4125808e18bc4d581250b0e3dbc2a9412593560b2c2c382b509da1b8a002c2ff053a0374017808d00ae0814025804904360bfc14e832b0c1e18143058e571b7a0a9c0ec8e5f019200144288f230d3211bc0dc83cb095e3afc2b54005854e325464c80d506560f4c1ff81011cc6127c0a482d3025604940ed8005096a12e42cb83430e6a1cdc379875703ea07c41d2800b012608fc136879305b60602002c27104de001416c83450f0e1cdc2c687570f1a02bc1d241db8e221c2c39e86f506860d14258800103e9052638d87210e121cf41a18345096a001413840f981ba00bc19582ff011a015c2fe829901f2074c2818149040a012c0ed8d8107ae076415282c9209223142ec85c701e2134c78e801d1ea60786115824883b710044f488511e4611bc34c41d987ae16640608b650e221c2c3b2871d0762108c16941498a06074c14c802f001e0c3c3b38f0904863afc83683931b0201b41eb801d202a03c407586710766408402640f98656087469a820d054e03e405682b71e822b14091c6710d02162a07cc2ff0712268a06ec32b05fe023402b829f053616b40e8803109de1b8c1b880b119ee0834153838914b6268c025810711ba162c21586b114b102c605e802905fe0fc409480e31e721b4425a84e10e12121413982a705ae0b643a18dbb0552362a046c0570162381c3058e51011a35b40e8803105320a3c14a84ef1a36379c71586e302520cac6d38371041a0a9c1c489a300962372046c0b11c0e182c728805701ba38ac14582971bce346c05e8129004e084c3058e510bfa40dc37386ef0dd61c2436a87050dbe038c72383d307da167c72590731c9e023413884bb160d03760588e07042607643058e511c7e015c2fe82ff065603746f3829b0246391c07c8127949a1faa091c32b04261664060812304c6099c11c80af19ae049c373870904e20236153808d1b4d049e0ed81dd0966280449b8fff1b95048e06085990e021c0c38486e904e6076c0ee82d705b2008c5008dcb0552335a07cce07042638fc2cf84010b6641b44f4814906a23afc07c87030dd2077426a8a0120e60dba07cc26304ce08e4057904919ae369c030909b1b95037619582130c16394471f81d70522346c0138129206e1bbc37686eb0daa1c7c38286df05a6099c723808d015e03446d38cd7213600b416a8dca8163015c2fe86111c02183430386031c1602c4145828f052237d46a88d07042a009c81b86cb0dde1bac25b84b90f4a037470180f909d62bd470440f9842a40dc37587a50dce3a4470080270d9613cc26185a103ae134c0f080f91b823c447668dff0a52382207cce010b42009c36584f3042a40dc37587a503ae134c0f084f91b261bbc36a86e71d2213d425b84c317f62fd45fc804505ae2bec15981231b820b8416f87931d9a38240f785270a4a37fc34587c10ca208f443a83d301f20384093818083c33cdc2958dff14ea38220bbc2e1044608f4786412382ae0c14702853d07fa41cc70440f9824602ec2db40dd87b628aa058c6110c0e382c07c857301f207ac3088ddb0c0e382c70080571aa2130c10a823105fe0a5c6838027017a078436586e709721c241388273054a412411c8215004e078437587050dde1b5405e860d02ee099438a80b1015e2bcc06e832f07da1c92118c6111aa2085426180f90a0607ac0e98ddb0c0e382c301860d1c02015c14d8df503ba1b9c37586e91d221c243af87050f4a1aec1d384b7097213d41588dc10462333c0578af504ce0994704823909d614ac187904909a6012c02482a50b8e171419e830304dd0ac616c82e9044908c60178bf517f23804030801d0b6602e4701827104e60b5c16d82dd05521e4c1588e090e4e41141da8a750a7a39dc7c540f98c22181c7058e0100ae364c47784f901f235442619093074d03e6700803105320a542778d071bea03e40f4810700920bd4667858d011e017c11842f5815e054c41b40f9806207447e4803103d2041c025823101f2161c466842b0852286c23d8a08846337d46c98ddb048e0bd43298dc081f314ac07c816b92d608c4032824a81f339c407c816a87131aa419a83331e4619bc359818312a60be4527830514d90dc615a82b7032a39fc34084ff0b36105426982cf86e23a5a100c7fd09a5023615282c3209208e4131405b83ba1bac37487a50d760e9c25b8af480af015c02d8e3f0c22380202dc05700b614242bd86070c22385470b808d172e3552046c5fd05320a3c14a88c91bba37dc1f88029017a3ce41a484230e6a1cfc3af86d7208a039470781570b3e38441fe907280b7015c709860b1cae1efc6bc8299051e34846f583f1025202f479c84b5090a0a9415382011b59015e2c0808d00ae356c5cb8e0680af02342bf85810c16016c6b68e511c9e084c02b8e4b093e0b3c2bf85811c9e13ac2b88389073202bc12c8cd706f238e41fc8dcb14721b143e043898b0215fc72784eb0ae20e244068e38871316042bf8e4f09d615c41c481db206e077468d84b3096a0a5c1488e2b1bce24dc1fc8dca871315fc2c08e4f0ae21b9c74885510a56372c3e0823904ae08ec3e48da700920c3a02bc37b06ea335c71c80af0046015c53742cf8ca2195c32c84a7066a38ac19589f280b7182c302808d0b021a5c2fe82cf0fc21fa46c387e90b02) (q (ReplayFast.packedGroup 6 0x1e147fc8e7d01ea3b2200fc16d003d002e02b80ab0016005e5c288cc8017161c09689090b0e04b427681d1002e16740558005011a015c10281070436162c34686710d4a002c00e80c10a8e05de1a8811b02ed03062fe817c8043017474b400b81820a3c14c829515b2002c68780210e65002e26d800b068612e42ef84f909ea1cd45ca8b9919e236346c88709017a196c139871705ba1e42060c5fd01820f4c1c540e587de3892060c1b90bfa0d0c39a873f0e761cdc38486d70f5a1aec0e280e51bbe38942ca85bb03b20a4c6fc863f1c3e076c13980c11c360ffc1c541db8f4e0c0c1c58101127107667128ddf0b2a0a7c68780bd0c3a09cc0a6844281cb039428841c583720d0c143828d00160084072c4f90c0e3672010c73f0d9e1cd4748804f1b3237e4687802119a6018c0308e0d02ea370a005c3430e6e1aec39f86cf0e6a1bcc02780e50a22002c6cc8df91a1e07cc010823b19a601846e140e586861cfc39b86d70d9e1aec2888df91a1e00a4072802102ae334c1bd8e1e8373139426d8e248353136c5944177882e0f1c269412d802e16740558005011a04b40bb8205020e087428181a90f0a2bdc2c586750b0e21940a484eb03720de41c941b98ce2046c20b83c707761ef20d4c58b0cea19c410e8503209629340249049202a018c02e8e9706a63abc20987c5010a071a0bbc12d002e161c0558005011a01340bb8f4f021e3ffc4328d2d1a7208ec456842b133905de0e9830f1e12158c7b68785203504b600b858701560014046805704a2151c03b81d30a06134c2c7812d040a21946568d5b0292009426d859f0b8e16841a38d571a921cd41eb80c10ebe0ecc20783b0825b01342a9801e80ef043c4328cad1ab634b401284db09f228ba00fc1d30a06080478440178b0e02ac002808d002a005c00f802d005e00c4021854704a201dc2fe812d1156263a096c10f0db20d340be410f81ba34b41078d5a80ef01dc15085ab021e0d44472886b081901de2cf84d30282140c3de83d307fa0d1439f86d70d9e01dc43280dd842a2ba203bcd59195a355467480af00ed02ae05580c58d621562055cef3093a001404680570bfa04b405583d30852106c1eb83f107d20fbc478891115e2031406e84ef02ee096c4328d591aae260c67441778fca20c40d4808302a3355c2d98ce88157015c0468005025a02ac24e8ef3089e0e3c25484a70cde19cc353802d016a01340bb820510ca05446ad4177816a05dc42b4151805a113c25480b5009a081425386a70ce619bc1c78ef3093a136c1a187350e6e3a5435d87570a2212dc27c8151074a05dc7fc804f00c61e146a981c5200621a20bbc0b5030e113c4d2824b1ff207144348feb08b6285a0a8cd55134a3652055c057011a00140968ef3093a05440bb80ab009206a40dc84db0c0e0d0c39b8757074a385c2bb8d548373384c6ad83a51ede1d5c71187370fc506a643282bf042a1cdc7098757074905de23b8ac682a300b42548e1f016a136c0268343040a1cdc43286bb1ab214444d284f91b2d053e711820f1b3505265c38d5a825b03e4095849d1fd211dc395818703860dfc1c186710ce605240968e1f19a2384426d80af16620d0a0a4c4791de6225449388690846092456f834d00da0522096c72b0ce63fa40e1818708f63bcc096840f08462294414845b049624647c38f54825b1274779847b1fd2070c3958673025a19c40c38149069a0d8c4b8845b15a10526779899907463d54125885e825b061c036836b0492071422d8207148104ae7798a81120e108c0d48af115722b341a8834d152e04ac096844f0952070c563412d825a387c3038e20825b124c34d831908fe11ac4b38abf060e026c30f872f0e621d6c39386010c0e3bd43e583871c2504ae5788acd1de62a0434d88190b5a04ac227847f08d6259c55f83070c3e1d6a095c37f0706129c25480bb024b19c431c40f98852233206ec8750bb6166c2cf8d0d082e38640178299052e046c23f88d2818b344c70e8e21005e11fc4284005811a1efc00240bb8b3e07ba002c6110009003639b87390d761e945958510800b0014305800d051a0a446c3400d8c1600140068cef051e34a2006c0050c160374302860f03ae023402b85fd02520314018828f1c661b4c64a8c9907e200a439987350e7e3a4474a86d701c2038c0a8814f001a02e405d801d0eaa018472a8dd70a460d7411282230ab605da062c12907e203741518d61018a16841958d831012231483990290b0e2a0206ec28b050e361a002c08d000a353430581d1006237cc14c829509de34146f186e300520fc40948d8f018a37bc39981290e6a1cfc74886d701c2038c36f8153017237b4666801d0d7201846f481751b7d03161f881570e1a1cca002c08d000a031430580dd01f233bc01480bd07e204a452e40f98c1604ac10d8125054e03e206ec0c501ba04ac09282a5054e3c2407c412b9a2a0a546944125817a0fc40948f39096a121207ccda1052a04aa06eccef017a0fc40948f39096a121415282a71e1234d2062c60b018a0a6414b8d60818b361c1498e32800b003c02b82ff0656037401780f9053a07440028125041a04ac281830f0ece3c2427e8ebf1eaa0e4c7f6806d003a405406284c68257182c6de4125853a074464b802f01aa003c2fe8125009a40a4075812d025e) (ReplayFast.packedGroup 6 0x1e7439e80230002136c1a1407b8476332203cc1d100620074011800109b602c403c8daf09f2022404e85130f2a1e74748873d00f6023204ec611168d022601180791b5e13e400084db016214443ce873d0112023626d8af919b9022601180b100f236bc27c800109b614443ca8e9103a200c400e807b8eaa018472981751ba101e60e88031003a008c00084db0162160403c89dd011214543ce873d15f2330c02f805d00f502263088d9a80f705bc1a1873307ae0fa467c8db3034e36da03cc0230b020744018801d0002136c05884f90a221e7439e8af900f201841a18b29068e08ec0148d0307de0a646ec407989b613e4288879d0e7a0d0c39983ef19520a646724001804600046d48e4109f201ec6e681d500a2336404480791add02261d38fc107c101ee01180011b5213e472080b1047601ec6b78a01074e1e543cf86f30de23a4c0ef407b800236a411d80231c8216042c380b103a200c403d8cd9015e05ac4cf804910c501ee0e88031003a161c3a4899f0096236470481290c2234740c88a4680f300c45ad801c80a3075401682d480030224011857b09ae161c058808d09f214443ce87990eba1e9403c81d5000235a40288a751acd01e605880230af6022404684d709f214443ca8e910de600240008d3a801308ec28f89170012088a028cd690eaa32bc766853f015e34ec28b83a5074201b424e849f070a00746b583730082010c23888348003008c058857b09ae022404684f90a221e643d287951d220744018801d009e00043aa80610ec601e453a87b900a101e671b81751b9100062bd84d709f214443cc87a50f2a3a440008cd50c8637240368ed11c6d00060278b5b0af6135c27c85110f321e9453a879f0e0e1e743ae86cd0f2a1bcc57a80370a36146428f8cc7177e02bc2a083a100f20e94132826700f6027400084a1060e1d4c3a781f50e6219b41558774811b135c6d28d2f03a200c400e808d0a2a1e643d28a751b4601b46c4851f15e902363088d928113008c2bd84d70162077437486bb011a1452028c02d0eaa00740308dc6804702c40728a010112422c71f8da7188a31247278cd7015e15fc02880231516057c37786eb14521d7438287a5074209941338541013a06ec04d408981ca02c40168135003a0754044413580c2022609a8e3f1b4e393c0448dca826b280484540e58162039409a8153025a013c0bf806100c605a46b681891b0a34d46a28d3d146208ec1118e870a7d05a602f81b900c2161c0e481691b4e0b8c6e541c98b0e07160258047163505a6030801307a60fc41f483ef02d233dc1718d0082d304140b482991cc506e600781b90afe393c64783d707e20fa472e82cd1cc2069e75b8982825b04b40e8902e82ff05fc0c481a7070201b40e481b90afe02bc72786c91ba906e671f83f107de0b3414c8e56834f33842bf8cda82ff0f4c2c38381070601b40bf804700921f4441a417f87a605fc4cf804b11b210a420e8427148e28f452186ad0bda20541e7861282ff26c45938cc10476332a0a9c0e502a640b4096415383a200c4816801c826b03940a980a5025a07440188f52825b161c6b6818907ae0fc46c08cef0ffe16ca072c0b101ca0744018816b03a200c400e817f025a161c05881c9034e011c02488ad03c63bcc0e0899d067604d20d3c58716362c340258ef311762d1c4e5812908560b344e78191853218620bfc06d00c20e020b5cf5302a7041c125412d825a0744018801d0b0e02c44c88a0910ae041c02588cd034e053c030874900c601744e68e9704aa26c44ff89f5072e2e0a0a7c38107060d9c1b5848106aa113c241847713fe285c5118945143604e430f8693072e1102096c0490b0e02c44c840e58b0e35b40c48d8514620d0c39c87a50a7e3b34096851d1a8a00f40728d72825b35e429f8ecd0a3a35146b981d500da1d5400e8cb9008602bc42040e583aa01b400e40b181ba04b40bf814f025a05fc0c880e5040a07140dc81d90162384c1a1873f0d9e054a058c1d9041a36f40b58da1051e02c46c741539c4a37e427782991a1e054c7768cd283b30a546de820d1c4906e609680e502fe07140c8800b037208346d6857f06861cec39c87ad0f4a16e476585951b420a1c6c741b99c2639d41a1873b0e721eb43d285b91d9616546fc82871bbd06460a784e10389053e6dd820d029d05fe096820f02fe135c26d8da882ff04b4107819103720864072817f1b3a00c410286a0832316042bd8dae82ff181c10782191b36083c0bf8d9f0c7a16f40c8854082ff0d0c0bf8f608373083c10c812d052a0a4c00588ef1b2a33c40dc8d9d1b3639d40bf83fa82a702bc0a9807a839b17b420b40e581ca0fbc0e240e581ca07160e2820d041e381a0e2c8ef1b4d039607283f102d608646ce829919e10396106820f01c904b6102810f92120376096810f01ba34d2072c0e507e2343a072c29901c905ae67b82991b79043e106810e80ff092c753807f095504b610c810e81eb14ac0b540c189ca41ba00fc35113e2134a005c0050016012c023804100ee03042c38909021e151c128801e8183041c2be8b1b205206f41848ee70ce21bfc784810f0496091c0f480a5113901de02b800b0096264402b808d000a002c02080470096161c2ce810712120734432814909d603042a38077003f140c00f40c1a07a))) (q (q (ReplayFast.packedGroup 6 0x400a8115043a02c402881f10b0e04f40c3819502d607d402680af814202bc129820d116507d60ed800082d706540c3801b0002006400a8115043a02c4028807b0dba161c02680a104a605ac21088b2827b006c0008115043a02c409980510b0e07a41258253027a011c459842102d60eec104401b83a6006c00041e9800607a4111850303e9088e099800300a204540f8858701620004125813d002a094c02388b3015e083621381891f3a0772104c11b039907d60998619061e092429881f283d304cc00181c500a2161c74b81e906a617b40fa8f09202a081e01e857c83eb161c23641e98b0e140c23641c5802600640008503061e22bc0a2c78516b60922033c06500ce14ca001c7c3000501ee2f687ec8047029c16740038c32045410e81eb151e140c8258051009601240e38a4d1e32000c0e286a303d2186c1b686810bde17b41c990488007045452680430096081478c8619003a07d428b85fd03e2172c03d88650312081c28a87950f3a3a5439e8343068e000c0148023091210d40a28369089a0d7c1c0898319d5081e6c2909f04032be41a1873319720f5c67780231306360203dc1f103ba01ec1008b071c9d0806849851480f707c46b7807b1ad907d608a821d0a06293430c81f38b86173c26941f1940228c46b784d71ad907a62df85c909a5071600c81c500c61f1402f837d0912113420983cc838b0e0c1c0836b0911014608a81c5043a140c77b80510c320cec35781870996186c82486810bda17a41c9824903bf173c79b41dd83ba16041684051838a012c10280511de604542c380771442062450085871ce6077c1688e3e83bf00ac1c583d31f35077671f857f1c9d071602881c50002005400c801b009a06f473e81db81d604c20e2cf09038a076635784ca838b3c240288ef30b0e071433885f91dce06f40268057109907167848051038a004c37f804c838b161c7798051038a010402b81c994360b145104057805e010408a8189168e0b34109812900ae22e20e2c5031dee3c2418781d3009a007473f81bd1d5204c2028cef3064200f402481c116aa19c433986750d5e07140e9830f1e1202847828f830f0a09fc02841c58092011c2c380b1000207145a3815f0236105c06482cd0252002c45c41c5809201e44e0842b137906ee4de89b320420eec3388416822b06ec2c3800b1442161c08a81bb0092011c01886190f8613bc37180b1015d06ee5a381150092011c0dd862f200e0a4c5af8129059906ee0e281bb0c322d1c08a8049008e072409482cd0526212419589f6839323cc12e88b8838b2d1c08a8049008e13bc14c82cd052a04a4424862f0dc60cac05888b083772d1c308900d0c1615fc72b41b98372210a079c1b301e604c20dcc1b904be097443641b99126096c54641158b0e04542be81150016161c025821b032218643e18299052a2b1c0dc8b47059a2124094832b118106e6466810713ea215c12a89cd0496061c4978b18832327dc5a58a20822b002c2c38ef3022a012c10d800103220a6407881a78c320e2a0c8c587034e0cd43578190834f161c14a8619032328841668b470252233a08ac031009a40a40de829302622c6c0838195022a3c2412540cf819e05fe02880b682d726e44cd8257134d05a61dd840882bf1c6445a4153884a10644dd41358236105a04ece0307b2382a044c233045e14bc17c407b9f4e145203cc049008e22da011c3d707d235fc0648cec801b002c4e040018162008c00084db0112160404e800d068602c401180010112027403d84db2116160403c83e9026a32dc6998051165208ec6a1413580020fbc1f883d701120274058802309b601e42c0908b00f6003477e8003026a32ac65e8cb5194213e435c89e90a2232c421a848b0f2904d600083f107ae022404e80b10046136c845858100f2161c02881350a3e415c3d087a31d221bcc35d80090a2a184469641358b02136c6738d2b1a822ca44c182390389027601180890b0201e400084db0162027469b84f90a221e7439e8af9197601446a3823b1651027601182090001022603c80230002136c05880891b5e13e404e8511111e2d1a04ecd7b0056136c4a8408989b602c42bd84bd1a6213e428887950f3a3a44379873d001234fc0288af9196501ee2bd84db001a2be203cc079000201ec011857b03a200c400e84db0b0e02c404485150f3a1cf41a183d3013a270481680af008e208c0468245027902be0268a871069027626d857b016214543ce873d06860fbc1f483d707a61ccc57c8efd0f321e943ae804b009202745948239015e04d42138419106224441cb834d11f904d650d849d0d5a0e7430d838501cb13fc2f68352815f142c779882a813b02746628cfb1b6a260c6dc409d83a20a64651875514ea33ca044c0b100ed01ee011807b011218446ca408980f6008c03c857b03a200c400e800109b602c427c85110f2a022474886f30012181c1f8808d19fe0a646e9408d80a22d6a03dc02300f215ec058800109b6145404487950de63a440e88031003a0fc4046807b00c20274004829919fd027614c8cf480f715ec26d85150f3a1cf403d8af9197d01ee2bd84db0a2a1e7439e87950de60e040368347004a01ec749408d8002008c03c857b0162136c28a808907de1e543798e911b6213e40048dd300a2337c0128b088113) (ReplayFast.packedGroup 6 0x3c74269852b0491005e01080bb06ea101a002c1d32096140c77b803d00923c2418780a1001a000400281c116aa3c1433983791f063a6c06786d8801b3f240da819b016e020473f400580920c3c0508001000a070c254837b016d0016024830f01423c2401e804703a601440068005018e030c191838a801b01440248f09061e00f40e98001001a041c7c1801700da3c941bc85b3021618a44d782f90cb21974202401780920c3c784800d020e000400d85031dee074c00b8392801b01440008049061e006c784803d0a063bdc82581d300ee041c7c1800d0b16154426280791d360e4c36c8ebf082617e43458ff7011901e603683750b661012006c049061e00f40838f831e12074c338800d00da3c9473f810b05710036000803d009201dc30c86b7061e041c00d8f090a063bdc0e9800d07250146000804912120c3c00d80a11e1200f42818ef72096074c028807b00ee102420681071f06033c0c280ab0ce201e415c40ab8b4611c41ba83931d7e17e4345808d85e618d203dc01b020e01ec046868b0be617e4269839309d60082046c64d0c9e103203dc6510caa1032028c001007a01244848051061e3c242818ef703a6041c7c1807b003a25ac0a1869480f73c241878503044e01b40348fed07261b6475f888d0c4e284c22540519e120c3c0e98077020e3e0c0288ebf1d5e01e6068801d044e0c5c1514077861e006c0508f090a06074c27584d30aa217cc2cf8f7305021b6403680a280a33e0c2818ef71eaa0e4c7f6806d02160a82010c3750819006e292852b1f05005e2a7801e801b152c00f4005803a0584082400390ae1c3c50d40018b0e0144001800100920014005882a800b0454000821d009608140fb800500ee2d1a002c001022a08740fb804b000601442c380050002012c024800300a2161c00683830322233400b842908ee04aa006c01b001a0064000804b0092000c028858706ee0082033c4a9094e015e0c38673049100860c88ff9071e005a00dc00d0032000402580490006161c1c0837d1ff2120c23f850a801b0004021801b003a3d4c08381448003000c08a8587000204f40058a20800300840008f091d7e000c0288115001a06245a381dd02d60b340058289135a0cac424400d8006161c00640018042000c028858701620004056808d0236161c02382cb168e270403c842b085206ea010c00300a2006c08a8587004202c4000821d002a0064033804700ae3e5c27f83531fde078a033c021022a087400180510b0e023202bc58705962d1c56240219eaa008474d8067061d00867aa8021061e3dc40368391070a000c00d811503e2161c02b807b168e03a4426849d015635446aa839d0eae1cdc1a1873307ae0542055cb47042a381c7098e2300560e745978efc80f7000c02885870432084c03d8047011b002c0dc407b822a06246bc8d6d03e2161c426849d073a1d5c39b8343040204b202bcf090a063bdc8258003003604542c3807b0312015c0ee801d1cfe05ac1668e9d018e04bc15c815f009a19c4810407b93822b144dc816d083e106c4de89b301da3cea010cf5500360814025804300ce07dc7b8802100da007403b8b470006161c42680ab119e2b7420e8acb01e211dc20340778006014408a858700ee05fc2da4005800a16d2033c049040a000c028858700ee20aa010c2051eaa006c08a8f7100da16cc010818903ba05ac16640218a063d547b8802100960814001858700ee233c20e8adc8043010c00d806d003a045401083c1055a3cda010c205000604542c3807702fe2b2a001c01b0c3204cc05781eb0a062a3c03d8043011a053c7aa802100060344065859f064607148244003803601ec057814f1eaa044430c80490a0601442c3800300ce3dc4298815b158d019e281885d06ca056a001c13300f602bc0a78f550222019c02480510b0e3a5c74d818710ba24bc20384830005008600e87550041053e046807b008602bc099801b029e0824757801d0f0a41220a7c07b0222023408a8043009205fc09980510036161c563843f07761e1400e4111811a045403d804b009205fc09980510b0e10fc3c28ff902221ab4319408d822a01ec0258043009205fc09980510036161c0d9801d011a053c20e81e10d5a186c2f68a10829f007456389f510ae06b40a7408d8b0e20a40468b368367045430c807b0096010c024817f015e014400d85870366167c06880cb0646077c2f683bb0c361ab456381e18b0e04420efd0490c3207ac547850302663d540e2c39303be3dc20d9c019036641242f790148367082430c81eb151e140c0998eef0726170c099824903be1862033c1150c3201ec021804902fe02bc28181331e32014400d858700ce032406380c304120c8c7aa904901523a5c7b885c303bd019e00e85c30b9e134c4fa885700ce09540f089cc82ff06245cb81dc82d70fc47cf407b80a2161c103807a827b06241098b4680f703a40578f09061e07ac5478133009a02847c1807b036a08840bf407b815e0c3c09980e9009a3e0c050861903d62a3c78c8f0916ba1ab42f78503003607140f4801d050239fc2e6807b1e6e0e4a074c0510b0e011c2be40af80360454000821d002a00642c2813d015e39f40d980e9026102be08a821d026601442c3846d022a014410e80b100020054026858503e2161c0b580ae827b)) (q (ReplayFast.packedGroup 6 0x182407d8101114e246c22a8920823f003c0ab84dd01be0f4c5fd8c170056047c39f86f1042a416a0abc255151e07ac1298007046e08fc007844f0d0e066433a818b03262fec1088295067205cc60d8a630496055c496832b0096226212ac253000e08dc11f800f01be0f4c2278bfb0816315c4408be10b2a2c143d8870916420a9c243425396d208fe11f80290463001c00784db01be0f4c1188342847f003c26d80df07a60d2439b86bb047e08dc547825304aa28b41478bdc84ab001c00784db01be0f4c7af425381be113c206423f801e136c06f83d3069208c65b087370d76003c5168a8e81c316dc14586f6817f037c1e985b701c202fc118411b8a862552008c00f0a86137408d879d0f321cf43d282bf183608fc6288027002108fe3208ea308e608fa121c0f1003908fe61a8915178508f61058f9c82b3012c10040ff892a126409589b481bf037c0cb8675092a12640c586830262186c10040df81aa037c07f844f0cfa19d414b80110cc903fe0ac80ff047a23d207fc495092e03fc11f845108ae25f211fc497092a03fc4bb845d12e5037e11f83d507d6037c643423f82b224f424b823f08aa281211ec159092a125c11e8a5512c908f624a849708c2116c55e4027804e26820b8c4e50b0505660ac849502e208f41218457062a287a121c253047b05c40ac8497062a08f20b8c497140a05c4506831502b105c624a8453140d056624b815902e208f45068453140908f622e8451143105c60b884950932125c5078a150752281a0b8c171089e062c0c9817314d231a20b8c159089e062c0c9817314d20354815849502e208f41298243140d094e24a84971429090e24a849b08ae2ac4448839915d62bf461f83f50022321a11ec193089e40ac0ac8171092a126424b849b047a2a9c2878a9e847b05640c9844f205605c40c58173047a08fe24a8a06847b05c411e80d5092a125c22b83df07ba221c1cc8ae115fa004462b423d892a126424b8adb15ca0ea45644171893605c4228845315360e5c43e4171892e126c0b88397075505c643b845d11150566227818b032605cc33e86750cca19f433a80d502b200445cf81708463055c611422f881a1ddc202422589b213745c642238b26165461f822191022f820adc69f03ee0b940f281e700fa3c747f8412d825a1d4415c866f02b508662a3854b09a5084e2a4854f0bd5067e210819e841b3da48224151949a0542104c9b7118e232c20e8a0e840f11d4042836b06fd080648289030edd07d623484ad030a3fda0f8c4fb107904561f5811482db13440b641e98d5a1caa0f1c4ff082907862728646823313a423e407d823201f2011c565004500de01b8b3e83bf00dc61c41cf806e31ba0e2c03718d5070e01b8bfc838300dc5e341bb806e2dc20dcc037161d06d601b8c72836700dc62c41ad806e319a0d5c03718ed062611c80dd1ea505fe0d289868213073c084416d8be60a020b5c2c10e29057e7b88b888197032c0af80dd009209543eb40cb81961fd20b0c0371839057e065814f92c60372065c14f01963c1c40287df08561fea0adc185067105464cb80dc829f2c740a740cb83ae074419b80cb0651053e0eb81d10cd20a6c14e85d10e25037606e8126828b09140c3900481bb03740e981d51d8e03740a785ff028a056c0a887dd072e20420adc1d303a21cb20a2c0dd0bfe051440f825f0fb505460a280dd029e056c0a887da82b7051406e814f07360e644074151872a1f620a7c0a90ada11220a2c0dd207a074c0ea8245030e40d209ec4830202103206ec1d103a6037410e87ee81bb07440e980dc8277192c3338648825b19e433883090ad20be2095cf470dc9046e27c84dd0416144a08ac3ef07b23912088c3eb07d20f5472440ff88b2118c22f8ae481e719ec33140ed8bde03a6356861a81a30c147a6409d813a0fbc1eb8e1c819f063409840cb81f60a6a05dc2151f3d02de2f782b68163041c7c140af8d5e0cd2055c3052071023609d80ef02e501fe1f182a280f724e412d883680ef13ac010405188c206947c6400b888a18d2000c00b0002001635581330b150006000850d00150006002805100ee15f400080a100fd01de0f180518016001400083210d5e014403b8b1b098201fc77785ed0c26013403cc4eb0aa101de005818b0675014680f800a809b1494293868a80170014058800b132500b6083832c802f12241ac401384823f1c4b5400580263c240e98005008201441599014800b005c0098f09061e00142818001134a3cbc0168b4d001601344b58767051618644ca404d83a60a8c199829b09d6061c13c8020805b3c2403d8eaf08260d3403c830f0ac6162c35886710d561a94002804d005a3cbc4d28017002601dc1c58ff7062e0a8c1fe835880ef01e41878005009a005c009800100ee25ac7b9818f030e03fa03bc30f0ac601da03dc30f002e3fb47aa4079800a15f200bc0051e1209d40288f2f134a0c3c28181d3000206ac3b3829b1eaa13f41848e9b0afa005c03bc58b0d561ac41c5405180263c2400281d3008201dc7a8800b202a048c0dc40138a063bdc784830f000a412c0e9800100260294026816d1212262c010800b01e613ac30c8077037201441138f7280ef1bfc0de86711dcd01460e980a51316008427581b90ac6162c3528f73062e01a475b82a28043) (ReplayFast.packedGroup 6 0x4dc4f141fd844e0c5a0fdc76b0899059e06581670e2507b6275804d0c9a15420f5ce4310ca35f20b7c16f109d062e4668a11083a28220b7ca07073628220b5c4c50aa1039674b80e4829f07bc1bf41279e3a092a08dc1070491043e187850302bd042e742811a8023153c00840218142008203bc0a100ed03fe81e8ff0819b17e40fd40b58142399a01ec62d007902ce052818a814708640028150814317fc0a8409f808601240a8801c810f07ac07f40838ba64052040c23d03a60ad2035cd551f3e380201ec27d05ed007e7408416800b011c024801f000a041c58189a8803f0014355858b024e05ba00dc23f017100160238fa1020e0012006c081010e0072002c00d160600141a8817c801b2c0c7d6809f1252161c0878205007a020c0ff8f79003608cc0598273055208140ff8f790b0e043c494803d003608cc1398f2500d6027c19280a1001a094400f837e80d7028c7f6806b02160be2059c03d064a07fc050800d1ef23eb40918317044e405204fc205029d020e2c3803d0246043c128809f016a02cc04180cc813f154c4d784a3057a134c3e982770a52027a087c005020e043c5818fad13e6230421589f6821f3e84819810f000a08140b5824f03fa273a0b5cf091e9d043e002810f04ea05aa087c20503da043a13cc9cf139607f621588ba821f0814087858683db178c0fe416b919628744ec816b03d607b47a789ca80b30c0402c42758ee6287a07ec0ef01fa007207bc0f701d6007211ac4e1140614fa100cfc9046905be2ae855f040103fe0b780fe84e70be4113810a803f140c7748f550db2134c00f83c3091109c60c6806f1cfd09be27585da819b0c9473f801d004e033415e426d862e09d417e423583360c5a119c069046a08cc0a1856315ed08f611e82b884cf242c1bf417782ee24ca132c8d7123e2912131cddb1c1623a4513904484b738043048e4284af19642758255809a1542129c3671d2d03762b1823901ba0c9c35585eb017108fe2f285f509a508f62fb85f309a502fe44280be841b1654106423781ea091a118c00f054104fe2b38f1d027e08d20f9c6ab03e608be2f5861484530ccc19a81871f79037e17d863101bd088611086791239089602f808e844713b41fc40e181c2154208fc1eb02de047c159804d09a508862e586a30cc1085e11480df8196079c06f411b80c2046c7ed4211830e023208dc165023503862f580e08417136c591420183e6197a0f8ca4b0c3213ac2f5409f813e01bc00e40d58aba03520e5c0fb053d067e315844a8337051c0ccc1430039065e70081291a2d064e07580f7031104b613a83090259062e11381471f6609220bcc0310d41058e0b1802682e701a401341718bda186a003c00703e1004e0038012809b001c026400d800e003204cc0070131055e00387c482a7001c5ae412b800e3ada08fc0070b49046e0038ee081ff001c28040e1800e188a060c0071d3902e6003868a804f001c0cd4011800e074c32686510a921404269400f85da09d435e4007818202e4013800f000e004405c802707ae03fa060c00f0182009c008c0110056150c36540c1804e030426d800e8183003c2438027001e02e400383430e6e1aec2a1888f16c102e600780b9041e2a3a05cc027005202e47f0800e81731cdc35d8011004e003c2a184db212100460078487004e136c00880b916e6001c060812917fd02e653980268023009c008817901c20f5c27b8c68804f009c0708c57044602e408d8121001e136430385b90eb210ca08dc0b9004e19d424a84990d06126c08d8a9f11f6108c3098aae823730ec05c802701c2315c111801102f219d424a84970876072c77b84f30efe003c26c8607104216e457187b10f661e2c35d8357023630d42bc837518a102e601386750d06184c01380e118ae088c24c849b001e136430385b90f661aec08d80b9023e067c47f411f872a30ea05cc02718ae1364303822301c216e43d986bb023615c424a849b008e21cc61d4027804e2fec0078a8f042200440bc81970cea062c34181310c36100c02580b8804f2fec00881790cfa19d424a84990316064c08f820108062cec0078a8f0a8618440138b69052a0eb477384831e7a306a08fc6750d06186a060c01102f228cc63484f7110231e40608be281ff00440bc8b7712d22c92070c01102f21ea40708c5716a20f5c4b48c8681c31ea4008817907de0f6459d8969187d037e2d784d281ab151c2c440bf905e20b420f88328173125424c80ff0256054c4df40118172037c5478237001e0f4c0088b6114e62fea008c0bf151e02e411b80d5001e184414b801104622da205fc00f114602e411b80df07a6113c05f8b61182e2fec117858f02e102fe06f80b9001e08dc1128543089e08bc2c780bf111e121a05fc0b9046e003c11280df07a61e743cd873d0f5a0d0c5828c56817302e419f8129017d02e619f800f01be0f4c2278499092e2fec26d840d0b222a3c05c80e1047a2d82070c29501be0f4c0078bfb14f21cfc36b802920fe2fca05fc0bf067e047c06f8495092e175c07d8101113d02fe08f8a8f001e055c10584dd01be0f4c56090470dde02e436a863701c202fa08fc00f02ae137406f83d3089e047c10b817301aa2bcc2058f9d044105ce19f800f02ae047c10b86830cea185426e80df07a6125424b8f9d18ae)))) (q (q (ReplayFast.packedGroup 6 0x49419a40b1810a3f6c02e8033044a028c09583f2810b00cc0a880ef010a0072051c0a305060c9c19084f081471a240b940a18d623db2046c31d0632274a045c187032a04c2032c06507cd01ee310830500a101b613c801c80c308740004053840a000201ac27f053a09ec1798e88805b0524308860b1b0d005e00b8107046d005e01884ed0142005c33d8f1d00f609f41868198802f03fc2768245053e050c1258195147600d414980d31152088c29582f101ba0c2c0508187044e3fbc0168b0300a6005c59e811302f9014e1e283bf02b100d6276824501fe050c4548223014224a40cc402d89da02847b780350116014c154852b00c218a4186806d005a10c41bd811d011901b60fc806d09a5022e01a8f6f09da01ec3c2808b000a10c41bd821b011b08dc07f824b06160842045c4ed1ede05ac1fc821b016901ee2b184aa80a702c41bd8107006a1e1412482b50862061c18a808c809301240b88897008e014c025807a80a705c444b808b02e2225c0258171112e093c4c286b31286107c49f898d06a2028c029424f925605c444b804704be20da024c25d127a093c4a18ef30091097649e8171112e093c4c28942849f05c444b8047106e12741278171112e011c41b81af093a109420c8947127e17b41a6893b012e09744a4829b071a155c525894484bb17b448e4171857a2514141883702e2098449c41718576251c12e89430d5e05c415342bd820e0aec073894685770974215894284bf097c4a2425d820e3bcc5818049928a24e4130825d106e012449542a7884224fa127c39b128a250c00282a70ac21f9c1a682bb128e093c2d442bb883e24fa120c989119502660e3809883ab3abc20b81d5209107d623483b703ea12b433c877082170904085407b80f624aa14fc01904f625aa0edcb9113f1044e08981da85370a6c22f845d12910a6e50f8463128500f674f803c83db19e433781ec807b00f4269406b93ae01aa13cc0190776007a13ac1070cd613c210bc85916862882107c47700ce13c20ebc199046d07563408248810f021c101418f83f208720bbc4e31f59056e54c887b07322b2a08ec1d5023900261078008824f0284093413f8142056a005c527001504f63568170826b1a4c2e0411f898a05da009c0190025047609f852c8207085c06f40f383ae047a036c27d033100e601c800080d7287c50a845b128500e601c806b00da03cc27686a90666040c0b582230aa22aec0c180570a52112c1e48111109e282412c89c8820713b43548333066a05ac2a88abb030606143388529082e112c799827481e700e4276806b01e601b4779840d0586040c4f28223056a046615281c904b209e2036c18f007301b409e801505a604f4036837900d608142068fdf00723bcc16f80570392000c0f5828b0c162d1201cc40d02063f7c00a82050072129c33982cc807301c401c81c7056205f40e4811d069a0b74134828a80db01ac102815106fe01b4779853b066a279433982a3053a031c021809f014e0dac001813480db01ac1bf813d0232129c2548673030e010c0a882a312b2086403682d4823301ac08c413d827a01ac1c7838a826b0b6412d8134823313c408382a3053a0e2c0638151080a040c2d580ff057a07dc08c8218826b0a6c4bd897f08a625d2035c15106ea0dec03584ed134a0b143548ef31e460cd4199816b044615443388183030a061c7dd82bb00de07940be801f026a0b8c428829e85c7007c09a83ff053d0b16035818f934a079408384f10496091c07f8237031e2acc111406b80d63bcc19a82a3066619c40c2838b172605f2035c06b08ee0b1456342e193f21754511406b86ea0814151838b07a60ffc0be81c91d5e2c341348e9b000601aa02bc33500ae0cca16fc335066619cc818400380060b764008855073227f216dc9d110b6096451142d99c7a21946bb42b3831a065415942d5849213c2169c43d054503ce07984aa85a3276c13089d2859f029c1a942cd856a13c2165c4c102d6008214dc29b08c2115457342bd83f20af2164c27105710b160c882c50852230413088cc858b21642148826850b041c12384f084cb215450d826113e5096e43c860b0c22395a129c25b1c7d046614280b30405045608a81191ae213646b640a7803a029c12940bf84ca02fc12c884c850701240004245816a0a0c12242bf87fa2e3a132c265058a0afc46d42c584ca247c49142c392021032122c18904890a6e14d8aec857f107c21588d4857b2184414842b10550ad60c48248814f029c00e40f38ce603ca00dc01b082d002e32785a700150ace0378e80822b046427384dd1ca1044608881151c9a0f5c72d401b8cf21a04342801a82e719dc2c54065938e0b0c4e1404580ca05ca01cc04510ca00e200ac01516810ac60ab8fda8047008c1a942ab8556209a156c8cb13e60b044ec42aba11a212a153c943106e0e5c49d42a5904e1eac42c426384c6380a138c19504e10a6e22d8ae2851738044328d54850f38144328d58826b0a1457d813485031ac4395427f853a41ec15142778b8e0ee42044275911a0a7a139cdf510ca353a128c2970c31093e2a381f0848715840028b751fb5082630c86af0ba2186c2f68208847f0c242d8423d881210342388ef0800f02e400385fa8433040c121419985ee0be4113819882d713340b541ff9286) (q (ReplayFast.packedGroup 6 0x9ca006c4f1004e0044260816b09e20004083802f019600340108b2d09d600d4124400d802213040b582e109e20004017853501960124051804d0b5a0a44275814d00ee1f4c26982f7012206240c98fd5007a03c4033808d00fe2b1c086846302761f1c0068007084e07fa026c01102d613c40008107005e0a7406382b5031200d613a8034802313c4083802f0196013414885c50c9a00440eb404d813a013401c409d89e2041c01780cb01d6064c15a806981ee01a4095408f804a0f9a044ce3b10ca35d2012c50709e2041c2158024810b19e4040c289057101fe168884680cf2d6446640598a9a197406586550cae15242a7822f0506004c01c404d8196058a01ec05900c600f43e7819b0111006e2348084801f06c44e74007818a2bc4561801b0c320a0c7798151009a13b4007837b08ee11ac1ba800700260004030803900860c5c10080bb0cf219bc33d82ef0a8a03740c382492091001e003801380960002003c283001e0dd4235847715860134276816b00361864779800100c200e40298043062e0bc417682d700fe2c5c1f9810511d63fec0618013055e3a6c252800704d2103c04e400f8506013427684c11586006c30c8ef302a22d4c25384a900c200e4338866f0ce6060c0c28187062e023c00782b905fa412411382190b660444563404d8506154429483f902d60544026806706f611ac04081bf0096010449a8131162e03ca040c28300ce11ac23b8ac315760fe400d86191de6054400080390086080405d4067809a0a0c55d83f909822b0c00d86191de62d4c25480670072060c1368202809b0a0c1fc8ef30509006e275828302a22bc4026812316062ccc25786b11622035430d855f057e061400d8352809b0a0c578804d1de613ac1fc8284809b2bc427582831de601341fc816b01021ab4107826e810301e429484eb095615140ab872b030e039435f404d89d60a0c0a88123160612bc35880a1009a3d0c3dd81850b42020204ec28b013a056c016886504c502ee35f8039062e0bf4144888d0faa2b1a047c231062d021e6858d07010e3444000820510ca33a410d8d0f1a0e15e467884f9011e3294029820a811f33c427c8d070af2014c0b881a90f3208e411d87a519fa043c82b40879a0e0004102808710ca33a2043c2051a1e136c013821b19e213e4685858104161444652879506f23ffc7488d0902ea33f2031c059028e16bc269822d1f750086596802080bf060c067405d800a0544053403b80661ca201bc08704390036006818080670034363402b801a1b82014c00d0cd9009e08e8908804b2c0c2b7400d801a073c01281290385009600681df07e200a4248848d160200ea006c1df00c600dc012802b080200cc006802702ca04bc428400d804a00ac200800d02a20324019805d0039009e012802b08020034013818d00be023a013c02b0802167c7938413004d00360648033008e21440b3800c80c700dc0e780bb00c606ea05dc1ad07ae02ea042c1f50ce20212012c1df004a2e5c0dd40258056009414c8036804b06e40ef8025091e12340a581b5024e07141fb81950695049e0ef814b036a13840158127035a167c0dc8493091e0ff41f8817303661ae4838834d1dd5052e0e781df0372123c24684db029607141fb8155077a29da0a5c1df09b606e41ba87690365049e0dc81df07ca0ebc3b086c10e8a1dec39d8a51036a123c246835b03660dd45b781c4810b19bc0934063853200aa01dc4db069100ae0d5802b07de077a015c1df007606ac0a581b509be05840dc8063037600ac042834880c705840dc803b0356052c0da8063006e3ad4042c7351d2a2d3c1bb81b280c705840dc8283010900ee0d5814b036a05840dc81c50332077c31d87af035a1de43be8e950e762d3c3da8eb5036606ec01b806303a20214064803b000106660d583f503bd05860d5814b036a137c248848d03be00941f783490e761db4216860b0385052e0d5814b03be13940dc876903660dd40e28161039d065639d815515fd0586247848d03c20fd40ca873f0e7618fc378877d02c2119c0aa803705260f840dd4195891e12340f083f5149105ce1ad874114ed052e0d5814b091e12341bc837b038206cc0ef81c506c20fd43a38e950efa1cd42328eb50f6a18fc01b81bb052605820a5cfff0926123c1bc8e9b13f60aa41bd814a82e3135c0298ebc82c7084c48e415993aa0b04462411f83f2047a051c04903460684425404581460112003c0a3000d055e0518254829b028c0f641498146095a070c0a301c10136051804c8287028c0ab413581461e5a095c0a30255030605180c08173028c05c40278146009a093cff7076e2992092c461034a294c36d815c823f2cd409340118146004208ec21b002d0166024805903b500263ca8e910de60022087c5170a0903fe0a6867e81e70d0408740d3899a034a047c033011e0594051816281df123409a40dd8ba60b22069c4d1023d004e1938012817f032c0cc40b1855229aa056c21b0446005c4f284f081333afc07980ac810b02147ed806300ba00cc112828d05260a6405180b103961f0c06e80bf080a034c12185b1038e026415840dd88ee0a04069409983c6104c04c8f55056d034e01c837c817f02141498299051a02c40e58fdb13060dec02e82c70c32041c4d2824d0b0e13c405f80b58666) (ReplayFast.packedGroup 6 0x7c4025800702fa09dc1c5400f80aa1b0c4a7400d801a00040128e411c0238fc00781070506012c30880171f5a09a40fb83e6802f002c0c8400d802e0094720800f03a6041c07385030506186427580e10a5201f414b800c802f003c0838013002e00dc073819700b900de700800104d207dc0cb804c802f00940058e40801f0a0c6d280171b9208ec083824700020094720821d03ce3804422800f003613c477989e50a76179c16d8551009206bc2308fb50a5201ec3c08e370e9622843e6400f820e3eb409180e7001e3e3c032401780020094720821d03ca041c14180f50a56005c056823f1252039c11983ad04a60f9a012c5351c7e161c01d40238c320a540574021828a091a00ac0151de6281a00ac001109e006c1cd8b1d009209644e480af05ce0bfc189830913c22834310813714a60144092894b0f021e0c3fb87f913aa14dc29c894f0e4618943db80ef0df2408c2aa826b097d002e779828302a200541998ee70ce219cc35786b300160a5c14480010086008415c8fd70186029c0334021802a3b9c35786b313ca1304199800b052e0a4c184853b05063bcc29a8061040601240108fed00b1008673989e7144a01ec50e400b802a279477386b3098219cc14181510016017c0458113008204d4167400b8a76279400a8ee70d661abc1418151004a01e435f800b080e00847fc81430826008a012c025002a3b9c3578ef307150096005840c802b00540128251015d00964f28185030e06f40008015006e0c241448331008a130401c8025036e3bcc10e80690406011c058811a80d30004021828302a204fc15c868100ce029c74b80f106ea01a404840598006096a022c1bd000200540128185050605442a58fad1eda011410e87fd0f7500e64f28185030e06f400a8297006f00940008283066a16c433884c102d600e403b8291043a0ae4101402585060a4c14c86190b6200e200ac1bd000206dc0c38183033a279414181511de614d401b800b081a101c275859f008a13041fc82cb03de067c012829501be02bc19a868d002a000404f806f00e2006c16d804900d60a947c8817a804b0a0c0a880370002002c20684070b3e27942758045098207bc0c1819f030e0b2c2558043040a06dc779821d0406016433880830032029c01240598506054401b80010016103427584070b3e01144f2821d030e0b2c260820303de060c0cf84ab036e02641e88015802a0dfa022c6b3028100de0008187030a27941418151008a13ac02c85b10d6605044948f6d052a1ff401b405989d61afc0a682cb015e1abc0ec8295006d01160de8ef3034d002e00080451dce061c005404580b21acc26086730ce2010c025837500fa0a0c0a88ef3008a0b3c00c815100c5011635986730ce2010c023804b06ea01f4141815100b2021c779837b069a02042958079012200e4204806d0662104c022408182a20acc20b808109d60afa040c09102d20ad4033c00304b6085a005cee700b23bcc1ba807d036e0cd403381071f5a05ac26081830086011c0438353001619e420885f9089a122404b8408801706140c1828302a20dd41bd80b90292105c048800b00da0bc40374067866a0dd403e828300b2011c0438ef31dca3a5c1a6868100ce0524048823d054101f63578ee7030e186c09980e4808f011c201848107fe021c1ba837b0506020403e817709820d4a03ec001040a3bcc2078eaf016a0a4c0309049169a0a4c08a8289000602240f5825b041a01f2040c02f050605441a782df1d360a4c0309049010204b47d7408184e2020433886811dce06140c381d520a1011e0438ef306ea016404280472052208c81d8297012305bc12d8a0a810b3bcc29d848907e61c4c048833516aa3b9c14983091e5e060c0c2818712d616cc226867b010a3eb412484c10e99024629d87131de612243378091005e2142048c02f03f5021e2ce80870cba3bcc04886af1dce061c78c816b09820004083861902a6025e14a8077006d02461e9800100960e2a043c3d300b202bc2d8862f20521afc01c406d882201b203ecde51f3e352a034c3d310a2044201fc57f003500ee2bd801b80d2286c00d8ef3007e00ec03e86b509e101f600d813f000100fe0008107008e09d427880a503ee00fc03e8af68077282401d80f9144100ee0348a1b01da006e00d80131199006e4ed810d00d2286c77989f505820244024831d013a215c043801b1422108c0f48a208037068c578801b069a288c50b89ff013604e404b803a810f01a450d8ef313ea276c16081210122012450480db010e00bc428810501862824090842903160734510409d80d2286c5438a210d6a1782048c0691586286a034c001009623342138a09093a1f0c0e4406789da055a011c4c90045018e0be806d071501761418066809b0a0c283403d8ac2017201ac5f101a5009e26d8a34804b01ac00182d8804305ac260814e803f0fc40434011803e003400886ab0d6200842b783e7084a1a3a010c3e701f6009200fc55900190046000800d020e00bc06580270022062405480a50192063c2c58671003e0d4a008c0cb00020034083824900d22c0c008809f01fa071c06040118002009c09f80b300221314275827e8023041c1248001001a009c12580cb00d215340fc852b027e07cc13480cb000200340f98107160608141c5810100c6))) (q (q (ReplayFast.packedGroup 5 0x2e78087830f6e18943c08723035e1a74310815d015603444a58a61060a3aac78b8075017a253c13586fd0df61b543d680e3085616e2004cf010f0618940d7800f01b20342002c001000a00241028f9f00163554002800d00120814005857f002a356a006c009000a002c0038bb11ab9002600283d707d200241e9800b000e004c0008205001a21946ae400d80020814002800d050e21944c18d56801b00142708b97005e00146ab8cad008e214402780fe8017002c277803102f20a6414782950dc6012c00b802100361f0c057805d1e3202dc00680190056007c05f802500123fbc34882c100a227ac4ef85570c4200a4450403d883a27ba014c08d0e9e00a421385dd01d20ab200dc041003500862fe800b002e05e40258295000e010401a8b468017001c005900d002e15fc12d400b8002186410d8017007a010c779800b143a2794512853b0092294c12c8781139e1c8c0108229043e0c2417589e68087186400d40419de6086c1148032806b09a409f8018804f077400b4015846a12dc013401180220052019c01100c100ae008804c804b004402c401f80220152001c0110005006e0088044801b0044021400b80220102004c01f000b00247038d51042a0014704800d0986016a002c0051c0e00d40064009801a0024704800500361604703400980163704000821b1b26381c27c80088017002c0068011004900260048170801f118478087830f6e18943c087230f120e6c349831b0156298409b815d0c42252c03986450b2a042401580330126003a02ec00704410136009805c8017002c0028af1044500ee08f803a803300440264015802a27b2003c0070017000402580050032002c022805f0856017200cc7c3000a0064005804280330004025800500160064213805c80570c7c04a802a80c70a0c152401985060062030c283023100561418014806f00dc031401d806e007202fc28304c90166141807e80ab0a0c170405185060aaa001c2830005013614184f0808f00dc2d9404585060642021c283158d01061418e72807f0a0c413403d8506216201dc03709a500e61418844806f0a0c0a840358b02006a012c03f1c110066003800b04c9005e00d80118b0e001600889090022151c002815103e2002c08e804b011d004609185470a9600140a880170002012c10e80430a06134c008816d003200f40668f548023151c2a5800502a2140c26990490ac60044281810b0f0a00d40af40118ac6002c2a3800502a207c4003854d0022158c002815100c605f41c58019040e0d342418267056900460a8806300320ad40fe8010802f00042a3854b000a054410e850309a6) (ReplayFast.packedGroup 4 0x27940be838b082e3fdc1a685d9057e01ac0018020801f005c003800b00020cd43398333030e0614057853b05460964017895901e205f40198025003a185c018827e8017001c189800b143e2344006800e8017001c17f8309062201240068009003205f41c58117000b0f4c005800508560902005c007002e0c440248309119622fc45e801b073611840054019800e0bfc18483110092003400f8008801b08240034009802e200c40389e7143a002446740078002004c00b8007168e00d400b87c3003203b409e8051001a00ac130803c80331f0c00c803900a200341568427002e0984460401b8472006a00ac057002900b601d8014803f007c01640418452005201fc103002900e609f8014803308e400c403385ce0052018c227002900a61158014804f07e400a402584920052010cd77003f014c4328007004d006e0098017007e096400ac015003e00841848f06802b006c4e380210612006c4e380af002a272a010c0211176208c01088bb002a3e244e54021804227440128af11395009600a850d13a200867798021139606dc19d8014804301244e28ef3002e272c18287f30fe2002401c401b8036005a00fc017138e006e1308038802b127400980328023234450f800f88562892006c1590021002609b86910736118400480d702fd)) (q (ReplayFast.packedGroup 2 0x34031400180260004003800f13ca0044003800303ca079c007800506660cd40c181850ce219cc00580150082009c01f817d071600dc30b802900590016003800f0a7601241848009001600cc002838a8013002418289e6801f001c01180028017096400b4003801e001c00583350ce20ccc0c280af0a76) (ReplayFast.packedGroup 0 0x11de6001a000c0130002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25400 : (runProg 6 (evenMask 217) (s25400,get4 s25400 0) p25400).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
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
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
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
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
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
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [18, 27] [30] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6247 := (m.poolC false [18, 27] [46] 0 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6309 := (m.poolC false [20, 33] [30] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6481 := (m.poolC false [27, 51] [30] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h44 h86 h88 h90 h92 h98 h100 h102 h104 h116
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u99 := (R (R (R (R u100 (R Z1865 u98 98) 100) u104 104) u108 108) u116 116)
  have u68 := (R (R (R (R u100 (R Z1870 u98 98) 100) u104 104) u108 108) u116 116)
  have u67 := (R u99 (R u68 (R u65 Z118 65) 68) 99)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have u35 := (R u99 Z1765 99)
  have good : Claims4 f s25400 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4303 u22 22) u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z967 u67 67),(R (R Z5395 u22 22) u86 86),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨Z2172,(R Z6470 u92 92),Z2172,Z2172⟩,⟨(R u44 Z3074 44),(R (R (R Z7645 u92 92) u98 98) u104 104),(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨Z275,Z4890,Z275,Z275⟩,⟨Z1277,Z5735,Z1277,Z1277⟩,⟨(R u102 Z2391 102),Z6668,(R u102 Z2391 102),(R u102 Z2391 102)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u90 Z504 90),Z5036,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1503,Z6052,Z1503,Z1503⟩,⟨(R u113 Z2635 113),(R Z7079 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3545⟩,⟨⟨(R u15 Z741 15),(R (R Z5193 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),(R Z6223 u116 116),(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,⟨(R u24 Z2878 24),(R Z7280 u116 116),(R u24 Z2878 24),(R u24 Z2878 24)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4715,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1044 u22 22),(R (R Z5415 u22 22) u86 86),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u44 Z2249 44),Z6510,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3128 63),(R Z7684 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4916,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R u90 Z1338 90) u92 92),Z5825,(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨(R u44 Z2471 44),Z6884,(R u44 Z2471 44),(R u44 Z2471 44)⟩,(R u63 Z3274 63)⟩,⟨⟨Z565,Z5052,Z565,Z565⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6100,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2718 49),(R (R Z7155 u104 104) u116 116),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3586⟩,⟨⟨(R u15 Z760 15),Z5220,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6255 u98 98),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u113 Z2947 113),(R Z7350 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3810⟩⟩,⟨⟨⟨(R u100 (R u68 Z182 68) 100),Z4781,(R u100 (R u68 Z182 68) 100),(R u100 (R u68 Z182 68) 100)⟩,⟨Z1167,Z5500,Z1167,Z1167⟩,⟨Z2319,(R Z6555 u98 98),Z2319,Z2319⟩,⟨Z3197,(R (R Z7752 u98 98) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4941 u22 22) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1400,Z5845,Z1400,Z1400⟩,⟨(R u113 Z2525 113),(R Z6929 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3324⟩,⟨⟨(R u79 Z648 79),(R (R Z5083 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6144 u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2777 u22 22) u38 38),Z7196,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3661⟩,⟨⟨(R u79 Z792 79),Z5310,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2119,(R Z6310 u98 98),Z2119,Z2119⟩,⟨Z2994,(R (R Z7424 u92 92) u98 98),Z2994,Z2994⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4809,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1202 24),Z5635,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2364,(R Z6620 u116 116),Z2364,Z2364⟩,⟨Z3225,(R Z7849 u116 116),Z3225,Z3225⟩⟩,⟨⟨(R Z482 u26 26),Z4986,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1456,Z5863,Z1456,Z1456⟩,⟨(R u49 Z2547 49),(R Z7034 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3460⟩,⟨⟨Z697,Z5170,Z697,Z697⟩,⟨Z1897,(R Z6188 u92 92),Z1897,Z1897⟩,⟨(R u127 Z2840 127),(R Z7245 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3701⟩,⟨⟨(R Z888 u26 26),(R (R Z5356 u22 22) u86 86),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2143,(R Z6412 u98 98),Z2143,Z2143⟩,⟨(R u63 Z3025 63),(R Z7576 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4522,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z972,(R (R Z5400 u22 22) u86 86),Z972,Z972⟩,⟨(R (R Z2186 u98 98) u108 108),(R (R Z6482 u92 92) u116 116),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨Z3086,(R (R Z7650 u92 92) u98 98),Z3086,Z3086⟩⟩,⟨⟨(R u102 Z286 102),Z4895,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u90 Z1320 90),Z5744,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2397,(R Z6692 u116 116),Z2397,Z2397⟩,(R u127 Z3261 127)⟩,⟨⟨(R u15 Z513 15),Z5040,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u90 Z1527 90),(R Z6062 u98 98),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2658,(R Z7110 u92 92),Z2658,Z2658⟩,Z3553⟩,⟨⟨(R u79 Z745 79),(R (R Z5200 u22 22) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1981,Z6230,Z1981,Z1981⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7297 u98 98),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4736,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1064,Z5436,Z1064,Z1064⟩,⟨(R u44 Z2258 44),(R Z6524 u116 116),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3154 127),(R (R Z7690 u98 98) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4920,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1349,Z5829,Z1349,Z1349⟩,⟨(R (R Z2502 u104 104) u108 108),Z6899,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u44 Z581 44),Z5056,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1606,Z6108,Z1606,Z1606⟩,⟨(R u113 Z2732 113),(R Z7171 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3614⟩,⟨⟨(R u15 Z764 15),Z5264,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2084,Z6272,Z2084,Z2084⟩,⟨(R u113 Z2956 113),(R Z7360 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3816⟩⟩,⟨⟨⟨(R u100 (R u68 Z186 68) 100),(R (R Z4787 u22 22) u86 86),(R u100 (R u68 Z186 68) 100),(R u100 (R u68 Z186 68) 100)⟩,⟨(R Z1179 u88 88),Z5507,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2344,(R (R Z6559 u98 98) u116 116),Z2344,Z2344⟩,⟨Z3202,(R Z7758 u98 98),Z3202,Z3202⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4947 u22 22) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1404,Z5849,Z1404,Z1404⟩,⟨(R u113 Z2530 113),(R Z6939 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3372⟩,⟨⟨(R u79 Z659 79),(R (R Z5087 u22 22) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1736 u36 36),(R Z6159 u116 116),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u102 Z2787 102),(R Z7215 u92 92),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3668⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5320 u22 22) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2130 u97 97),Z6326,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3002,(R (R Z7446 u98 98) u104 104),Z3002,Z3002⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4853,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1235,Z5648,Z1235,Z1235⟩,⟨Z2375,(R Z6632 u104 104),Z2375,Z2375⟩,(R u63 Z3235 63)⟩,⟨⟨Z486,Z4997,Z486,Z486⟩,⟨Z1470,Z5869,Z1470,Z1470⟩,⟨(R u49 Z2551 49),(R Z7041 u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3489⟩,⟨⟨Z715,Z5176,Z715,Z715⟩,⟨(R u102 Z1905 102),(R Z6196 u98 98),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2849 127),(R (R Z7250 u98 98) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3726⟩,⟨⟨(R Z913 u86 86),(R (R Z5362 u22 22) u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u44 Z2147 44),(R Z6440 u116 116),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3045 127),(R Z7609 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4158⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4638,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z979,(R (R Z5405 u22 22) u86 86),Z979,Z979⟩,⟨(R u99 Z2229 99),(R Z6487 u92 92),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R u44 Z3091 44),(R (R Z7669 u92 92) u104 104),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z300,Z4900,Z300,Z300⟩,⟨(R u90 Z1324 90),Z5817,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6703 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z531 15),Z5044,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1538 90),Z6078,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R Z2670 u36 36),(R Z7116 u92 92),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3560⟩,⟨⟨(R u79 Z749 79),(R (R Z5205 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u99 Z2016 99),Z6242,(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨(R u49 Z2917 49),(R Z7332 u92 92),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3773⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4748,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1071 u86 86),Z5458,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u44 (R Z2267 u36 36) 44),Z6532,(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨(R u127 Z3165 127),(R Z7730 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u24 Z373 24),Z4926,(R u24 Z373 24),(R u24 Z373 24)⟩,⟨Z1366,Z5834,Z1366,Z1366⟩,⟨(R u49 Z2509 49),Z6909,(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 Z3298 127)⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z5070,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨Z1648,(R Z6122 u92 92),Z1648,Z1648⟩,⟨(R u113 Z2745 113),(R Z7181 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3619⟩,⟨⟨(R u15 Z768 15),Z5294,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2107,Z6286,Z2107,Z2107⟩,⟨Z2968,(R Z7382 u104 104),Z2968,Z2968⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4793 u22 22) u86 86),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1188 24),Z5596,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2349,(R Z6564 u98 98),Z2349,Z2349⟩,⟨Z3214,(R (R Z7767 u98 98) u116 116),Z3214,Z3214⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4951 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1414,Z5854,Z1414,Z1414⟩,⟨(R u113 Z2538 113),(R Z6978 u92 92),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3412⟩,⟨⟨Z683,Z5120,Z683,Z683⟩,⟨(R u100 (R u99 Z1799 99) 100),Z6168,(R u100 (R u99 Z1799 99) 100),(R u100 (R u99 Z1799 99) 100)⟩,⟨(R Z2801 u86 86),(R (R Z7228 u92 92) u98 98),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3686⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5326 u22 22) u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z2135 u97 97),(R Z6340 u116 116),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u90 Z3007 90),(R Z7472 u104 104),(R u90 Z3007 90),(R u90 Z3007 90)⟩,Z3884⟩⟩,⟨⟨⟨Z247,Z4878,Z247,Z247⟩,⟨(R Z1259 u26 26),Z5693,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u102 Z2379 102),(R (R Z6644 u104 104) u116 116),(R u102 Z2379 102),(R u102 Z2379 102)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u90 Z495 90),Z5009,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1482,(R Z5943 u116 116),Z1482,Z1482⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z7056 u92 92),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,Z3496⟩,⟨⟨Z719,Z5180,Z719,Z719⟩,⟨Z1913,(R Z6207 u104 104),Z1913,Z1913⟩,⟨Z2859,(R Z7256 u98 98),Z2859,Z2859⟩,Z3735⟩,⟨⟨Z939,(R (R Z5368 u22 22) u86 86),Z939,Z939⟩,⟨(R u44 Z2151 44),(R Z6451 u92 92),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3056 127),(R Z7630 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4253 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4662,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z988 24),(R (R Z5411 u22 22) u86 86),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u44 Z2243 44),(R Z6494 u98 98),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R (R (R Z3121 u92 92) u108 108) u116 116),(R Z7674 u92 92),(R (R (R Z3121 u92 92) u108 108) u116 116),(R (R (R Z3121 u92 92) u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z315 15),Z4910,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u90 Z1334 90),Z5821,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6707 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z550 79),Z5048,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6092 u116 116),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2701 49),(R Z7131 u98 98),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3579⟩,⟨⟨(R u79 Z755 79),Z5211,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2040,(R Z6247 u92 92),Z2040,Z2040⟩,⟨(R u49 Z2932 49),(R (R Z7340 u92 92) u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4765,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1129,Z5491,Z1129,Z1129⟩,⟨Z2303,(R (R Z6543 u98 98) u104 104),Z2303,Z2303⟩,⟨Z3182,(R (R Z7745 u98 98) u116 116),Z3182,Z3182⟩⟩,⟨⟨Z406,Z4935,Z406,Z406⟩,⟨(R Z1390 u92 92),Z5840,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u49 Z2515 49),(R Z6914 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3317⟩,⟨⟨(R u15 Z622 15),(R (R Z5077 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1656 u88 88),(R Z6131 u98 98),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2764,(R Z7190 u92 92),Z2764,Z2764⟩,Z3635⟩,⟨⟨(R u79 Z788 79),Z5300,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2112,(R Z6302 u92 92),Z2112,Z2112⟩,⟨(R Z2989 u26 26),Z7394,(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4797 u22 22) u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u24 Z1192 24),Z5604,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2355,(R Z6603 u104 104),Z2355,Z2355⟩,⟨Z3221,(R Z7832 u104 104),Z3221,Z3221⟩⟩,⟨⟨Z470,Z4963,Z470,Z470⟩,⟨Z1452,Z5858,Z1452,Z1452⟩,⟨(R u49 Z2543 49),(R Z6999 u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3451⟩,⟨⟨Z691,Z5145,Z691,Z691⟩,⟨(R Z1892 u38 38),Z6176,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2824 63),(R Z7234 u92 92),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3691⟩,⟨⟨Z864,(R (R Z5348 u22 22) u86 86),Z864,Z864⟩,⟨(R u44 Z2139 44),Z6348,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u90 Z3011 90),Z7488,(R u90 Z3011 90),(R u90 Z3011 90)⟩,Z4018⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),Z4886,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u90 Z1265 90),Z5707,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2386,(R Z6652 u104 104),Z2386,Z2386⟩,(R u127 Z3253 127)⟩,⟨⟨Z500,Z5031,Z500,Z500⟩,⟨Z1496,Z6036,Z1496,Z1496⟩,⟨(R u49 Z2598 49),Z7066,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3521⟩,⟨⟨(R u15 Z730 15),Z5187,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1960 102),Z6218,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2871,(R (R Z7275 u104 104) u116 116),Z2871,Z2871⟩,Z3742⟩,⟨⟨Z950,(R (R Z5372 u22 22) u86 86),Z950,Z950⟩,⟨Z2155,(R (R Z6455 u92 92) u98 98),Z2155,Z2155⟩,⟨(R u127 Z3063 127),(R (R Z7640 u92 92) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4287 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4305 u22 22) u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z969 u67 67),(R (R Z5397 u22 22) u86 86),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z2181,(R Z6472 u92 92),Z2181,Z2181⟩,⟨(R u44 Z3079 44),(R (R Z7646 u92 92) u98 98),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u102 Z277 102),Z4891,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1280,Z5738,Z1280,Z1280⟩,⟨(R u102 Z2392 102),Z6670,(R u102 Z2392 102),(R u102 Z2392 102)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u90 Z505 90),Z5037,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1504,(R Z6054 u92 92),Z1504,Z1504⟩,⟨(R u113 (R u99 Z2636 99) 113),Z7080,(R u113 (R u99 Z2636 99) 113),(R u113 (R u99 Z2636 99) 113)⟩,Z3546⟩,⟨⟨(R u79 Z742 79),(R (R Z5195 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u104 104),(R Z6224 u116 116),(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R u102 (R Z1976 u98 98) 102) u104 104)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7287 u116 116),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4721,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1046 u22 22),(R (R Z5416 u22 22) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u44 Z2252 44),Z6512,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3151 127),(R (R Z7685 u92 92) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4917,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R u90 Z1340 90) u92 92),Z5826,(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨Z2478,Z6885,Z2478,Z2478⟩,(R u127 Z3291 127)⟩,⟨⟨(R u44 Z569 44),Z5053,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6102,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2719 49),(R Z7156 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3589⟩,⟨⟨(R u15 Z761 15),Z5236,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2055 u36 36),(R Z6256 u98 98),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u113 Z2952 113),(R Z7354 u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3811⟩⟩,⟨⟨⟨(R u100 (R u68 Z183 68) 100),Z4782,(R u100 (R u68 Z183 68) 100),(R u100 (R u68 Z183 68) 100)⟩,⟨Z1168,Z5503,Z1168,Z1168⟩,⟨Z2326,(R Z6556 u98 98),Z2326,Z2326⟩,⟨Z3199,(R (R Z7753 u98 98) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4944 u22 22) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1401,Z5846,Z1401,Z1401⟩,⟨(R u113 Z2526 113),Z6930,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3325⟩,⟨⟨(R u79 Z656 79),(R (R Z5084 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6148,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7198,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3663⟩,⟨⟨(R u79 Z793 79),(R (R Z5314 u22 22) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2121,(R Z6312 u98 98),Z2121,Z2121⟩,⟨(R u90 Z2995 90),(R (R Z7431 u92 92) u116 116),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4810,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 (R Z1204 u22 22) 24),Z5636,(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,⟨Z2367,Z6627,Z2367,Z2367⟩,⟨Z3226,(R Z7850 u116 116),Z3226,Z3226⟩⟩,⟨⟨(R Z483 u26 26),Z4987,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1464,Z5864,Z1464,Z1464⟩,⟨(R u49 Z2548 49),(R Z7035 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3465⟩,⟨⟨Z702,Z5173,Z702,Z702⟩,⟨(R u102 Z1899 102),Z6190,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2841 127),Z7246,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3703⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R Z5359 u22 22) u86 86),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2144,(R Z6424 u104 104),Z2144,Z2144⟩,⟨(R u63 Z3031 63),(R Z7585 u116 116),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4622,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z974,(R (R Z5401 u22 22) u86 86),Z974,Z974⟩,⟨(R Z2187 u98 98),(R (R Z6483 u92 92) u116 116),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u44 Z3087 44),(R (R Z7651 u92 92) u98 98),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u102 Z288 102),Z4897,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u90 Z1321 90),Z5747,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2401,Z6696,Z2401,Z2401⟩,(R u127 Z3263 127)⟩,⟨⟨(R u15 Z517 15),Z5041,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u90 Z1532 90),(R Z6063 u98 98),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2665,(R (R Z7111 u92 92) u104 104),Z2665,Z2665⟩,Z3555⟩,⟨⟨(R u79 Z746 79),(R (R Z5201 u22 22) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2001,Z6231,Z2001,Z2001⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z7304 u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4740,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1065,Z5441,Z1065,Z1065⟩,⟨(R u44 Z2261 44),Z6526,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3162 127),(R (R Z7694 u98 98) u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z353,(R (R Z4921 u22 22) u86 86),Z353,Z353⟩,⟨Z1350,Z5830,Z1350,Z1350⟩,⟨(R Z2503 u108 108),Z6901,(R Z2503 u108 108),(R Z2503 u108 108)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u44 Z584 44),(R (R Z5057 u22 22) u86 86),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u24 Z1617 24),Z6110,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2733 113),Z7173,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3615⟩,⟨⟨(R u15 Z765 15),Z5265,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2095,Z6280,Z2095,Z2095⟩,⟨(R u113 Z2958 113),(R Z7361 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3817⟩⟩,⟨⟨⟨(R u100 (R u68 Z187 68) 100),(R (R Z4788 u22 22) u86 86),(R u100 (R u68 Z187 68) 100),(R u100 (R u68 Z187 68) 100)⟩,⟨(R Z1180 u88 88),Z5587,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2345,(R (R Z6560 u98 98) u116 116),Z2345,Z2345⟩,⟨Z3203,(R (R Z7763 u98 98) u116 116),Z3203,Z3203⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4948 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1411,Z5850,Z1411,Z1411⟩,⟨(R u113 Z2531 113),(R Z6943 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3375⟩,⟨⟨(R u79 Z660 79),Z5091,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1737 u38 38),(R Z6160 u116 116),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u102 Z2791 102),(R Z7220 u104 104),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3680⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5323 u22 22) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2131 u97 97),Z6328,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u90 Z3004 90),(R (R Z7450 u98 98) u116 116),(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4855,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1248,Z5650,Z1248,Z1248⟩,⟨(R u102 Z2376 102),(R Z6639 u104 104),(R u102 Z2376 102),(R u102 Z2376 102)⟩,(R u63 Z3239 63)⟩,⟨⟨(R u90 Z488 90),Z5005,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1471,Z5870,Z1471,Z1471⟩,⟨(R u113 Z2572 113),Z7045,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3491⟩,⟨⟨Z716,Z5177,Z716,Z716⟩,⟨(R u102 Z1906 102),Z6202,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2850 127),(R Z7253 u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3727⟩,⟨⟨Z917,(R (R Z5365 u22 22) u86 86),Z917,Z917⟩,⟨(R u44 Z2148 44),Z6447,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3049 127),(R (R Z7615 u104 104) u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z4190 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4646,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z981 24),(R (R Z5406 u22 22) u86 86),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u99 Z2230 99),(R Z6488 u92 92),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R (R Z7670 u92 92) u104 104) u116 116),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z305 15),Z4901,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u90 Z1331 90),Z5818,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6704 u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z539 79),Z5045,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 Z1539 90),Z6080,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R Z2671 u36 36),(R Z7117 u92 92),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3561⟩,⟨⟨(R u79 Z750 79),(R (R Z5206 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2027 u104 104),Z6244,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2920 49),(R (R Z7333 u92 92) u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4749,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1072 u86 86),Z5460,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u44 (R Z2268 u36 36) 44),(R Z6539 u98 98),(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨(R u127 Z3166 127),(R Z7731 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u68 Z380 68),Z4931,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1382,Z5835,Z1382,Z1382⟩,⟨(R u49 Z2510 49),(R Z6910 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3299 127)⟩,⟨⟨Z618,(R (R Z5073 u22 22) u86 86),Z618,Z618⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z6124 u92 92),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨Z2750,Z7184,Z2750,Z2750⟩,Z3620⟩,⟨⟨(R u79 Z785 79),Z5295,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2108,Z6288,Z2108,Z2108⟩,⟨Z2971,Z7386,Z2971,Z2971⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z4794 u22 22) u86 86),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u24 Z1189 24),Z5597,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2351,(R Z6566 u98 98),Z2351,Z2351⟩,⟨Z3215,(R Z7801 u104 104),Z3215,Z3215⟩⟩,⟨⟨Z455,Z4955,Z455,Z455⟩,⟨(R Z1415 u26 26),Z5855,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u113 (R Z2540 u97 97) 113),(R (R Z6979 u92 92) u116 116),(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,Z3417⟩,⟨⟨Z688,Z5124,Z688,Z688⟩,⟨(R u99 (R (R Z1817 u67 67) u97 97) 99),Z6170,(R u99 (R (R Z1817 u67 67) u97 97) 99),(R u99 (R (R Z1817 u67 67) u97 97) 99)⟩,⟨Z2806,(R Z7230 u92 92),Z2806,Z2806⟩,Z3688⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5341 u22 22) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2136,Z6342,Z2136,Z2136⟩,⟨Z3008,(R Z7473 u104 104),Z3008,Z3008⟩,Z3885⟩⟩,⟨⟨⟨Z249,Z4881,Z249,Z249⟩,⟨(R Z1260 u26 26),Z5700,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u102 Z2382 102),(R Z6647 u104 104),(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u127 Z3250 127)⟩,⟨⟨Z496,Z5010,Z496,Z496⟩,⟨Z1491,Z6030,Z1491,Z1491⟩,⟨Z2594,Z7060,Z2594,Z2594⟩,Z3498⟩,⟨⟨Z720,Z5183,Z720,Z720⟩,⟨(R Z1923 u97 97),(R Z6208 u104 104),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2860,(R Z7269 u116 116),Z2860,Z2860⟩,Z3737⟩,⟨⟨Z940,(R (R Z5369 u22 22) u86 86),Z940,Z940⟩,⟨(R u44 Z2152 44),(R Z6452 u92 92),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3057 127),(R Z7631 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4255 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4674,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z999 68),(R (R Z5412 u22 22) u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u44 Z2245 44),(R Z6496 u98 98),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R (R (R Z3122 u92 92) u108 108) u116 116),(R (R Z7675 u92 92) u116 116),(R (R (R Z3122 u92 92) u108 108) u116 116),(R (R (R Z3122 u92 92) u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z318 15),Z4913,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R u90 Z1335 90) u92 92),Z5822,(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6708 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z551 79),Z5049,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6094,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2705 49),(R (R Z7134 u98 98) u116 116),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3581⟩,⟨⟨(R u79 Z757 79),Z5216,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2050,(R Z6248 u92 92),Z2050,Z2050⟩,⟨(R u113 Z2940 113),(R Z7341 u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3797⟩⟩,⟨⟨⟨(R u68 Z179 68),(R (R Z4768 u22 22) u86 86),(R u68 Z179 68),(R u68 Z179 68)⟩,⟨(R u24 Z1130 24),Z5495,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2304,(R (R Z6544 u98 98) u104 104),Z2304,Z2304⟩,⟨Z3194,(R (R Z7748 u98 98) u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4937 u22 22) u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1392 u92 92),Z5841,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u49 Z2518 49),Z6915,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3320⟩,⟨⟨(R u79 Z645 79),(R (R Z5080 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z6132 u98 98),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R Z2774 u38 38),(R Z7192 u98 98),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3637⟩,⟨⟨(R u79 Z789 79),Z5301,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2113,Z6306,Z2113,Z2113⟩,⟨(R Z2990 u26 26),(R Z7395 u116 116),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4798 u22 22) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1199 24),Z5605,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2358,(R Z6604 u104 104),Z2358,Z2358⟩,⟨Z3222,Z7839,Z3222,Z3222⟩⟩,⟨⟨Z472,Z4964,Z472,Z472⟩,⟨Z1453,Z5859,Z1453,Z1453⟩,⟨(R u49 Z2544 49),(R (R Z7019 u104 104) u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3452⟩,⟨⟨Z694,Z5165,Z694,Z694⟩,⟨(R Z1893 u38 38),Z6182,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2826 63),(R (R Z7235 u92 92) u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3692⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R (R Z5349 u22 22) u86 86),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u44 Z2140 44),(R Z6402 u92 92),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3012,(R (R Z7568 u92 92) u98 98),Z3012,Z3012⟩,Z4034⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),Z4887,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u90 Z1267 90),Z5726,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2387,Z6660,Z2387,Z2387⟩,(R u127 Z3254 127)⟩,⟨⟨(R u90 Z501 90),Z5032,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1497,Z6038,Z1497,Z1497⟩,⟨(R u113 (R u99 Z2632 99) 113),Z7067,(R u113 (R u99 Z2632 99) 113),(R u113 (R u99 Z2632 99) 113)⟩,Z3522⟩,⟨⟨(R u15 Z731 15),Z5188,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1970 102),Z6220,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u24 Z2872 24),(R Z7276 u104 104),(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3745⟩,⟨⟨Z952,(R (R Z5392 u22 22) u86 86),Z952,Z952⟩,⟨Z2156,(R (R Z6456 u92 92) u98 98),Z2156,Z2156⟩,⟨Z3068,(R Z7641 u92 92),Z3068,Z3068⟩,(R (R Z4298 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4306 u22 22) u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z970,(R (R Z5398 u22 22) u86 86),Z970,Z970⟩,⟨(R (R Z2183 u98 98) u108 108),(R Z6480 u92 92),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨(R u44 Z3081 44),(R (R Z7648 u92 92) u98 98),(R u44 Z3081 44),(R u44 Z3081 44)⟩⟩,⟨⟨(R u102 Z282 102),Z4892,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1287,Z5739,Z1287,Z1287⟩,⟨Z2393,Z6671,Z2393,Z2393⟩,(R u127 Z3259 127)⟩,⟨⟨Z507,Z5038,Z507,Z507⟩,⟨Z1510,(R Z6056 u92 92),Z1510,Z1510⟩,⟨Z2652,(R Z7104 u116 116),Z2652,Z2652⟩,Z3547⟩,⟨⟨(R u79 Z743 79),(R (R Z5196 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1977,Z6226,Z1977,Z1977⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z7290 u116 116),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4731,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1048 u22 22),(R (R Z5417 u22 22) u86 86),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u44 Z2254 44),Z6520,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3152 127),(R (R Z7686 u92 92) u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4918,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1341,Z5827,Z1341,Z1341⟩,⟨Z2496,(R Z6889 u92 92),Z2496,Z2496⟩,(R u127 Z3292 127)⟩,⟨⟨(R u44 Z575 44),Z5054,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6104,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2727 113),Z7162,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3596⟩,⟨⟨(R u15 Z762 15),Z5245,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z2056 u36 36) u38 38),Z6264,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u113 Z2953 113),(R (R Z7355 u98 98) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u68 Z184 68),(R (R Z4784 u22 22) u86 86),(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R Z1176 u88 88),Z5504,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2327,(R (R Z6557 u98 98) u116 116),Z2327,Z2327⟩,⟨Z3200,(R Z7755 u98 98),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4945 u22 22) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1402,Z5847,Z1402,Z1402⟩,⟨(R u113 Z2527 113),Z6931,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3326⟩,⟨⟨(R u79 Z657 79),(R (R Z5085 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6156,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7199 u116 116),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3665⟩,⟨⟨(R u79 Z794 79),(R (R Z5315 u22 22) u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2122,Z6320,Z2122,Z2122⟩,⟨(R u90 Z2998 90),(R Z7432 u92 92),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4811,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 (R Z1205 u22 22) 24),Z5637,(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨(R Z2369 u38 38),Z6628,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3227,(R Z7852 u116 116),Z3227,Z3227⟩⟩,⟨⟨(R Z484 u26 26),Z4989,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1465,Z5865,Z1465,Z1465⟩,⟨(R u49 Z2549 49),Z7036,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3467⟩,⟨⟨Z708,Z5174,Z708,Z708⟩,⟨(R u102 Z1900 102),(R Z6194 u98 98),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2846 127),Z7247,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3704⟩,⟨⟨(R u90 Z904 90),(R (R Z5360 u22 22) u86 86),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z2145,Z6428,Z2145,Z2145⟩,⟨(R u63 Z3036 63),(R (R Z7590 u98 98) u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4626,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u24 Z975 24),(R (R Z5402 u22 22) u86 86),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R (R Z2188 u98 98) u108 108),(R (R Z6484 u92 92) u116 116),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨(R u44 Z3088 44),(R (R Z7664 u92 92) u116 116),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u102 Z291 102),Z4898,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u90 Z1322 90),Z5750,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6700,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3264⟩,⟨⟨(R u15 Z518 15),Z5042,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1533 90),(R Z6064 u98 98),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2668 u36 36),(R Z7112 u92 92),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3557⟩,⟨⟨(R u79 Z747 79),(R (R Z5203 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2002 u35 35),Z6232,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R Z7320 u92 92),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩,Z3767⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4745,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1069,Z5443,Z1069,Z1069⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6528,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3163 127),(R (R Z7715 u104 104) u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u24 Z356 24),Z4922,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1362,Z5831,Z1362,Z1362⟩,⟨(R Z2504 u104 104),(R Z6905 u92 92),(R Z2504 u104 104),(R Z2504 u104 104)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u68 Z593 68),Z5058,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u24 Z1624 24),Z6112,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u113 Z2739 113),(R Z7176 u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3616⟩,⟨⟨(R u15 Z766 15),Z5266,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2104,(R Z6282 u116 116),Z2104,Z2104⟩,⟨Z2965,(R (R Z7380 u104 104) u116 116),Z2965,Z2965⟩,Z3823⟩⟩,⟨⟨⟨(R u68 (R Z188 u67 67) 68),(R (R Z4791 u22 22) u86 86),(R u68 (R Z188 u67 67) 68),(R u68 (R Z188 u67 67) 68)⟩,⟨Z1181,Z5591,Z1181,Z1181⟩,⟨Z2347,(R Z6562 u98 98),Z2347,Z2347⟩,⟨Z3208,(R Z7765 u98 98),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4949 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1412,Z5851,Z1412,Z1412⟩,⟨(R u113 Z2534 113),(R Z6968 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3378⟩,⟨⟨Z671,Z5099,Z671,Z671⟩,⟨(R u100 (R u99 Z1796 99) 100),Z6164,(R u100 (R u99 Z1796 99) 100),(R u100 (R u99 Z1796 99) 100)⟩,⟨(R u102 Z2793 102),(R Z7224 u116 116),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3683⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5324 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2133 u97 97),Z6336,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3005,(R Z7451 u98 98),Z3005,Z3005⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4857,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1256 u26 26),Z5651,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2377,(R Z6640 u104 104),Z2377,Z2377⟩,(R u63 Z3247 63)⟩,⟨⟨Z489,Z5007,Z489,Z489⟩,⟨Z1478,Z5871,Z1478,Z1478⟩,⟨(R u113 Z2574 113),Z7049,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3493⟩,⟨⟨Z717,Z5178,Z717,Z717⟩,⟨(R u102 Z1907 102),Z6204,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u127 Z2852 127),(R (R Z7254 u98 98) u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3729⟩,⟨⟨Z922,(R (R Z5366 u22 22) u86 86),Z922,Z922⟩,⟨(R u44 Z2149 44),Z6448,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3050 127),(R Z7620 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z4191 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4654,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z983 24),(R (R Z5408 u22 22) u86 86),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u99 Z2235 99),(R Z6490 u92 92),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R (R Z3119 u92 92) u116 116),(R (R Z7671 u92 92) u104 104),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z308 15),Z4902,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1332 90),Z5819,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6705 u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z544 79),Z5046,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u90 Z1545 90),Z6088,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R Z2673 u36 36),(R Z7125 u116 116),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3572⟩,⟨⟨(R u79 Z751 79),(R (R Z5207 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2038,(R Z6245 u92 92),Z2038,Z2038⟩,⟨(R u49 Z2921 49),(R (R Z7336 u92 92) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4750,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1074 u86 86),Z5462,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2295,(R Z6540 u98 98),Z2295,Z2295⟩,⟨Z3175,Z7732,Z3175,Z3175⟩⟩,⟨⟨(R u68 Z390 68),Z4933,(R u68 Z390 68),(R u68 Z390 68)⟩,⟨(R Z1388 u92 92),Z5838,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u49 Z2511 49),Z6911,(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u15 Z620 15),(R (R Z5075 u22 22) u86 86),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R Z1654 u88 88) u92 92),Z6126,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨Z2753,(R Z7185 u116 116),Z2753,Z2753⟩,Z3632⟩,⟨⟨(R u79 Z786 79),Z5296,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2109,Z6290,Z2109,Z2109⟩,⟨Z2977,Z7387,Z2977,Z2977⟩,Z3845⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4795 u22 22) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1190 24),Z5601,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2352,(R Z6567 u98 98),Z2352,Z2352⟩,⟨Z3217,(R Z7816 u116 116),Z3217,Z3217⟩⟩,⟨⟨Z459,Z4960,Z459,Z459⟩,⟨(R Z1416 u26 26),Z5856,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2541,(R (R Z6994 u98 98) u104 104),Z2541,Z2541⟩,Z3418⟩,⟨⟨Z689,Z5125,Z689,Z689⟩,⟨Z1871,Z6172,Z1871,Z1871⟩,⟨(R u63 Z2811 63),(R (R Z7231 u92 92) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3689⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5345 u22 22) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u44 Z2137 44),Z6344,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u90 Z3009 90),(R Z7486 u116 116),(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z3886⟩⟩,⟨⟨⟨Z258,Z4883,Z258,Z258⟩,⟨(R u90 Z1262 90),Z5701,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u102 Z2383 102),(R Z6648 u104 104),(R u102 Z2383 102),(R u102 Z2383 102)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u90 Z497 90),Z5011,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1494,Z6032,Z1494,Z1494⟩,⟨(R u49 Z2595 49),(R Z7061 u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3500⟩,⟨⟨Z721,Z5185,Z721,Z721⟩,⟨(R u102 Z1958 102),Z6210,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u24 Z2869 24),(R Z7272 u104 104),(R u24 Z2869 24),(R u24 Z2869 24)⟩,Z3739⟩,⟨⟨Z941,(R (R Z5370 u22 22) u86 86),Z941,Z941⟩,⟨Z2153,(R (R Z6453 u92 92) u98 98),Z2153,Z2153⟩,⟨(R u127 Z3061 127),(R (R Z7633 u92 92) u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4270 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u97 97),Z4678,(R (R (R u65 Z34 65) u67 67) u97 97),(R (R (R u65 Z34 65) u67 67) u97 97)⟩,⟨(R (R (R Z1018 u88 88) u92 92) u116 116),(R (R Z5413 u22 22) u86 86),(R (R (R Z1018 u88 88) u92 92) u116 116),(R (R (R Z1018 u88 88) u92 92) u116 116)⟩,⟨(R u44 Z2246 44),(R Z6507 u104 104),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R (R (R Z3123 u92 92) u108 108) u116 116),(R Z7677 u92 92),(R (R (R Z3123 u92 92) u108 108) u116 116),(R (R (R Z3123 u92 92) u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z320 15),Z4914,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R u90 Z1336 90) u92 92),Z5823,(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨Z2454,Z6710,Z2454,Z2454⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z557 79),Z5050,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6098,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2706 49),(R Z7135 u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3582⟩,⟨⟨Z758,Z5218,Z758,Z758⟩,⟨(R (R Z2051 u36 36) u38 38),Z6250,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u113 Z2943 113),(R Z7342 u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u100 (R u68 Z180 68) 100),Z4769,(R u100 (R u68 Z180 68) 100),(R u100 (R u68 Z180 68) 100)⟩,⟨(R u24 Z1132 24),Z5496,(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2305,(R Z6547 u98 98),Z2305,Z2305⟩,⟨Z3195,(R (R Z7750 u98 98) u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4939 u22 22) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1393,Z5843,Z1393,Z1393⟩,⟨(R u49 Z2519 49),Z6916,(R u49 Z2519 49),(R u49 Z2519 49)⟩,Z3322⟩,⟨⟨(R u79 Z646 79),(R (R Z5081 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6140,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2775 u22 22),Z7194,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3639⟩,⟨⟨(R u79 Z790 79),Z5307,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2115,Z6308,Z2115,Z2115⟩,⟨(R Z2991 u26 26),(R Z7396 u116 116),(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4806,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1200 24),Z5606,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2360,Z6608,Z2360,Z2360⟩,⟨Z3223,(R Z7840 u116 116),Z3223,Z3223⟩⟩,⟨⟨(R Z480 u26 26),Z4980,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1454,Z5860,Z1454,Z1454⟩,⟨(R u49 Z2545 49),(R Z7020 u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3456⟩,⟨⟨Z695,Z5166,Z695,Z695⟩,⟨(R Z1894 u38 38),Z6184,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2834 127),(R Z7236 u92 92),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3694⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R (R Z5350 u22 22) u86 86),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2141,(R Z6404 u92 92),Z2141,Z2141⟩,⟨Z3018,(R (R Z7571 u92 92) u104 104),Z3018,Z3018⟩,Z4038⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),Z4888,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u90 Z1268 90),Z5727,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u102 Z2388 102),(R Z6662 u116 116),(R u102 Z2388 102),(R u102 Z2388 102)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u90 Z502 90),Z5033,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1499,Z6040,Z1499,Z1499⟩,⟨(R u113 Z2633 113),(R Z7070 u92 92),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3524⟩,⟨⟨(R u15 Z732 15),Z5189,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u104 104),(R Z6221 u116 116),(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R u102 (R Z1971 u98 98) 102) u104 104)⟩,⟨(R u24 Z2874 24),(R Z7277 u104 104),(R u24 Z2874 24),(R u24 Z2874 24)⟩,Z3746⟩,⟨⟨(R Z964 u67 67),(R (R Z5393 u22 22) u86 86),(R Z964 u67 67),(R Z964 u67 67)⟩,⟨Z2168,(R (R Z6467 u92 92) u104 104),Z2168,Z2168⟩,⟨Z3071,(R Z7642 u92 92),Z3071,Z3071⟩,(R (R Z4301 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4307 u22 22) u86 86),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u24 Z971 24),(R (R Z5399 u22 22) u86 86),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R (R Z2184 u98 98) u108 108),(R (R Z6481 u92 92) u116 116),(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨(R u44 Z3085 44),(R (R (R Z7649 u92 92) u98 98) u116 116),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z284,Z4894,Z284,Z284⟩,⟨(R u90 Z1319 90),Z5740,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u102 Z2394 102),Z6672,(R u102 Z2394 102),(R u102 Z2394 102)⟩,(R u127 Z3260 127)⟩,⟨⟨Z512,Z5039,Z512,Z512⟩,⟨Z1516,Z6058,Z1516,Z1516⟩,⟨Z2656,(R (R Z7108 u92 92) u98 98),Z2656,Z2656⟩,Z3551⟩,⟨⟨(R u79 Z744 79),(R (R Z5197 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1980,Z6228,Z1980,Z1980⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z7291 u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4735 u22 22) u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1063,Z5432,Z1063,Z1063⟩,⟨(R u44 Z2255 44),(R Z6522 u116 116),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3153 127),(R Z7687 u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4919,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1343,Z5828,Z1343,Z1343⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6898 u116 116),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u44 Z578 44),Z5055,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6106,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2731 113),(R Z7170 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3613⟩,⟨⟨(R u15 Z763 15),Z5262,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2083,(R Z6268 u104 104),Z2083,Z2083⟩,⟨(R u113 Z2955 113),(R (R Z7359 u98 98) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3814⟩⟩,⟨⟨⟨(R u100 (R u68 Z185 68) 100),(R (R Z4786 u22 22) u86 86),(R u100 (R u68 Z185 68) 100),(R u100 (R u68 Z185 68) 100)⟩,⟨(R Z1177 u88 88),Z5506,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2342,(R (R Z6558 u98 98) u116 116),Z2342,Z2342⟩,⟨Z3201,(R (R Z7756 u98 98) u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4946 u22 22) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1403,Z5848,Z1403,Z1403⟩,⟨(R u113 Z2529 113),(R Z6936 u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3327⟩,⟨⟨(R u79 Z658 79),(R (R Z5086 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6158 u116 116),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u102 Z2782 102),Z7200,(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3666⟩,⟨⟨Z810,(R (R Z5316 u22 22) u86 86),Z810,Z810⟩,⟨Z2125,(R Z6323 u104 104),Z2125,Z2125⟩,⟨(R u90 Z3001 90),(R Z7445 u98 98),(R u90 Z3001 90),(R u90 Z3001 90)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4852,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 (R Z1208 u22 22) 24),Z5638,(R u24 (R Z1208 u22 22) 24),(R u24 (R Z1208 u22 22) 24)⟩,⟨(R Z2370 u38 38),(R Z6631 u104 104),(R Z2370 u38 38),(R Z2370 u38 38)⟩,(R u63 Z3232 63)⟩,⟨⟨(R Z485 u26 26),Z4990,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1466,Z5868,Z1466,Z1466⟩,⟨(R u49 Z2550 49),Z7038,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3488⟩,⟨⟨Z714,Z5175,Z714,Z714⟩,⟨(R u102 Z1901 102),(R Z6195 u98 98),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2847 127),(R Z7249 u98 98),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3725⟩,⟨⟨(R u90 Z905 90),(R (R Z5361 u22 22) u86 86),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z2146,Z6436,Z2146,Z2146⟩,⟨(R u63 Z3037 63),(R (R Z7594 u98 98) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4126 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4634,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u24 Z977 24),(R (R Z5404 u22 22) u86 86),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2189,(R Z6486 u92 92),Z2189,Z2189⟩,⟨(R u44 Z3090 44),(R (R Z7667 u92 92) u104 104),(R u44 Z3090 44),(R u44 Z3090 44)⟩⟩,⟨⟨(R Z294 u86 86),Z4899,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u90 Z1323 90),Z5751,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6702 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z519 15),Z5043,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1536,(R Z6075 u104 104),Z1536,Z1536⟩,⟨Z2669,(R (R Z7115 u92 92) u116 116),Z2669,Z2669⟩,Z3559⟩,⟨⟨(R u79 Z748 79),(R (R Z5204 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2003 u35 35),Z6234,(R Z2003 u35 35),(R Z2003 u35 35)⟩,⟨Z2912,(R Z7329 u116 116),Z2912,Z2912⟩,Z3769⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4747,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1070 u86 86),Z5457,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6530,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u127 Z3164 127),(R Z7716 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u24 Z369 24),Z4924,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1364,Z5833,Z1364,Z1364⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6907 u98 98),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u68 Z602 68),Z5062,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨Z1629,Z6120,Z1629,Z1629⟩,⟨(R u113 Z2744 113),(R Z7178 u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3618⟩,⟨⟨(R u15 Z767 15),Z5292,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2105,(R Z6284 u116 116),Z2105,Z2105⟩,⟨Z2966,(R Z7381 u104 104),Z2966,Z2966⟩,Z3830⟩⟩,⟨⟨⟨Z194,(R (R Z4792 u22 22) u86 86),Z194,Z194⟩,⟨(R u24 Z1187 24),Z5595,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2348,(R Z6563 u98 98),Z2348,Z2348⟩,⟨Z3211,(R (R Z7766 u98 98) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4950 u22 22) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1413,Z5853,Z1413,Z1413⟩,⟨(R u113 Z2536 113),(R (R Z6972 u92 92) u98 98),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3380⟩,⟨⟨Z677,Z5115,Z677,Z677⟩,⟨(R u100 (R u99 Z1797 99) 100),Z6167,(R u100 (R u99 Z1797 99) 100),(R u100 (R u99 Z1797 99) 100)⟩,⟨(R u102 Z2796 102),(R Z7227 u92 92),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3684⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5325 u22 22) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2134 u97 97),(R Z6338 u116 116),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u90 Z3006 90),(R (R Z7471 u104 104) u116 116),(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z3883⟩⟩,⟨⟨⟨Z244,Z4877,Z244,Z244⟩,⟨(R Z1257 u26 26),Z5661,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2378,(R (R Z6643 u104 104) u116 116),Z2378,Z2378⟩,(R u127 Z3248 127)⟩,⟨⟨(R u90 Z491 90),Z5008,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1480,(R Z5942 u116 116),Z1480,Z1480⟩,⟨(R u113 Z2576 113),(R Z7050 u116 116),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3495⟩,⟨⟨Z718,Z5179,Z718,Z718⟩,⟨Z1911,(R Z6206 u104 104),Z1911,Z1911⟩,⟨Z2855,(R Z7255 u98 98),Z2855,Z2855⟩,Z3733⟩,⟨⟨Z937,(R (R Z5367 u22 22) u86 86),Z937,Z937⟩,⟨(R u44 Z2150 44),(R Z6450 u92 92),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3051 127),(R Z7627 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4194⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4658,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z985,(R (R Z5409 u22 22) u86 86),Z985,Z985⟩,⟨(R Z2238 u108 108),(R Z6492 u92 92),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3120 u92 92) u108 108),(R (R Z7672 u92 92) u104 104),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4905 u22 22) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1333 90),Z5820,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6706 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z545 79),Z5047,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1550 u86 86),(R Z6091 u116 116),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2700,(R (R Z7130 u98 98) u104 104),Z2700,Z2700⟩,Z3575⟩,⟨⟨(R u79 Z753 79),Z5209,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2039,(R Z6246 u92 92),Z2039,Z2039⟩,⟨(R u49 Z2930 49),(R Z7339 u92 92),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4752 u22 22) u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1075,Z5463,Z1075,Z1075⟩,⟨Z2300,(R (R Z6542 u98 98) u104 104),Z2300,Z2300⟩,⟨Z3177,(R (R Z7741 u98 98) u104 104),Z3177,Z3177⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4934,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1389 u92 92),Z5839,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u49 Z2514 49),Z6913,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3316⟩,⟨⟨(R u15 Z621 15),(R (R Z5076 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1655 u92 92),Z6128,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2755,Z7186,Z2755,Z2755⟩,Z3633⟩,⟨⟨(R u79 Z787 79),Z5299,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2110,Z6292,Z2110,Z2110⟩,⟨Z2986,Z7393,Z2986,Z2986⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4796 u22 22) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1191 24),Z5603,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2354,(R Z6568 u98 98),Z2354,Z2354⟩,⟨Z3220,(R (R Z7831 u104 104) u116 116),Z3220,Z3220⟩⟩,⟨⟨Z460,Z4962,Z460,Z460⟩,⟨Z1447,Z5857,Z1447,Z1447⟩,⟨(R u49 Z2542 49),(R (R Z6998 u98 98) u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3420⟩,⟨⟨Z690,Z5137,Z690,Z690⟩,⟨Z1885,Z6174,Z1885,Z1885⟩,⟨(R u63 Z2814 63),(R Z7232 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3690⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5346 u22 22) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u44 Z2138 44),Z6346,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u90 Z3010 90),(R Z7487 u116 116),(R u90 Z3010 90),(R u90 Z3010 90)⟩,(R (R Z3986 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4884,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u90 Z1264 90),Z5704,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u102 Z2385 102),(R Z6651 u104 104),(R u102 Z2385 102),(R u102 Z2385 102)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u90 Z499 90),Z5030,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1495,Z6034,Z1495,Z1495⟩,⟨(R u49 Z2596 49),(R Z7065 u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3517⟩,⟨⟨(R u15 Z726 15),Z5186,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u102 Z1959 102),Z6212,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2870,(R Z7274 u104 104),Z2870,Z2870⟩,Z3741⟩,⟨⟨Z948,(R (R Z5371 u22 22) u86 86),Z948,Z948⟩,⟨Z2154,(R (R Z6454 u92 92) u98 98),Z2154,Z2154⟩,⟨(R u127 Z3062 127),(R (R Z7636 u92 92) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4285 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4710,Z35,Z35⟩,⟨Z1023,(R (R Z5414 u22 22) u86 86),Z1023,Z1023⟩,⟨(R u44 Z2248 44),(R Z6508 u104 104),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3127 63),(R (R Z7682 u92 92) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4915,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R u90 Z1337 90) u92 92),Z5824,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R u44 Z2465 44),Z6712,(R u44 Z2465 44),(R u44 Z2465 44)⟩,(R u63 Z3273 63)⟩,⟨⟨(R Z562 u67 67),Z5051,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6099,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2707 49),(R Z7136 u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3585⟩,⟨⟨(R u15 Z759 15),Z5219,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6254 u98 98),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u113 Z2946 113),(R Z7343 u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u68 Z181 68),Z4773,(R u68 Z181 68),(R u68 Z181 68)⟩,⟨(R u24 Z1136 24),Z5497,(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2318,(R Z6548 u98 98),Z2318,Z2318⟩,⟨Z3196,(R (R (R Z7751 u98 98) u104 104) u116 116),Z3196,Z3196⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4940 u22 22) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1399,Z5844,Z1399,Z1399⟩,⟨(R u49 Z2524 49),(R Z6925 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3323⟩,⟨⟨(R u79 Z647 79),(R (R Z5082 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6143 u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7195 u104 104),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3641⟩,⟨⟨(R u79 Z791 79),Z5308,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2116,(R Z6309 u98 98),Z2116,Z2116⟩,⟨Z2992,(R Z7420 u116 116),Z2992,Z2992⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4807,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1201 24),Z5626,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2361,Z6616,Z2361,Z2361⟩,⟨Z3224,(R Z7841 u116 116),Z3224,Z3224⟩⟩,⟨⟨Z481,Z4984,Z481,Z481⟩,⟨Z1455,Z5861,Z1455,Z1455⟩,⟨(R u49 Z2546 49),(R Z7021 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3458⟩,⟨⟨Z696,Z5167,Z696,Z696⟩,⟨(R Z1896 u38 38),(R Z6186 u92 92),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2837 127),(R Z7237 u92 92),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3697⟩,⟨⟨(R Z887 u22 22),(R (R Z5352 u22 22) u86 86),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2142,(R Z6410 u98 98),Z2142,Z2142⟩,⟨(R u63 Z3023 63),(R (R Z7575 u92 92) u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩,(R (R Z4058 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z273 u22 22) u38 38),Z4889,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1273,Z5734,Z1273,Z1273⟩,⟨(R u102 Z2389 102),(R Z6664 u116 116),(R u102 Z2389 102),(R u102 Z2389 102)⟩,(R u127 Z3256 127)⟩,⟨⟨Z503,Z5034,Z503,Z503⟩,⟨Z1500,Z6042,Z1500,Z1500⟩,⟨(R u113 (R u99 Z2634 99) 113),(R Z7075 u104 104),(R u113 (R u99 Z2634 99) 113),(R u113 (R u99 Z2634 99) 113)⟩,Z3525⟩,⟨⟨(R u15 Z734 15),Z5192,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u104 104),(R Z6222 u116 116),(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R u102 (R Z1972 u98 98) 102) u104 104)⟩,⟨(R u24 Z2875 24),Z7279,(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3756⟩,⟨⟨(R Z966 u67 67),(R (R Z5394 u22 22) u86 86),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨Z2169,(R (R Z6468 u92 92) u104 104),Z2169,Z2169⟩,⟨Z3073,(R (R Z7644 u92 92) u98 98),Z3073,Z3073⟩,(R (R Z4302 u22 22) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25400 ok25400)
