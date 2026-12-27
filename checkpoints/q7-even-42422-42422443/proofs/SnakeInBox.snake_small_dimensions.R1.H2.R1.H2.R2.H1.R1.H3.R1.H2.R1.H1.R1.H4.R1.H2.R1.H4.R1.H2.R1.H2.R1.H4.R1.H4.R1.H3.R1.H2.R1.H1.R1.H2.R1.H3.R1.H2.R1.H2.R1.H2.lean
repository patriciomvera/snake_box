import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s28021 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3260715) (lf 108864805060676) (lf 155653)) (node (lf 1351717) (lf 1135020368882270286) (lf 1351717) (lf 1351717)) (node (lf 581701) (lf 9298113881832055013440) (lf 581701) (lf 581701)) (node (lf 8121098345) (lf 9002947931467330224136) (lf 8121098345) (lf 8121098345))) (node (node (lf 11342585993) (lf 3539291) (lf 8707746009480191049784) (lf 11342585993)) (node (lf 24741897609229) (lf 6862945485923151052828) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912858300615) (lf 12818939916) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507192107217) (lf 8117414146134136815628) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 114908697059469) (lf 864780748316999696) (lf 9003002015344788996178) (lf 114908697059469)) (node (lf 30239992635415) (lf 963862685005742120) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704470319301) (lf 990893079467360312) (lf 134704470319301) (lf 134704470319301)) (node (lf 1153058410315284664) (lf 7305757411287486660628) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6107389979) (lf 878307492130979886) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311901) (lf 136347495530540) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103053766813) (lf 90169080578056) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056383) (lf 8707745998485074772004) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1335443) (lf 3211577) (lf 13556842570) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 1117024662070427760) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 663561) (lf 981902372551442508) (lf 663561) (lf 663561)) (node (lf 15772246187) (lf 9002677717688710758412) (lf 15772246187) (lf 15772246187))) (node (node (lf 1155085) (lf 3309933) (lf 7748542341442337062972) (lf 1155085)) (node (lf 131403384971431) (lf 963856087935975452) (lf 131403384971431) (lf 131403384971431)) (node (lf 62127843434513) (lf 909808494965243924) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880275) (lf 8117477196528920117260) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013707411) (lf 878297595318222876) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558569) (lf 7822284270745919422504) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804116164807) (lf 108858631249990) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846119099) (lf 936830093333495828) (lf 16846119099) (lf 16846119099))) (node (node (lf 51131384569877) (lf 100066497495094) (lf 51131384569877) (lf 51131384569877)) (node (lf 516143) (lf 1135039055815114796) (lf 516143) (lf 516143)) (node (lf 942187) (lf 8707628889501600137224) (lf 942187) (lf 942187)) (node (lf 17249018097) (lf 8707628905994274553894) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13221568645) (lf 3260741) (lf 7231970451485188653106) (lf 13221568645)) (node (lf 57727112241161) (lf 864770297587662864) (lf 57727112241161) (lf 57727112241161)) (node (lf 1053955576127045770) (lf 9150666041026793046100) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1135039063399416036) (lf 6789167508031340363788) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 79174300680324) (lf 3449251) (lf 8707800059272789360708) (lf 79174300680324)) (node (lf 133603213598867) (lf 8855274910680699322396) (lf 133603213598867) (lf 133603213598867)) (node (lf 102158438020455122562727954) (lf 765703202493775910) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980582645) (lf 7231862348601457147924) (lf 16980582645) (lf 16980582645))) (node (node (lf 10537312403) (lf 1116999920441557020) (lf 10537312403) (lf 10537312403)) (node (lf 1515689) (lf 9150566937645734903848) (lf 1515689) (lf 1515689)) (node (lf 104576584825608357357961242) (lf 129749620686943) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067049149) (lf 93469494558756) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121508719730829) (lf 1135009371618508858) (lf 121508719730829) (lf 121508719730829)) (node (lf 581699) (lf 9298122879135705120814) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 7748434226463977652232) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293453) (lf 97867943788586) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208351879) (lf 3490127) (lf 9002920932959310135346) (lf 11208351879)) (node (lf 1400875) (lf 927820693310636048) (lf 1400875) (lf 1400875)) (node (lf 51132727140365) (lf 860290892048072712) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175194287) (lf 120955675049996) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745222795) (lf 3539327) (lf 990900776652734534) (lf 11745222795)) (node (lf 16443187365) (lf 7896134290838605381660) (lf 16443187365) (lf 16443187365)) (node (lf 64327135158341) (lf 13959299135) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130743) (lf 114359142055956) (lf 16712130743) (lf 16712130743))) (node (node (lf 1499287) (lf 107215269134380) (lf 1499287) (lf 1499287)) (node (lf 102816351084699) (lf 864793387331960876) (lf 102816351084699) (lf 102816351084699)) (node (lf 51133398294557) (lf 6051198663690790535176) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056891) (lf 129753378816036) (lf 1056891) (lf 1056891))) (node (node (lf 1269903) (lf 116561319460940) (lf 1269903) (lf 1269903)) (node (lf 1630279) (lf 7896134307331279798330) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 7453367386077380771848) (lf 16443547813) (lf 16443547813)) (node (lf 3522845) (lf 107764085456946) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1106053) (lf 3391789) (lf 13154189380) (lf 1106053)) (node (lf 10773348923201055662114) (lf 1117009268907638868) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 7047094343) (lf 9298239982621621616704) (lf 7047094343) (lf 7047094343)) (node (lf 1925227) (lf 8707854069482969071624) (lf 1925227) (lf 1925227))) (node (node (lf 5033271307) (lf 3293533) (lf 8117504242315940200504) (lf 5033271307)) (node (lf 59926403964941) (lf 7895963154052764991516) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912858267791) (lf 891817738975625228) (lf 114912858267791) (lf 114912858267791)) (node (lf 1153054011731837136) (lf 7674728317161321299980) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 114358941237388) (lf 927831143100301328) (lf 1099008059235991656) (lf 114358941237388)) (node (lf 93696104730989123407757334) (lf 783718699239850024) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510330671253) (lf 990895278490615868) (lf 121510330671253) (lf 121510330671253)) (node (lf 140754200461496) (lf 7748515297854340235284) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 14698127515) (lf 107214061273134) (lf 14698127515) (lf 14698127515)) (node (lf 139101174472891) (lf 1080977167783411756) (lf 139101174472891) (lf 139101174472891)) (node (lf 1135028616763703452) (lf 7453223270889304653832) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1153058960071049406) (lf 7748542328248197529636) (lf 1153058960071049406) (lf 1153058960071049406)))) (node (node (node (lf 872488965) (lf 3506491) (lf 120960238452816) (lf 872488965)) (node (lf 127005875314855) (lf 702640709660016656) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663051) (lf 1080983764853276748) (lf 1663051) (lf 1663051)) (node (lf 68726792478765) (lf 6936714439023520940044) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 24740957921293) (lf 3408241) (lf 9002956967253887303740) (lf 24740957921293)) (node (lf 1071961176664227982) (lf 1134992876326191132) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7583965201) (lf 105013293416468) (lf 7583965201) (lf 7583965201)) (node (lf 16309182643) (lf 936825695286984716) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013756563) (lf 878307490923020316) (lf 12013756563) (lf 12013756563)) (node (lf 1405189058262908968) (lf 954855485617045544) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 118211594469526) (lf 990902975072010314) (lf 118211594469526) (lf 118211594469526)) (node (lf 68727329366077) (lf 8707809040083765051412) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127663781805736280076) (lf 1080963977066709046) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564847) (lf 864786791067549742) (lf 1564847) (lf 1564847)) (node (lf 1990885) (lf 103363220307976) (lf 1990885) (lf 1990885)) (node (lf 17248952513) (lf 107763280150566) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 11074183301) (lf 3424585) (lf 7748515314347014651954) (lf 11074183301)) (node (lf 57728185999369) (lf 1116971880478507024) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928820162635) (lf 9298276037806919712880) (lf 59928820162635) (lf 59928820162635)) (node (lf 138554371817700) (lf 7674611223571009454092) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1171471) (lf 3375485) (lf 990899677141106756) (lf 1171471)) (node (lf 12416606357) (lf 7822284264148849655836) (lf 12416606357) (lf 12416606357)) (node (lf 133605361377491) (lf 828755796300333098) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980549861) (lf 91269397528596) (lf 16980549861) (lf 16980549861))) (node (node (lf 1286293) (lf 819747502097350696) (lf 1286293) (lf 1286293)) (node (lf 136902151184553) (lf 9298275998224501112872) (lf 136902151184553) (lf 136902151184553)) (node (lf 121510733439131) (lf 6051162634893771505672) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224653501) (lf 7674611236765148987428) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 990895282651873420) (lf 927848738507571264) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1630403) (lf 954863182198439990) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 9002812823478508863496) (lf 7047258181) (lf 7047258181)) (node (lf 3457297) (lf 11409358890) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13356032135) (lf 3227987) (lf 9002947954557074407474) (lf 13356032135)) (node (lf 90068884478223274941366282) (lf 1080943082922934288) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928551661581) (lf 936823495659749384) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911023) (lf 6936777489418304241676) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892968591) (lf 102265520676922) (lf 8707800062571324244042) (lf 13892968591)) (node (lf 16443220117) (lf 9150539909450900865052) (lf 16443220117) (lf 16443220117)) (node (lf 7852499029) (lf 14093639762) (lf 7852499029) (lf 7852499029)) (node (lf 16577781943) (lf 129752305074196) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429905047) (lf 116559171977260) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150620029082) (lf 1135009369000722476) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718556749) (lf 6789068426640514777096) (lf 68725718556749) (lf 68725718556749)) (node (lf 1007727) (lf 7674647265562168016932) (lf 1007727) (lf 1007727))) (node (node (lf 2214830097) (lf 119859854393420) (lf 2214830097) (lf 2214830097)) (node (lf 6912925767) (lf 9298276008120105762874) (lf 6912925767) (lf 6912925767)) (node (lf 7047274567) (lf 882780300735184904) (lf 7047274567) (lf 7047274567)) (node (lf 3490079) (lf 103366441533496) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597573) (lf 3457327) (lf 115462009143366) (lf 1597573)) (node (lf 11342749829) (lf 1080981571400237142) (lf 11342749829) (lf 11342749829)) (node (lf 7047012361) (lf 981897974504865868) (lf 7047012361) (lf 7047012361)) (node (lf 16040960235) (lf 9003074032256896827400) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476770955) (lf 3162467) (lf 7453367414664683094076) (lf 11476770955)) (node (lf 59927477723149) (lf 9297915703657241051164) (lf 59927477723149) (lf 59927477723149)) (node (lf 1071971074416623758) (lf 738671709124853780) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7852679251) (lf 8707745985290935238668) (lf 7852679251) (lf 7852679251))) (node (node (lf 1543675923) (lf 963877532305375248) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669479) (lf 819747496258879528) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269653364884) (lf 945863680263340100) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8255135803) (lf 9002893894868871446548) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698111115) (lf 963877534318641198) (lf 14698111115) (lf 14698111115)) (node (lf 12953559197) (lf 1117009263874179116) (lf 12953559197) (lf 12953559197)) (node (lf 17248788689) (lf 9002749773083725561864) (lf 17248788689) (lf 17248788689)) (node (lf 8658067521) (lf 990882084955062308) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 2483134469) (lf 3408193) (lf 14093713490) (lf 2483134469)) (node (lf 8486322021408760414342) (lf 6420223621556246741008) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99739700883462732043010058) (lf 1135039055815114828) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 68727060930605) (lf 738667311682322444) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 42333143932933) (lf 3539313) (lf 8707755023276515573828) (lf 42333143932933)) (node (lf 63225878470707) (lf 9150368772665060474908) (lf 63225878470707) (lf 63225878470707)) (node (lf 131955422773392) (lf 882795693293994020) (lf 131955422773392) (lf 131955422773392)) (node (lf 112434676557187077582389332) (lf 9002956940865608237068) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1220629) (lf 927848736091652124) (lf 1220629) (lf 1220629)) (node (lf 1515703) (lf 9150512894450206359592) (lf 1515703) (lf 1515703)) (node (lf 712789) (lf 990906273606893648) (lf 712789) (lf 712789)) (node (lf 114852675792889672658288700) (lf 9003001981259928535060) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 103914386186389) (lf 102265520750650) (lf 103914386186389) (lf 103914386186389)) (node (lf 96718788228421268288241696) (lf 1116988373153185838) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990887) (lf 114358336749576) (lf 1990887) (lf 1990887)) (node (lf 3285391) (lf 120957419880486) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1105927) (lf 3293515) (lf 7748524321546269409330) (lf 1105927)) (node (lf 92919941079177) (lf 9150368766067990708240) (lf 92919941079177) (lf 92919941079177)) (node (lf 42336231399437) (lf 860268901815189512) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211047) (lf 97865930522636) (lf 7584211047) (lf 7584211047))) (node (node (lf 5301739535) (lf 3506557) (lf 1098986069003403332) (lf 5301739535)) (node (lf 16443220147) (lf 9298023790048298139676) (lf 16443220147) (lf 16443220147)) (node (lf 8929206034056095482002) (lf 12819300408) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147495) (lf 7231889370199221420052) (lf 8121147495) (lf 8121147495))) (node (node (lf 1745045) (lf 954855490918711336) (lf 1745045) (lf 1745045)) (node (lf 33539064487979) (lf 954858784151683116) (lf 33539064487979) (lf 33539064487979)) (node (lf 1126020867820241098) (lf 7231754255613330292744) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 139104664395965) (lf 103365099356196) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 778273) (lf 981891934036115520) (lf 778273) (lf 778273)) (node (lf 5704884293) (lf 9298113876334496874550) (lf 5704884293) (lf 5704884293)) (node (lf 7315693605) (lf 7453331357280361742344) (lf 7315693605) (lf 7315693605)) (node (lf 3277077) (lf 8707691958588081111082) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2751602697) (lf 3424599) (lf 9003001997752602951730) (lf 2751602697)) (node (lf 129204361715851) (lf 8855391997673941401616) (lf 129204361715851) (lf 129204361715851)) (node (lf 100344827885064449117683724) (lf 105012488110088) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129856946281) (lf 7453313345080875483148) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 44531361882121) (lf 138549404860483) (lf 8707854105766852788298) (lf 44531361882121)) (node (lf 1098981675520901268) (lf 9298122869240100470812) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 7852433429) (lf 15839256684) (lf 7852433429) (lf 7852433429)) (node (lf 8121131113) (lf 7453286327881157722132) (lf 8121131113) (lf 8121131113))) (node (node (lf 101165137297544) (lf 119857706909740) (lf 101165137297544) (lf 101165137297544)) (node (lf 35738222026797) (lf 1080969471201902636) (lf 35738222026797) (lf 35738222026797)) (node (lf 12839492372788973043788) (lf 7453151213295266594824) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 909375) (lf 8707691955289546227748) (lf 909375) (lf 909375))) (node (node (lf 303139) (lf 138549404860492) (lf 303139) (lf 303139)) (node (lf 127008023109831) (lf 981890277923455040) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911015) (lf 7674737322161552801800) (lf 16040911015) (lf 16040911015)) (node (lf 3227941) (lf 129754720993336) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597575) (lf 3277107) (lf 134153707094086) (lf 1597575)) (node (lf 30239724216359) (lf 1080983770423492698) (lf 30239724216359) (lf 30239724216359)) (node (lf 860229) (lf 981901273039798348) (lf 860229) (lf 860229)) (node (lf 16040943819) (lf 7231790286609372577804) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476885643) (lf 3342691) (lf 8707746011679214305340) (lf 11476885643)) (node (lf 25841409253391) (lf 864776894657429532) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843434573) (lf 801722103908155412) (lf 62127843434573) (lf 62127843434573)) (node (lf 16577896691) (lf 891789699013197836) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570256915) (lf 1134996725959720976) (lf 5570256915) (lf 5570256915)) (node (lf 9076653869361651925142) (lf 837761894768394280) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5839151175) (lf 909835982755938374) (lf 5839151175) (lf 5839151175)) (node (lf 16980598971) (lf 909808495569223700) (lf 16980598971) (lf 16980598971))) (node (node (lf 15944730714125) (lf 1135002774548742190) (lf 15944730714125) (lf 15944730714125)) (node (lf 1135012671898730652) (lf 1117010363385823276) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 17181671632) (lf 6936741458422261956616) (lf 17181671632) (lf 17181671632)) (node (lf 17249050873) (lf 93469628776486) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630814725) (lf 3522881) (lf 129757136912476) (lf 4630814725)) (node (lf 22542605918217) (lf 7822176171160722800656) (lf 22542605918217) (lf 22542605918217)) (node (lf 129207314800843) (lf 9298122896727891165262) (lf 129207314800843) (lf 129207314800843)) (node (lf 110016382146554406048989228) (lf 91268860657676) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 86321394720907) (lf 3309941) (lf 909834883848290372) (lf 86321394720907)) (node (lf 12282388627) (lf 9150404801462079504412) (lf 12282388627) (lf 12282388627)) (node (lf 50033483997203) (lf 945846088077295652) (lf 50033483997203) (lf 50033483997203)) (node (lf 13724936101522781798484) (lf 1098955282677825548) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1243039678521843730) (lf 981891931620196380) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 16711622839) (lf 8855401018067335692328) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 115461539561554) (lf 1794139) (lf 1794139)) (node (lf 139105067245805) (lf 6272640672762163413028) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 121508719730843) (lf 963877535123947578) (lf 121508719730843) (lf 121508719730843)) (node (lf 140750441922748) (lf 8043735274921919152174) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925315) (lf 134149546344456) (lf 1925315) (lf 1925315)) (node (lf 3408135) (lf 7231952430489609371686) (lf 3408135) (lf 3408135)))) (node (node (node (lf 9597689991) (lf 3490125) (lf 7674755359649806499890) (lf 9597689991)) (node (lf 92919873962120) (lf 864770298393133072) (lf 92919873962120) (lf 92919873962120)) (node (lf 51132727140421) (lf 860280996443275272) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449731119) (lf 108861046964236) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731956875) (lf 3408255) (lf 8707773038774536716358) (lf 9731956875)) (node (lf 12685090981) (lf 981870486714155036) (lf 12685090981) (lf 12685090981)) (node (lf 5704933397) (lf 13154115652) (lf 5704933397) (lf 5704933397)) (node (lf 7986667575) (lf 103364025614356) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838659591) (lf 95668450738220) (lf 5838659591) (lf 5838659591)) (node (lf 94905178124558541550600218) (lf 100060658843692) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1126020317460381850) (lf 8117197971152999383048) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 9445872513900345000124) (lf 114360215797796) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 188431) (lf 1135014321366990912) (lf 188431) (lf 188431)) (node (lf 116561454579844) (lf 9150449853951027707962) (lf 116561454579844) (lf 116561454579844)) (node (lf 16443613413) (lf 846751503716155400) (lf 16443613413) (lf 16443613413)) (node (lf 3391773) (lf 936842187961401386) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11342520455) (lf 3391835) (lf 7674728341350577111096) (lf 11342520455)) (node (lf 1053937981793255562) (lf 9298122862643030704144) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 44535523139655) (lf 1098983321566609416) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577312605488510992464) (lf 7231970430594467725324) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10035389081661512728588) (lf 89619861700624) (lf 990906274210873424) (lf 10035389081661512728588)) (node (lf 1499191) (lf 837761893560320040) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 891817741525762098) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643749955258445950943288) (lf 7231952420594004721684) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12349243528) (lf 138549404860460) (lf 12349243528) (lf 12349243528)) (node (lf 68723570860077) (lf 116553870311468) (lf 68723570860077) (lf 68723570860077)) (node (lf 14832853205) (lf 8707529810309797806088) (lf 14832853205) (lf 14832853205)) (node (lf 2105583) (lf 8707709969688055742500) (lf 2105583) (lf 2105583))) (node (node (lf 1351843) (lf 981897979403911246) (lf 1351843) (lf 1351843)) (node (lf 1035941177349128326) (lf 7822347334334842257472) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1108016365720617126) (lf 8117477194329896861704) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3309863) (lf 114361826410556) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 286725) (lf 3309867) (lf 111063828348996) (lf 286725)) (node (lf 24741763391493) (lf 963886881576763476) (lf 24741763391493) (lf 24741763391493)) (node (lf 7047012421) (lf 9150548936441364922432) (lf 7047012421) (lf 7047012421)) (node (lf 66528037642281) (lf 945830695518486536) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 756683911430455428) (lf 3178845) (lf 891813888269008952) (lf 756683911430455428)) (node (lf 59926403964965) (lf 7084306414808068325404) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405666967755) (lf 9396019212) (lf 131405666967755) (lf 131405666967755)) (node (lf 141303419347153) (lf 8707709956493916209164) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 114908697059465) (lf 878307490117713936) (lf 1098993765584797778) (lf 114908697059465)) (node (lf 65424633258023) (lf 1080956277062205480) (lf 65424633258023) (lf 65424633258023)) (node (lf 117112149942421) (lf 882808887433527356) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153058410315284664) (lf 7748479269057321205780) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10537361555) (lf 95662612267043) (lf 10537361555) (lf 10537361555)) (node (lf 68723570745373) (lf 138546787221548) (lf 68723570745373) (lf 68723570745373)) (node (lf 16980353237) (lf 6567779555349635563528) (lf 16980353237) (lf 16980353237)) (node (lf 2023663) (lf 9002893903664964468772) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1597587) (lf 3277113) (lf 129755928952906) (lf 1597587)) (node (lf 100617059377319) (lf 1135039058432458864) (lf 100617059377319) (lf 100617059377319)) (node (lf 7047094281) (lf 1080981565829988428) (lf 7047094281) (lf 7047094281)) (node (lf 1941613) (lf 6272631652368769122316) (lf 1941613) (lf 1941613))) (node (node (lf 15944059559947) (lf 3342701) (lf 8707773033276978577468) (lf 15944059559947)) (node (lf 855780147877691534) (lf 981870486713892892) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7583965261) (lf 936830092729516052) (lf 7583965261) (lf 7583965261)) (node (lf 16577880243) (lf 909804097522712588) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161191059) (lf 819744752848519196) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023607) (lf 8855301938875533361192) (lf 66524816023607) (lf 66524816023607)) (node (lf 118211661586583) (lf 1062958370959122502) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298289549712696230074) (lf 9002947938064399990804) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 51131384569869) (lf 107214598144054) (lf 51131384569869) (lf 51131384569869)) (node (lf 1581247) (lf 1135043453861691436) (lf 1581247) (lf 1581247)) (node (lf 106994141370981130044981282) (lf 9002776794681489833992) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105593) (lf 97867675353126) (lf 2105593) (lf 2105593)))) (node (node (node (lf 10000375941) (lf 3293509) (lf 7748479285549995622450) (lf 10000375941)) (node (lf 31338833158153) (lf 79169937834000) (lf 31338833158153) (lf 31338833158153)) (node (lf 1053962173196812426) (lf 9298239993616737894484) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1135039063399416036) (lf 6936741460621285212172) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 85771571798154) (lf 3539321) (lf 8117513256112264724548) (lf 85771571798154)) (node (lf 8929061901273685835922) (lf 9150422815860589019164) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 120410953392339) (lf 12819152934) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641205973) (lf 7748371182666264117268) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1220755) (lf 1134996726765027356) (lf 1220755) (lf 1220755)) (node (lf 16711622825) (lf 9298140890235679752232) (lf 16711622825) (lf 16711622825)) (node (lf 104576584825608357357895706) (lf 134153237332072) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224719085) (lf 6567806592340562624548) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 846763051944411276) (lf 105564055633984) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 614467) (lf 9298276001523035996206) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 8117369107938839773192) (lf 1876069) (lf 1876069)) (node (lf 3326221) (lf 101166478721066) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355835527) (lf 3539279) (lf 7748569357542543196210) (lf 13355835527)) (node (lf 32438747504683) (lf 954842291477512208) (lf 32438747504683) (lf 32438747504683)) (node (lf 59928820162573) (lf 891817738707189768) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943823) (lf 9396092940) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892706443) (lf 89619861889040) (lf 8707854103567829532742) (lf 13892706443)) (node (lf 16443187349) (lf 8043708243428550230044) (lf 16443187349) (lf 16443187349)) (node (lf 46734814781461) (lf 13960208464) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880279) (lf 115458653700116) (lf 16577880279) (lf 16577880279))) (node (node (lf 1761431) (lf 10939367468) (lf 1761431) (lf 1761431)) (node (lf 138001260109995) (lf 102259682132012) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725718605901) (lf 6272559592575707807752) (lf 68725718605901) (lf 68725718605901)) (node (lf 1056879) (lf 134151425392676) (lf 1056879) (lf 1056879))) (node (node (lf 1237135) (lf 117653516156963) (lf 1237135) (lf 1237135)) (node (lf 5839118407) (lf 8855392020763685584954) (lf 5839118407) (lf 5839118407)) (node (lf 15369543845) (lf 7674728314962298044424) (lf 15369543845) (lf 15369543845)) (node (lf 3359007) (lf 114361155321906) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138821) (lf 3457325) (lf 129755526299716) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 1135023667417153620) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436399625) (lf 9298276011418640646208) (lf 5436399625) (lf 5436399625)) (node (lf 7315742795) (lf 9003001974662858768392) (lf 7315742795) (lf 7315742795))) (node (node (lf 5033517067) (lf 3342685) (lf 8707854095871248138296) (lf 5033517067)) (node (lf 33538124849165) (lf 8043537106642709839900) (lf 33538124849165) (lf 33538124849165)) (node (lf 1071971074416656582) (lf 945832893937762316) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 140753663541456) (lf 7748515293456293724172) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 114358941237384) (lf 927848735286345744) (lf 114358941237384) (lf 114358941237384)) (node (lf 93696104730988573316399126) (lf 7822203205952626606120) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134705007206549) (lf 891820491177246788) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056315) (lf 8117450179329202356244) (lf 2056315) (lf 2056315))) (node (node (lf 12550627475) (lf 927837191689322542) (lf 12550627475) (lf 12550627475)) (node (lf 12685107357) (lf 1117005965339246636) (lf 12685107357) (lf 12685107357)) (node (lf 778331) (lf 8117306057544056471560) (lf 778331) (lf 778331)) (node (lf 2105473) (lf 936838889426518052) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1409359877) (lf 3178813) (lf 13959495760) (lf 1409359877)) (node (lf 6715398561535624495238) (lf 702640711807500304) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 50033081294923) (lf 1117012562409111628) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727060930661) (lf 7231862344203410636812) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 42333143965709) (lf 3457393) (lf 7453376426261984362564) (lf 42333143965709)) (node (lf 8781505959233624260750) (lf 783712102170083356) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16174948559) (lf 81370840555540) (lf 16174948559) (lf 16174948559)) (node (lf 2007157) (lf 8707800028486463782924) (lf 2007157) (lf 2007157))) (node (node (lf 14161240211) (lf 89620667269148) (lf 14161240211) (lf 14161240211)) (node (lf 1405189058732695592) (lf 1080956277062467624) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 135254360342678) (lf 111057654505546) (lf 135254360342678) (lf 135254360342678)) (node (lf 68727329235005) (lf 9002956945263654748180) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127663780156267462668) (lf 1135007172595253302) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1581121) (lf 7822284274044454305838) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 107761266884616) (lf 1876163) (lf 1876163)) (node (lf 2105537) (lf 111061815083046) (lf 2105537) (lf 2105537)))) (node (node (node (lf 13221666949) (lf 3162443) (lf 882803390479368242) (lf 13221666949)) (node (lf 10920940896786378440712) (lf 783705505100316688) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 44535388921869) (lf 860264503768612872) (lf 44535388921869) (lf 44535388921869)) (node (lf 138554573168868) (lf 765688909446594572) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 1140973579) (lf 3391869) (lf 8707854102468317904964) (lf 1140973579)) (node (lf 16443187379) (lf 8043645193033766928412) (lf 16443187379) (lf 16443187379)) (node (lf 8043744303020015894674) (lf 891817740988891178) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980549845) (lf 747678908983590932) (lf 16980549845) (lf 16980549845))) (node (node (lf 14295474325) (lf 837761900606865448) (lf 14295474325) (lf 14295474325)) (node (lf 16711688377) (lf 837765192095219756) (lf 16711688377) (lf 16711688377)) (node (lf 138003542139083) (lf 6272523563778688778248) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224522429) (lf 8707628904894762926116) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 990895282651824268) (lf 954870336271843392) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1663171) (lf 1116992771199696950) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 9002839845076273135624) (lf 7047258149) (lf 7047258149)) (node (lf 3490065) (lf 129753781469226) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1122313) (lf 3277139) (lf 945853785262669874) (lf 1122313)) (node (lf 90068884532266470469812234) (lf 1116971880478769168) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 59929625468941) (lf 945830694914506760) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040714415) (lf 7305712370893166362636) (lf 16040714415) (lf 16040714415))) (node (node (lf 7600842263877932630150) (lf 107215269134371) (lf 8707809069770579001418) (lf 7600842263877932630150)) (node (lf 16443023509) (lf 9298113862040845713436) (lf 16443023509) (lf 16443023509)) (node (lf 6241820693) (lf 14765514844) (lf 6241820693) (lf 6241820693)) (node (lf 16577650871) (lf 134150351650836) (lf 16577650871) (lf 16577650871))) (node (node (lf 10134659209) (lf 116561319460908) (lf 10134659209) (lf 10134659209)) (node (lf 9224227824150619963546) (lf 105558217064492) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 51132995575837) (lf 6936642379230459625480) (lf 51132995575837) (lf 51132995575837)) (node (lf 1007711) (lf 7748434241857140441124) (lf 1007711) (lf 1007711))) (node (node (lf 4362346525) (lf 131952334995532) (lf 4362346525) (lf 4362346525)) (node (lf 5839052807) (lf 927847081589702720) (lf 5839052807) (lf 5839052807)) (node (lf 7449927719) (lf 8707745983091911983112) (lf 7449927719) (lf 7449927719)) (node (lf 3522847) (lf 107764488110136) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138823) (lf 3506479) (lf 120959567364166) (lf 1138823)) (node (lf 15369314469) (lf 1117010368419266646) (lf 15369314469) (lf 15369314469)) (node (lf 663621) (lf 1080977167783411788) (lf 663621) (lf 663621)) (node (lf 16846266603) (lf 6051198665889813790732) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624254603) (lf 3228003) (lf 7748515319844572790844) (lf 13624254603)) (node (lf 11068532865973856059404) (lf 783712100156801052) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1071970524325265550) (lf 12819005460) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7852679219) (lf 9002893890470824935436) (lf 7852679219) (lf 7852679219))) (node (node (lf 1812111379) (lf 981874338628845584) (lf 1812111379) (lf 1812111379)) (node (lf 135801968418983) (lf 7822239234749645635624) (lf 135801968418983) (lf 135801968418983)) (node (lf 1098995421161226388) (lf 990899676537126980) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16980599027) (lf 891794097059708948) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698373275) (lf 981880387217866798) (lf 14698373275) (lf 14698373275)) (node (lf 16980123837) (lf 1135023662652096556) (lf 16980123837) (lf 16980123837)) (node (lf 17181671632) (lf 91268592222216) (lf 17181671632) (lf 17181671632)) (node (lf 8658034801) (lf 1062939679261524004) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4630618117) (lf 3440961) (lf 129756465823826) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 6715371526736136437776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291179273090748661770) (lf 1135043453861691468) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129722466349) (lf 8707601870102859120652) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 42334217805837) (lf 3178869) (lf 7674755369545411149892) (lf 42334217805837)) (node (lf 11289920813158002606098) (lf 7084369465202851627036) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1728595) (lf 891817740586237988) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250681444) (lf 990868890815528972) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 46731190509587) (lf 954870333855924252) (lf 46731190509587) (lf 46731190509587)) (node (lf 12953526455) (lf 8855392010868080934952) (lf 12953526455) (lf 12953526455)) (node (lf 991319) (lf 114356189388880) (lf 991319) (lf 991319)) (node (lf 114852675792889672121417788) (lf 1062930883168501780) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121506572230805) (lf 927843788759089210) (lf 121506572230805) (lf 121506572230805)) (node (lf 11806492703664705601568) (lf 1135002771931103278) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892547) (lf 120955406614536) (lf 1892547) (lf 1892547)) (node (lf 3293443) (lf 11140923430) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617319431) (lf 3342667) (lf 8117459203021131530290) (lf 2617319431)) (node (lf 101716168335497) (lf 7084369458605781860368) (lf 101716168335497) (lf 101716168335497)) (node (lf 59929625469003) (lf 666607518017028104) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584211023) (lf 101164465455116) (lf 7584211023) (lf 7584211023))) (node (node (lf 3154239499) (lf 3539325) (lf 9003074065242245660740) (lf 3154239499)) (node (lf 12013838485) (lf 927827290380402716) (lf 12013838485) (lf 12013838485)) (node (lf 1744981) (lf 12819333180) (lf 1744981) (lf 1744981)) (node (lf 8121147479) (lf 7453250299084138692628) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537312389) (lf 981877088682983464) (lf 10537312389) (lf 10537312389)) (node (lf 67623924949035) (lf 1080959575597105196) (lf 67623924949035) (lf 67623924949035)) (node (lf 990912328639266970) (lf 7305541231908302716936) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 139104127525053) (lf 107763145932836) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 221207) (lf 1080969474624847936) (lf 221207) (lf 221207)) (node (lf 97926681115943859833552900) (lf 864793388137316410) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564549) (lf 7674692286165279014920) (lf 7852564549) (lf 7852564549)) (node (lf 3293461) (lf 8707709972986590625834) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9740061023700435124228) (lf 3539287) (lf 1098976173398753330) (lf 9740061023700435124228)) (node (lf 129205167022219) (lf 9150539902853831098384) (lf 129205167022219) (lf 129205167022219)) (node (lf 100344827939109294114947084) (lf 74773770788872) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722695761) (lf 7674674273965792755724) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10035172900632860393480) (lf 734172510832263184) (lf 1062960569982451786) (lf 10035172900632860393480)) (node (lf 1098979476094877844) (lf 9298140883638609985564) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 64327672045637) (lf 15838576735) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528306077753) (lf 7674647256766074994708) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10067542152) (lf 131952334995500) (lf 10067542152) (lf 10067542152)) (node (lf 35738222026781) (lf 1116998268757737516) (lf 35738222026781) (lf 35738222026781)) (node (lf 12839352759550854397980) (lf 7748299118475156291592) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 115457138689183988937637950) (lf 7231970443788607258660) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 319523) (lf 138551552344140) (lf 319523) (lf 319523)) (node (lf 118211393151111) (lf 1080969471202000960) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577781959) (lf 7748524298456525225992) (lf 16577781959) (lf 16577781959)) (node (lf 3260709) (lf 134152767569976) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204363) (lf 3309875) (lf 114362765934666) (lf 1204363)) (node (lf 56628003282983) (lf 1135026963804553306) (lf 56628003282983) (lf 56628003282983)) (node (lf 565257) (lf 1080980466318344268) (lf 565257) (lf 565257)) (node (lf 16040943787) (lf 7453151215494289850380) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624369291) (lf 3178861) (lf 9002893916859104002108) (lf 13624369291)) (node (lf 61026049810471) (lf 85767007600668) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535523155985) (lf 882786897200971796) (lf 44535523155985) (lf 44535523155985)) (node (lf 16846332147) (lf 8707754992490189996044) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570453523) (lf 756694358065217564) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651826838) (lf 9150422822457658785832) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7986667603) (lf 945864779774967878) (lf 7986667603) (lf 7986667603)) (node (lf 16846315707) (lf 8707773011286746021908) (lf 16846315707) (lf 16846315707))) (node (node (lf 18143888187405) (lf 837769597188259894) (lf 18143888187405) (lf 18143888187405)) (node (lf 532543) (lf 1135024762163740716) (lf 532543) (lf 532543)) (node (lf 2097360) (lf 7231889363602151653384) (lf 2097360) (lf 2097360)) (node (lf 17249050865) (lf 6567806593440074252326) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 15838576744) (lf 9463472261)) (node (lf 57727112241189) (lf 8855193839290336739344) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410416439435) (lf 8855401042256591503444) (lf 120410416439435) (lf 120410416439435)) (node (lf 110016824868412175078228012) (lf 6936723446222775697420) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 86321394720901) (lf 3342709) (lf 8707773037675025088580) (lf 86321394720901)) (node (lf 16308953267) (lf 7084387479601361141788) (lf 16308953267) (lf 16308953267)) (node (lf 102158438020456222141603906) (lf 990882084351082532) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13724936103172250566740) (lf 9003074034455920082956) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1243039678052057092) (lf 1080953531236483100) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12953526441) (lf 9150548923247225389096) (lf 12953526441) (lf 12953526441)) (node (lf 51133398278219) (lf 115455701016658) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245789) (lf 91270471270436) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 103914386137229) (lf 981886984287633466) (lf 103914386137229) (lf 103914386137229)) (node (lf 140750441922744) (lf 8855392014166615818286) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925283) (lf 6936777487219280986120) (lf 1925283) (lf 1925283)) (node (lf 3457287) (lf 882796793409601574) (lf 3457287) (lf 3457287)))) (node (node (node (lf 10134560903) (lf 3359055) (lf 7748542335944778924082) (lf 10134560903)) (node (lf 828755251310133384) (lf 7822284257551779889168) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 59928820162629) (lf 12818907144) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175194347) (lf 111060070252556) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731956871) (lf 3441023) (lf 9002920943954426413126) (lf 9731956871)) (node (lf 12685090965) (lf 1080949679992700956) (lf 12685090965) (lf 12685090965)) (node (lf 51132995625029) (lf 13289119814) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130803) (lf 107762072190996) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838921751) (lf 100066497314860) (lf 5838921751) (lf 5838921751)) (node (lf 103916399648939) (lf 954863182198259756) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810525) (lf 630578721601978376) (lf 1810525) (lf 1810525)) (node (lf 9445872513899808129212) (lf 115459727441956) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 778255) (lf 113260637044812) (lf 778255) (lf 778255)) (node (lf 125357547602052) (lf 9298023806540972556346) (lf 125357547602052) (lf 125357547602052)) (node (lf 15906676933) (lf 8707709954294892953608) (lf 15906676933) (lf 15906676933)) (node (lf 3440925) (lf 8707800044979138199594) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9731907717) (lf 3440987) (lf 7748515317645549535288) (lf 9731907717)) (node (lf 1053944578863022218) (lf 756690502258327580) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100948774286038799349235726) (lf 1098953083654496264) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13577380161132323242064) (lf 7305757406889440149516) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10035389081661512728584) (lf 783715955024183312) (lf 8707854109065387671632) (lf 10035389081661512728584)) (node (lf 31339772796967) (lf 864783491727196200) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510330785989) (lf 936846585403932722) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905775554745) (lf 7748461254658811691028) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1269787) (lf 819750800632234030) (lf 1269787) (lf 1269787)) (node (lf 68723570860061) (lf 117653516156972) (lf 68723570860061) (lf 68723570860061)) (node (lf 16980353243) (lf 9002677715489687502856) (lf 16980353243) (lf 16980353243)) (node (lf 2105535) (lf 7453367401470543560740) (lf 2105535) (lf 2105535))) (node (node (lf 1368227) (lf 1080977171206242382) (lf 1368227) (lf 1368227)) (node (lf 1035945575395639430) (lf 7896161332227578953792) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66528037642343) (lf 8707773004689676255240) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424553) (lf 120958896275516) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 155659) (lf 3326251) (lf 114362363281476) (lf 155659)) (node (lf 55528357437477) (lf 981901280086278228) (lf 55528357437477) (lf 55528357437477)) (node (lf 4765294601) (lf 9298140903429819285568) (lf 4765294601) (lf 4765294601)) (node (lf 7584161833) (lf 8707809033486695284744) (lf 7584161833) (lf 7584161833))) (node (node (lf 1138699) (lf 3244381) (lf 8117477220718175928376) (lf 1138699)) (node (lf 33538124898317) (lf 756690504405811228) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912858300559) (lf 882782499154460684) (lf 114912858300559) (lf 114912858300559)) (node (lf 140753663541484) (lf 7305793435686459179020) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 114908697043081) (lf 89619861962768) (lf 1062970465587101788) (lf 114908697043081)) (node (lf 65424633159703) (lf 1116985074618040360) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470319253) (lf 909830485197799484) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905708437688) (lf 846758100785922068) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10537361547) (lf 95668450983982) (lf 10537361547) (lf 10537361547)) (node (lf 11658900734477227884572) (lf 963883575726948396) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 14832803997) (lf 6936714436824497684488) (lf 14832803997) (lf 14832803997)) (node (lf 2023615) (lf 7453376408669798318116) (lf 2023615) (lf 2023615)))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 134153975529546) (lf 7158066364012550996100)) (node (lf 127005338443943) (lf 1135043458626453624) (lf 127005338443943) (lf 127005338443943)) (node (lf 860169) (lf 1117010363385823308) (lf 860169) (lf 860169)) (node (lf 68727060930667) (lf 90169349013516) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 42333143932939) (lf 3285391) (lf 936852083566051388) (lf 42333143932939)) (node (lf 1071961176664260774) (lf 1080949679992438812) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5436448785) (lf 945837291984273428) (lf 5436448785) (lf 5436448785)) (node (lf 16846315731) (lf 8707773006888699510796) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013723795) (lf 837759151358033948) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136297) (lf 9150449844055423057960) (lf 66524279136297) (lf 66524279136297)) (node (lf 135804116066455) (lf 936859779543466058) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072701) (lf 8117513229723985657876) (lf 2072701) (lf 2072701))) (node (node (lf 85835946946058649289785356) (lf 954870335600754742) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564859) (lf 7822239238048180518958) (lf 1564859) (lf 1564859)) (node (lf 1892581) (lf 97865662087176) (lf 1892581) (lf 1892581)) (node (lf 17249018049) (lf 101166210285606) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 11074117765) (lf 3342661) (lf 8117414167024857743410) (lf 11074117765)) (node (lf 57728185999397) (lf 954842291477250064) (lf 57728185999397) (lf 57728185999397)) (node (lf 8634058124478159274122) (lf 9298276022413756923988) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131957302051044) (lf 7305676342096147333132) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 85771370446980) (lf 3187075) (lf 8707809066472044118084) (lf 85771370446980)) (node (lf 12685090995) (lf 9297996768450533867548) (lf 12685090995) (lf 12685090995)) (node (lf 118211795902611) (lf 12819185706) (lf 118211795902611) (lf 118211795902611)) (node (lf 16712114405) (lf 738671709728833556) (lf 16712114405) (lf 16712114405))) (node (node (lf 14295408787) (lf 1135014318951071772) (lf 14295408787) (lf 14295408787)) (node (lf 2039993) (lf 9150666016837537234984) (lf 2039993) (lf 2039993)) (node (lf 121510733439179) (lf 134148204068959) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224719069) (lf 6789167521225479897124) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 990878240020267148) (lf 107215269232704) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 680003) (lf 864791189114060854) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 801715507442368520) (lf 7315726437) (lf 7315726437)) (node (lf 3375377) (lf 103365502009386) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208417415) (lf 3162451) (lf 8117504239017405317170) (lf 11208417415)) (node (lf 58827026571307) (lf 963849490866470928) (lf 58827026571307) (lf 58827026571307)) (node (lf 59929625468997) (lf 891787499385962504) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943791) (lf 129751768203276) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745222791) (lf 89620667195420) (lf 1062958370959196230) (lf 11745222791)) (node (lf 12684927125) (lf 8043735265026314502172) (lf 12684927125) (lf 12684927125)) (node (lf 64327135158293) (lf 13959422032) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880247) (lf 120956211920916) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429642899) (lf 5100822572) (lf 14429642899) (lf 14429642899)) (node (lf 7010609527555859234970) (lf 954865381221548076) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 51133398229021) (lf 81372987424776) (lf 51133398229021) (lf 51133398229021)) (node (lf 1056863) (lf 7305712384087305895972) (lf 1056863) (lf 1056863))) (node (node (lf 1564823) (lf 117660831105100) (lf 1564823) (lf 1564823)) (node (lf 6912860231) (lf 9150539925943575281722) (lf 6912860231) (lf 6912860231)) (node (lf 1099008066820014244) (lf 7748515291257270468616) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3408159) (lf 11946229810) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204357) (lf 3359023) (lf 134153572876356) (lf 1204357)) (node (lf 10773348921001831055364) (lf 981902379597906006) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 860231) (lf 954876376337989708) (lf 860231) (lf 860231)) (node (lf 7315742763) (lf 1062924286098735112) (lf 7315742763) (lf 7315742763))) (node (node (lf 9597722763) (lf 3318163) (lf 1098979471933636664) (lf 9597722763)) (node (lf 59927477723173) (lf 8855193845887406506012) (lf 59927477723173) (lf 59927477723173)) (node (lf 936862535504150670) (lf 105012756545548) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 140753663525072) (lf 8117450174931155845132) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 114358941221000) (lf 954870333050617872) (lf 114358941221000) (lf 114358941221000)) (node (lf 101717107957927) (lf 9150368779262130241576) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470204565) (lf 909834883244310596) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389615707) (lf 882786897804951572) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698111123) (lf 954858789453594670) (lf 14698111123) (lf 14698111123)) (node (lf 16980091067) (lf 963886874261880876) (lf 16980091067) (lf 16980091067)) (node (lf 778327) (lf 738665112659066888) (lf 778327) (lf 778327)) (node (lf 8658067577) (lf 8707800041680603316260) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 129756331606096) (lf 2483101701)) (node (lf 8486322024707362447522) (lf 7822122127965194256400) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 50032947060747) (lf 1135026961187029068) (lf 50032947060747) (lf 50032947060747)) (node (lf 62129722662989) (lf 7453223273088327909388) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 42334217707533) (lf 3482023) (lf 7674737355146901635140) (lf 42334217707533)) (node (lf 1466419) (lf 7822203199355556839452) (lf 1466419) (lf 1466419)) (node (lf 14027448465) (lf 765702102982148132) (lf 14027448465) (lf 14027448465)) (node (lf 68727329415253) (lf 945832894541742092) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14161436819) (lf 107212853313564) (lf 14161436819) (lf 14161436819)) (node (lf 12953526455) (lf 1116985074618302504) (lf 12953526455) (lf 12953526455)) (node (lf 135254360244374) (lf 1062960569982378058) (lf 135254360244374) (lf 135254360244374)) (node (lf 114852675792889672658419804) (lf 990873288862040084) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85837127663781805736230924) (lf 864793393975787578) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11806208975238779568160) (lf 954858784151928878) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1876131) (lf 108860778528776) (lf 1876131) (lf 1876131)) (node (lf 3162371) (lf 114360350015526) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221798021) (lf 3244363) (lf 9002893911361545863218) (lf 13221798021)) (node (lf 10920940896786378424328) (lf 7822203192758487072784) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 51132458688581) (lf 630578720997998600) (lf 51132458688581) (lf 51132458688581)) (node (lf 1957999) (lf 8707628891700623392780) (lf 1957999) (lf 1957999))) (node (node (lf 1140973575) (lf 3416479) (lf 9003002007648207601732) (lf 1140973575)) (node (lf 12685041829) (lf 8855301932278463594524) (lf 12685041829) (lf 12685041829)) (node (lf 8929188018558074372242) (lf 936842187357421610) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298276040563618513108) (lf 93468420816916) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1220741) (lf 864783498371137576) (lf 1220741) (lf 1220741)) (node (lf 16711622825) (lf 864786790262095916) (lf 16711622825) (lf 16711622825)) (node (lf 121510733373595) (lf 76974940848136) (lf 121510733373595) (lf 121510733373595)) (node (lf 139104664527069) (lf 97867541135396) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 270363) (lf 963877535526600768) (lf 270363) (lf 270363)) (node (lf 1728707) (lf 8855392018564662329398) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 7231970428395444469768) (lf 7852630117) (lf 7852630117)) (node (lf 3522833) (lf 134151828045866) (lf 3522833) (lf 3522833)))) (node (node (node (lf 22541129293831) (lf 3293523) (lf 9002956961756329164850) (lf 22541129293831)) (node (lf 90068884532267569981440010) (lf 8043708236831480463376) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 100344827939109294114947140) (lf 990896930509520904) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8855513644349823500462) (lf 801717706465624076) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1187857) (lf 105564055560256) (lf 9002956974950468698186) (lf 1187857)) (node (lf 846777896962130068) (lf 8043744272225569259548) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 7852433477) (lf 1564776) (lf 7852433477) (lf 7852433477)) (node (lf 9150697582724241866934) (lf 7231925398996240449556) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12416376969) (lf 117658683621420) (lf 12416376969) (lf 12416376969)) (node (lf 9224227823600260169882) (lf 954868679756480556) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718556701) (lf 7231790284410349322248) (lf 68725718556701) (lf 68725718556701)) (node (lf 974959) (lf 801730900605157412) (lf 974959) (lf 974959))) (node (node (lf 4362346513) (lf 131954482479180) (lf 4362346513) (lf 4362346513)) (node (lf 56630687883271) (lf 954868679756578880) (lf 56630687883271) (lf 56630687883271)) (node (lf 6912794663) (lf 9002893888271801679880) (lf 6912794663) (lf 6912794663)) (node (lf 3178789) (lf 114361557975096) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204359) (lf 3162419) (lf 13288407110) (lf 1204359)) (node (lf 1026913085091496068) (lf 1135024766928781398) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7047094341) (lf 1117005965339246668) (lf 7047094341) (lf 7047094341)) (node (lf 15906726091) (lf 81373255860236) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476787339) (lf 3260771) (lf 8117450201319434911804) (lf 11476787339)) (node (lf 11068532865973856010252) (lf 819740897712635932) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1712209) (lf 9932890132) (lf 1712209) (lf 1712209)) (node (lf 8255332435) (lf 7453376395475658784780) (lf 8255332435) (lf 8255332435))) (node (node (lf 3422724115) (lf 981891930814890000) (lf 3422724115) (lf 3422724115)) (node (lf 7010591510958326464662) (lf 9150404808059149271080) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653250196) (lf 107764958167108) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16980599019) (lf 9002902902068126203924) (lf 16980599019) (lf 16980599019))) (node (node (lf 8043618171440365453450) (lf 1080959579020197934) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139101174472861) (lf 981902372551442476) (lf 139101174472861) (lf 139101174472861)) (node (lf 1802448) (lf 93467615510536) (lf 1802448) (lf 1802448)) (node (lf 8658034753) (lf 1098968476817358884) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2483200005) (lf 3473729) (lf 134154512400466) (lf 2483200005)) (node (lf 1384489) (lf 7084306408210998558736) (lf 1384489) (lf 1384489)) (node (lf 99740291233316286277107722) (lf 7896161339924160348238) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 68726792233005) (lf 9002749775282748817420) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 81000834017446539126980612) (lf 3228021) (lf 7748542345840383574084) (lf 81000834017446539126980612)) (node (lf 11289920815357025861650) (lf 819740899189112860) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 50033618231379) (lf 909817291058266148) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724936103172250681428) (lf 8707854071681992327180) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1243008891726479364) (lf 963877533110681628) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12416639145) (lf 9150539916047970631720) (lf 12416639145) (lf 12416639145)) (node (lf 991317) (lf 1062963868517261392) (lf 991317) (lf 991317)) (node (lf 114852565098911132447113276) (lf 1098959680724336660) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 103914386186381) (lf 954870335869190202) (lf 103914386186381) (lf 103914386186381)) (node (lf 11806492703664705568800) (lf 7822347324439237607470) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892515) (lf 9127657480) (lf 1892515) (lf 1892515)) (node (lf 3318163) (lf 129753513033766) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764803079) (lf 3391821) (lf 891810589734125618) (lf 4764803079)) (node (lf 101716168319113) (lf 7822239221555506102288) (lf 101716168319113) (lf 101716168319113)) (node (lf 51132458688525) (lf 860277697908342792) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584210991) (lf 103363488743436) (lf 7584210991) (lf 7584210991))) (node (node (lf 3154239495) (lf 3359103) (lf 8117477228414757322822) (lf 3154239495)) (node (lf 16443138213) (lf 954848888547278876) (lf 16443138213) (lf 16443138213)) (node (lf 5704933445) (lf 12617244732) (lf 5704933445) (lf 5704933445)) (node (lf 8121147447) (lf 765693307493105684) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295474325) (lf 1116985077504344104) (lf 14295474325) (lf 14295474325)) (node (lf 94902964506261946789871642) (lf 1135002771930857516) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1126020867820241050) (lf 7453115184498247565320) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 9445872513900345131228) (lf 108862657576996) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 221199) (lf 1080971125838446656) (lf 221199) (lf 221199)) (node (lf 125908377182341) (lf 7822284280641524072506) (lf 125908377182341) (lf 125908377182341)) (node (lf 7852564517) (lf 7748479262460251439112) (lf 7852564517) (lf 7852564517)) (node (lf 3326229) (lf 7453367404769078444074) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9731907719) (lf 3211609) (lf 7305793459875714990136) (lf 9731907719)) (node (lf 837765199679471754) (lf 8043744265628499492880) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 100344827939109294114897932) (lf 1062924286098661384) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 111225898279995991999184976) (lf 8117396131735627300876) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 82209907356971112272592904) (lf 878287698908119056) (lf 9003074068540780544074) (lf 82209907356971112272592904)) (node (lf 1098981675118133396) (lf 9298239962830412316700) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 51132995510293) (lf 16376127604) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121131065) (lf 7748434233061047418900) (lf 8121131065) (lf 8121131065))) (node (node (lf 12349259924) (lf 136350381572140) (lf 12349259924) (lf 12349259924)) (node (lf 68723839311931) (lf 1135012667535654956) (lf 68723839311931) (lf 68723839311931)) (node (lf 12839492372788973043740) (lf 8117233999950018412552) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2105595) (lf 7453331372673524531236) (lf 2105595) (lf 2105595))) (node (node (lf 352291) (lf 954876383787122766) (lf 352291) (lf 352291)) (node (lf 1035945575865442498) (lf 1116998268757835840) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16577781927) (lf 891787499989942280) (lf 16577781927) (lf 16577781927)) (node (lf 3309861) (lf 107764756545596) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335435) (lf 3326259) (lf 115462277578826) (lf 1335435)) (node (lf 30239321546759) (lf 1135026965952036954) (lf 30239321546759) (lf 30239321546759)) (node (lf 7046995977) (lf 1117009263874179148) (lf 7046995977) (lf 7046995977)) (node (lf 16846250187) (lf 666609717644263436) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624500363) (lf 3244397) (lf 7453376421863937851452) (lf 13624500363)) (node (lf 11142328850567594852366) (lf 927827290380140572) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7583965263) (lf 891817739512496148) (lf 7583965263) (lf 7583965263)) (node (lf 16443662547) (lf 7674755338759085572108) (lf 16443662547) (lf 16443662547))) (node (node (lf 10134659219) (lf 89620667007004) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 9297996775047603634216) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5839151127) (lf 990900776048754758) (lf 5839151127) (lf 5839151127)) (node (lf 16846250203) (lf 9002920916466635718676) (lf 16846250203) (lf 16846250203))) (node (node (lf 33537050976269) (lf 864791194952532022) (lf 33537050976269) (lf 33537050976269)) (node (lf 516155) (lf 1080983764853276716) (lf 516155) (lf 516155)) (node (lf 942181) (lf 7305676339897124077576) (lf 942181) (lf 942181)) (node (lf 2105597) (lf 6789167522324991524902) (lf 2105597) (lf 2105597)))) (node (node (node (lf 10000343173) (lf 3178821) (lf 16375513192) (lf 10000343173)) (node (lf 31338833174537) (lf 9150341744470226436112) (lf 31338833174537) (lf 31338833174537)) (node (lf 1053962173398212802) (lf 8855419056655101018196) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 139104396091627) (lf 93467883945996) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 702640716170477700) (lf 3252619) (lf 9002920942854914785348) (lf 702640716170477700)) (node (lf 12550824083) (lf 837755297698627612) (lf 12550824083) (lf 12550824083)) (node (lf 102157552558725185994768402) (lf 105014367158308) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712114419) (lf 90169885884436) (lf 16712114419) (lf 16712114419))) (node (node (lf 10182981046450943836164) (lf 1080971123422527516) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1581241) (lf 9298122875837170237480) (lf 1581241) (lf 1581241)) (node (lf 67626206978131) (lf 120953259155548) (lf 67626206978131) (lf 67626206978131)) (node (lf 139105067180253) (lf 6936723459416915230756) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121506572181645) (lf 1080966176089964602) (lf 121506572181645) (lf 121506572181645)) (node (lf 1597507) (lf 9150539919346505515054) (lf 1597507) (lf 1597507)) (node (lf 1990851) (lf 7231925392399170682888) (lf 1990851) (lf 1990851)) (node (lf 3211529) (lf 945847188192903206) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208302727) (lf 3408207) (lf 8117477217419641045042) (lf 11208302727)) (node (lf 101166412513416) (lf 7896071233846752313360) (lf 101166412513416) (lf 101166412513416)) (node (lf 44535388872717) (lf 9127583752) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194343) (lf 114358605185036) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745239183) (lf 3473791) (lf 936857581124190278) (lf 11745239183)) (node (lf 16443220153) (lf 1116978477548535836) (lf 16443220153) (lf 16443220153)) (node (lf 64327672045651) (lf 13557555274) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130791) (lf 108861583835156) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237139) (lf 102265520603180) (lf 1237139) (lf 1237139)) (node (lf 103916399583387) (lf 1080963973643681836) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398294605) (lf 8707493781512778776584) (lf 51133398294605) (lf 51133398294605)) (node (lf 9335178535360133824700) (lf 120957285662756) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 86441664369572614215221262) (lf 113262784528460) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1026937276495052932) (lf 963872580610654266) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906676901) (lf 9002857859474782650376) (lf 15906676901) (lf 15906676901)) (node (lf 3473693) (lf 1062942977796407338) (lf 3473693) (lf 3473693)))) (node (node (node (lf 92918464454789) (lf 3473755) (lf 8117450199120411656248) (lf 92918464454789)) (node (lf 8633913991695749628042) (lf 6420223628153316507676) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 100949364644900102929465358) (lf 666609717040283660) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577380161132323209296) (lf 7453331359479384997900) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10035389081661512712200) (lf 819744752043212816) (lf 1062963868517335120) (lf 10035389081661512712200)) (node (lf 31339772796951) (lf 92364077367336) (lf 31339772796951) (lf 31339772796951)) (node (lf 134705007206611) (lf 990889780932476978) (lf 134705007206611) (lf 134705007206611)) (node (lf 141303956283577) (lf 828743702276407316) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3959660571) (lf 837765199141748782) (lf 3959660571) (lf 3959660571)) (node (lf 35738221912093) (lf 119852807847980) (lf 35738221912093) (lf 35738221912093)) (node (lf 14832853149) (lf 6125057697579801018376) (lf 14832853149) (lf 14832853149)) (node (lf 2056439) (lf 7748515306650433257508) (lf 2056439) (lf 2056439))) (node (node (lf 1400995) (lf 1080977173353726030) (lf 1400995) (lf 1400995)) (node (lf 8486466157489704943750) (lf 8855392024062220468288) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8121032807) (lf 9002920909869565952008) (lf 8121032807) (lf 8121032807)) (node (lf 3162411) (lf 12617318460) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375405) (lf 120959433146436) (lf 77978150488493595035746308)) (node (lf 10773096719422698307588) (lf 1080980471888609364) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 663623) (lf 9150666030031676768320) (lf 663623) (lf 663623)) (node (lf 8121032745) (lf 9002956938666584981512) (lf 8121032745) (lf 8121032745))) (node (node (lf 2885787659) (lf 3277149) (lf 8707773031077955321912) (lf 2885787659)) (node (lf 59927477723179) (lf 7822176177757792567324) (lf 59927477723179) (lf 59927477723179)) (node (lf 131405666967751) (lf 891789696731439116) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507124990160) (lf 7453367388276404027404) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 79724123619464) (lf 107212048007184) (lf 1098999263142936668) (lf 79724123619464)) (node (lf 93696104730989123407855638) (lf 1134999473395957800) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134705007206597) (lf 936852082962071612) (lf 134705007206597) (lf 134705007206597)) (node (lf 140754200477880) (lf 7453367392674450538516) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 12550643867) (lf 95662612439086) (lf 12550643867) (lf 12550643867)) (node (lf 12953559227) (lf 981897974504865836) (lf 12953559227) (lf 12953559227)) (node (lf 16980353181) (lf 7305649318299359805448) (lf 16980353181) (lf 16980353181)) (node (lf 1958079) (lf 891802893152731172) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1089541) (lf 3391803) (lf 115462680232016) (lf 1089541)) (node (lf 100616656707719) (lf 6198808649475800924176) (lf 100616656707719) (lf 100616656707719)) (node (lf 12101532530699875680264) (lf 1135024762163740748) (lf 12101532530699875680264) (lf 12101532530699875680264)) (node (lf 62129722712141) (lf 6789140486433576091660) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 15944059559941) (lf 3375473) (lf 945859282820808764) (lf 15944059559941)) (node (lf 1071961176664260750) (lf 1116978477548273692) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62127843418129) (lf 990873288258060308) (lf 62127843418129) (lf 62127843418129)) (node (lf 16846315699) (lf 9002920912068589207564) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161207443) (lf 864780749122306076) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023593) (lf 9298023796645367906344) (lf 66524816023593) (lf 66524816023593)) (node (lf 135254360342726) (lf 945866978798223434) (lf 135254360342726) (lf 135254360342726)) (node (lf 68727329366109) (lf 945837292588253204) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127663781805736280084) (lf 981884785264377910) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564855) (lf 7822257252446690033710) (lf 1564855) (lf 1564855)) (node (lf 1925349) (lf 101164197019656) (lf 1925349) (lf 1925349)) (node (lf 2105585) (lf 103365233573926) (lf 2105585) (lf 2105585)))) (node (node (node (lf 13221601413) (lf 3293511) (lf 7305793456577180106802) (lf 13221601413)) (node (lf 57727112224777) (lf 1080943082922672144) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388921925) (lf 8855419057754612645974) (lf 44535388921925) (lf 44535388921925)) (node (lf 138554573168874) (lf 7453250294686092181516) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 85771571798148) (lf 3219847) (lf 9002956971651933814852) (lf 85771571798148)) (node (lf 12416606373) (lf 864776895462899740) (lf 12416606373) (lf 12416606373)) (node (lf 120410819158163) (lf 801734198536060970) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712114389) (lf 9002749779680795328532) (lf 16712114389) (lf 16712114389))) (node (node (lf 10537312389) (lf 92369915838504) (lf 10537312389) (lf 10537312389)) (node (lf 12953526441) (lf 9298239969427482083368) (lf 12953526441) (lf 12953526441)) (node (lf 138003542139091) (lf 5460866824533992112136) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224653533) (lf 6936741473815424745508) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 990895282651873428) (lf 927847087293972544) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1614019) (lf 7822284278442500816950) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 8707664918298619166728) (lf 7852597349) (lf 7852597349)) (node (lf 3408145) (lf 114360618450986) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13355901063) (lf 3195219) (lf 936846586007912498) (lf 13355901063)) (node (lf 32438613270539) (lf 981863889644388368) (lf 32438613270539) (lf 32438613270539)) (node (lf 51132458639373) (lf 909801897895477256) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040911055) (lf 134149814779916) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892706439) (lf 95668450910254) (lf 1098987168515031110) (lf 13892706439)) (node (lf 16443220133) (lf 8855392004271011168284) (lf 16443220133) (lf 16443220133)) (node (lf 6241820741) (lf 14094426194) (lf 6241820741) (lf 6241820741)) (node (lf 16577781975) (lf 9932963860) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642887) (lf 113260637044780) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150620029098) (lf 1116994970222805036) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718605853) (lf 6567707497755597504520) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007735) (lf 7453286336677250744356) (lf 1007735) (lf 1007735))) (node (node (lf 104463940632718) (lf 119857706909772) (lf 104463940632718) (lf 104463940632718)) (node (lf 5302181895) (lf 9298239979323086733370) (lf 5302181895) (lf 5302181895)) (node (lf 1892455) (lf 8117450172732132589576) (lf 1892455) (lf 1892455)) (node (lf 3473695) (lf 129754318340146) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335429) (lf 3408175) (lf 114362497499206) (lf 1335429)) (node (lf 10773348923200854310916) (lf 1080981569252753494) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 581641) (lf 963883575726948428) (lf 581641) (lf 581641)) (node (lf 7181262891) (lf 1098953083654569992) (lf 7181262891) (lf 7181262891))) (node (node (lf 10403029131) (lf 3514795) (lf 7305793462074738245692) (lf 10403029131)) (node (lf 59926403915789) (lf 9150341751067296202780) (lf 59926403915789) (lf 59926403915789)) (node (lf 1071971074416656526) (lf 76972794044428) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7986913395) (lf 882782499758440460) (lf 7986913395) (lf 7986913395))) (node (node (lf 1204243) (lf 963859940119330832) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 9297942731852075089960) (lf 101717107859607) (lf 101717107859607)) (node (lf 990909030104334484) (lf 936856481008582724) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8389615675) (lf 8707745989688981749780) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550627467) (lf 954870335063883822) (lf 12550627467) (lf 12550627467)) (node (lf 139100906021021) (lf 1080980466318344236) (lf 139100906021021) (lf 139100906021021)) (node (lf 778319) (lf 8707601867903835865096) (lf 778319) (lf 778319)) (node (lf 8658067569) (lf 945846088681275428) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1409392645) (lf 3375425) (lf 134154378182736) (lf 1409392645)) (node (lf 8486285992611741450374) (lf 756683905188560912) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 99740291233317385855918146) (lf 1117024657037197388) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 68727060930637) (lf 7674584201973245181964) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 24740957888517) (lf 3506545) (lf 891820485338775620) (lf 24740957888517)) (node (lf 32439284424723) (lf 7895990175650529263644) (lf 32439284424723) (lf 32439284424723)) (node (lf 16174948497) (lf 12819136548) (lf 16174948497) (lf 16174948497)) (node (lf 68727597867093) (lf 8707809035685718540300) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7748434236364146507923) (lf 927831143905607708) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416639145) (lf 1134999473396219944) (lf 12416639145) (lf 12416639145)) (node (lf 1108003719927611542) (lf 945870277333106768) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 114852675792889672658419772) (lf 8707854076080038838292) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 86322065875085) (lf 878307492936286266) (lf 86322065875085) (lf 86322065875085)) (node (lf 11806492703664705601592) (lf 963865983540887598) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925351) (lf 111059801817096) (lf 1925351) (lf 1925351)) (node (lf 3260675) (lf 115459861659686) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7231862348606289805445) (lf 3260747) (lf 7453376416366379712562) (lf 7231862348606289805445)) (node (lf 101716168335525) (lf 7895990169053459496976) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928551710789) (lf 666607515869544456) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584211051) (lf 9002776796880513089548) (lf 7584211051) (lf 7584211051))) (node (node (lf 3154255887) (lf 3473789) (lf 1062957271447568452) (lf 3154255887)) (node (lf 12685041813) (lf 9150449837458353291292) (lf 12685041813) (lf 12685041813)) (node (lf 8929206032956583854226) (lf 12819251250) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2023543) (lf 6567806583544469602324) (lf 2023543) (lf 2023543))) (node (node (lf 14295408773) (lf 878307491728326696) (lf 14295408773) (lf 14295408773)) (node (lf 1531963) (lf 95662612267052) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 6936606350433440595976) (lf 120410684874907) (lf 120410684874907)) (node (lf 139104664527037) (lf 101166076067876) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 270351) (lf 981890282822516800) (lf 270351) (lf 270351)) (node (lf 1613893) (lf 9150539923744552026166) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 7305757404690416893960) (lf 7315693637) (lf 7315693637)) (node (lf 3178773) (lf 6789203553321033809962) (lf 3178773) (lf 3178773)))) (node (node (node (lf 22541129293829) (lf 3342675) (lf 990889781536456754) (lf 22541129293829)) (node (lf 102816082649227) (lf 8855364976076177129488) (lf 102816082649227) (lf 102816082649227)) (node (lf 100344237589254090412032012) (lf 990866691188293640) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1974385) (lf 7231952416195958210572) (lf 1974385) (lf 1974385))) (node (node (lf 44531361898509) (lf 119857706909763) (lf 990902975675990090) (lf 44531361898509)) (node (lf 1098981675520901284) (lf 8855401011470265925660) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 5704818709) (lf 852063) (lf 5704818709) (lf 5704818709)) (node (lf 2039929) (lf 7305712375291212873748) (lf 2039929) (lf 2039929))) (node (node (lf 12416360585) (lf 117660831105068) (lf 12416360585) (lf 12416360585)) (node (lf 1548349) (lf 963875879145439276) (lf 1548349) (lf 1548349)) (node (lf 68725718491165) (lf 7305577260705321746440) (lf 68725718491165) (lf 68725718491165)) (node (lf 909407) (lf 7231952429390097743908) (lf 909407) (lf 909407))) (node (node (lf 1335331) (lf 136352529055820) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768159698950) (lf 963875879145537600) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911047) (lf 7453376393276635529224) (lf 16040911047) (lf 16040911047)) (node (lf 3195173) (lf 12348883000) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335431) (lf 3227955) (lf 129755660517446) (lf 1335431)) (node (lf 1368103) (lf 1080983768276009050) (lf 1368103) (lf 1368103)) (node (lf 5436383241) (lf 963886874261880908) (lf 5436383241) (lf 5436383241)) (node (lf 15906726059) (lf 6567707499954620760076) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624270987) (lf 3309923) (lf 882808888037507132) (lf 13624270987)) (node (lf 1433647) (lf 837755296490553372) (lf 1433647) (lf 1433647)) (node (lf 5436465229) (lf 860285395295158292) (lf 5436465229) (lf 5436465229)) (node (lf 7718199347) (lf 7748524300655548481548) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570207763) (lf 1080953530431176720) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925158) (lf 7084387486198430908456) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 107759119622212) (lf 1761367) (lf 1761367)) (node (lf 16980599003) (lf 8117477200926966628372) (lf 16980599003) (lf 16980599003))) (node (node (lf 1286173) (lf 1116988376039227438) (lf 1286173) (lf 1286173)) (node (lf 16980091037) (lf 1080981565829988396) (lf 16980091037) (lf 16980091037)) (node (lf 2097372) (lf 6567806576947399835656) (lf 2097372) (lf 2097372)) (node (lf 8657969217) (lf 9003074047650059616292) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4630683653) (lf 3506497) (lf 14764802140) (lf 4630683653)) (node (lf 31338833174565) (lf 756683907336044560) (lf 31338833174565) (lf 31338833174565)) (node (lf 99740291233317385788735498) (lf 8043744299713359953998) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110016824881924623630630956) (lf 6272640659568023879692) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 81000834017453136196747268) (lf 3277173) (lf 8117477227315245695044) (lf 81000834017453136196747268)) (node (lf 12550856883) (lf 7822239228152575868956) (lf 12550856883) (lf 12550856883)) (node (lf 63228026200147) (lf 936838888822538276) (lf 63228026200147) (lf 63228026200147)) (node (lf 13724918087124272316500) (lf 1062926485121990668) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10182981046450943836164) (lf 981874339434151964) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 136901614297257) (lf 9298113868637915480104) (lf 136901614297257) (lf 136901614297257)) (node (lf 189124053745748) (lf 990907373118521426) (lf 189124053745748) (lf 189124053745748)) (node (lf 114852675792886373586534460) (lf 9003074038853966594068) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121506572230797) (lf 963872585778118714) (lf 121506572230797) (lf 121506572230797)) (node (lf 1153027620231151800) (lf 7896161322331974303790) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990891) (lf 129751499767816) (lf 1990891) (lf 1990891)) (node (lf 3326211) (lf 134151559610406) (lf 3326211) (lf 3326211)))) (node (node (node (lf 79187223900077411688054791) (lf 3457357) (lf 9002902918560800620594) (lf 79187223900077411688054791)) (node (lf 101166412513444) (lf 9150404794865009737744) (lf 101166412513444) (lf 101166412513444)) (node (lf 59928551710733) (lf 738665112055087112) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449927727) (lf 107761535320076) (lf 7449927727) (lf 7449927727))) (node (node (lf 5301985295) (lf 3383707) (lf 909835983359918150) (lf 5301985295)) (node (lf 16443138197) (lf 963856087936237596) (lf 16443138197) (lf 16443138197)) (node (lf 7852433491) (lf 13154902084) (lf 7852433491) (lf 7852433491)) (node (lf 7986798679) (lf 97866467393556) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237015) (lf 1134999476013858856) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 864791188308672556) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1126020867820175514) (lf 7748263089678137262088) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 9445872513900345131196) (lf 111061680865316) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 778267) (lf 1135012670153392192) (lf 778267) (lf 778267)) (node (lf 125358554259650) (lf 8855301948771138011194) (lf 125358554259650) (lf 125358554259650)) (node (lf 6778560549) (lf 8117414143935113560072) (lf 6778560549) (lf 6778560549)) (node (lf 3375389) (lf 8707755008982864412714) (lf 3375389) (lf 3375389)))) (node (node (node (lf 92918464454791) (lf 3359067) (lf 7453367412465659838520) (lf 92918464454791)) (node (lf 1053944579064422562) (lf 8855401004873196158992) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1695823) (lf 1098953083654234120) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323242088) (lf 8707691942095406694412) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10035389073414974177288) (lf 756694357259911184) (lf 945870277937086544) (lf 10035389073414974177288)) (node (lf 1098981675520786580) (lf 9298275991627431346204) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 64327672045589) (lf 16375513183) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121032761) (lf 801722104512135188) (lf 8121032761) (lf 8121032761))) (node (node (lf 12349259912) (lf 136352529055788) (lf 12349259912) (lf 12349259912)) (node (lf 33539064438813) (lf 113254932774956) (lf 33539064438813) (lf 33539064438813)) (node (lf 12839492372788570325020) (lf 666607518621007880) (lf 12839492372788570325020) (lf 12839492372788570325020)) (node (lf 2105591) (lf 846766896878944292) (lf 2105591) (lf 2105591))) (node (node (lf 417827) (lf 963883583041880142) (lf 417827) (lf 417827)) (node (lf 963883583311200390) (lf 1135012667535753280) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15503777959) (lf 8707754990291166740488) (lf 15503777959) (lf 15503777959)) (node (lf 3326245) (lf 108864268189756) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597579) (lf 3424567) (lf 120959835799626) (lf 1597579)) (node (lf 56628003266567) (lf 1117024659922944112) (lf 56628003266567) (lf 56628003266567)) (node (lf 860241) (lf 1135023662652096588) (lf 860241) (lf 860241)) (node (lf 16846250155) (lf 8707529812508821061644) (lf 16846250155) (lf 16846250155))) (node (node (lf 7453250302387237781643) (lf 3260781) (lf 891816087292264508) (lf 7453250302387237781643)) (node (lf 11142328850567594819598) (lf 954848888547016732) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5436465169) (lf 891794096455729172) (lf 5436465169) (lf 5436465169)) (node (lf 16443662515) (lf 7748542315054057996300) (lf 16443662515) (lf 16443662515))) (node (node (lf 10403094675) (lf 783715955829489692) (lf 10403094675) (lf 10403094675)) (node (lf 1515577) (lf 864783492532666408) (lf 1515577) (lf 1515577)) (node (lf 103367511432038389123694614) (lf 108864469794886) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16846250171) (lf 8117504222524730900500) (lf 16846250171) (lf 16846250171))) (node (node (lf 51129237020685) (lf 878307492667850806) (lf 51129237020685) (lf 51129237020685)) (node (lf 516151) (lf 1117024657037197356) (lf 516151) (lf 516151)) (node (lf 942183) (lf 7453250292487068925960) (lf 942183) (lf 942183)) (node (lf 17249050817) (lf 6936741474914936373286) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 11074084997) (lf 3227973) (lf 134156257230956) (lf 11074084997)) (node (lf 57728185999399) (lf 783705503087034384) (lf 57728185999399) (lf 57728185999399)) (node (lf 981897982089117834) (lf 9298140914424935563348) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 139104396091621) (lf 6567806579146423091212) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 702640716170477700) (lf 3424633) (lf 936856481612562500) (lf 702640716170477700)) (node (lf 16308986035) (lf 7822257242551085383708) (lf 16308986035) (lf 16308986035)) (node (lf 102158438002440724053245970) (lf 90166933577764) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980549875) (lf 6567779561946705330196) (lf 16980549875) (lf 16980549875))) (node (node (lf 1243039678521843716) (lf 1116982328255512604) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 16711688377) (lf 8855419032465845207080) (lf 16711688377) (lf 16711688377)) (node (lf 104576584825608357357961290) (lf 1062970465587028060) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 139105067180221) (lf 7231871364596804927524) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 121508719730837) (lf 1116994973108994106) (lf 121508719730837) (lf 121508719730837)) (node (lf 565315) (lf 9298113871936450363438) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 7453286321284087955464) (lf 1990819) (lf 1990819)) (node (lf 3260685) (lf 1098969576328986662) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13355786375) (lf 3457359) (lf 909824988243640370) (lf 13355786375)) (node (lf 101166412497032) (lf 9150449830861283524624) (lf 101166412497032) (lf 101166412497032)) (node (lf 59929625501773) (lf 860285394489851912) (lf 59929625501773) (lf 59929625501773)) (node (lf 16175194319) (lf 115458116829196) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892722831) (lf 3506559) (lf 945864780378947654) (lf 13892722831)) (node (lf 12416491669) (lf 1134992876326453276) (lf 12416491669) (lf 12416491669)) (node (lf 51132995624981) (lf 13556768842) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130775) (lf 111060607123476) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237127) (lf 105564055535660) (lf 1237127) (lf 1237127)) (node (lf 138001394393259) (lf 1116992771199516716) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725718605909) (lf 9002641686692668473352) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445872510601273245884) (lf 11006705700) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1269911) (lf 116553870311459) (lf 1269911) (lf 1269911)) (node (lf 1026937276495052932) (lf 1116994970222952506) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443547845) (lf 7305793433487435923464) (lf 16443547845) (lf 16443547845)) (node (lf 3490077) (lf 103366038880306) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11342520453) (lf 3490139) (lf 882806689014251576) (lf 11342520453)) (node (lf 33538124898341) (lf 6715371533333206204444) (lf 33538124898341) (lf 33538124898341)) (node (lf 100949364644900102929432590) (lf 765688908842614796) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577380161132188991568) (lf 7748479264659274694668) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 79724190736521) (lf 837759150552727568) (lf 1098992666073170000) (lf 79724190736521)) (node (lf 31339772698647) (lf 954855485616783400) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510330785941) (lf 909828286174543928) (lf 121510330785941) (lf 121510330785941)) (node (lf 140754200477940) (lf 7231970434992514236436) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 6107144219) (lf 864786796906020910) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311917) (lf 131948912148524) (lf 68723839311917) (lf 68723839311917)) (node (lf 121510733455517) (lf 6272631650169745866760) (lf 121510733455517) (lf 121510733455517)) (node (lf 2056431) (lf 882795693897973796) (lf 2056431) (lf 2056431))) (node (node (lf 1466531) (lf 1135020366734786638) (lf 1466531) (lf 1466531)) (node (lf 5436399685) (lf 9150539929242110165056) (lf 5436399685) (lf 5436399685)) (node (lf 66527500754985) (lf 936823496263729160) (lf 66527500754985) (lf 66527500754985)) (node (lf 3244331) (lf 129754989428796) (lf 3244331) (lf 3244331)))))))
set_option maxRecDepth 524288 in
private def p28021 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4512152c3a905490aae1d482aa84eb07f413a427983fa09e213bc1fd04ed0f661e383d887bf0f1c1ef43d7878e0f5a222c3cb088910fe1e5843e887b0f2c21e4317874e0c5a18dc3a706350c761d3831c86db0e941b64367874a0d9a1b2c3a506c908c60fd8230845b07ec116423383f608ca13dc1fd04f513461e684d089970f34265422b83f608aa1fdc3c907f50c561d3831486330e9c18c42c383fe0b0a13ec1fd04f90ff61e483fc87f30f241fc43f587920fd21fbc3c907ed11061e5844088870f2c22144cf879a133a1dbc3a3076d445e1e59116a24b0ce4907484b874e212a2f8c04b22490a9e11582310be20a9a3f2c7e503b91f4e44687d302751fee46087faa443058c8fa8172903f230440f521fa27e0aca90ed2190d6d486e3308684a433210c45c5217a37a22e290ac5db07bd484e31e863f0b81484607280e10049483e1d386e102c20c62906c5830b2d3fee7728ffb033a3982905c4d709e213b478444cd879a1332904c1eb06e605f40d350c389ca430a903c19101b2079a3f0c83b0fc148160c08711096a1502901c71906cd0f7602083dca4030e9c0b08314917f230445f51ffa3fe48040d081a31a8d48066ba819d1ab147fe6b58d4f033e375a8fec44f08d23a9a8dcc5e3237147ee79890cd09c644028fcc7770efa1d52266c6a9099947de1e683c70a252d9e5b38acf15860dc455351f5a16647ac373852ca06b403477584e32069133609684cca3cf0f2c31085c096cf479c5b9837316cd47ce3ce859686d30e941b44805905a20120e3c1df038d47c609184cea3df47a48f551ed85860094137818f06d547ae02e8230a3d317d42f88788856707dc15951e786ee0df45ec51e595d22f941b98bfea3c70a4471251e1879a048c26651df8e320da28eec3cd099944d61d18393076d203689a880ca3b7033c14f436b874a0daa8ecc3a50e320daa154c3a90551475e71e8e55050e39928eac2a50cd319a433285c0a3a707d4043826a9d431eac1dd4e8d9d42474c746844f1d69474e75091d3089a3a428e9c4531d433a9475084651d0d47463be87750e0d473e0b1852aa2530f0c3079129238d473622a84512195472e01991c4a393077c0b951c783ea022c13551c58b9e0f4a421c88d1085470e0ef8176a383045c01a84e522a246fe8a5813aa37b22343e951bb908a1f5641687d4a373013406347238b5e16c439150b38bee42ca8dbc4ad236b037c24751b387461eac1db51b18f560ee28d7c6550742033c14e51ad8f1e1c3431785630e6646ae33d91a99196233445451a7872a46963cf83b8a3471954318867a87631e441d851798b9a00b48bc51a18b9a1ca431d519f8ba218340fa808722ba09a48ced1330fd9466e34984f1022a04ec1599199902a1f3a8cbc7ab0b354656278813aa327022c1344815918a20528c8d1910baa174486951919f0217347c1518f825a1342183c39f060d4636049843ea317192c012818303cd447e41790e991ae20323ecc8cd0fb143060b181768e2719f489a885a842b1c5438985c0818f07e410a40c38186002c063422f83f608ba859c1fb223d3a76227901a9d133a748608e8921653a7674e8451089e3aaa74ed0e908d23a728c4c3a30775461e0ea80f8a30b05fc2a14e8988ae113c744513b81d244ea8c1c09308854606021811d004945fe388818106ad45f62c2859687b7012c1ed51658b46459431d517b89f2045409e420d8b9608323dec7ef118e1ef28bcc1f122ef0a341075175820a02fa8b9c1970b111c2629c87250b111c1638487770e0945c60e080c4a2df07c4106516d913a1fc28b5c247041503c6393846b0c7500a6014846301e202d28b4c7530c8d459e2d585a507f1459644d88c51121458e39384f70d7145760f8803122b945860f8827f041d227645e889ca2bf1ca435c47b18f6222dc35c515d851e083a425c6eb02d20c6241ec84b118a20f28adc66f0961456642588c50fd9455e0b581e6a2ab174c01b84f907a5454e2728117027945462ea820ea29f1bac0b4852aa29b04f48a5c7f30fa322943e8514983ba21e446687e4a28f011c1ed46898cbe1a228a2c6610551450e04880bc8d1b0f2c8a146878d0e1de434651438c420274220411d823e04740f351418a4a1bb289fc815118a22ca89ec3c70bb60f6a89dc66b091d44e61e3848107b6169c220512787520a9a3afc66b09251d763ae87750ebd211e44688468ffb449c3fe51378ee619f446a913591ae229a897c8c51095000e0018001225d215e4568856a24b0f1c8925133918a1ff2898c16303cd3f56306860b1fa921ae3d8886aa25f0d4434982b490331ec440c512d878e178c1ed512b8de2399a894c4330f6a200a893c8c5113544962ef850d07bd0a8e1d482a290a30f1c1ed47b58f6a214240bc8170fff22f43ff47c9915a1f22325c16502ce0092323c64b0b4e191a891c15f02ba00921dcc3a30771448606780faa23f01a411843b3904a235c464407d87360eca03bc07700fa009288ec0a901e5446e71e828f1f9544667128f6105123d02842c28f1ccd41de83b907d08a2421283bc45508ce41da88bc1850312110a843d117210e11a483b511788ae1144840511387960f1c88990a3222b11a4848511388ae114484c420b83e2082a888c06100ca079a887c04707bd443614882871c79442e143828d1e81) (ReplayFast.packedGroup 6 0x4c0613191af26020d62986c6d9060d4c2e3c781e90c6202a48d15309831a079a983c06b01f54c1646981a8a6071f7c4145301904e203a93cc17d0e1e49e40d452ff8086450a910c0e924414bf63e18844a58f0e9496352fb807a471401252f983c2042a97bc04107b14bd62f983faa5e720b40bf870d03ba14742a052f1831215f40e452ef81b20422976c07d25d706a4974c7df106d4b9e816828d1eb14b9631792c0a4cf1e7493352e38f4e166a924c79d2491462e05d918aa56f05f495b52e18306061401252df8316079a96ec1630a594ade1bd92b68fc71f243f152db90f2217296cc60500e2481296bc3e108fd228e3e188a2a5ab1e441bf92a6a5a7398472b844d1cb54b4642d847ca59f114480552cd8dc61e22965c42b2593196423e52c78e360da4351c6a30f114b163d483b8a587196414e5007a00e119c22a9002a00f401c228901e8e3f1c7c1b5475b8e2e15ec3ad52c1819e19548d152bf82fa0dcc0d452bd87021e4403e52bb819e03e295cc77f06d54ade3878358a56b1e9c2cc52b38c2e09da958c5df07bd4abe3c892aaa55b1ea434552ab80fa1ccc954c8b710614a9e0f680ad25014a960a3814100494a8e1318358a5431eac946529f808e0f6293ec79724f9199615182a90cca09ea94ec1d525014a6e067826301f246bc94cd0e90f894a5e2bd8596a52b1c442158542a527035c23f5291892a164a947c7210ab14a361a39188a5170204083528982c20c62920c65324814a1e068847f082219f2942c0cf25014a0e02180bea50301f492680f885831c6c0c582c106d949fe32a927da4a648c433d525b8c5e1e3c2b7817f0e1a10ac399925b0a8549ee3ec87e4a4f31ccc469c7e111a539261478e48a4ef06043888358a4eb08e40795273835247be8f780f8a4e3078c0b9526f82c20c6a936c05d045d461e8c381a8a4d7176c1eb5269a49a01f2933c5870b31499624a91968aaf06242ab52638ca611f2930c07101f5497e2fb83faa4bb05fc2b3870d0a85496e41688d0a4b31744147915d22db45b431d525782960712916c70f223a195413188a721d22094916829ca4ab064c39085568cff0d6413091268cf319fc3b18678a4a707ac928c79700f9493e06f8108a49b1f2c41b524b81ba449a924c5870b2d491e0cf8ee6a48b0374912524382c205d2920c0d108f948fe455867ca47b00ec91dc093018948e622d8e56a46f194c91ac3e308fd48ce3b0807ca46320e4458522f816618cc14a522d83aa0d62915d1c5010548a6329867ca44f216c3e252258cc2449a910c66b224d482e32c829ea06b482c81a520581f61f3433e51f581fa47be3e487dca3db21ac42051e3914a1eba8edc70d0a8147568d48732a39b078c0bb51cb84823d7a750c3a31d41201640287e8a38b016402d81e68fcf1ecc3f351c183ba225a8d1c0f90cf61f363e688b0a33f1c34447519b81a203ea8cac6610549464e39885cd0e6546160ff91ec854f07ec153517b83f648828b1c3a923a945860fd91eea2a307dc8cd512983f647d2890c02b232944763c791a291c317348b148df8baa457a078c5cd01e123760f4911c91b7162c90248d988ae473246bc46923952336045912891970a348f148c78742476a1d8c39b076123160f891c091830efc8e248bd851e467a456c60f2325223e2c5918487771e9c1dd488d806a454243fc5d522c108360f8820c907700dc8bd420783e2081a1dac39b07690a761d0829c84d707d4135426d83ea09b2134c1f504d110de1e18436861307b48904221873e0c220f9c1f304410a7e1d0829e88670f0c219430b873e0c2a104c1f10411083e0f8820e856b07dc15a43af87360eba1d6c39b07590f4e1df83d2897f0f1425f43ef87820fba25dc3c5097512f61e284bc8a87162c2a1447d8b1e11f229fc58b0a7d1eee41d87ba907320ec41c47cd90761f320eec88f03b91f7e44787de90b3223c42c4861911e2182416c88f10fd1f2e44787ca800f20b400347f7905a1fda3e1c82d0f852076416881c8f6722343d94889911a22223e0c88d0f8121b6446886c8f6f22b43db48ab915a22aa42fc8ad10bd20464568810901722b44054871918221c2424c8c1109122de46688ca90f3233443c4855919a2152413c8cd104d202646688089127235c44947b991ae1ee243bc8d710ed216e46b885a904b235c41248a5914a22da443c8a5110d208e4528822910b22f4442484d917a213243ac8c710e9208646388208fd723143f547ad918a1eb2432c8c510c91dce46e877291ab23843b9489991b21dca44bc8df0ee5225646d8772912723543b945a3912a168a448c8930b451fae44885a28fd322642d147e7912e168a0eec7e903b91f8e3f381dc8f771fac0ee47b98fc6077202bc7b900ad1ede3dd8056800f1edc00347b38f66001a3d7c7af000d1eb63d68006a2ef07c42e69176a447012c28483de86ab0e741aa4357873a0d5a1acc39d06b115062c585408a3f163428f447b8b1e11ea23fc58f08fd10c61e18430886b0f0c21a442f878610ba260c3c5098148561e39214a4070e9490143dd878e0f728f5c1fb23d5443e1e3910ea3cf07f48f351df874a477a8f8c3cd23e1471e30791c6a31b0f2c8c6518f8d52463a8c1c3cb230545561df9154a2bb17448ae520f80be459a8bfc39d22fd0f6e1e383daa28f0f1c8a351458752)) (q (ReplayFast.packedGroup 6 0xfec2218d531aaa17a4305853b0b46356445287d10d72454c39291728bff07c4437886b10ca1fdc459820d111a1ae435b85ff0c52168aa0dc691283621bc43287f71166083430386b6a837506c3488117097e145c1fd85191bed506e348915d0fe622949e14e358b861a4471a88b9278538d608b8e34a833457c0ce88b9237a454aa0ac60d0512474a9d0c691278538d68de91209b971f548904d5f8b86009c6e58d5f022e38d412393a09b97045c2e180271b963e5c708824727423e5a6e5c1170b4e170c013800b084a3644147915d0fda1fd43f88865237a227409e8197033e382c6e58dc927e214e422185891bfa1c9430584570c75372e08b8d9122ba1fd48de813d033a37741628dcb048a3644147825f15fd10ce22b84329c1b170c2d28027001238347998f351d8a3874a0a851707f6146478954158d2245743f687f310ca229425f86b711be046c37a8f051dee0b1477e4e0d9c1a0fec28b941b28325054884541ba82a3ae2a0cc117282a3e54a0bd1bf22b9505608b8691097e504e43790e58faa04ea706ce0d1d323e1c87290e728230a3c4624e0d822e14642078e0d1c1e36346ad869103e20a3c25f93df1119503e26c84d71e6950363be877728171b243ab5409813602741b554078b4e169424083f9280b004c2205403806a0d4408a826b100244cc40c87ed056a16741075401803603129ffc54523e14ff615a883b06f61ae29fdc2dd02e94fe695e87b9105d4fde0f592eca7eb0f4c42287f7041d4fc608d93f0a7e7175c01c820ea7e31a5c26053ef889e182c31d53ed800a0ad2461c839118520ae40a882aa7d71e541da4b6987022da22cfc59f05654fa60cb80c4a7cf136409d53a5a74a33b29f2c01301814f8e006801b017d4f863a98648a2bf1394348915ea7bb1bcc35b53a58832335a8adc28f041503c630680f09a3f14ec21a4d158d3a4772685c117027520163078805238d33e605287ac998716bc3244c718b5e1902103ccc3040e31c264ec2f7193a0bba665c5d90d9a16dc3204cb38b4a16bc3224c9d874a0e9c09082c2979f0c845e74c8d8d3a048c28291dc98e331c468a93dd0802347a638d3dd083210346854c638c42027413e42079986081c1d483a70b4a08cc02e93dd18c6103c2128d1e98c7318c2068c709913183c2194c798b5e1102103ccc307ae081c4284c6d822a317c90b912098bf171c6444c59805a0832628c5d522dd312e08a93a4840f134c9ee83a5074e0ea4004800b001a009c0258041009a011c1158233046a16bc2d8827d0586312c1038d1f199632746598cf90b960a0408a91bf0415081e1038ca90822314262ac47701da456a103c3a5074e0b0c1d4827d09a6103c62a8c5918e2317c14085cb022a081c3fa87f3237a229409e819f18da141c63c8c898d264f0a625cc8d1912104462553df90da1fd29eec3a707524f6e2fb806904654f662ed83daa7af004c05f53d58fda1fd43f8912f0f82227421980b5094218e29e9d2e9034d4f4604487f50f8202da9e7c4810d194f36025850907b14f2e02583d8a30715148c153c980be0fea9e3c5df07ad4f162ef9396a7871bc427886b6a783067409a53b98bbe4ee25b0c37b16c14efe3f988a50d654ef628383d6a77700d409d53b98a0e443a9dbc3a5074e4ed609686a905854ece37a86b6a76301342f183dea5670e941d492b2a75f0c8c9d553ada42e04ea9d5c13b242e1ada9d4c087016d4e9e1a8860d23a54e9609d914b04194e8e01a93a18276452c8b7539f8ef61e14383539d8d2e046c25f539b841e1adc9ccc8a50fe54e5e0208850a72b177c1ee53938d261ada9c8c69d23e14e3e0f28174a71b05440ba538b874e0ea49c4c05d04554e1e32a867aa70b12ac9715383873a1c3c44953818f2e4a060f69280a6ff07f40fd82a48d4f1ea494646a38d4e1a8a9bec70f0e654dee05581e903514de62ef9146a6ef1e9c2578598a6eb058c2cb87770a594dce32a84a90cf94dc625792e2a6df185c32052c981ae4b229b6c16302e54dae3bb87830d091ef63de916ea6d3064c3908554a6cf1e8c381536581b2036c01253638f46165a0c2c18503064d8603d807500494d7e92683b4a6bb05f49adc70f06ad4d66258859aa6ab1b640ad822086930d249aa52798ade49e29abc2431ebd4d563d29188a4f30dec93c53539b4e3fbc1238f4ea62b0dec98a5181812207f48c05351812203129a7ce63051e3d7a9a6ce53051e3d3a914c60324514d2e0c181c2a6933a3446c90b708d243c2093c12b024e079a9a3c6330c5e2e8a9a2c4c30a4d4d0e1c391b0a30b04a48c253418f564cf299fd28902c20b3c0ba533d867a46228d2c39323494cee004801301894ce60c3838b03854cde2c28594a66b1e44386856325554cce1d2818703cd4cc60c3836aa65f1dd4345532d850232ba995cf511caa0a047e2530d82b64c32994c37124ef098c93b532786b201f4992c8271061447e30b82789017447c14e480784c60dc41498807101643a441a829d0ec601f2991c18723bd4c860548e24a5cb1c44980518783d21e3c05592e4829f07a43e587df230d05160a2814f00491f8e3f180f8a63f00ec05e531d898614aa8fad1f503494c3e335930ea6371eac2cb53198c3e09ea98bc70d0e654c563179278a62705a42965311a4220aa22a9c3cd0796154a987c0e90551) (ReplayFast.packedGroup 6 0x134c0058009004e363c10f886d0f6a130425f85390a2e110c6c484330a3211dc78e4027804e087e45c804d0082012c6b086911b1a06662e393c2804f0134020804b1ac2045c34884d30052009c00491bd10da35d48a984bf1b0a067c28b8d8b0ea619040cc85190f4e19746c383f709561a2a08cce0d0232087c1f684d3004e505a1f6c3ed004e046405a85d51c1a134c10f8d4700ae1a440148041001618242ea87f511721ae43928649100638d46ed460989a61f4a1f6c027023202d4706821f00ae00a4020804b0016231414782810baa134c6a38691096614443e987f5103622e435c872507da192415a8803069e09ea1f6cdbb1b8e38846cb421f8082012c6b2411980ae02d4706800b0096010408b811b1ace04642ea869109a6009c10f820e82330a2c1408d6b1c6a358a02bc0b50d2238342698041009a012c0138057022e35842ea8119043f1fcc45286b70de235da08cc5d5043d015e70680b502321a442698041009a012c013800900ae35846b881f10baa02241f687ed043d0fb62d78609078a21943f587ad097e145c1f68d6e843f45741078d790502185c6b140579c1a02d42d786910082013402b821f033221944598c5f1b19087e70684d3004e505c05a88c500820a046db80410c2e365202bc6d10d2a1754026804100ae087c304869109a60f1443787e9097e0fa400485af0a2e0fec0208df70c2e367414088c48da3009c26990e48d2b16bc34884d3004e504c0cc42698112115468f419989a601040268009033212fa10fc1f103ea363c30b8d7e80af04642db85af00820134013800d001212cc2e6941900ae087c0f88d891afe360c6c2845706b60b0c8a7819913c5087e2e686090d220f1410f82690fd5195e147888c84d3009c08c85af0d22134c020804d00120f1443284bf0a2e0fec13487ad07da505c6c3426981120fa46f74057804e1734a0c86090d22134c1e281f5051209a402b87ea84d30a240fa87ed111a195a02bc08703ea44cc8e9805704d10466304869109a60104026804b004e00241e286150c421edc15681191ac2363c6bf81170b9a0a240fa808728321a548e982690cae015c3f54657809a01040258d61043f134c01381598f9e04ea02bc3c510ca1eb426084bf02b2035410f83ed22fe209c02b41198f6e0ab4013804b0082134c31086150c121a441e281f10baa1b5c401811702321fb43f98c53189e35e46b191330fd6229414788df117a474c35c86b70cae1c3c3c686d11132209c1ab47b78082012c3ff86d70236045c6b346d789a61754004802700821a4430a862110061fcc45286b70d721e340f88609078a1fb43f588650b5e130425f858b0a2e1c341fd88910dae14646ce46d78dae07c404388bd0f5a0e8432b815901aa087c1f687b70ee522466d08df7010e0fb43d64803a2ba083c1408da08fff0024013804b009a010426986210c2a16bc3048691078a35846c78d7f1b06045c2e6828903ea021c34a8269052e066425f886f10d6207400385a30566087c17c82331af9066628b851903311a562d78609078a200c3ff886d0f66224425f851707da06620cdc2b5102e50520ccc3fb1b0d02d60208027009635ec08b804d1b22383426980b5282e384205ac041016a37f40268d9103e2012c6bd811718ee31ec70684d30052009c00583c509661854221853918aa44cc43284c127e212f42d0859d1b92351c6ee8ec71e6e368c04391d304d21eb406a81591c1e35243fa91bd027a066c0cc81dd10521a5262ace0d008201346c8804b1af6045c01480270fda1f3c269813d033e382c62a9172816b01040258d7b009a364470684d30052009c05a8e11229a382c7008e0ea29b022408b819f08aa14ec09e87cf225e219421a85a10981380608b8c55237e352234ac6950d2e0d5a05ac041009a3644013828f0ba24e848ae84570fda1fc48a6912f113a02d470053a1851e1f043fa91739a92383a8a6c0890c164f5279bc28f050238446d186171c69351e1458d468f7f1f443df4f1f9e3e04f2791d14d22b93c7e26088650f9d3c761fb8d869adf0fec6b74f158516083a763c6171c424da413d4e3586b609ea710c7531abd383601483d69aeb06748a94d698e2e15426afc6170c91356630b864498ab0a0462a86171b4535262e5820e9a8f06748a6820e98b318542204c55851619243a98ddc8c73188422146298fee4572014c0470082013402580270016177c2ed83d50bfe136401440b58c16115c21980b518aa18e205ac08908ae02d2014d40f0052135c6bd40298b4e170c314802909ae3c7422084111e2a12042118f2293bf06242ac40298052135c79b455f848e3162014c02909ae3b1a014c4570c160224123828f04161fb43fa87f1225e1f0444e8433086a00a405a80b70c7218ec23b85390abe03b40cb866f0e4a12c42c48f1e8c53135c71045ff804e002c70685ff084a18a2219c0890c1610ca314c5a70b8635e46b08d7b1a8e0a3c348915d0fda1fd43f988650f82229435c86b711be1c9439386f31ad635d46b482c51ace4fc429c84430b1235c40cb808908ae02da2ffc5a70b861694013800b0012045c6af86911c6a17fc6c78d490c52219445993a08c530f1425f84c10a2e14e41fd84431b0e36242f480890c16115c4ef83eb0fcd17fe3488117078a07c4a0d8d5d0bfe12fc26085170a72))) (q (q (ReplayFast.packedGroup 6 0x52406240db866a02041a0865d0cc252cc12f825d042208cc009815f02e2040406d928a82031e1c08081e7035e0312a59c081068252c68e6810aa95f16fc267431983be0c62a3fd47f0a2552b62c39376a957160c9bb54a987664df2a53c661292152962b38bf0a94715ec98d54a18b064c6a415c01707f1102e086914708150cd60408161066a05da1c2c82b0709363e0c38d8ea93f078c085549d83c60422469c56d11a5520e1a09482a9370d0c3639366a93316e43364d8f8efe0e2c9988d8f0385525e2bc8596a92b061c1c582b706d1508e3659422a92707ec0ff83169b1f186c6c74d6f8efe1de46b754918c22191292fc66724bd523e15f8368a91b2a941c08ba0a81f428ca0790989e533ca426a8f0ea917004400f80c4a9134b749ee90c0a90f0d04860548585b61d5aa41c15102f1059e295852702ce0fe2a40c3cd0792149aa3fc1ff079a1aa42e0497792ea25dc2e0542986624a22580c53316012e365c6853328512e365c685351731509e3009426a83707f40fd941aa8fb0d3410f547b83120712a1dc3412875510e0b19442a8cb14b4a328526a8f3025413c5477a52a51d696d92caa8e715640ef852ea8e31c340bf88d38e62234c0d3546f8ad20f4423a46c38ef21e0c36145818b02155aa36c35b04ed51ae3e58828a8d3489c07a416982d20c72a33c22304ad51960b284cea8c7077c18e47bd8a6a2bfa039c7bd00e55186256859a825304a40f35087a10e39dc737844f1ce1517e276945d889e2302a2dc1930316133a725c169063539166a58e450822392aa2cceb71d22100c74d54578682097aa2ad0f31d6e114486743b183d60e041d846c38d861bfaa29c8791061514609384cea89f10046fb544d82fe4c1498b544ba89237dc2008deaa893106c20790b0a88f1b5c55341ada2b210d20d5c1ab039a06b2a05c77f0ef2502aa22c0ab15f9510e1f0852ca8830fe407282a2a87f0d6c179543d98822ff41918bcca877084c12f543980ca08c2a1bc579263550b6047942ca86b024c06054338c622fda117c069045d0c3e032830ea86318c43198b2ea8471dfc3bc94229e6b3c346ef8f34a85f1de43c18706a7af00249eb542d836a02f2187c30f046150ae04781b5018950a62988b90a84f181c58150f5a1ea50960f18106a847160c3aa54218382030aa0fc7790f061bfaa0ec223023143d62d385a50f0e43d408392a901ba19b2583cb070c5e2bf2a0dc0dd0545506622890f295f32bec583837515f1505e73e844f1cf1503e2288e82a7eb024406050f583c2041a75dd0d321ea114475d53ef820a00ec06053e796062cac31a8b46a7bb017c1fc53d5902a0ad29e1c693022a0ad29d3c487241d4e8600280b6a29b04548a642a1854209da943c4a9250d3c8e0188f22a72300c4a0b480587862012997c77f265d4e2e2e393dc8d6317343584da3806e368a6a3c0311a8d4d762e69418989700d46255357a69e40ea99fc331267d461e2539186a4ff1e5c93f522d86f248b2942c1ed250945869c59160a3a7175c8e9515b8062456a989c03522dd35e60198d788caf07c432b4d638066358a984c5cf27dd4bfe14393a6a597035c965529583024a5297ec1ed257548de24e9236a5db0df49294d87805a361a08cc16102310fb62ef83eca5a70dec9ae52bd83d64af2906c79d2419235e1df88d6915b07d445643bb87460eea446c1f111194b0e2829390a57f078408450dd8a8a110a857c6eb262542b62be92b49e5b06242aa4dff80ce0fda6fac1df038937c62f783f89bd3018c0f34de384924d5a6efc4f309f23cb2205cddf1bc637d4208840a9bc7377c6f88de3081237a26efcddf1bea37fc2054ddf9be2377a6ffcdf5084642b2205c40b217d37d620b841d080a4372205c423081642ba6f8cdf51bfe100c6f84df5882a0ffc6fa52aba3d2444411852a981be079a94ec88510d14a1e32980d1106e20d43e5886111564a1c07d525f8cc6170291fc6310f1e19ea90fc0d10942194c23f51ef8136153422151d380724fd28dfc09104f546663cc86fea31f481c98493608daf1e9436b51738d8e1c1233fc17b03c219fa8b5c34502e9454e0f580a901a247bc95f514d8d260aca896c865097d439628c939ca00f06ec97f4f37866605d278ec69d09a13b1e2d782769c4309440414e01822a1a4c90f8c5e908f211c3fa4dfd84a200fc0634dc9a37a371e08b93e69b77139435b4da389c635e26ced1270465365e12991ea9b2316dc2d486489b1f024413c46b18e4e1ac26c5c3d325fa02da6c4d12f0865361e2e5916a9b0b185c13d4d5f8bb21d3c6af4d83a7524bf446047b18f622102661c5a5198535fe2ed91469afb176c9114d7988a20f4a078c28901e135d687288449ae301348964d6f872e1d5a6b1c46707a5358609d8d49a42e1ae215dc31906360aec11485c09a3f035c9614c7b88aa067c56b480b81ae19644054c778f2e194c0f684a118ab0ed4627d23f1069278e9548730917b00242d288509133048c2654891879a463a436c05f07ed200e2b784a7015607a43c78381253a4bb23ffc72103260daa3dbc7910e1a4aaa3dad00725a51b5e1a591888da307ec0fc82568d2b01a492f4609871a477a1f6c50107b9087e3d0870682330cd418d40b5822a1a4c09d8057a3320ad2013c119016a383402b804d0082012c6b081170d22) (ReplayFast.packedGroup 6 0x52645e5c10117ae102c06d80ff179646e43c1914725ee502c0a8933f02512f2e2058075020a040407f8bd701b62f2c7e993a707fd2f2e01d80c5072e35bc0a4940b02ea031c0b08f791f1a19ac6c74b1196222f2ca838bf497970c841938bcaaa3f0c845e45507864a2f12a6bcfb3046e3d7aa4cc10907fe037c6f84101881604043409507249f01d4a8e94b882032f5c205951f0202197432f94ec8203102c5eb951f1f1a493c06d840b17ae446ca8f8f8d0cd6526403a807b01fe3f4ca6b81012a01547e6bf85db07ba52749c6551d890e37c2a80c2ed0e9e0bca094c5a90d920bdc179838d02513a963a9874d05ed3a2611d8fa49ce73a24752845b08c61124743445988ce116473954238dea1bdc81e4bd7a6e22f5a88dc03f21e93a0e7148e8297af1de4a308bd6a2334464a89911b050239927e8c23b1f692f5e2058bd71fa20104a1183d89fa3102c7c6d3a729713aae7178fd11d560a047c654e9aa0213b42778eeaa9232d6c10c8b50a857092c3fd88329c87284450c84b5140d38a67218e289e8f2daca748a9a9d4b3a94225845d21753a9674884471d49390e1488287051a388a714cf471c520a0c7214f47851e3d1a9d3c05f1be146160b681e697af52442ee86c90b5616a4205878717ae037c8c2807b02de05b4198807503ce0bd4094818f29ad46165eb840b01be52442ed878700f605b40f3942b257e4e9ca5c4bd7a922177436485ab0b52102c3c3877f17ae0374a8e807b02de05b41988075230a079aa8ec7792a371d4c2cb55198bb64e5a2aac1df0aa9545e2b88885107d545604d854f032952165d38bab06e62ab2880ce63047638e2211c4231ff943d62ee80c69fb73d64815823b1f59108e7a8823b1f4d102e2059425084605da713ce271ee1108e2058423284a3f6c0b9877f0ef20b8ca424fdb8d0204327e8ce2f1fb52c4e1918b129e9313ec9d84f45a2025382724c2b72405369e6d38fef04823e92713cf450512389a717ce2f05063922717ce2f05123d22211c4230816508c87a83d729d52c465968b1f06462c427b8cf711cee0a047e85513a2320a0c88d4f4785120a447a35511822a4e42a87d42502ed19b62f784870cd95436a128172aa172c14547837d164954268809250a463181c3028c40a20348c4a6e4c89811632227bac4d909d644025b2cb6d153e0dcc5b24f739ee611447ba5185a30a0bd2a83c5db29213e4e2e98f9496af0c9c1928b568487090c6c9430d85ee0c3417a4e078baa40fa6bdc5cf0b923e4a6b9c5cb0ba2175c8674d6d9c0e35b46b984e11af5381ea8384f909c6381aa83cded09ca3792a82c6930d71540680684f11db5472e8e58db52a0236028e5d50523963ceaa82c24704723ecaa81cdb5048a3602a00c00d28015406123823b1b2553fe34886b8a9fb36dc6c082831b2953ee81682831f8d53e62998535140553de17181728817102ca759423253d4be681d84251b6d102e3c384230cba1a0431f92f90815108ea4885db29d5105e7e48ffd04fe3d7a20ac4151b6240ac20e9004882b105c20a84231b55105e6da841720114be6a4f92f902164aa4a5b532386e64c8aa7ac5830b3153ce3038605185d535e0ff94d6a2db0a3c8b654cf8d52533aa78c5d122dd53be176875105e52fa62e7919081b70d0404080db02ee50941a0817904ba07ec84b81490682097ca4582e517d153b69ee94b9a97240542009008a973103420c900097d31dfc3bc875728162fa2885d10b297153aea758db508364022204c4091ebd53ae21284191b5510267e4828320750ffea75840920120ffc80a54eba00a403c201902aa217442c7e5827f1ec1530e7e282891ffd4436142910d1f9552e67e28fff05063d42627c797189e494a991c17d27ed08460fc821100493f4e33394b90126058ca614f798efe1de43ab82ed0d7e04a26c7cd8f05ae4c8a741ce831fa60a047bc54e986e60df45b14bd386ee2f4aa73c12709955396007801d0189538e300867c9e4b3c942708f0aa9c31e5c1da54df9cc61bcc73354dd8f2e19eaa1dcfef08323faa06dc0db287510262048415200150ee308808128761912a49d23124a10aee1979493057504b60968512a9971c340bf85670a8104a609482c297d31afc3344ac397d20dd41c08ac297d32bdc1b98be8a6931de43c194ca9d1b077c0f1809f2245186630c84830879074e0e9835691b33a349a488d908d6119c85d54db82aa072a740c0ab0aca3a02a6cc62f26f952a6a5492b68aaf15f42ab54a5a94a2fda61fc56f0aca15ac61f54d782520092a6ac25f04ae01e411954d3a24605daa68c49f17d5533e09684cea99b15ec3aa509782c2425a18cc2b706320da2a65d2dd090e166aa64c00f003a02faa39c77f0f0651ca665c74d1995531e2ec864082531e1c092c1250251531606f84ad0211530e1fd848ca98316d42dd866ca9330f24a4c43fd8bde0ff2a5fc4511e1d52661e594992967037c246509780ca52ca6eccdd9083210946e64dd9a12e106c6ec54bb8bde0fd25ebc5a529752b366048acd06f62f5aa5ec9c9092e2712a3fc69f28fd52ee2d3866ca93316cca4c54b38f0e1dfc3bc94b2a9731e1c047c08f011a079aa5bc06307f152d630d8278980702640f34bfb97f614cc2988bfe97f7300c29a8bfaa96747a4119528b859a0db219ac65d0cbe1e0c1a094888203)) (q (ReplayFast.packedGroup 6 0x1ddc03d91b729021dec9b8915b24ce56dcadd949d0382462c0ff958d05e956ee32392f7290214ac296805f295e079c95480d901fe037421f81c31ce656ec5bc8d1729d156ee3239119071609d2adcc1fd2232258aadbc59b0eee46dca40807b03f256dc0ef92e100be14b2adbc595236e166c3bb877b290207e48c581c305b256d608495b383c605d28c5c0ff017206dc8e2918aa95f04aca5792e0ab6306cca4e852b2b6216fcab855b1a90214ac0f3812326c944262e785c90ba644227c9c5c91f253ac626a84ed1d614d1e319863518854bbe9a38b9f0c6a31228dbc59b0ef61de42ca85852ae64bdc97780b9036e47148db94b8ab5f16ec2d68640ab5b16e42d58640ab5716941fd52efaae656aca6292ef087d56ae9b8859524ce191c2c292f722b639ccad385312b5314d461255a7982e14cc60e51b787ee0fec8db85af08855696857822f0815568e1d487a70cc21e22ad0d2e1038502de017819d016d567e24084409e533ca427784d921895676198926eab370c8410c8fa4ab33183431d4fd39fa638540d08e54ab2713846bc921929fd4fee08b84e509831a442604ebf807200dc75f418d831a04ba1a3c34702e944d606787e2867f0cfc89a4d1785d24fea19dc33b2365101e68b84072b26565e28393c6ab2b02ac6085593892a1652ac3c1912b0d55b601d956c85ab0b541b45305a60a1cc2ac8c58d15ad563e0c9872106d10d2e1a583b69187230c37c558d8b5a16fc3664d45879617646a2558b89e232aaac4c4d32af5561e0c68024a7bf13a49ef558589da13a426b8d130a8a3442ac1c34502f1132626486e302cd101e20f84071a2e4e5c2108c72aa7f54fc2e0558183c21562947c193251d55fe3ce857b0b3155f632f848eaaf7012c1ef55798136110a2b9c431033e213c4438572aaef13c462953df89e2329a6a2c6150b81342e9ef84ba880f351468b85db080e107c6a044078bc6169420f8cbf0842101c6398d2127921084639858b092a4bdc6858d3b09f6130c69e845f0e4e30b4abac79d0b25342e2699575097634f443785090faa32ac01a8d0a910710bc441929caaeb117c2b855738afa16528acd159086d10c62c7858b086155c627f91f0a7ff13fc9ff529d8b1655a225dc58b0b1a1a4425d4d178826107c68b45718b16163434884dd0ae24a7425d556f846a08222b8c58b0e4e13742b8556d81260092ab5c091004947b62c5858d09c21a448f688c0aad31c9c2b851eda3da12ea217c58f0b16182c2175567848a4c4a218c0890861351620f8d44aacb134c1ec5563833e15ca25ec58b0b1a045c25e55618862220e8978882aabf048c012555d8dbe473a3cfc79f076d556e2a484cf09961b8c96e555980ea05da21ac60b086918de39485cd0c6d457e06b915e9c4300fc02e8e20aaaf0e9c3708788aaab1b3c3c18221042e0aa2aa9c7a7095e1a2aaa8c79729ad18e604e8638aa9b01a4aa6554f801e0074060554d8bee0fe28ced19d041d552e3d48661243646c4750832d06760e4c1c38cc32a963614aa6531986be4c62981c4011b594ade0be92b726064dea9cdc5d527353cbe7978f0f089a3c6aaa6c2a5224e0394118554b802603841189144a03f40e480f84571cc11a9635286a10f111a6e27d926a87670ecc1ac46998d361a643c45549a4d6486aaa3c1e9070602a40d4554583da4dce1bf807ca4c307b424f9260a6cf07b41b8807ca417035c90546db8dba1b6c2e047cd89521e5c18487cd26e519ee32984a10cf54d7e0f6935e867305843709125067205d416b9366aa870ce493755418dbe1bfa9afd35f01f554fe00e8442aa7b1e6c345553b8a020f7aa9cc6df0a5954de2e9883b0d263522a9ac38b2661360e2348d82a9af195406781009d133a24a6b8245047e3ceaa99c3f5297654c62f98788aa5f47240e2524f8e22493aa96c695055219aca5d552ba6fe0094908805d055154a600780170105549e0f695089e3b145478e850eaa4b018c1fb552383da01f2a90c1ed0f2e4a1c03e480d8caa0a7c40694e38f26538a8afc6592592457c14f417182c205c2a83c03522de53d68a58134a4d307b493480f2905716d441554c18a622822a5bd26901f952662d894b6a8171c3c9274c718b4a31c29aec4a127013a267f78e891e9d4cfe02f8082a64f2cd43008b32a5e740c480484e31dcd4b660f483830152513230ec61d0879074e419882f103e20940e98306a5271dfc3ba8684a3331df439d9198a49f0dc413187970caa493c14e81cf03aa4c9a927c80f21d2209c4178359039a4942923cd1f2592457e4308812a2b71e8c2cd413f822e4e8a09cc13f000204e223ec42b0ca61e3c31785630e1a19d4457882d10c2150c0ea847c95030dd45404fd3833e068c76c4b27a48e398a58bca83164e0dec58b4af586ea2bd27c6c6050cf13de673182811f91392e8048e6308a240826c7c5cd22bd35ee017935c9adf175c6bd4be98f3a53d25ebc62317d1186e32c92928543186c1504bcb8ba2456a2c0c7170b01102e3758e4a845f17dc11741298b164bca080c4a925b1036e0808bd70816036c7bc8d6f23722f2c081939725ee05440944bcb9ade0f1c5e5810117ae102c3c38687293a4afc08481752552036406e814329824bea6b7cd8f1add3de63bf87790f064a240b0933f02ea0b5c3ab4d8fa49e102a6b7c40b00ea) (ReplayFast.packedGroup 6 0xe7483589c9093603442c783c9079a42fc4e8842b252a060443e88810f76217c0ab847b0a5244e28b5c0ab2b9d44e61f189cca21b02b44b050cb803e00440604e9d878e0f248718405219519ee481906b1392275425089c509623a741e8867b13961e3c5f489d8a17f15f48324e9d878e401233dc9c520d627244ea86530942034474e867b115e2184931842b089a11444e891a32afe07a4ad689290afa43ea74ec3cb1d3941ce45787cb01ed41c60118019003e0044837c42b2b6d41ae33583c9079603a4249506987920f34833c1630a5141960c485528ebf03a43af50638a52280a830c5d32b25417e22889e0a0bb50fc17b505b82c645aa6f8d30f1be20aa282cc7470e7a1e2282ac6c50e09414e3d4933ca09b1e9c2cb4f81a70a4f727bdc5f30dd64f227b6c73f19853dae19992009ed30dd49be4e2d9ed238b40198f7a9ed300c401c8e869ecf17cc36f93c886bf187c1af827c9e871ce43204f238cbe4e9a6b9c6110c261e225f3c69d05e92bd6330953c959b19a42e08617224d179636285e495832b3457a8ac107022f9a57ac37315e935be6b98d6f1f0217147bf4ef3828605d2346d30f0d193aa678884e91e1538be0fe805f079200ecab54e0d8a724fc26e1d0bf1d6e42fc75490bf08b63a3a67cc61719f10ae615c884a946b1a746a24a33946a0c8c5194dc18eee1e0c345426b86a24fb41354cf99b0a09dc04a82a891971e8c36f87068cef38341ec447d893211f230ec4a7270d17fe39691a90ced17a61b7910d23ad168e4658f61051639920b4c6eb02d1001e23480071fc1152e2408dfe87ab178406343c5890255321e0c097090a10fa0c6c519208d021e2a5861c8053135c826400788d6115c003818d0052103c043402980523bdc284906e831b1034043c00708c6115c2358087031a015483293cd1de5063677793cd20a5021e82e93cd1de10156a03848110a200240058c7907f1001e2318457000e002c02a808710a24154833940720bd021e235845708c617fc003800b00aa0f04269802f014235c442885df07aa0274043940720d23da471783c4810f134c043818d1ec90f5601795d51ecd0f16378869127350f0642883c109f64144831940720b50f061ea906480ab01546b883c080ab0f142ff805509f60a3c20688c520d50f061e285cd0bfe015427d83c1000e134c22b8f6b1ece045c3488519013a12fc7a1886b03ea18342d185e91ed90f162ff80550a0e103483941658bbe214202ac46b081a41ba003c5ff08c6115c23581650b5e33e400384fb20ba41941e28f22800f05942d7845700aa001c82d8dc120a20f161e291389b83103c67c400799f205942d385af0bfe115c235800710a20024207808707f2120482e850720c1021e829850720ad001e67c811702ca17fc269802f08ae1a449c88dc11ae23d9c7b286211e8607d404380069b83169c2d78d7110a23d9c1e2c00909020fe202ac5ff09a6118c8318117272235c47b44007878a015428c800710de12fa67cc5ff08d605942d38cf909f6141c9cb8dc1004e214267cd3971b8505962ff846b02ca33e49cb90591b8613ec6e0505999f217fc83884fb08d6115c231905920b61104240840f20a141c6235845708c633e482c905d088212047914cf982ca118c22b846b19f241748328441272e12046e18f23881e414a260d413098133e62ff811709a6118c6b88cf927223da267cc5ff0a0e35c40b28851004e103c22b8cf928224184acf905699f33d9cacf8f6482cb118c22b85df02ca41848349073280e57620b2c5ff08c6115c235816520b233e427d906f081a0f5267cd05b20d6501cae943d5a0ba501c8294165878e17fc1ea85ad02ca009402885e309a6118c22b8cf91ece3da4a0395d699f3045c1e2802f03e2195c7918cf90fd905962ff85df0bc61694269802f08ae11ac838816520b63d9c82f95d5a0c20636348828f0de24e6a0b2c015021e04c42218539031a05941fd95d72baa41ccaecc40d20ad575e7b6840d1ec9575632b87ed10ca130483595d3881a4142838c4fb098e110c82e45ff8bfe00341ec45ffa0e25754ae9806b276204c431180a107ae4f1c1ec85ff084a41aaaead5d72baa574c22b8dbf084a417aaebd5d308d610948375071abaa115c23584f109b2575c8388dbf278e4182838d3c720e1575e9e3906cabab16a41eb5059a0ca416486e9062aba7115c23580289b7f1514267402987ae4bdc1ec85a71b8636fc005802921ba3702aa1c6e12a8552de0f6837d015252da926d24d01ed4b060f480ab258157461b992528ffb0a1c31d87fd238d573e0be837b035151362b3944c86971e941a54d6389e6358aae6c5452585572e35182c2ab931764322555f81664fdaa6ec5dd04bd4eae348811727553c562ea8f149e3f18cca6e4d47822e351c2ce8f1e81fb00f4aaf40f781ee073c07e55c783ca05caae2c79102fe159c9fb535d81a24d723b3c76706ad523e38d948ea9b31e3ca6c4295816618d414a55c383be070aae0c0e90d4a5142adfc27518070254601424384863e92adec6c10e0956ee3708706ab6f27144e18024ab63180c12550fd8b96082285fd0bf08ba11a487e50bfa19e118c85f55738c2a110aa40c5bb0b5a1922719ce3304fe39328dbd58d05dd462e2ca918b037a55cc2cd87770ef601ecad891b6a31755cc2ca85850b36)))) (q (q (q (ReplayFast.packedGroup 6 0xf1c1e69035059e41b2014c3c7079a122c81a82cf078e0f34014904889170f1c1e682e905a23bb426c904888fb156c1e383cd0b1224b44f489f30a2607ac0bf92bd02624f4a18bc6e1062d11ce1a882b5102e471a237c1510a2511b60e0917487cb0f341e383bd82a2143a1cec7cb25f9088e32a8653131241ac4ee40f58efa1dd438140d7814202963119512803303d44ec80b113a200644e283c907960e7411180f513b202c44e88019138a03744c083c90796125425784ad13aa272432a80d708564b2c42e885b10aa229c1de89290aca029444786230ec211b433a83d10806272c2c190d4877b088c07a89d90b5616e42c386452219088e07a89d9003227142d585b9078e0f24050822324ce52b408289d512c21914319944a844703d44ec80b113a22714494856501ea276405889d1003227141e483cb04460e76a598be913920f944e5422381ea276405889d1003227143ce80dd1302125425689c9259610ac42e885508e611bc31183d1077a160c4e5401981ea276400c801f0022492405f4019920603d44ec80190446161c1ce4223878e0f2c111401981ea276405889d107960f3400c8e5b0a76397a111c7b51389006673080f513b202c44e8858b01ba00644ea89811206033c1d0855b0b0e160c4e289291396129c0f4817f01f21f8c3e287c7044643a443b87d9139a46bc0d488db02b609841b789af1c92267a1cec9c5015624a200cc0230032007c00895b708fa03d44ec83e7073a272223ed0cb078e0f2c3da42518a36150207ac0f5125242fc4e889c504a216144e5847d07ce27241f2c42b07c911f607a892904a216144e2872513aa56b431789cb01ea24a41e383cd08f305247944251938a1c94128904d13aa56b4317910d0142125407a8929217e27442b180dd13020f2c878842b13920f9c25689d512061e3c30e8e9d20e5094607a8929217e27444e285630e4a0f241e58599256a1de44ea95ad091618bc87189c921f611e4878422382ae46a207ac7250cf6271406e898107920f2c1e680f506f626bc947822313920f9c4ea918704a2240a111c9d1138a15bc06e898108ee10ac8cf887d10be52f496540f5938a065c00f83c700220f2c11189d501ea39cc9b880be81eb03744c083e71392035c4e2856f032e007c1e3801107920f2c1e68495095e240c05f81e90156236433f842b13a24a3c2bc89af139645ac1e887dd1d0a1f2420780f487cf0f241e5865f0956122a111c0dd13020f241e591871206088c4e48251895a52ca111c0dd130218bc32a878f0ade0f2c1e6925b0932274494789af29b2234446788611156186c206867481bb0f1c1e483cb079a41ac11180dd07ce4d044e4892913b209444ea878f096e11f44d789c52b5a15bc317925b295227441308553249615e4a3989cb139a0f441f190b088fb12dc1f380dd2682276412889d520d6272449480230032007c00883cb079a4a3c23e89d0896f03741f3934113b224a41c1896088fb496cadb43e7a6821e742cb906b1392271405889d10856160c4e583e5938a27241e383c907960f3429743bd878e0f241e5910d0b3242dc86a8105080a37e2058c57b129d029647583bd078e0f241e583cd221a160c2bd89cb13a20f4421590ab217642d474383e707ca189c31684b7097202c405287e684a3199411140dd844619949a0896101ba27644ea863120d627242d585b90c860f2c1e68251251e11f2128c96113b227543c78653135e0de44e28499247e46b445489d1116e41942ad913881bb16ac2dc85b30c8a088c06e8ea304a2007c2dc89de8b67088c06e8ea304a2007c2dc85b313bf4914a4a827a8b6741ac9a089c9138a25842d989d484a3088c12886658cc2554a128d34112c241ac4e485ab0b72275412889c50c8a16ce31983cb0b0211f64e889c50856408a128d34113aa09442d585b913b2190c9a0906b1392258431883c707920f2c1e685b306f226bc94789d1138a10ac23e90d9080642ea2d9c223268241ac4e4801f0b720f2c1e690a30cca09ec925877f13be16ca332d06b268227240118019003e00441e583cd251e41bc4e845b3a0e22742128c22301ba006400f85b304a208c41c5866484a3007c2dc8251071609ea886c3c7079623644e2425184464d044b080dd248a0a8c88685ab0b720704083825122321d4c321510d84464d041e583cd24961dfc4ef89d1248a27544b085ab0b72036c4ec86430c624432111d34104454a5605e9118a3530f241e68528a3470b6488c51398c624df23cfc3930f3d443681190330a7640e20aac3c7079a0554287455387960f342a9855103c21dfc89343b98eea0ee2751c01f0b721dfc38c827b224d253e1e583cd1ad119ee2d585b90c91088e11186610cf5223e93192db111d088e83589c912060f2c1e689c5044626bc94789d10856432c886867f878e0f241e58e951d0e100c75142238446413433d4223920641ac4e489c5078e0f241e583cd073a276411181e9125242fc2c289d1139610ac297c3d121560f8c83389cc873b240c4e2801f078e00441e585870af6160c49480bf13a2272c055842b07a23a1a111c55b073a41ac4e4849b01a2163c1e483cb079a1c3c89c8929015605f41bd92b722d609843eb87dd104a21dc3dc87c9252a055c07a89d10cfe0a942ac877d0a5e27340ad899f044601c44a751398ab6) (ReplayFast.packedGroup 6 0x21742c188f5ab5a229e1e383c9114e23d433f845712de1464742490b940218bc4fe467f878e0f241e583cd0cfd23d6234844f102d229e1e4867510f211442008e9a90f30f1c1e483cd218a1464858485d878e0f241e583e726e2242c29883e3121a15e448a842b12711f963f2937111ea1614298890c8fcb26441e383cb2b5a39cc2c887e511d6251449e88f50af218bca3089290cea10ac49847e587960f1cad68e730b22161485f888f0a6256b428b890d1416518443c87e48ddf11f428b83c7079225044b089810c5a24a41b788a70a6614c425286ef22b6263c83583e713222174ad68519124216147218a0b0fca18bc22890b0932349242c188ea931f27d42c2893090bb18b41b7892901da12c4835885d0b0a24864a2893d124219548d6485dab5a145c1e383cd1416281c3f2862f10b9229e4b783c70792229a4c0c47d078e0f24055896f114f1464453496f878e0f241e68e9708023a2a4b0c579016242fc4758531141627d483583e7131e461c503494188fa156c1e583cd12824a3c2bc80b1217e23ac05581e901a216341e483cd0a620f8c4da8a0b1d2e321c0be916b0a3a49ea4a0c47d120624a421583c707920f2c1f18939a156106486b4929927216144474903878e0f2405583e3114f3a1420c8e98902f0f241e583cd1d2a146474f447da0d211f2377ca090b0a250223ec3c707960f3423e8a030dde24d485f8a0d13ca11e41f389f708560f4485a84d902923c1a23cd249142a27941e383cd142256b431784788ddf11f45018023055a14d450986ef0e071c0c9b8891113ca02ac1e888168e07279450185351426456c3d185ab0b720f44381946113ee205c45391131206190421580b11419229e501853514260f1c1e688a7206a0b6c38248a79422280c1e383cd05d21d4450a95ad0c5e3ca240bc3c7079a205c73c8e8b05d2136470c470387a214d450987a3078e244425880ab0e06205c73c875114291bbe1b7834b00320e0450a86c1068a0bba23ec47d0b0616cc5098a150f1a0dbc2ad83c707960f342c28579126a2794506870d02fe187448881e90156513498286230d561bd428982db210d18764f28a15078e0f2c9b88a112b5a496c73984ad13ed11f623e801900460ab4245c151067a0bb223ec9e50b0a24d423e8a130b06285426980230ab6122c2bc8a0c89170e040f58795055a122c1d8831f0dea51c409882ec891705fc1c081eb078e0f2c41b88310fbe22dc24581a9262e04549c88f7288fb161449a80230ab611f400c861d0b06285230ec2ad07020f1c1e686c70a260bbc098831f09164ba41d8447d87561bbc30e4023804641a423e88a7126a16149248a151252253c36b801906fe25ba4a7d4f9142524a65019249142a16f42d583c7079a24a450986cd0d5e42a426a909a92530d2c00c89e51406240c9248a150ab642fc3d18a0d0e1a10ac4fb946107ce244450881ed0c5e4aba481c3c707960f3485084d52121229e23e80230c5b18b4453924911d714c449948a78c5a229c2988a0a914f14cc45389ef125a0d140a488dbab8605d2453c62d0b7a16ac1e383cd114e250450486cd029240d2453c62d0b0e14c41a5801906fe25aa447c531140921e61e383cd085627d44fe84b50c5e3abc42ec45121891f961e383cb079a19d43178e431d3e11a485a467587920f2c1e686748c5b16143164675a1d6146486c462d8b6614cc4a045b3878e0f34363846e88fb11f429985b28b0f161c31684510ce916ce23e9069004616cc50a858329f116ce1e383c907961c944f285b312224dc450895ad0c5e1804867941928b116ce2d9859913c916ce1c1896e8b3302ac1e383c91cf6100473c447da0d2008c1e5847d14261e8c2d98a030b0615e44f28a15141a166438189f70856496c73e8a1101564dc44884703a0d651841f389911222461c5084599870216622d9c5b30aa7154c2cc45b3878e0f3438187e52126410477f84d705ae426a23ec02308fa16cc8d8801906fa14c44b54817878e0f347588e8b09ae3a4a2d9c47d0046160c2d9852e88fb008c2c3862d0cea114440b89ef0d8e15e42c18599032e11f240bc6750fca417c2c347e5879a1c0c26a84ed20863c0c16b90a88e070f1c1e684d909de424a33fd0b50a3242aa33dc3c907960f347c285191f1119d61e383c9079a424c28c908e8ccb129c960462d87920f3473d85191cfd189e9e995228c3b00641a58a128b670e0451286c702a20d1417b42518b1607743f2889710f209422ccc34b0031161e1e483cb079a427428c90a08aa70df44b7452fa362006225bc42b233d122e1e583cd241206344dc928f141906360f5817f034d00a638687910e61000645980012259008e0118029091605441679069140606341e483cb079a14cc200904f1eca414473590570bae1a4490e8d78831b0f1c1e483cd031a4122011c48b23ee008c25b82f289734c9496944b780520dbc18f83c9079a0cf41a28331003228244d287950daa0ebc419881f060e4c340ab9062804747dc25c82c50b7a008c1e583cd248612da28dc0a927ed12e616285bd00460e3492182c2896f0b0c947838b0b11122e17482d1078e3f842458401078e0f241e5904f208e3d947778e6b1d7e175c6d191bb1b8d122e1e383c9079a4124200905080530f3401484d509de122c17482d11de9122e01484ed09aa)) (q (ReplayFast.packedGroup 6 0x180c1e647378f3a16b4007857b0e2e23642a8953b0ea90eee1ba952287731264253890884cf099c176d41b26fe07ec98781fd232a1de49ac426783fe07e42d6801d0b7607bc0fd81fd11ce25641dc898505da26543228633077653940dd81c10e6e065c4cc90391ec23f2c7da8fe71dd2158c2b48035022a264c4c6813d08fa1f3c4be82670f5a014c6db93ef266d0eee4ac82ed0b7616b432283ba8e6f0ee41cb94e48e5f16ec2d6864503f207f4aa7911885db25644c2876711f602b439b872f07720bb43b987531cba1ed600e85bb001e12ac89e84410f691dce4ac873707750bb63b388fb0e6e1cbc4c2895905da25fc0fc81fd1332520496a8eab01a212ac4c547678e6e1cbc1dc895903f207f425793771d561d4ca40473787725394aa781c126ed1cbe1dc84950e5e53940e092b48e5f1cbc1dc94810ea61e6c948472f92b20eee0fc81fd22310ee61dd895903f207f435783b922151abe0fc81fd26550ee62d685bb077219121ddc95905da25fc1b8837f12fa1bbc4cc43b98772247ca4094ad2a9d0ee60cb94e48053159c01442ed83fe07ec1768f6b12f50bb636b8737132e0cf41dd89950f261abc1dc897d234a266438789590c621cbc46488250b5a16ec32182ed0ece3fc2176c1ff03f205241c882ec8ecf0ee44be81fb123e4b4c17d8fb48e6f0ee44be895906f20ddc4cc91a7123d1abe35791a513310c1e3b383068d5f1b5c35747358f1e44e2357c6ab03fe07e44cb86af131a054419e82f2877307fc0fe838707720d9a381d481223111f60c9847c8ddf07fc0fe838d24051a5e1a2958c8cff19fc26a84d91df119fe77d84ef20f519f63ca935e8cf71e8c9b184fd0dfd19d62c281c48c5b1cdc3b087348c3b1ddc1c383b68b7b1a0434186988b73175c2e48f5e8b6708ec62545ab911a00d4a7a4599a79605ca2c3c0410105154e3c889e3075d14be05f928300764db2270cfd31ff512d6255915a88fb07fc0fe872106d911e60f581e9120111be00881e301c6039c0bb80fd02e90f9e0ce8d4687cb396c801846920450f363cb8c5487974a1ca7043c9906a0eb20e7c655039d0f1e05483bd84c638f21d9c61b244e0c22128c3092532231a111c8210fdd073e10b829e839b0e6c0bf93f8831b11742708ea682ab41dc73a40b182fe15941be955e80473aec8fe90bd08ae3a4a00fc1cd076500667e18f4f0502394a008d06900224d8c00c825100220f9200cc011078e0f3400c83bd1405006600f8935002216f42d583cb079a134c98d859700324d8c3c587750f3a07ac5098551142a1b3450683810ada1abc7ba9470803f00449b1801f04a2253a00fc1550023008c05893710022073c0c64011803e00442c280be831b41a433d818c839f41a40c6853101624dc43d383e70046028400f8011017e065c0e08585217e166c9628929131e243424a8019085603441f181ed0cfe11ec20d9468816341a40c683c9039e02c412885832b5a14cc51082231449094629994c08163073c834818d0046007c1e3801107921e8c05885830af21614ad680bf22b65184082846f04a2287450c83e30c5e51246fb446fab5a0f1c1e4890b10f25124a27425187920f2c215867f07c611e2058c7a3039e41a40c680230142156c00f801107920f2c8ad8251017e23ac07681050dae00640f5846f140e19d43cb83e30162223c215867f08f3106c6f740b187960f3494780b1136a4c54505446fa0d214c40c64251a0d2063429881cf249256b4834818d0792281c50582238c5e21e42009016839f073c834818d0a6216cc4f041cf93de41a4299818d831a522c011418d8046070429780230142156c0c681510b66160c2bc91f70b0a284c50a8a0d0d5624d43ca817f0e1a07ac1c09304831b253c011801f22b6522c0de93ef2b0504a60ef8174804704a42c285830af206340119069236224d450a89e5141a00641c0861d0b322442011c1cf00450636011818d039f0f1c1e682e708dd06362c1818d0b0e16cc29989ee831b18b40c689f3070214ba0c6c62d0b5616e4453864107ce2174962890300320e045004129825206340e7822313c2161c2998a09069600641be896a8447063409485ab0b7227849f088a6839f063409485ab0b7224cc92489e10c92229a0c6c531025341a45018535142604a449a870320d20dbc2a94129878e0f241e590bf08f228344f283e707a227dc21590ab081a42e208dc79126bd03763cb867c804711f401184b50a6203742c189e081bb0ab429885330b1a156c33d85850af224b44f789e913e61e8c892915b02fe1c344d18495073e056c36c8129120e4dc4a3089ed13ba088c3c783e3112622543b987d7105e2324438885f0a3e48dc30d811b0d2e073c06e89888253056c1cf870d02fe07a409489dd20d60f9c4c489ed0caa033c3c78250825307a436c815b073e1c340bf85310b1a03441f181290f761ee441b88d110e6218c3eb851f0c3611fc08d869713121d8c06ec0dd07020ec4014818d232606a401793ae8cf714c44f044b588fa12d431188a6896b245423e86ef10ba12d447a879d0162223c21585310ceb2434a3089f4896b245423e86ef10ba1f942d585b9078e0f241e58e2d0cf6205c33a867f016619043a685d70e4a02c4447820f0fe6229425a853308021aec86d44b58cfe0f2c1e684b509da43b248ac47d0dde) (ReplayFast.packedGroup 6 0x101c67247b5880e343a3b9c40718d11d662038d328eab101c69846e1880e33ea369c40719991abe2038cb68ccb101c69a44af880e349224cc4071a5d0d4e008829704ce48421a5c5b128fd07d60fa8804863b0b74001431783f207f4182d4fb1eb10c0e1c8895e85370604972427f83f207f47a0418d83da1f143e490e9106a231c3b183b480070634924800283a738f413f8e24831b074c0c688111239074e0ff81fd0006480c0c6834b0eaa249a0c6c1d303fe07f40019203003a003c8d8818d11f21dcc43c418da36207fc0fe80032406099c2df80210b5a00742dd800f29ca0a6c4ae895f12c61d54a62896708820c0ca559377095e25a41ef855b0af639cc4b884cf0e9a10aca3b9091031a4282181c96303fe07f4001920312ba099c2d685bb0c8a25cc3ad849912e21594a3b429b800653948d881ff03fa480c36989ad0eaa1aba0e9d1b106a603b40ff81fd0006480c00e800f017a0c0c0e98305111e0d4c18b817f0b16099c0f480cf03fe07f4001920307420c743dc81dd053620bc409882912b6548c1d6917f0ec60bec463431d8a7207fc0fd81570cca0c744ad466582ae16fc010815b12da48342679385105614a218bc0ed003a003c05e8316860b074c447835301da007400780bd00061e74182831712e215ec3ad89630f6a164a18bc1e904ce033c0fc81fd015238a44034305800607fc0fe920306071abc4ae429b84ce033c1d081ff03f61ee40ee882f1026548c1d687630f2a0c7c14e8317137e098c4ba41d384ce223c1a981e9019e000c0ff81fd24060e840fd81d302d20c0c14d89bd141e05f42c686650f7220bc182466583fe07ec0ab831d86620c5214dc1ff04ce07a4067800303fa480c1d086550f2e49444178cd521d246bc14d87b902fa1f8c4dd429b84ce19540ff81fb0742055c18e86cf11260a6c0ff81fd0006480c4dd853d8af647ca181c1ff03f6074c0b48267111e0d4c0f480cf000607f490183a10b1605fc18186550f2e494441b882f03ba055c18e86cf0dc2224c38889bf0a6626da181c1ff03f60c0c182d523075a1e5418f8317143d0c0e0ff81fd0006480c4de8267105e2094994897283a7099c447835303d2033c0ff81fd0006480c1d081fb0cca1d642c5817f060626f44d48a1f0e221e5419186d52a4620dc0e981dd06023e9a181c17f0b1614e413381e9019e07fc0fe800324060e842df80210caa1e5c9288837105e1f7c0ee90e9104a46bc46388a70606266c18283011126411429e920d099e410a181c2670caa494441790e9118e46bc41287970b16033c1d0932922fe0c0c4ad48a782fe162c0f48267019e07fc0fe800324060e842ad937b13622684181917e8eb3223c3ac826703d20d4c928882f21d246bc00181ff03fa480c45389bb04c625c2453c35304ce195400187e38eb6188c93e84952afd1d66001879d252e285a332c88f06a6000c3ce88e70c461f8c3328a170e2e15ec36087588ccb099c32a879724fa199424a95750af6279a3f1c8e70c46099c44783530fc6195493e849522b51f8e07694c906a626a43f18e8113d51f8e0bf858b0a720d4c0f480ed0006003c2c19215114e53244f580ab1cf21f8c2238e7c91cf0d4c07681f903fa239ca648e8312e5239e44788eb02fa239a475c0030eb607fc0fe9203137a26ec0bf88e68eb71e743ad48e783d20d4c92888370fbe0d4c07681f903fa4d8ca64855b1d064dec4b1488f81da07fc0fe8003240626b400e800f017a1b4c4af4353a3620d4c1b9837712bd0d4e0ff81fd0006480c8d8875513590a6e1a9829a90ff26b40be89268fc7099c06783a103fe07ec71d8e6906021f8a408d4e50d5d200605589628da70ddc3574003800607e40fe94812215007e38787911ed2007c9574305905e43a441b83a1019e07b4463830503b91b463c89523257a23ca001c6d10682000a368c6d10005154e3d3917c8a8707fc0fd8337062d0a6e0ff8fde830f101c68340038696257c133894700060d2c2df81ff03f216b42dd81fb0b6a07f44bc895d030e1e447d38cd51ea23f1410c829b046e256c1d78169105e25b49c186d32a8625da1bac42b12cd061e1ba895e8117126c4f840038696099c0ff81fd08fa0d9c1b2888f0e1605ec0c3855313ae255c4d58a1b12860c840f582190006022c2a1860f8aca27c2045c26710fa22044088839241653844ff93851445000e2a98957111e26ac1a7826704320d2c4eb81ff03f207ec0fe959b1f4e3cec7cc8fa3238e183c0459403100244cc76488190fda0b8c0018fb68aa707fc0fe8365030e154c48e4003800621fa464c0332751154e1a585530702257a453c0110b7e16b42dd85b52a7d154e13388a70aa608644a348a7911e256a2a9c1fb03f23cf40ff81fd1f3e0d940c383670e1611f41a7834b0aa522560f592ae8aa7257c4a38971123a0c842b381eb2b8a154c3db80310baa4674a0a488f83fe07ec0fe836706ca1df4a31448b924a02a447f434b8696122a43cc0bd0d5d122e0ff81f9067a469424591b690e70cc40ff81fb2401218e0b1953890bb07e40fd91ca904307e400e81fd001e4a5240bc64322311fbe197831486070d4c180830323811f963c895448f7703449af4773920223fc1b988f286eb0dd44ae43cb83da1e5c1e547678c02313a3aac755123a0dcc4ae475586e20df449243cd864e))) (q (q (ReplayFast.packedGroup 6 0x65c3928003129a0e64475847d12a50e5613388f7043223f21c7c79700060dbc13384a701564a121bac72f12e5035e92b814b0251022e2b3896e804300841c780d7077227ec24d89ea8043111413383b9019e035c001801d001e022c3778397017a008449789c71366259c0f480a904c6201c00e85bb03fa11044ed84491c8d008600e800f0772035c01080170936258c4d895b70772035c24a81ed00060dbc133839504c61d8468f880f104e4a8c994817d2afe24da045c4450772035c00183750716022c13383b901ae125440589c71366259c1dd882f104a4ca485689f890170ee406b8021002e0074007849b2b6e26c44b181ed0f220e52045c08b13fd0dd622283748e6f520447344458772035c001801d001e0e441c380bd093e1cdc4d943b99212035c24b8904872b000c1b7826704c6202c03e438f81ae0ee448284a113b50e26184842501b90a6e317952681af0a6c22280d713260e244b3897912be23d44b143898cde1cba14dc0d7088a24ec00183910cde07e42d6801d0b7607f400780bd102e247206bc2671326111449d800306de035c1ca8389123a249414d94a3126d035e1338993019e111432a800306de07e40fe838f138e549c9c080d712cd0e3e1338993019e111449d865500060dbc1c789270f2e549c9c09523106e2184920845712550e3e3928267019e111432a800306de07e40fe838f0f2e549c9c095230c46028441b911910c2490422b896293271114337872f11f124ee222893b1326242447f88f902fa099c001836f245a098c48c8d1f101e43a4413882f06b2574438889012946244a4c9c93b088a07a44ca89970152264a4cbc995088a099c4bc918712c52656222893b132a07a413380cf132e03e43e290e9235e267c4af82631359267e1c98002932f02a4400499584ce033c001836f0f2e4e044c588009277099c222893b132a033c0cb865500060dbc00e800f017a265c4bc838912be549c9c086230156239a4cbc445127626540f4826708fa02a495d87c510b61bbc4ff8a1b259627c24cac19700060dbc13381f9003a07f40078919071202f447c8901014a49fa49dc47d088a24ec133844512e3195406791872616258a49dc78f00060dbc133891311f21c342b3863123aa447242ec95d08fa25c239bc26703fa24bc1e389668b0302b44f8438f80060dbc13389c713ae0e3c4d6895f04c6491c68f8429101e16044139277139d09660fc81fb04b111164ca84450e6e288c48b893b03d2099c001836f10ba285c23e89bd0e1e05f44b980a9254651ac95d485d922e24ec13380cf00060dbc0bf870d0ace21744e98791131625ca42ec00306de099c1c38973137a02a4951814f10511cde2228917132a24ec0f489fb0006099c4b980a925761f148748d1f04c60e344de4445932a111442e800f0b5a214400e80bd0b76007422081f903fa446447383e512ce1cdc215897090bb1e9ca8d8002888b07e40fd844510ba54a48e588f690bb2654353844500060e6423e8996888b265442e8375800607e42d6801d0b7607f400780bd073211f422288512902239c88c83e506ea25c242ec003070e1a9c00b85b507f2007400780bd04ce07f4a94885d1296246c4a38263015239124ccc4011d31265e133890511e6242448c891328ea12da4cac1f903fa553c4ca92490e0526564ca88f912c6259c4af88f5249225e247ac26700060dbc3c892852a4620dc4188861116e4b2c964897108ae115423e88f512b926561c880029327099c95d929b0f962704457911c932324440b9498f80ce37a24c6c56725b11c86055814e8327064c3909369099a0da24c5c0a9250126264a281c484f302743108278930b03440f680ad254e10ac4c0c0f90ec64b443e2431186221bb24bfc0e7004925f6198924292f71d4434e945b23bd25be0bf91db28a60ec2380c7830ef21c022f7c5ef2a6100460088acc92db0044988496b802252ba07ec01101f925a6008956c92c30044ac34959802256824a7c0112a55251600892e08db7004436d49418022534a49ec0111d190aee00882ba8423004410849398022497a49ac011231d24ce0089360830b00440c2493180224d92496c011254905160088144925300448c04669802219a2490c01125f5247e0089212922b00448b1421580220852488c0112245192e008864a80ef004403b4025802200922e0c0110b810c1e419882f103e2094183490d922207e40fd8e890006245416d890c922b07e40fd8e8900060b6c76449119222099c0ff89150432247c01a823b1fca454481e491f83fe07e47af8f4d1c023d8a48ac26703fe07e40fd81fd1e763ecc7d18f991f6e00d4349811518be1bc448588b304c64f52488c1f903f60c74744490d9d7a08ec773490b8d264e6a477c39312f123b6439895a8f6f000c1b7826704c6266c476838b08fa0e1c49189a70f6e2672476c00313360e344d548e591ca23b447588ee8f6f07ac2b388eb05121eda483c1f903fa389a481c6df043d23ee0f1814902e90d2e2d4834a87771e441dd4029870200a239ac3790e6912de2b184b691eb1e447b440dd8caa0372236c03b08d923ae1c095c491cf07e4adc44c98b621322463c1ed2aa1229e0689260912700c478a488f8ba6358a43cc5d71f2520ae2e595668f4b057caac433f8f4a0cfa408c1ed29c120162038ca28fc7) (ReplayFast.packedGroup 6 0x7fc0fc81fb03fa3e647d18f3b0486098c18e82db030223b200fc00301a60d3c1d58399015e099c0ff81f903f607f400f8f991f463cec131814911da3b24acd82af063a16ac7db401f815e099c0fc81fd0432007c052cf4104c623b200fc0af04ce08640b481ed01a6000c1b78237075a20bc4128003069e0eac1cc836f04ce07e40fe8873029223b44d58263014a4ca400f89a70ab651ea0c0cfb71d920abc2d5416982d2034c48c800306de099c0fc801d03fa003c47c826311fe11f41c58387122623cc05e89010e1a159c052889482d302bc11a81fb03fa0602069c0d3015e000c13381fb03fa1bbc1cb891d124a098c7cc821910e6248a069c0af00060dbc0fc801d03f6003c0cb83930dde02f423c80d302fa21fc47f895d091605a49908e390f9208dc1e440d3815e08d413381fb03fa1bbc06988f911fe098c0c0cf9910e60e52069c72500060e4c37780d30f9600740cb800f017a02bc13381f903f607f40678169078e200471292751c7105a613380cf003a065c00780bd015e07e40fd895d09164c8446e82391c71034e00e8197001e02f4057800306de099c0fc81fb106e034c06780d5264202a42228e39135a08dc1d640d580060dbc1ba83ad064223b2069c8371052000c1b7826711f2240406988fe815f000c1b782670536060448c83930dde0e5c48088ff11e623e40f5817d015e20a441b80d3a4664a8a057c1810536246437788ff0fbe034c05782af10e623f2069c1810536246447c82670dde23fc13181ff03fa3f02057c1ef03020a6c48c800311f20e5c47981fd03f207fc1b788e3003a003c05e8393120207ac13386ef11fe098c0be816901aa034c0ec81a5015e1ecc40d87f90f5a1fb40fd81f304b231448b7859d056609fc7b882fb1f4109fe0c080030536246447c82670dde23fc13181fd0e9e3f3212cc1810536246447c82670dde23fc131827e83e707e40fd81fd0c460a3c79c890705f6167c0f941a59c4638fc0d28131006a0454a8087ad1c9a1fb4a7841d984ce05a406980d503b20604001829b12320e4c47c839711e61bbc47f817d04c624040f5801d001e02f447183b906de07e40f781fd063e0b7419783ad11fa20c41838809055e0ac412c8e23035206947278293006a478c470425983020a6c48c800311f20e5c47980b3120905a61dc83410302000c14d8919072e23cc37788ff02fa0e4c47c844504ce098c48081eb074207fc0fd81fd02d223f412c8f9b198e3f3c17f81dc84b3099c1d081fb03fa09640ee830105fa3e7212cc1fb03fa330417d8cc882d30604001829b12320e5c47986ef11fe05f41c988f9088a24040f58267074207fc0fd8169062a243c0ab858d03b9060614d8267019e0ee4001836f003a003c0c083930dde0e5c05e858104b224741ab892b094a4a9a1abc003072e1e5449f829f868656f214ec263019e204c41b829c84b30ee414d800303020e4c3778397003a003c05e85810882099c067836f0b7e16b42dd85b504b225740be838f102620a441b9523075a1d843b1879506ae0a7c4bb82fb0a86256a1c7c6ef12ba05f40018393072e110401083bd071e25ca1dec79b095620043ef800306de06a42ad859284b30ee414d800303020e4c3778397003a003c05e8581088200841de860f04b220da307c00306de548c9288795137a12d44df425984ce033c3e588dd00d609621dec0a9000606041cb801d001e02f413381fd077916062208267019e0e840ff81fb03fa0dd443f8927135a02a4131844518fe38fc71b81dd0602055c3f7899c888307b40f4892683030a6c001818103da07a44eb83911285060614d83b9000606044e0847d07160e1c50d894302fe25e405489d704ce033c001836f0b022374035860f106e1f7c220460f80060dbc0fc81fb075a0c7c12d45819436250c0bf89790152000c1b787c70fb2110630781a883030a6c4bc8267019e0ee4010800304c611040be81811286286c1c889d70c8616043e287c921d220d414ec29d0ec64d9a321c72f12f116068568267092a160495d444184ce098c067800306de07f422284410ed61b4c98084ab1445110613383a103fe07ec0ee815708821fbc4d5444183f607f422082fd06020d047ce444584ce098c001836f102620a414e876925451106001836f04ce0e840ff81fb03fa0d547cd882903ba0bfc1a08fce86eb000c477895e86070c0c001429b87720a6c1ba89170e4a099c00185ad0b7607f447c86430c6220847e5838b04c623fa1bac4410e4a1a9c482954f0d110a6e22087252a9e1c0c222868906ea129c14d4689a902000c2d6801d0b76003c4288e73088611f48568398888b1c94a408021088a1ea434444458006099c1ba9187094e0e4422247038e4a5204aa788e688831254010844109560dd40018703088a0e4414dc2670caa000c1b7872f12be0a6c4b1444580060e3c1c384448e0725c4133444584ce24749168924871f1cbc4af8963071e2472220c72503f207f447c954f0e050ee64a38267000607fc0fc81fb03fa21cc4a483b912360e2c0a4894b04c63b347a08f991f82045417d95071f86175416e8fcc877321cc4a4844112ae251c47b800304ce07fc00e81fb03fa003c0cb80a9017a0ee41c3833d1296098c71f8e3705f63902220c94711ee099c001801d03fa003c3778397129602f41e3891a8773)) (q (ReplayFast.packedGroup 6 0x27c4a2818f073124968808e2480e700b40394923951e29fc1918a82823b0474093851285073f641418f8a850b3a0c719828505163d2a48cc3bb0731245e2d285b10d992336466894091ff2444012811d02e923e647c88ff15760de4568427784ee505a489c6c7278d22f66408cf1051e32ba13bc457222909d613b82750b4e002c063422daa9a42ba115c22d117a08aa487c151279524268dc94ea920f394c7f882911fd117a62f494c323ad24167a88ffd048e36a2480c86d297123fe1b8837f158923f66b8841491f30df41c1837717b51cfe114873e91ef398c148903a91eb178c8a341d3a656074c14582851e8123ce20f8f5e91e34acc478481d9fd2394c1458f4e8e7f18f431f82151039168e2d18f511caa0a3c7ff46138e7e184c32448f1998a4cb46404447875a11742238e5a91df35fca7548ed883e4022474c5d11c0d239e9458398837713e40dd48e58a421e22471d49f02e523360218178918324c4085407781fe047403b45d78ba6175c5eb8f969133024c24948959ae6191243fc78503ca14b242ec91125bd1ea607f803b030a02e43d446c58d8a56fa413c79b104e1e22414c6dd04650846166836d031e062c10840c5811e0312413c5ef07f61b8c48f4821931e0fea3f4c7410fd11bb69b686ec903b0d743c445bf802616fa40bc98f07ed204e00e941e901f354420c8d5a901747a4118480789ea0aba400c2af09f247ea3ffc6130e3617022dfc0090b7d1ff696686e70b811fe63fc8e85081a3a3a3fcc41913311fc652d8a73064629523f7c04527e91fa63a587888f7f52fc78d47b79c32387c2278e1a8f6707048a147b189de13c427590cc8dd317bc1fc46e58bba35621aec6e90dca1702137c29704ce0ea4137835d0f5324440f347498b6e0b0a39bc41926ad0d5e0f1835702e91cbe212840d1aa51c763768788854b33e415247038c2e1702377c25905e51b4604c8d848d8b0d740f346bd8e7e1d243c4431580ce0c52351cd4902791a2675b841d1d21190e6b990590c91187610b82070d460c4c6b985c08c1f1b043cc87568b7f00544a745bb836e079a2d5c6990d460bd22cfc34f1b09166657a864889bb1764324863f0f3616f439c84dc8b271d0c34c458184a649b22a4c16d011d025688f8029812a00a22a1c03b27e9149604780c089bb47a42e044db843e1c142ec86da896f25140f3448b881a396223ec91102e911e67b19085207d11162ea931288834d347f841ad8c1606b221cc09b012e455a1e4c60d0ff90f1ea1583b4831b063445343bd8f7e04e217dc2fb22a1042608492bf025e24c21ddc18f0316009218ac52525e906be021816b011e0c5405f81af23890ee628093c6876f06244b543ad9cae40142259002874f084c32443958caa538a06cc075030a079c06c80ff125a07120c6c321043206321c8c3a702c2079a1c7c7a32b750dd63ff94ce86af050c0a68352865b10e438e9581092502961c380a4863b09bc0c792b9224d0c56007808f008624b405f43078af24c74181c7770b2d0c06a7b817685ff14842a3854905a90bf697b859885ab1e244c7951c856f058c0ba42b589fe2262159d20108161332158c03f07a90abe15782b11e5613cc78442b189b6137478842af9e4a3cc214dc3430e090a4e7b18289a07a091c6dc42098ba2082213fcde32a0509966fa817484c7263c1fc425986b60adc6ce42438432457a10dc69305f6453489f938a840b141c9ca42038512360a0f9c5d52a0907be14682090fe61fc4452889d03b31ae42d091a08377455401b8d74834b0c9c5e74181842e550a0b4c03b27ca020a079c013010503561d2879d0e3217ba069c3d907ae00248b340bd8cd60ea4ae040af82fe162c0689149096d0296196861d06321dd41db402981324612010c2e705a9007e0a89582803b1b1435e85c080331a4c2e687290c1a1ae44599133102a09aa00bc5d309e6119439387b11181003e00f80af02d2000c0fc801d03f607f40078021002e00a41c38391124a02f4245833d264238e411b8018802f02bc11a801703f207ec0fe800f1f323d0411c80831b2900a6010816901a600a405080ad0e6d00a6010818104ce099400f80d30052035405280f2830302bc13381ff03f606047d140f3804202bc133800303f200740fd81fd001e03cc05e81bb1d92060610c88730f6d03ce7128e391c2a08dc16d801881ab008400f80af000607e400e81fb03fa003c06a838b017a389471c8e67046e0b7400c40d584ce07ec4d688731336566c10c831d1f6d029608a80af04ce000c0fc801d03de07ec0078693056a206c40e91bd014a02f40e08197026a04e410184f71eb902967128e39040a086c3f44029800623a4478847d07162392010c01f02d2034c010847700060dbc0ff81fd12f2257442e838b070e2474220895f11d6159c0bf87910da202ac0538627106e20c441688b724ba476c01488cd09ca02d47e0401f83fa099c0578169003e00740078197017a0f1c00180d3069e0e640fd80a504320cf436b8fa5064a25d2052c1fd04ce05a400f801d001e065c05e83c711d9007e057826703f207ec0fe801f014a098c7cc8f41043208dc7e18873067a2672052c3031239007e0578169014a099c06781ed003e028407987c90f9620d414e83bb01a9029613381f903fa01ac0c08219047202920c0c00304ce) (ReplayFast.packedGroup 6 0x4c00a86b493d318d435c49a5931e079c13180e3004924a61ae926e92132d6c5c8832316d91c7e963871e91df182c92c43f587ea0fdc2d79404901f203c20d84251d1d233624281e6913327bc54280a9146d1ce63948b82811b023444c443b84ba041a04fc43b013d025e04b81e68b27164c39c85ef1349207640e88cd08ce11a484548cd9cee119473a4871811e02fa40ed08120fa11ac73747db8e9a191a36cc5f11365041ea7581070f461b62083c10729d646e413f8b0521822c0236cc179279a165a0cac0150329147e3028b9e86572c1c5814107820e0caca7585db0e0a1b1c1eb432b820e1c14a75937923722072111c32b044645ba145c28b016602b4516428b95aa02a45314107820e05e40bbc1770b2e1e9c4fd41779afa53aa083cea105160dbc86091c302f2473409882e502ee0e440ab88cd020e11040a8814905d211e437a827f26ae248c59d8b15166a28f436c84e909ae02a40d58d4d0fb621c4208851e919b05dc0af91cd051605e417289f5125253f42128408903b4d5c21289e8851746cc8e18179239a0e444778107119a20740a6814921ea09fc14589230dee2c9451e837d01523952477c8ef119b000c48488cc93f71e74323431baa9a0c6a40ec909103927e606892d4919b442c2d18091119927de18a849293eb07940bb49f3946628f24f8c44307c90c6e20583f51bfe17cc18d49ef816602b451349eb8cd627aa4f6d371018527ae07482aa8e3f1c7c2e041958026065488849e99b6e36041478d4c93cf50cc5f946bb83c20aaa35ac195131d0d861b081948b3b1aec2ce86b493cb18c43c7898c93bf20d445589d08beb453c85985270a5217d4a1c49d18c6219e2230d43127cd1166230845920f10d9e1b38ac113be180c4e8454f8a9e14424e8c9d117b20dec60549e389b242d422b8e8a93c343248e98f90935b26b41fd49df86ce2b043018ac293bb29642508bea93b7258421f42859c520a124e8cac3159d068e0d1819d1e15272e4df820e935b1c8c2f741b98372079a400d02b081a403a2acc9610ab106d69d281b503cd17e69b8864689bf19742fc42af90020abc27b84de82ab41dc0aa89d1089a39c23dfc9ad13951ede3db87bf08ae11a478349d98bb235cc7a149d78b6e10f24ead0dd0b6e36fa4e4d4f316561804596420384063f0a30fd11906b6168a1f2c61f07c926ae79a89c91355132e2a284ca93a721b49e486672369255611d8fb69217555c40548ed92163e8a209c41311da4012209c413112b1064815412d824204b23ccc9b312a91bfe3238799112a1bfa225c9d313aa112c73249d588c6112472d49d39cba406c22b902c8897112c81149d1a0ee39ba4e6c9cd20fe100484149cf8b0a536a4e6c40d083241d213dc27b101526fe01c89be935b181c4d68c06939726b459149c99e6a377c27a9106938f52e42408c7927b927163d186fe9383563c31c461f8c3e4b3c732461f889e187a4d7d1dd2069187e22b8e5686c700e44d7427b8c3e4c641b1827a927f00cc49f49bf806200d470c49bd9cc63b9c81e8fe520120674394866293773f447b049b98f6213c423c49b7970214cc5bd49b59d923ea42718fae8dfb3ec481b823b1eb91bee37e86fa935326a480449b3a8463fbc3788ff2936319a4154428b9cc63d7c1458ffc935f00cc71249ad8c0a180459249aba1a213dc86448958bb21d0c44a49a99f5208ec7a9498b983a2ca43018c1a930b40248e98f5e89c3138453d494989a625224bdc37d1315126e24d8984839b07ac0e6401185da00424acc00312b125b62f99140872b12a41ca491589fa25ea38dd37f12d90a561c182948cc713e4a9b42038066080a1a5c5b706950cb61768914857f1c6c15f431d8cc60cb2070c0e10639269e2a284fb0b4e110c00d85a9099d269631f863d26e2003c2e0495f842e257a313c1e90c4d17fe3c785fe839b162c0e649a389ca4eaa4d0c7932451146e1be851a87cf00d41f344478256556a1d6c447075a406c2288e5c933f25cc5b9496b92d62dba4cecf5320160a3c72b47b19d7a3ba41478e148d3f1ec475441a5834a2f1c1928bfe8aff144c28a857f09a103ce00580f2825f1a7c0974807800624b40e144df89be201c8634997932e399491c8e5c932f265c80284692059265e231845d2015118622c899708c239ba4cdcb3516262c824ccc00312610dce567832515650d9e1b98366932f116483e4373962e0e041b98b1c86cf2a445408a82857f0afc1b3436386c60bd24cac9951aaa113c6ae499588d211446fd4801a3f6200486182ae923f143c0938f1c842b18fc3cd891f042a4b32116c22d0815264e08181e68e7f1e6c10b820703f61cfa3fec7fd0f1104be34e812e887f026c21f497996b62db4acd8b5092ef3af411d8ec892eb07ac1da4973954e0e045d1497186e62da24b7c34522e525ae550838117350ebe3ca83ae92cf05340a180249027062c499465b8cb61974409496396ae2dcc1908b5e9233251448c495f840e47a24aecbd506ee2b2242ec03b10ba00920e4c0030392072c01e894492b70dc41be8abc9293133481a46fb8df625224a8c5d90d99253e17a93390585252e48689508213527408449499ae6007213fc27f26a5250e34c86cc927f00dc709493b8dce17e249bcfb91ede08ec83f492f847e091479f445988b2422422e8e74924f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22c06281050172104a1a5c3ff020a4f244e985b512d103160bc808b017207fc0b6807b274a03120ffc0b929d504b690686468117022c05c815102ea0adca628dff297104260848366825708dc7dd4109a84e147a045c67502da04ac084808b05c207e4040807b02de02e416390f5025a335c20c89bc825b144c0f389931262131440b83fe825719d404581f902de02e41708513031e04ac0849371017201ec04090f5058e0d14170816f07ca27244de410985b2022e19e8331011619d40b784d3025a0b2c2d98675011604b4165834500064dc4906864700f601d40b6816f063e02e4a6285a3021212cc27e84c71592165446c89db1325042603d8075017204242bb899320ce276c1f289b6811719d4906808100f601d40b6816f063e02e4269839905ba0e9428a85130af212cc04589191326104a096c00300f605b40b780b905ea144c1a5812d058607fc9db8931031e44c22a6c54d087d19d60a8950c8a1b148433642ab8d2a0aac4f594ba84ef09dca07435b86b63a3c75b84651d650d6e1ad90cf08ce44121adc46b08d24322153c77d0eea27620f2c5e3272d02e66b880b8828b24440a240b9817214349b8835b01021c1433a8d7f020a03fc03d80750e3a05444be817503ca244404882a71d1226cc5828b45165a128c182471d8e0a07ec74487988ceb0d6c6b880b90a1a054417993970b521694a8c808120aa25f40ba91eb02ba3a24161861f13662c120a2c14502e915de43693dd0dce473a1adc35b11ea02e408380b904bd0d6e05c950e81b725cc1bf837d15ed02ee1ad874928d902e606d80b90176041499b40bb8172036c0a593970b5a061433a40b981b615dc05c80bb029626442d691468aef036c0a5950c81b7054406d44d191d23d842e28f5e86c302641b04367a84e2c1206dc0db02e64db41b3815f228e16941fd843d94fe103c212901486cf036ca864125833e15da013c40d084a37cc0138d5281b735c406d84d109f614349cb95190b4e16a490682f506620cf41a28003010201d40b6937106ce04948e790670eee1df43c186e92552037c0c78a0686cf0e94669836719d9049617a8331068a000c03d816d018a168c2bc94c5087a26dc2258103132604940c782c281b70b6426884fb00ea036c8e790670eee1df43c294610dd1036e1628331068a134426988130e96036c3a093970b4a16a42d9871c90270cf4448885d058a0cf426884fb02da0e6403d8075102604240c78992912316b49cb41ffa76e07fa268c89109a116ce2d98206912316542569375241e4e5a2d9ccaf199e324c2d98cec8117243448d894d12a6022c4ab44d18a1a14440b685950b2e4e5c081877b0b5216b4093893509a121761d2839883ff07fc44884c7898e481c499481381fe023c42e418f831e204a286c50d0bbe451c9cb950c937b40ec4de8ffc95932e0c54d8b6b01162df2562d1a30bd12b0e70884651c152b06232844f1e2d2afe6f58de108ae354255ec5b91ea6172c8044abb9ef23d7a55cc37f255d2ade7d58fb71f5238e48308fae928717644a14ab3a0563d641228fec95071e0c893485789aa3b0a399c4750e66215c4674a1186f62f720f7c72903dd26c69eb8a1085db0bb44d84019850e0062478c79126e522f647888bc8e0707f438149278026249a42ec3a510b913760fd84dc950307a49394095a566025230ec1ff0c3907be2e681ee815f07a40574a538dc647c21b8c371157d27be5de8be5188a48b4620495b92b63d1a4a7c0ab14891ffe9a5894e812f27bc04b95728ffb1ddc3fe436ba42e16721aec7ff06d50aee55b8ae906462b22119c16106ba0aea070c2c301c208ca472c4ff11c928ce193832514a527764ee8bf2945b52945634667946628b4568448d891e123433383fa94ff36b42068db494df01742c34a55a05e1cac8144a3989b213c48544a338aca15bc6024a2d8ac62b2a2b0c5611859289e8958e62944b3ff4511c40d1fed28863ce859a93c31954a93487993c221e47c185c71efd125e2518497094a29ba50fc97f0921287602f951c928b44c404789450a5d286e20c8e569423003c9f18968902f4aa440b468d865a4f6a2bfc57f08364c0a2bfcdab081e4002196d2210afd0396a9680e501d20fda160c32d05820a8a2bfca112a9a1694a2043538d1a318a151c3530545047608e857e94331e74a8d46bb961628e459086bb1665239635288e4942f488431c875e942b1bc43594a139d92067471c4a11a442553419694990545283e7ac902b048e36c2506c353224d282e7ae9037048e36ca188c5f5062125fe071897e8cdb35cc336878894134e642ce493b927224ea1a5c2c90695281e09295ca940b24f40b9493b87e224ea466d1ef1199280e0b989ff8366079a472d5710a8e23944ff4a018baa4efc107437585ea0dd481a46bb83da1aea4f0c8790baa172c868436586ca27824ffc6a523c115a62b4856d0ad62cba2b4ca910ad22a122aec5690ad6157457946bb8caa3d12334c6030cf10d968648eb308a243ba15fc003057e0d9433486ba825704aca8a43a1874244d24fec0ab01ed27d63ba85968ffb1df43c187850ff927be30a957886eb0dd49da499ba99e2f9c267492388a211a487941538186054c29244e389c6113c2348e9e86e70dcc49141a5834a266a4adc95b17a62b1a1b9c373064e0c8455c46b5935a) (ReplayFast.packedGroup 6 0x4e14554859715362a742ad857901a2466c55187c50e1a10ac42d88770a7e11ec25983e107c6419c5504243a88e4a8453d920d263650dc16a8aa90ab62a8c54d878d0a662a841218aa50c5e3e3445488b709c246c2121ca7b270a552c54e8a930856090c54a83332b4910fe21f806b00ea28a4038948314f5120e9b187510e0910fe54f8075145201c453d806b290e14c455043b386221a121d1c693022a1a8a04ad371145202543c495a3074621fc5498a9907c20eca1b3c7810e16156c9b88a2922b612ac54e80d11536125436f87a3012a12cc3528547154610ac29f887d10be11ec1f0946509fa550216ac5b302cf4dc451484a5153502562418aa70a662a842638aa50cba197c9b887870efe1de43c1816325ba52242cd859702ce3e0416a89ed012a0d9c17f84ff087e2a6c17e83e4898f131c2418aa70c9a1e0ca7188af10c201d4514850d0a66166490f44c7898e2a7432f85b3954a16ae2518a9a898f127c24e84c6890716ac03a915b0962456c03a9363018616ac3c3878309062a6c4e286ff2b2e0f922d5c91d0cb51666a218aa08a9718bc54d450d953a4d242998aa089c30dbc9be8387152d131e5529371145112e630a95c888c326fc49f43f189724af206ed49301b90ede0e9916922310ea62fd86b2810701d404143a5a29e14ac54193da841700c410543758c2e1b942ee83a926e202542cc4311812a0c44a8c85db07b6571a188d3a5012900560068015010504b63408214812b013c04a834102d1025602795190662125418f8623025a191c65984b10e4a1e746cb8345067a0d040b7920d01e6446c2cb853d29724c3c8b48ccb0e7a55cc9e4850d012a0dd40e98ab729221aea096c04f2a321a0c34084ab025903ae02c80ea825b165c007812d0c7e18f482c87fd120104b66618f812971013e027812d26f253aa027c341025a0edc34183a5076e04b42de868305ba176417182e1001e330c32487030df635146b981d30d9a273c188804f14090c46acb83b90622472c27043b7825a191c3ce83a58e9a165a161c3f10a5909ee7f28da5048e3d32115c667145905de77382471ac904b60bb8331068249c4161812d29d61a0c89e8d7104560024005827b24490b0e0bb812d001e53ac93891450d021a0c8e483450662176c89e8d7124d6002c006911f0586184c3c4920d1986364437642c385ea16ac161871f23b2330a096d4eb025a49aa1b3d1c9131e12ac9b683f6869738946a682471cc506c64f3863503610cae230832a8563399c234900c82172e3c3008b9081bf037c256810a855f158c61f8ae483f756ac42840b998e24dbc05c40db81b6302c1c18ace839323ac5ce41b18c6630220c2c01b057a361208ed2ef186618c46174103a91a2dc206cc5150b76192c08e404d809a44f2045cb6116e902062e685c5207901d6021814900ea022c04092f727490206ae3807480f724b40ba407581160d2c03a810525ee104a03ac34b00f601d4021808b0102040c0b581410562072406c81b10b6a16b4954826307ba0ffa081c081055e56d2040c04302920d2c08182af010201ec03a804326e225641d29339072e07ec0c28993072244c4a5c93c9216637c4763836683fb4f24a5c41fb83fa07e426381fa874b022c97b42af855e0d2c8c58042855f0d2c0b6816f010201ec03a804301160414081899312b206e40c283b70b5a0f741d28697055e252a1d2d24900850d2e045834b253e53aa1a5c04302925432158c1bf133227fa140c7790efe1d5a063c15d1de5010e021808b25ee031c209410d92920bca021c043018e52c2021c2b10006031c08682810086050c46042b1818e0b6c4714281818e238a13ac5d122da2f2a063c0c726e20a04040810519da09d49cf8109117a46e49d24275875233b41d28275117a0d14084427582de0ac488d91b905b209d41a2834a8503031c62d842519d9063e4bc8afe818f175c0818105050219d450e86c502c644c4063818f1d421b420c7c16302ea44c4040808b1a2e0b5c001884b126a063c89492c30b663a24aae854a8da305d408f808100f61e949b8871d0e0a26cc47f8935031e0264506822f1d122d045828b25168a2c6c9278b0c818f175c040867500f6031c256920e8d8b175c33a84ad10d919d62eb807b01160f64a5c45ef8e321e743ab45d78502022c083851384be4ec4a75428181160a0497b808b05024a7c2894281867a0d04a758105020605b44c9816f00ea022c9b88345066252e48598df10502000c0c795bf0bae16cc0848ffd1dce40242778b648baf0ac488d834b858e0d2a140c2d905ba0b143628abd29d213147af8ee71f66398c7f28fc9022a0a04a4893a28b67168c36881d2888f4dd422390668a971ef4582451f8bde0fea289d42505f913364ca8abe886b44bc044843486bb133417941fb83f60d72263d5af22311316918932686bb07e4744894686972b1408489bc83ff30045e88323188906d65e48c1d06462fb207fc5d7232102e6001835c8117022c0a580ff056e07fc03a80b9036a04140ba815d069506d604580ff0b0a035a072c0e5142d03fe0ff816d011602e426280ff036a000c9d287a8898b022c99b808b03fe05b40818075029601ec4ac82d90172134c68b82c50a2a16cc0dc436782be152c1fd85b51279031688480c521a2173486740c58b8a171c869408b82a2)) (q (ReplayFast.packedGroup 6 0x1cc25f80670a2e4f22039c1050e950146000878300a2019c039871d1c0501ce207929f09f6437a033c741097e146480a4051800213c43a08035008e1e0c2e881f120420f0c8a3929f0b4a13ec3cc869507f60144009806300ce01cc38f81170e3210b43d7888d114a18d4a7f40739a72380c7de85bb047202fc07680728f331e0c94f84fb00021d0428b84bf00ea1d2e278874b006a45dca1090a6897f13c42e881170d221c6425f888d10ca18d4459808e80031d043c193cd1952000494f84d309f63c9c2f68d7700ea1e6c8bc87988f371a443f988a511be1e66a108f048bdb451c2d2929f0ef64f22000c7410ba21e0c9e6804703e2408430583c31e261e646bb92f7020a134c27d8f270d22146400087ed0fe61fac45285ed1d9629bc12993b31df9000634885d10c461e6c78291770002237a3cdc105040211b43d980f3081255ba3ccc783279a103c7894787820a06ba3c2d3a3046a05a23a5c7f5237a1d2c09c4783a042114c81b4741a042113c2298741219235c47c84781822a1a4c6b047418e82408422790088e97065c0614473822a1a4c239474980ea50823a0d02108921d046b88f8a8e83408422b87490e8235c43a584fb0a12134c9dc8ec51b1a3e5465e8f8f020a4e5c08b86910b4a1dec9e48f870a3212fc43288b31b1e50847bb477b89f6419c13a82428e974ec497b8d8c8e834f3481087411ae23b123a0c4570e921d2c2f1840f1f0e4ee47ca929f09f63e3c348811709e232f43bd85170e811dee02381fb00ce018c2dd933a8e97115c8a387499ae238c2047c4d729fd010e0b1808f008506f60de866c8e8312fc6e5886e8e3f173434884e527f621bc43287f7116627a4446471d89f64a7a38cc7f5006a372203bc66700ed183e001860e80631744018423390e608ca0a9c66702a51b763ce86dc8b0f01d42c342c18f060b02161c6e7058511861e784608a5f002c4934043808614ba38bc5c71429164e3cd85928e1701d4517432f865e08b236ec71729991a2e36e8706871f1e8c383838f10510ece1d9868a8be7226404a9445145d0fe629585290be60fe2210c421083e36d2095c12b1efd1c0e38187970f2230c2381cbf30f1e2fda37fc4d3135d1bee01d86ed8682020a372c96705ed1b46179905d27691b1e8c185450b6e0f04a2846c589024f7213ac105001e010402f81fb0912058c4a2403188ae02245e581ad0c16115c14780310ace09d235dc093001e00ec4d889110b751a9602e80828d4700eca1a406581863952030c217040e4f5c03080650b751a5e12b895f29a90aae34a89eb2a4a0aaa33acff508323ff20d7c667035d19b603a80c28ccf4e949e5877b0cb714242cb464d845224a227ac0331b1506860d084f50c9700dc09e91bb07a5150e0bc854311b5191602394348c7f05241a291d12a6a05e499c854380ea150a31ec92f126d18762e986b885df1874177461392c2133a307c3bb23b117ee3488dba8bf314cc5f745d7a61e2ea22ded1d1285e242a292c1e302a6149401d92708b6752e49ee94ea8b5b1d4c17745ab833a0252275c4eb034204e22ccc03b010515de0b792888aa750843a985f88a97151431c454782da16ea29fc2552235143627793f309c3452c09c44c7807650b4915448388ee12c223dc47b1c1e10646f6447b88361094868443fa49a2042215cf2f15823c2c2298f06876f3bc42278eec866716342c58c20841700ec082922a84073fc472982031fd500c601893d1041500b6018802d1a990b060f189f68243253c5bc40e180ea0c4419982c10bb617742ec85ad0b5216941528257042e017410383b722d2164432382ef05ee1cf4090803d004a0384a3383130cda52e21dbc2c106cf27ec2cb433385820ccc3234361807a05d2199c075020e005407985d90666030c16085dd0b5a16a42d284b10f3a14f42cb91691d4a0bbc64e892106c248841db836686eb07a405491f486cf1c1493689b31d122c12199d2490c8e0b062ee82c1054a176c2d284ab29d90b069b88310857f286c73142a584be041a0c5c18b09de215a0c5cf7d09b23b0207ac3450d8e03d20c2c5dd030a529c1524185830a00fc0c582d90875062e0c2803f087617741638375057d06162ee82c10c2e06143308644830b1774160861721ea1c6c0c581850c120e9a16ac5950b2e1e9c25842438aee419a0b3c553096102f68a393972a5d025621f8243153e02f455287a705aa2a9c9b184b502ce2a742988aa10dbe55741b38094817b090c54f80bd0a6a2a9a05ec243153611ec3178aa90a7a1e8c8ad842b153219bc21f8075145212c419987cd152602f4aae80e486672a6c23d862f1552188c9b186710c0a466453d834d0666183a23dc243153e16ac2418f8d14f60d3423d448384862a7c03a8a2908562a64458883910220c7c23dc53111962a82215c2d5288d0cce9b1855b06de2a6c2d5870509061aac554862f0f1e46ac31642d5848614d454f424388562a9c19982431532054416a8fef064625f454a42d588562a9c16a8601154910ae8b9833386660d145534333866601d45148243153207b416a8aa5063e538441a88ab241a166c5548a9b092a18bc334834114f50cce18f83330f462a9a199c0751452090c54c81ed05aa2a94a7088351156483455484a90c02152c33c42d582ce01d45148243153207b421f920d0f4e) (ReplayFast.packedGroup 6 0xb7c0fc80d9247500661e0800701be068c16c82e105be06846dc8d710d26173439480bf006e13e43318019073a18740cb8d4b11720114421945d2476367a05fc7290d2604546cd828900320d4423984f71ada066c1c28de11bce15146a88197017d06861e08d71000e037c08a81a3009a0b6417082df03ea068439483b70cc60a1a1dbc197075247fa0d0cded1c162b0c2e781a083eb07d41bbc1a305c235c423d41f58782037c00386930b9a1ca40fa88b309e21ae20fac3c11ae2037c0d1804d000e205443293c3053a07d46a88d7b076e37920fac7290d2613e430e81f50cc622d41bb889d2612355431c854b0a724fec6ab43c19ae2037c0d1804d000e0b641708e111bb637ac1e48da10782198c41d872b0f9e1f4470488651082455414e84cd0c72152c29c93fb1c090f26170804d034638440038d711bd613e406f869305b2376c1a880572786357440d8815008a46f4459883b0c3a065c1c18473247637ea1e0c197033a0ea46ae43b78a96133405b8de0850f1ca42e680df0346001c6f384f7050d0ea60229350873b00bc0ce83a2827b11a409e40df9ae20b1c0d180df1b8a106c82540df858e068c21284191b790366049854523061b1c1e085b701b102fe022918d0126037c05f4385870a4f0a05bc2910c1602248d088a3016d093e12790b2848f13e4123413d852204f2143c663074600ac6d5426b822e130212ac5cd0ba642620ecc1eb27d504f639485cd03b1015e0ce802f022a1a4c1a880570279091e2e981150d264ff20d1c07504aa46e401f80eba67e52e2026c53f1ae2105403a8310800f0b7c0038ee900ea03ac0268311082903ae6b8800705be14fc79984191e1d001e17082df1dd60e743948007034603ac27681f58b9a1ae490c88d681d70b7c0758e148347068c16f80eb1ae238620d1c2df1ae23c3416f82e105b2188c1ce8eeb0e5203ac6b881a3058e3bb400382470e2e22cc899886525fe3b44310809d21ba18e478490351c19068e0e5875d0d3e068c28a8aea800f03ac17082df1dd60e7439482870b9a0b1c2d086931c2e001c31d889f114a07d42ce86f11ded07d617082df1dd60b1c34984d303ea4ec4776424781d60b8416f8eeb073a1ca414385cd0c460b1c6b887b7048e1684349863b1c2e3bc477688a10066210ca2f424785be188c0758d710f6e0b84775839d0e520a1c2e682470d7222e445a8843113a18ec3058e1b11ae3c1a123c2df1ae23b6c0fac2e105be0fea075c2e105be3bac1ce82c701d6178c887829d09a6091a075c43505c20b7c775839d050e0b1c0758001076e0a7434987290b9a0f247838ed11faa0d4413581f5113622cc1d486368793113c76f40eb885610d417082df1dd60e7439482870b9a0b1c14e83c90892566421b889b192e3bb4899912f083a359c77888ad191201d42a4829708ee4c7c075854688933b3c7698ed1077e1a4c0fb87290b9a182c9849165113e22942fe86b2886f1ca42e6860d2b32226c135d133102a09aa1e4cef71e323b541a883c884d71a4c135442b85b20b8421a82df073a0a1c47a86230eba3bac394842b170510d6049804500ea0302216c04524750fee2768eea848f091c76b43df8c4227048df439d85be0b641ce8255007e0f7c77f808300be100478043df83ca0e721e1c05f01050e7616c82df1ad635c477f82df05b21074782428785be0b641438ed8801b0034773428785be0a441438e15053b01d43f7428785b20b7c76c82871d990a266e682871b350a0e056839d0539091e00c8ecc801b003420c8eda801b178c75e800d046a091c11d8d651d9208e602086a4801b0a0c2ed8ee90bc63af42d28c93001a3b9420684251dba359402a93dd1dbe00c413a8e14801b176c77485e31d7a16a411c83d90cee4a7c0068ee31c2a269c2678bcb1dbe14e43f68457086908e611c8283883e3b8211cc5df1dd613ec77186910de2134c2e186b70bc63af42ed8ee9192622ec3fb8bcb1c2a103476e85ed0abe35920dfc0751c41034e731846b01a606fcacb90e0837f0004731846301a611ac02a959721f1034e731846308d60004141823901a60a2402a90f9244614242f189a71f1643dc34884d722ba1fb43f98865114a237c0df90a4851300042358463050608e406990e1244614242f189a71f0e437c26b915d0d2211ac87087ed0fe6219445288df213e06fe0df82cf000e4fc438481f2847308e4235800109e20f0c02a90e121be3d242a284fb05123e1a1e1c46308d6000487c90f71e92151427d8f8b0513533c9c88115000d0a0e87f805521cd08e6272811708c600049c88d711f1601547c340d39e4201547894073934e13ec1ef800b001a2752033c40f1ab500063118741040200049ab9021089e115c0008e8f0f061d043058067279a3872033c0672b2e3ae2033c88d0e321fb43fa8ead225e46f427d92f71ab6448400281151cda533c29c843708ee103c0698e98800340842279009204211243c193b9000243fc023874104024a7c28484fb1e4243dc01a8719111a45dc14190a5012245c2028c519097d00063c187410ba200049dc93cd253e3bac27d910309b2045c02893a327720a22028d3b91a86011c97b81050f0e134c27d8eeb2206045c028908d02da21c40db820b046a4e8a028d3a3046a08dc5378fbe80031e0c3a0800100a24bdc9cb84fb0b4a))) (q (q (ReplayFast.packedGroup 6 0x11a473194eb01260f3c4e34019806208d40dd8075047e3a240b7802903ea40ec00c800101823f6c10c89a908d2119449286fd0a9211b409a4219806201049cb92f701e648ac2d385df088647bc2a740c1805207d481d8019047e118c06089248033006401481f5047e3d7c204824f043226a427791d2843300640dd8041046a01d400a82a3005208fc0fa84091f663a245a7821906622d620fac1bb005207d4a8c900883eb08fc11a81bb00ea03cc09a81f50dfa08f44928467047508f601884c6847708fc2dc81bb1d12093c27780291ebe00d41e988450f8600647e4816f124a2aec59388c883eb06ec11a8075047e03cc09a824f09de00a47af80190aa62aec8e98031047e06ec11a80751d120f3c07981350aa62494014816d08ba392c11e8fda826b08fc0dd824f00523d7c00c80750846105c2868197033a4c7c4924029805208fc20c89a8805304d4127823f018224940178019005208ec37e819f03ea44644dd846b077a4ea211dc1bb2a3200c411f8235037609f412a86f100820f0c0608925003201d488c823b0b0e48ac9cb83d900b2169c8f7828726d61e9c8be89c5012a29240558b80850f12c408486c3092508ee11f80c1003226ec88c89251fb61a1c339846316fd04d6127823f0376134c27884ef04aa4e544d440c1806206ec01d8075047e3a242a480c080533e6411d8f40803300c411f81bb003200ec74480750052030200cc031047e06ec744824f003209542788029124a00bc1438f5f026a0a2c1628423033a1384449428b9fca167c05a4135847e0a1c7af8925049e006412a84f1026a40ec148828a850f093c11f8925005e006412a84f10de2171c146813513760a441438f4d053b4e4c08a93ac852308fc74481bb06622494127816f058a1aa421185a30ffe16aa146c23f1d1201d4188841f1fb50a2ea888fe4850f08ec14788ec84ab08fc7b18955207904d6127823f124a00bc00c84d104aa04d481e903126ae231209ac23b1f6e04d47d742559ebe3d8c7ad81358de2268a00cc24f026a00d400c4135847e08d40dd8f5f083210347a98f55021f01041e14019806204d400c823f04aa108c0dd8e89005208ec143810f157a546406c4287851a447c81d410f847e0954211824f0376083c3fa91bd09d61bf4102824f047e06ec4d484ef0a1a04ec0ce94b9021e38bc49241358062006411f8255084606ec7448029049e3cec7d980350b960a1c10787f5237a04d408a82cb1f450a1e146911f1f6904d6127823f1e7600d40dd8e8902de13ac09d81350dfa13bc50993b91f51006611f8e89068a00c411f8255046a06ec744802900320a2c2df8587050d0a2e3bc85968033006413e81bb0ef2166c144ca1d297109f610281ba803300c411f8e89059609540dd8075005205bc00782a903c209f41d987750e8a0da414380410bbe141c00c86cc850f0aa40f081bb0b7e08fc211824f1d1201d44d4841308321bec403831126ae16ac731427d837616fc11a8587261e01d4258841284ab08fc16e8e88849f06ec11f8e8902de25dc77342479cae06747fa423f837607940dd8235007e03ae03a80ea847b1854103c8cd18b107e6003887883ef04549e041f5aa3206ee8e581f50376092411e8fb283eb472c6c98db5047e06ee0038da683470a448d041a185ea001c178419b9b121fb20acc57b0c3104de54680a9160504861458121012904be018804710e1037e03c807f077503662e885cb207503165848b2b163e2bf41cb838b165e502c58c40bf8fe622942fd408581461eb2018c08519a2001c1038caf006208ec6764031995e02fc67a93a50bbe33b42068425083e336c62d8ce300aa54648a3959719ba33c4640803119d502fe6768caf0cce324c01a8207047608343f98719114a339c62f93b7199d0216333831f271d015e9b883b280a701e403f8024809b245c36240458f2e25d200cc5b7122209f438d82a903c204ba00bd3a1026d001e003801706ee037c63680170836402400c8377008a1ca42e680df000e005c01593b109a61e02022c05706ee0064003801701be013414e804506a231b47ee4045808a4ec426980df06ee001c00b802b0169011602b804506ee037c00380bf00a6021406293c3103646f49f4883a818b015c06f8019002e01341a8829d083a3f72029c377000e006400b802b01be04540268405018a014c06c8815229a4f0c17c8351053a3f5c1278fa081b313e40158158818b0efc08a81f70f5a1ebc3e788b31032091a05fc04d01be0ddc00b80d9000d015e02680bf000e068c06f801700320ddc6b882e1018a015c06ccc6d219d015e344819d022a13e43258057289610746e18923279e3f7205fc04d05c235c406280df06ee00640d18007101e1ca4278839c816f115c05b40199ae2068c16c8dd8802f001c06f81150346013416c82c705c235c41e080191bba09546e684f9002e02fc6a783df075237440cb844f0c9502fe08a84690375005e0d18d7105b200646e682e11bba001c06f811503760f0416c8019034636643068d711b9a0b846ee8007006e037c34980171bae013412a845b08d2113c6e98d4f1ba2011405f8dd5247637746e684f9077e1a4c63081f7032e06dc41d87cf10ca1fac9ce85e70a2e0fa44108dce817f01140d1801905b235c46e683c105c23774003803701be1a4c00b8dd718c2) (ReplayFast.packedGroup 6 0x49240cb8075011a465c8ad859b091a1de421c863909224f246388917206a265c0da8202811b018c03d8027012e05d40ae8075001e00949c281610afa16140a282df017a492424a85912312035c07280bb11b6150c071863f26621dfc04693c9122e40d44d980a117fe2e446228c4114e630749a3837f13c1038e1e094b8817707041c580bb0a5e18641fa40d780c6164403d8027012e05d42be8585028a02f492494b9062a0f049e487070716245c178407b80ea003c004801302be0fec23e406380ea003c031807b0012004c127407b804e01d416a806300f6035c2ca84950b2e1de43ba9363209a02f4924800f065e025c0ba826503be05740e3803b041625a401285570926024416f869527920aac48b903504ae26cc5c6821113dd025e03a800f028e05ac09a407b80ea003c0f1805901c601ea031c02702de018c0f080590df60712031c02702da05bc2ca807505aa4d8c82680bd249211240c1818900c6120488b809726ea169c2db83bf0d9a1bfcad380e7098a05a41ad40e780ea003c03f80790269018e013816d02de0c7c2ca84950b2e1de43c5807505aa4d8c826931b017a01ac924819709260f84031807f0076072c1b780e703f214540a0864711b105064e489ab17da307460d8a63183e0ebc21f837926be20cc065884909ea109a073c02702de05b42ca807505aa165c3bc849300c600ec68b81ca817b009c03a92f7008205042c2933722fa035c16a877902da018c05e807901ce086424940bd804e4bdc2c28141008201d406b800f0df62622031c075001e122402f8134804f009c03194eb02824db48e480bd0b4a0e720a0c14b2795018e01381492a5e165c3bc807505aa49c42499435008e15fa013c5850afa009c0b180630a5a419c529936c804f05242c2857d02824724a75929f07b20f5c9e386770b4a0e7401390df081e380a0a0c2b524e20b7a031c16300ea003c0b984150282051c0d9806312fe0f241fc85b12ae111ee29a8bf483f72fb42988bee828b052415b40d780ea003c2c2917d02960adc06b87750ef205e40ba803b02be05740a289690aae3c7416a81fb01190de64ef87e4814302841a283791616028419c8107271200621bcc3792b7a02821bccb51014201d45268bbf22b612541bc8bbb0d4e4e145d58bad13f22ed21bcc0a126c61e8c5a88075149a19bc3188379155a030c05487050e0e565c3ed880f1ece51621bcc6310f1e02849b1855b22b6125403a8a4d0c7e2e9c5d683790e1e1cd405688d1119e1ccc3e588ab01ee10744e8432f82c604d41b090c0845f08bc00c4267886e03f2050c267177a0284197905305fb01d4258426781422ef45d582670a662eda133c79500ea29345da80d1093e058c17e826726be0f2e03594ea84cf0c9c1918266865f01d48cb92e317560f2c299832706462edc133cb0b065e2e92050cbbd00ea29349c28bbb0f2612a430080a1175607b413385951442156c5df8bad0c5e200c33c8aad115222c42be88b710722ee41da870d0dea1cb2133cbbd0a662edc0b182c305fa099c58594eb24da0062133cbbd0a662edc050938517761e4c1a08bad08e62eac03a81632692293413390c102ea01fc03c813108ee12240f3813502f6037c4b08aad290a2ee42b2862688ef058c294846f092502865de93850a662edc0b1919705fa11cc9508bad177a2eec3008075149a12a4585807100023e3445787cb01ee0284725447382c61204242844703cd0dc61d58b6506fa0dc2236c78f24f11196805845d883240ea1e5cbab17762ed41e58a4c88b702540f581e9148104ae49b863d0255010e5158ad309422b6a018c03100851136018877a889300c48c24275806209d221cc0310d7510de0188438886b00c4601442b80621492105c0310415108e01885bc825b00c4096404f8062013a20bc0310a3d10560188a02881300c44a140978062025a202c03111c90fee01889fe87eb00c450343e980621ad21efc0310b250f2601889a4878300c44d64195806206520dcc03103710a9e01882a6877f00c448f4215806208521dec0310d790ede01888fe875300c43f4439d806220821cbc031104d0e1601886e886ef00c440542ff80620bfa1b4c0310c85098e018826286a300c44c7430f806235ca17ac03120b10b8601895ca85bf00c4a7342c780621a62151c0312a650a46018922a851b00c4898428b8062455a143c0312555049e018812684fb00c43c441e78062079a12ad31d09861552127c14908f9022e47c809512e2022a11fcfff1caa11a47fa423dab3a2c4211dc0311241081e0f481eb03eb01d452c41bb81c219220a9c031180623fa09ac031096d0306254849d14c1024e3d3949680c312041fa40398062006411a80392042000481d80932012392c226903700c2166409a40938072000481d951904fe00c4a8c804e8073024c81d80392012006411a8a6f04fe030477383db279a1694505830f08d6054c73140c18072402400c823514de024c81d8055202a3d7c060903700e6565c81880510525030601c9009012640ec23586451cc5024e01880392012546409a4039803208d4049903b03761a8c0608e63207a119c81b81f500723b9a0fac0310c2a05ac21c820680733d7c01c84f901e61854ab990dd0a7209ac81841bb8062024c81d8135809e09fa060c0310c2a137425c4093879e)) (q (ReplayFast.packedGroup 6 0x177c6458117097a21bc3ea9397189a00ac09d40b781ae4f1c04fc0b71906032402395650192011c1ec80c9020213ec04f842519ee032408084fb013e103437880e30192040427d87e3028233dc02a810518de319c0788c74820b03243f1914704ea483a071c7e3028233dc2c58c651a3a348c082872701e234644d8859d032e038c45c409f8fc603240a08cf71a8234f40788d2b00aa3484207809f18e504060808cf70b1604942128cab1a7600ac1354125820214443f180c9024a34ec635840d272e346c2d2844d2791049608087e3019233dc25d886710ca21d4459812503ca04149cb85c3027a32ac65f81170f0904f62c686f10a6d049667b8691020231cc0cc8c5282031f8c0648787027a140c092810118d504f694f80c8824b1094677410199ee1a44064814118e631d426b86f10976219445993cd0d6231ba078c453110503260648cd881cf106c63940c9819233dc07387e3013e13b420c8d2b0fc604140d78cab028200dc05e8d4081cf02dc06bc183190902f605e883d28b902de05b8cf70282199406b849901ce1d5439381450f6a03c4402850302021abc2f1957a81e313dc0dc84af0e4e11ac0928887113e03c4369809d0c42222445c819f005e173447083a30b421b840d18e35030d0406274819a81cf02dc67b81410cca039c0a387b481cf035c24c807309f612bc0c593b10d5d035e06b87b501ce1d540808509100a50446b886ae8203035c3da84d7097621bc3fb93b122ba1aba073c46b0ae1035e01981c6816f33dc0db80b7006611a48f68ce901ce02dc67b81b708d2035c080813d0b9a03b40b4413d8b1615140c48c19090213fc2008c9e820300cc2e6846907a62104443818f0201035e67b81b701ce02dc01985cd08d20f4c4208887031e040467b81b701ce02dc06b85cd08d203b466f84070ede162c0ed8545031230642c284ab095a2b646148a6726162df206bc0330b9a11a41e98841110e063c2c580d70202151460c85831859040620c8d3c81af00cc2e6846907a621143fb865701da32d441f889d1082229409e859d1a0a1bd416c8cfe816f040466c80b701ce06dc67b8d710386071406b8c91194e066e0c786291115035e67b81b701ce02dc66c8d710202070c0e280d7033601540f1419b81ce06dc0a08cf70b1a1c9c235818f1116221c3fb889f0cae03c465686390dba066a06bccb51a5232840c780d70cad071628193ca838701cc27d92f71a561094633410199b202dc07381b719ee040469384bb10de21a43fb8885031e34a49e68d711942195c65a410199b206dc02a81c3020207120f1c1e31a39040602a81f30201071697b86771a76071463541f3a68a1ddca4b410182821b7407381b719ee163c2c68101181e30e431a8b8483c7103469e41019ae2163425584ad03c604045328a790c5e29da080c76f03a2076c3b2858d03e6309c60b8c230e4e15e40808d371976342c5e541f381562bc43178aee83c715f44fa8f2c8387163c2c5858d03860ccc61b84ab188e18cc5ca41c380aa419a0e0c58f0b1a305c2398c0c8337307c2618c26816f039c67b81b719b2163c219884f10d612ec42987f7016e45746b88cb909f64bdc65f842518ad02de22b858f0866213c443929d10d612ec45285cd1a6e062c65d93b10a06329c05b8d09059a001c67e8d010dea4e4a0c5c58f0385039e67b84d30382039c27693df2796344a073c4d3036e33dc07384ed03364f3409181e31a1a4ffc0c584cb0d424b720f1c58f0c16115c219912f1136070c65882e50346340a0e1c4330c52214a0cdc4d309da13c42c78c9b276201cc64892f72b16328414795770336361a073c1c309da039a0e3c46923d9070e26993cd09e2070a0e2c4111a35070e33b8ca4838313a467b41b98112163c2c584552ac205720dbc14119e506ce20c8d40831f11ac94e418b890256144eb93fe8313163c2c5858d181e30442618c0c830710646474169883234aa0aec58b08aa558a0a5c58b18ce31bc22a8572828f10643ac41458b16223c23384f32a2d05066778419084a3364a8c8c5c81db1144218883d1af1039e26b8d1081c722242ba40d78fee222a064cc5d083a33ba062c0870b220e1205ec44f085d02ee42383ee813f0414351407b90b621dc23f87690a81018e8e792dd0f464d8c17f915a80771d942c7876f17d64e145f9803b01da07d201dc1d103b629640808b1f0b1e2fac2c58bf10b1a2fbc4e1800b02c600c41a080c7218201fc03c802512fe25840a9809e804f1c9c27481f2802b28e476c400b817a02ec005800700ea492401380630b0a15f40b780c5067a0cc41a283410076005416e816d0372032418f806b29d201ec39b899c80f72de45228b9300f62db200ac0f3002a001c4cd85a301ae1ffc81a85b713e22de206bc9171b2e006457c823f15f90316013800b02da05bc03a933308564ce205dc00b249201d43238097a5c61e9c34083b2807700ec0db8290811b1e9c342407b894a046a005c8fb004e002c0a2886d017a52e2005c02700c601ec04b817502c2077c2be8585028a0b7c05e9385011a002c03f803b007e070c07280bb0c720d7c160848d0b2252d413e40bb8afa03949c48ea10b0a492405d864722320f940c780c5031619fc11b89b48177110c2d781fc811b4e14013806300f6025c0ba81610afa16140a282df017a) (ReplayFast.packedGroup 6 0x514555954b158e229c3e287c910b620d409e81418642050209ec075145607b406883b5027a1d8c91a8ad6828b4e1456980dd150a456c24a814520a62b1a0a2c65900ea28ac038818d04a2060455a40dda6c61e8c1a68349158e051406e938528fa1df414d82a32b2e52e206ecadb00ea28ac1a48ac703da456c24a93630ab6025406e8adf0c62052c1bf87692a11037606e8075069a0d24563814522b614f407284b081bb0d24563915b00ea03720a5c6311571051636f821f028d010e03a8a2b02c6010c9c28ad305aa052c09e806b028a05ca0a5c31f064608b455a404380860adc29a815115a9010e56d879500ea28ac0b1831f102220cc41b8835117e20b44558043269212a4a718601072a1db43b486790df22aac29a80e915aa0a34906830702f62b7c56c87270a8212cc1a085f50551010e03a8a2b15b60c7c408883511562b4c02189a106822a120a3c07522b6051c06ec0dd0961051e03a915b09624d8c3d1955d10c619ac202905a81bb01d45158adb1556231c542915b092a1e5c0f6892b028e548c06e88370f9610941844147869a031c3d183ab06de256c0a3807900fe037c012897f03ce1c1c8e894090581051e9b18179028b4f34a7540f5a2b6125456d80751456204441b88350f9622ac07a8389155503d603a8a2b15b62044419881f0f462b5c33580e901ea09f4aab8ab502b655520a0c339156903d656b853101ea2b5209ec1ed01a2127c3dd919b0cfa1d8c3e28add10b64b5c431413b82c23cda07ec075001e058c86091cf02ea017c07980fc819320e4064412585c20682091c48b1cc5019e39780671d31045e73184251a99016602c849281db533c48a402b80560e82073c02b226d038e01581dc81af00ac3dc40c98056235205ec02b112d02de35f86c91271027e4d98b80810f25ec0ea851a80c30fe41fb404d8016030a015c02b083233ba015c02b19b100ee0078966806701d40d7402b813e177c8a380d7006602dc01580610832039c0628d2080570134030802b083232aa015c02b00c202f423480b7010e12ac256803a810f021c0268061079e163c60681890a1d00ee01980b7096212049ba802b00c202f4234931b007601342c68333184603240718ad6817b050404f80b7028e00ca043c04d017a0182019c04d00c200cc04380bd89de139c6534087805600cc09281170862213c4438061005603b42e4804d1a7a05746554033810e15ec2bc855b009a018408b8419006613bc64a40338056018422880b70066027c355876f0ed6163c05e8c0d183e17fc2558c1a822f05a403040878056018404380b700c2101c3b7858f0b1607440ed8765182212ac2568c2914ce106420d920481c700ac203876f033e067468e8117189d035e2008060809b00ac2c7858b00ea002c06b804d14da5654571404d813e013409d80d700ea003c00580610056163c071869d23c2048c0b180630a7a245c4a882eb05d20c049ee8447047610d4142812107a22dda071c09f009a04ec06b813101c615ec09e84c902c6018c83386cd241e0c02071d28f001635a42a881450efa473a06bc04d013e035c071813b8a16141409d40e381ae0134071800b013e14f40a593490306048c0a640638dbe018a0a6c163058601d400782e3029a11dc1e483f312c1060e03a800f20ce473c1f9877d029a15620a5c131013e1aac3b581d703a21d942c68c8d182e5644613928f1422234a071c0d7016e12ac02680610056114423481251a5a15ec32340d7816e12ac0058075009a0184015809f2586035caae91cf0eee165c2858ccb01c611442348d2c81c7162c0718c18827727d42a8412580c200ac22884671a51021e2288168809b02dc043814b024a060c02684810b1a4dd49b195a9182d01360c1814b010e04ec09880b7013e0b8c17482eb03161d6c978958f028a061c9b1804d2181051604f86ab0ed6163c0eb81d10eca163461a8ae1187205145f0418b8b1e162c31c8285170d061e043814b024a163c2c69375181d060e043814b024a02dc04f85050306061c2c7858b031612046088105a92e1ddc082418b8606149a0c3c4070ede163498d8c2306662fbc9b485970eea1e8c7968c252b22256c3b34183810e41320a5c087016e027c0a3c6150b2e17643a186830c81021e05b809f0a16573404384810956052c0a3874d0c2a531a0a5c02b00c211a405b81c109aa346c08b8d3a828f02dc043848100c210046914087813e142cae6808720ce04f2043c0b70a9a021c2c88351070905161bd88d2828306cc030413d80c2163c2c68c3507a2303a09dc2d7013d0496030802b08d2119c69f41178806018205bc14700c3027c66c85df0be24e5c0bc802b19b2027c2ef83d70a0e17c409d809f0bbe4e5c0308773084a1d62030c09f0bbe0f5c28384d3272e0ee46b885f100c20b2c181809f0a0e134c293805505ba045c09281b918a6329405b8c9880c3163409e8c731a7a32ac2078c7b1a420184695413d884a10346298c6500c2052a09dc2dd039504962c58ca11a0a32d41f38d26822f162c65d8ca71a120f9c69b41058eea0952080d37106cd03c61d38256818b120402f80c481c714d461540d78b1616345768333015629d2064c57d28f502de2c593f1081e21a464f884d00aa328422a84308057027c0158c7d030617c4642402b81ae02dc269809f0a02)))) (q (q (q (ReplayFast.packedGroup 6 0x218c1a2905b2182287420241b38a622e5a0a0c14101522dfa0d7c24904820882088d2ef022103060f480ab018106b61938603079a0ed43b688c28347002c0d981af0ab6068c54885630359068e0d981af0ade15940d18b42836706bc2b48a870ade2cda0d1c55b034614e40d6c1b30359068e0d7856f0a72068c2ad81b3a6c614cc05941af8ab647ca0d6ca89020a2a2a0d1cb43020a2cf20ced45324b9066e2b783b107024baa0ccc019136602ca0c7d0091db640347d4821b1fc103b627e80ec81bb002c06e41818b6a0602048c4610121060e3cb8182830f0e9429441818b4a24ea0abd4df1ca5044e9e486950875044608e8b808167044405991a5169102ce0058a8f00ea28f40f48b2d160a044c5a280b3022203049a18b1a82272cb4582800b151e02cc08893712a9628f458681e9094a4aec06787c70fb2202442a88b702ae2d2431a83830ade0a54a37862d03562a0423a85d302264e8a0abd1a50223055c5928187168a1e5c0c79249151e07ac0cc807d106e2cb4088855b030104460cc818f24922a3c088920d166a15ac1e8909524d64f1c3ae4199831e4924a854111830e066459a811106de055c5928187168a49245479253106e2cb42b581818e4206020ccd20d031f061c088c00b0221055e0c381571689061e0c3800b151d061e5828b25165a066459a856b26e2063c5a48a3d094a061c59884ab0009061e054837d0936061c8a98b4108522c6c2bd92548333063c9068b48831f4dc451e8b2d03da23c441b80a906fa15bc252814e830301d451e411196922a3c03a811082af128c5964111968a2c9451e8803165903ce2ae82af15d5026e021809b0ac2307a02dc7a725ee161c02d865b02e903be07793b125ee03ca077c1111442165400580431d42060400280e30a12141c2bc8175136630ac0ab8a6b17ea30cc0e680ef11d506060c08d7101e5060602781110d0e001407193970bbe26cc617849d182a166c8c594c50ef248f48da4111921e35c407180f3272e4bdc2d285df13660bcc17b807514d60dbc156806b092a56cc7508bf503da044441b882f0f9620948cd80fb061230540ea8bb10cd616fc154922104b209841aa8bde8223548c3c8920d186503ce07181790db2097c13f8b2c81c7244c382404f81c6176c1ed951900ea013c0bc40e3800a546421040c18c5e11b205fc0cf0f2e548c41790e9039e096a04dc56d0ace3062044cbf309522962012c97f004a02242474091937e38ac0178ec08113026c0f340598182304c24f8a688007000c0208ffd10a2483c5114003a5ee054403a93970bbe35c417b8003068203ca001d3970bbe35c417b85a701220224020800300b201d402084850432110c224807912c1016602c86ec812302242438a248113001420f8ffc80ef02fc222405980be0162024c03f009205e2025c16301fa14b2002c18f000a40bc9e2819a800b104c03b80891566012c77080771eb200d40448fed0baa1bd44d190270d560bcc15684f119c2111411193a30fda1fd43f980050226044489991bd114a208c09c859d0d6e0ca41f881eb257a168434782f9106620dc368881f01c63f1c185829904d9022603b8f590baa012c7708089046a111438c90270fe6229401a84f10d5640ac378819d0b3a3fe43948a550d3640b2044c1991b62043c400407791fa01dc0df8fac80ef012c7708077006e00bc80288f51cb901de0258ee1000e3fb437a82fb1fc60b347fc8181205201dc6e390271e92066a03bc04b1dc2001c7f686f500ee36c427891bd11721674394902d2a32104a03bc06b11f9012e03b804b03ca104a03bc8fd0097104c9ec84130112012c7ac902b0b9640b40d1902f0de206b47f1939311761fdc5e5855f21fa103472e8db1062e4b9c182900f021e3fe40488077200d06b681581a3205e1bc4816808900963d641678ff925ce1ca45048208834717c42094089941e05bc559404b8826134c0258089205213a4958902e811306bc81381a315663d646be80732b1216a4ab88539037a406c8168e5d08962f2c04481ac835f135c2f8902e834706640b78db082c305845b2419d841a1fcc4529393058a3f8a0cdc89520090666212902a831f40ac2128db0828302ac056809481c31d4c03a80030e7a1d3492481990336095c12f82272a320504061818f06260bd418c86e5061a0a8421b81d3136603841d68b80831f1d342d641418332050412b87530e8e1d340c782ee83371d1c39e874d0e02555a0ccc5830bba35c492480750e9a066417a80c329d63dec6fe82b324020b4c81a81210ff106662ee818f8c2208ca0c5c7a30845062661e817f0a35061e0f680d113024a02082c5790209060e3ca8791189102160178133010901862448060830313c4275872b06d505a62318e6282c30dc44ae40db81b6267a0a6c9f31466053200bc7c1237a067c235801680af065411840118f42486c33081610b5e169c2db801106ae1e8402b4161a6e2003c3d083b309b50576237957c829b28f452f832114ad052e27d92f6828f1bbc1cc4145846a08e400c414180ea003c2d285af0c9904f612f8d710afd03d639d874504f9010e0218ad70a6603d2021c0f52682010c56340f595ba037606e9341158d037609e80dd150a051c0a28ad3028203d20a2c13d00ea120c8ad413d81ba2a148ad849500ea28ac9c28ad300e2) (ReplayFast.packedGroup 6 0x5bc09b808300ba03da09bc03d00ea4cfc2f894b881ef1c140cc40a581a2194c3899262810f48345c6406f810e01940058ae700ea29c40a08c410312310c3c680a50daa0c9409b8c3b02b603dc5fe8381257a20cc41b819b103e22fc3ef930d171e02a409d9323035601bc0d780b50df104de0a08c410312310c3c6800b15ce01d453880f717fa066c1c092bd106e1f7c09b93f703560754098926900d64db207bc00b15ce01d453887ab268649948d8931b17c600ac1b7855b02fa02a407b40a5979a0624621807514e2002c5738157171e02a40c6800b15ce02945f1817d0312310c1bd807514e207a40d487d7104a4d6c15694290eee059a0abcbcd06620504620818918861e340058ae700ea29c45fe8381257a20dc3ef819b02ae4fdc0d581d5026249a4035817082af002c573807502ad066e005818d15cd06260a091a517fa31040c4800b15ce021c032832703b220dc3e5807514e201c44fe8010831312545104141810e019403a8a7100e24d8c8ad855b092a05b4621801100162b9c03a8a71015627f43e387c90fb220d40a0416d868a56f20a0c07514e2002c57381e92b9e4af45f1934317f9021e0a087a300162b9c03a8a71005602a49b1915b0ab612540438bfd268605b45f1817d01ed021e0a0915b092a4d8c2ad83430056002c573807514e2021c3c895bd188504ee03a8a7117fa1f9441b87cb00162b9c0f488dd03aa04ea0a0c14125422ff20a0c18900162b9c0a0818d8ade00420a0c18900ea29c401587e5106e002c5738383015205040a74189988200ac62191a517fa1e548f9800b15ce01d4538855b0af6062209dc13b002106061a188ca82db0e0c8d28c4282cf499407bc07514e207a40d487dd0f9203dc038928d00c9055e09b8a7082831294008413b8156066a09bc0ab002104be30b827928f255f207cc5b10452060206ec30f037502b603a80ad0275032e02f8416815b12540278412802302b460d801117da1e5c03a8a630952032c60e86010016010c5bc808706f2156c8f98c1e819702b460d807514c612a40088bed0f2e4d8c06e855b010e2de2008c7ab251a0042056c0110d4e2fb406580f9183e1e4400886a70016456c24a80ac81f3032c14f8010819700443538bed183a1e5400580cb015b010c5f69371015a298a065d3710196298a056cb7912f6034405640cb893e02b69c28c0c80232ca4008807100ea298a008c0ad165201d48ad86d701ba298c5f681e90022306c2588605118e1e5c050930f042e0f1c19c951e802302b436b8bed00ea298c5948011096a0284606818d06722f22056cb29183a03e49b88a630196001403884ab181a03448298bed015a19f207cc0f901971254065859a81f3032c07c933d17d903e603a8a630016010c0f48c1d18361e4c4c58b29015a0f3463b8655181a0284987821700e20f1a065c7a70f56032c3ce8c1e8197306c5f680ad00ea298c4c58c1d0f2a07b41da883511562ca42548795000a06b433485910e4e40da04bc0972a324e5c343936b25261694ad1858100320d040b6937125ee059c0979397241e17cc0914097812e023432e87a70b2e4f348e482630879025e03a8096809b01d402640c38faa13bc09c406581862ce403285311665030e06186df068a012a061c0b300ca14d4599406581f2002c9068a8d00ca2c8c03a8a3b03d2191c19580cb207101960cb8075147600ac09b806501660504a508b470f1a2cac06186470656068c4c68eb50af22cfa0a0cb3300ca14d40594065867e065c5a3802b0706019403a8a3b026e4d8ca10916906563992032c075147604dc03240cb8b0615e45958b47167e0e0406588eb08ae4cd207cc1a31655032e0ce92bc815b2ca41938c1c80cf019c058943c80cf002c15d80750fe206d405580cb015a07a40a080a1019e03e43e2885b0186019c97b8157270a2fe20abc61b07c21fe20a0c7a700160aec03a87f1036a02ac06580ad17fe552490d866100ea0c7c06181570ff20f7c20440cb80ea1fc425281b4815b069418f80ad00d6144a056c909001601d406180750fe2002c15d80a901ee1f1441294b70f2207fc3ca8761036a35341be80a925ee02b45f2838d1ca902b61be80a9050605f41ac80a104c20cb43fc4067836a019c03a87f1015a2422033c31f08764f6c03340b1828201d43f8890900160aec0da92ed106a22ac4188809106e21643e5837d01524d743cb8633094e02c478f92a7245e27f433c864f019610742af915908e1050603a87f1095224240a08633036905065ff860100ea1fc4484800b057602a418f8679115e1f2c07b806b21822fea05fc0cf03d24af41c08837017e1f2c983413b86220012093cd1506b9040e0f381270c2503ce368868c81cb1c1405940af987e03ca015c1b7005606cc5c7402b815e00ac5b8920d1742002c04a8075148e12542ca81410af20722057c075148e48345d081b9173e1e34005802b02062dc4a918837012a2dfc2b78720805701d4523800b012a07a49068ba1036e2e5c8cb9437092a2dfc0a08b9d02fe054409d8b5d073e056c057802b171203945a941b980ea291c0058095241a2e849b18579173a050447586d716e106de03a8a47001602540db8b8f241a04145d08b9d03722dc40a088ea837306dc5c7816302a20d1c09d917b00322c0a0dbc535173e4d8c8ad955d0f46)) (q (ReplayFast.packedGroup 6 0xf8c0fa80d100962c7c038800b0086081c8cd87c510b611fc3b8817f00f6147406b40bb83ea002c021808902da058a025c03117de012c052c53317e902265fa80310bf1012e3d1803100164d8c1a681670d16044c02181f516d619b405487f8806300c40258089066e232a044c04b00621bac0fa8bf5215e0464a0e8063042e55345d49385019e20345f9404b80621bac025406383ea02249c294d08063002c018806317e60cd401b40638cde0224031920d0022018c0b6847a80c702943d1806301761b7ca4d8030817716242cb40a597ea02945f88105017502965e286d50cde1c0c5fb80a5175219541cf870d0c02039a05dc535002102960b8803101762fcc0fa8089001606045fa87930c0202945f580e9017905c605d819b02e20bf4002419b801610a4074913b092a02f20b1cbf713ca2daa05ec031051a02f406f9486817b0a340bd8043006207d44ad8341056e43045b5813100d60dd205dc7a7033500c60d48163271a06a401881ab17ea0414906800b0456134c58f8bc5063e02b4003815126da45ec30380bb209a06142ca9375220a120408781b106c902ee58f803103562fd49b6806b0c0e48345fb878d0daa002c0218207020a08ac5f8851703ea02f4971859b01121ddc05d91ce817b2c7c01881ab17ea4db40358607241a2fdc3c686d50016010c103810504562fc428b81f5092a02ec121938517e6535c2eb40bb8e1a05fc269839f096613f427d94cb01fe21ec43e8881105a21243fd87c90fc202f4126824b2336551c2f591d31396087405d84268357557436f867a835300440d4834508f600420d4c8cb08f506961a28704834713bc123419d815a3a92018c00b0061038605680e0809301246ac419b8092486a0ccc049054d063e0249292802f00bc00b4059831e01620c9c0ad1d4103c612b800304b902e629980b881bb4924336407580ea03c2007c00f01b9014e0078052811301d4044418f80ea125a081c00f020500960078024831b01d422d40b7801e02da01cc0750071048603a812081bf003c06f405980ea01620c4c00f0775061603a82d482fb003c4b3417180ea27720b0c00f143d0576007897e829b01d40a6401d801e00720adc00f12c1054e00786da8293003c4a0414780ea28c209ec075146d04d603a8a4881ef01d451f40e580ea292a06ac07514b502e603a8a4e813b01d4528408d80ea2972045c07514bd00fe03a8a42801f01d4007403b8c66004201bc0490119000e003803f037e000c1ea80f6800700ec01b8007000646cc01f8075001e01e4109800b00b6013404595bd013a2d9c4d986cb0a6a058204ec00700ea003c01f803b006e000c03c8213001604a4072805b009a022c304860f291e0af4029827301aa1702045c007236604a404580b9026a474404e8704826b036c29982b712d6241c37b88f681cb0794a5c4037800e06fc16682e700760794a1d94e9031e039401b84191dcd039620c8ee71f6640f417d8fe480770b9417581bf003205bc01d89b301c900ee0a4816f236601e40018705136601d40b5803b05a610d406d920316cd000e0018674825f1a5412b412d80ea50d207ec04926d503c6007816b01e103e67aa840d1ebd03c601e815280b74b8c02487a701e2016c90d8d710d0a095c8269097279a05d2078c7a700920a2434240dd80fe01e41db40ab8092191a025c331009502761dd802080d315ec1c68192809301a4a8c8049297101a602480ad027a056a030c37301561fe2024d37100c202b4083804901e24cfa024c049015a4dc40308107267e00f4791911b2792330c1ef82f680c302b4034831b0cbe018420586eb013a1cfc0b840618d2a018204ec0ad00d20c6c0249371001e03e48a7884b0d5202742e0861502b9027605682b9229e4dc400785dd0bb25374237805305ee10dcabe406980924dc400780dd0bee01a434a954d27b61a3432f80e90c2e08540dd957d013a185c00780ad1b2219246a285dd0dc9037605680dd04ba16bc7c040dd80c202b412e8f2304ae4dc42ee800f0ffa0374341836920990376056825726e2003c12e8f2300be4cbc1cb83a680c302b406e825c809301240568107021e0184209404980c2012407e8695028e37048e740fd82fa012603080fd1e46017c9b8800f015a17746fe932f1b820e5c0248cc3022503f603080ad11fa097a030c0ad00c203f4096869504b904b634193c91eda032a07ec06102b603769c2886c80c303f4341868100c20ef406e40498092473a030c0ad26e2003c37386eb025a06ec30b80610d1a0972030c6e726e2003c371812d0376185c05689030dd625b4290877d00be0184346825704221a9c197839881fb056c05683c301e3058c1b0404980921484341830f01fa02b407840498a4203f4661804881fb02b41de8f230875012605685210a4603f49b8800f015a05f4172932f08761a9c03c8049025256cc0c293dd026a04bc473417d815a095a0a3c52126e2003c05685f700d2553432f83bd02e24ab4237957d065e28d412f8267028d05c634180dc81c70d1407140778baa01da0b3c3450e0a17c428385df07ba05e20adc0ad020d055ea498678815f0004a2a409b815e026a0aac25f01650506300811082030504080881c8283207422c8155028212044e6414189621a0c2cb413b807a05bc03a800f086e12141db4137807a) (ReplayFast.packedGroup 6 0x16c01d8079004e1bd49a6800b07320b6c162834f0f6202d40374027809e00144ce8363009211e4276805b0b9a00ec03c802707a6211442088a5272601bc30f82cf07321ec40cb80c2800b0124023805b009e4d3c024847900f20b6c16287b1137201bc62f8115000a22e401787d28077012402780791432016c906803b001e26e203cc049009e168c056800f05ed012602780790b46074c2ec804880f30b741748079009e04a4ad9844100b60adc1c8934f0dee01ec040824500fa0062040c013016501f685980f880f7013c12b869502460a3c07c4079815a064c3a781991abe0b4400582e9073204a41b6406f9e9a0a3c728403b807601ba009c34500b2038c3d191d11196032ca5c40098012004c03c814880ef18bc02d403380660502037c03300dd0196019806480eb00cc088402b806600aa039c033030501a6019811c80c700cc085405f80660caa02ac0330f7d01460198108804f00cc977402180660bf2006c00d0e9a1d442bd863922160142006d249085a1d443a686c100aa16bc8f780210bd20032010c0270e7600841a940558bc21d140ac82c723ce1d343a892490cda17a4028c6c1001b160c0064027804e013e003800300b1009e3a2873b12be056416387510e9a03d4a0691e70d96442c360800d80660bf42398086800b398c056805b0b8a045c7338a2709e20afc0f28e25006a001414e8e50800b045c15f81e51c4a000473384f1015a016c002801903de0b1472a400584a608e2000c001009e016a000c051004e01340028001001a35c4712400d809a289c73384251a9a05140a5800d00ee397a002c04d00021094231800508ae009c026800100aa018c0a580731b5d015602f8463000a115c028802700d201d4a08800d1b5e01546d6400da72e4f3400640759b724064062902480d30134206800080c7407402a840d2021017e231800508ae0144023804d0002001c2068f5700aa3d52028c5df277a009a000c0d300be00040f2805080bf009c069820500a3103c6da40019cc63d7c0b4800500722f2c3f68865004e034c00080732062011c81e805109ae3b9c87282c91fc9009e02680271cc2117c00284531cb6015409140278c46017a00bc047000e3d7c00b804d1cc640f402380ad00b602048ae80630fe62294047903100e60b2481b80271fc9005e0268047015a016c9a78f5f1cc640f477394110cae13c403190310fea005c039903680c70004477902080c340f43948ffc808f00cc4d98705008e546402d804107b248340884047808e080438289b300e9011e6b8804711e60012023c03300c635c47a78f630de61c1403a951900b6011c7ae92f70b060442023c0631ae23d3c7b186f30e0a01d40348f5b00c2011c75e407584fe0552030c4d71e9e1bcc9ec805b028a1e1c059840d01e238947aa83c508d601847ab40698066018c6b887051e9e3d8c379806927b2140c02d93cd1eba13a4393806f188a1d748fc879f059e0a942bb80b080d3018c6b88f631d7a011c7ae814b02f1011e7a780691c4a35fc023805b01de114c0968f5680d313c4379819f027246f445c859d084a1c9c6c0951900b5018e6b88f5e80c3182c29d8269109e221cab4405f80b611ac231901f206e001402a840d2025016e031806100b636dc01e845d201601a480b805f021e05bc0b580f1025e55340a8814302fa0f740ae84350b52040c0c34069881a40ea031c05b000636da030c02525f1016e212903a804b11940018f6120763ba40128ff110561fcc41187f5237a051401a86f71b8e10341949033202e0be41f6810f01e603c2012c1452076038c02d903f0de2009202dc14500063d8406c939507da134c09f9032806f09bc1cc4033806e1e9ca7580fd031e09f432f8097006501660078178806700cc01b810680af033407d404b806204f458480cf0cfa046c059816d165d00de9c2804b008200dc32e85b2809700cc041805d078603f426f92e300b612ac0254033806e19749c285b3270a35c404b80328097025c2d9403380b6097a012c3410165003e007890f29d5003e0b7803d00b6003c14580c702ba0bf402c8004801f04dc02b804b004a165c2cd93cd02de016c17e81e1000600cc005800f086e064404c922102a216241f280e10e7a1a5a02bc16f1d41012e0128597279a07840b78003006600f40058151009601740ad8075031216244ad95bd0cea1d4c3a89119013d012e0128597279a05bc0018257007a03aa012c11f03c205bc0b58033007a002c3bb87790f561e8c02580250b22015c24984370276014c02e926f121e018411e89cc80c30404030814c80af054401e805f02b605ac08f877902de012c01283c301be12042c887ab0f3a1ddc3c581e102f600cc098800b2796026c02b88d9008600c44ad820727a601f202bccc31b22044c081852a804b058402f802480971e7401e805b00160bf40c293cd02a216240ad805f07fd00c60188069009615e40fd404b8112456c24a833903ea05b43d180690ab6018c0058043040e012c58f803117e20fa403d8beb270a2fcc38194d717521d7c31c89eb032a015c391837680d300c45f793630149018e03180690126002c1158bf100f62fac9c280bb17e5024e018816d241a2fea034c0310126483403440938126002c02181f516d602ac33680a903623992049c031012607ea03dc03117de))) (q (q (ReplayFast.packedGroup 5 0x12e2998aae804f004c0248151002200ec1a082b70172004c0248151002200ec1a082b7004e200c2998bae8027002c00940498a6a0282009c00d0026009c04e8ab11786200c5d8404380860014006802b16aa03dc005809501822d3a021c0051695008e0028b4c802308d49a0800b000a00ac01d804b001a007c0f684a90c0a008c4c18bb3130e010c95e83811066055c3fd8011014225bc01d804b00e2007c0248bb080970394011c001007608bca5c40118c0a12a403881ed0f2e4af41c0862b0c4a15b441b8831189e053c3ef87cb116e1da432880a3014e004407d873103aa1ab401181a68093006410b8030807700ec0058a7c8077012400f8193001a2c3c01d80648093051c032800d161e200c584403b80ee2c2201cd00908d2398a018c3272b6100be02f805a8053129c4fe402382661f9a00fc0230052007c03880d5005e14d4045402f8052038c1e5401f805201ac00f8029004601c4035808b001e4db4299808c8053004c0178029079e000c02a8023006200e4209402f80aa36d2014c023000600a43d180e3067200bc0b791d122c204aa017c3390f46000c011834501c647440958129050d00a6011814500aa4022011c00515f5006e00680aa802b01d4301805e802301b402b400d801e00143ce8a21241a47cc0248015004615ec076801101ba00340569597015e1e74510920d23e6012400a80230af603b400880dd001a1b0405695970036018a008c2cb0c121afc364873b092a4f1c00881e103be0c7c8d28341066205cc8b0806b25e600a4176804a8047005490693c7241a008c9248049002a004402180dd05ba01a40d18ed88047012400a91f31442037400680ad07ca00bc00a401b8f6e013c7944015809202b49248a21241a47cc2bd801b004600ec0d085ef299e00540338069a34a256a033c001003500ee3928393071a00ec1d486cf000a06340008005005602b418f803116fa2d8c00b805b073653843cb87110ce2032201dd2f726da05cc0af803b0879008e00d920d0002004200dd4e90092001c05680ff241a492439280110036013416280910242394470a805b0f020ac200dd20d23e600440248331234a0d14056857b0f3a49242f787570502049438a801b2802110c13b80af00461bc48f24049944247cc906879d0f3e012403480c712fa05e415b8003033a0bdca77810d2b7a0e34170801100ce1d240ac908680d34bdc9d882a4809f138c4f14049a3e628840068021016e03d416081748077121c1fe402fa41a4f1a013c02b000b0134024803b0156069401d805b00d2013c002804908f2016c37a833d269900160278005133a0d8c024847909da) (ReplayFast.packedGroup 4 0xd2a009c0050056016c0098016803f001402d85d1001e0134016820f0fea46f416e82db002e00040078201052609ec00d84f1022a4eea00dc00f02ed005e00d805b001a017a009c2e3000a0004007820104f60a4c34982db120a004c394804d002e00b43018a00802f018400b400180020b5c165801e8003004c023802100360014009800f040202b4000805b15fa2414149800d0e71008600782c5059e05e200fc00f02f1006e100800f28ad006600782010549004ea75800f801e00640358013063e0d0419e8065000a007c005870b031a0254a7088370f9600a457e4013802601040b280468027003400c820103e202ac0268d6f012245bc3f6800b056e006c0028025005602540098033007204bc7318ee7202a26145bd803f12ca0fac042401b856e002c8ad936322e6179406381270042232c3d1800d0b12474438380cb063a054a00cc01900ba08d4041803d004e490c00c805d004e002c9a0806b046a003410b801f031601cc11a801f000a0634011801a804f08d49a08005005605bc18f801f00d60cc41a2800b012a011441987fb103e00640158235042e45ec0188b9926aa2d7a011c23500a1006e4b183c68027006c0174011802200ec0098043070e0cea009c0230026012400680110076002c1a08151056e012c01385331781)) (q (ReplayFast.packedGroup 3 0x600480050056003400180ad000e016c0008015068a000e0048005020e000c00080510012041c001800101c6006a004c34100b2001400580950682031c006802b000601fc029801700021bdc004813516e62e8c06d84a92a4202fc00c8b8b0046003c008801280130d0400480f105360094a178023003e004c010801c8037106400d4011806e0042012c297071d008e1ab8010804309c4008400180023d7a00fc2250021006e0008f52803300047a8401780023d3a009d1270021003e33580108003000400780ad00b1000600c801f002e004c026800500b6174400d8035041e1fd48de8001001e080413d890503ee) (ReplayFast.packedGroup 0 0x60cf400040039d42))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28021 : (runProg 6 (evenMask 217) (s28021,get4 s28021 0) p28021).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [30] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h44 h76 h86 h88 h90 h100 h102 h108 h112 h116
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u79 (R u76 Z791 76) 79) 112)
  have u26 := (R u90 Z1288 90)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s28021 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3522,(R (R Z7522 u24 24) u88 88),(R u1 Z5 1)⟩,⟨Z864,Z4648,Z864,Z864⟩,⟨(R u44 (R u36 Z1820 36) 44),Z5737,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u36 Z2664 36),Z6868,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u76 Z184 76),Z3741,Z7650,(R u76 Z184 76)⟩,⟨Z1082,Z5061,Z1082,Z1082⟩,⟨Z2004,(R (R Z6046 u24 24) u88 88),Z2004,Z2004⟩,⟨Z2888,Z6988,Z2888,Z2888⟩⟩,⟨⟨Z383,Z4006,Z7839,Z383⟩,⟨Z1355,(R Z5202 u86 86),Z1355,Z1355⟩,⟨Z2170,Z6479,Z2170,Z2170⟩,⟨(R Z3119 u116 116),Z7119,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u15 Z634 15),Z4328,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1516,(R (R Z5388 u86 86) u102 102),Z1516,Z1516⟩,⟨Z2384,(R (R Z6750 u24 24) u88 88),Z2384,Z2384⟩,⟨(R u127 Z3256 127),Z7255,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3582,(R (R (R Z7543 u24 24) u88 88) u116 116),(R u65 Z31 65)⟩,⟨Z941,Z4724,Z941,Z941⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z5802 u102 102),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u113 Z2745 113),Z6900,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z247,Z3816,Z7706,Z247⟩,⟨Z1168,(R Z5082 u86 86),Z1168,Z1168⟩,⟨Z2040,Z6139,Z2040,Z2040⟩,⟨(R u113 Z2952 113),Z7012,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4132,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1399,Z5261,Z1399,Z1399⟩,⟨Z2229,(R Z6591 u116 116),Z2229,Z2229⟩,⟨(R u127 Z3166 127),(R Z7155 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z690,(R Z4434 u102 102),Z690,Z690⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5416 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2518 49),Z6791,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3295 127),Z7305,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3637,Z7578,(R u65 Z65 65)⟩,⟨Z980,(R Z4788 u86 86),Z980,Z980⟩,⟨(R Z1920 u102 102),Z5850,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2800 u102 102),Z6934,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3861,Z7752,(R (R Z296 u86 86) u102 102)⟩,⟨Z1280,Z5135,Z1280,Z1280⟩,⟨Z2108,Z6235,Z2108,Z2108⟩,⟨(R u90 Z3004 90),Z7043,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u76 Z486 76),Z4184,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u90 (R u76 Z1434 76) 90),Z5305,(R u90 (R u76 Z1434 76) 90),(R u90 (R u76 Z1434 76) 90)⟩,⟨Z2318,(R Z6703 u116 116),Z2318,Z2318⟩,⟨Z3213,(R (R Z7188 u24 24) u88 88),Z3213,Z3213⟩⟩,⟨⟨Z717,Z4510,Z717,Z717⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5498,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2540 113),Z6812,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3378,(R (R Z7398 u24 24) u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3686,Z7611,(R u65 Z126 65)⟩,⟨Z1023,(R Z4868 u102 102),Z1023,Z1023⟩,⟨Z1939,Z5986,Z1939,Z1939⟩,⟨(R u127 Z2841 127),(R (R Z6955 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3886,(R Z7791 u116 116),(R u79 Z340 79)⟩,⟨(R u90 Z1329 90),Z5166,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2144,(R (R Z6373 u24 24) u88 88),Z2144,Z2144⟩,⟨(R u127 Z3051 127),(R (R Z7088 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4272 u86 86),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1490,(R Z5352 u86 86),Z1490,Z1490⟩,⟨Z2355,Z6731,Z2355,Z2355⟩,⟨(R u63 Z3232 63),(R (R Z7213 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4596 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1765,Z5681,Z1765,Z1765⟩,⟨(R u113 Z2576 113),Z6840,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3458,(R (R Z7491 u24 24) u88 88),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3528,(R (R (R Z7528 u24 24) u88 88) u116 116),(R u65 Z19 65)⟩,⟨(R Z886 u26 26),Z4668,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u36 Z1824 36),Z5751,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2700,Z6879,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z201 1),Z3747,Z7669,(R u1 Z201 1)⟩,⟨Z1086,Z5067,Z1086,Z1086⟩,⟨Z2010,Z6066,Z2010,Z2010⟩,⟨(R Z2909 u88 88),Z6994,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4018,(R Z7852 u116 116),(R (R Z403 u80 80) u88 88)⟩,⟨Z1366,(R Z5213 u102 102),Z1366,Z1366⟩,⟨Z2180,Z6519,Z2180,Z2180⟩,⟨(R (R Z3123 u108 108) u116 116),Z7131,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4336 u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1530,(R Z5394 u86 86),Z1530,Z1530⟩,⟨(R Z2399 u102 102),Z6756,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7266,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3595,(R (R Z7548 u24 24) u88 88),(R u1 Z36 1)⟩,⟨Z952,(R Z4752 u86 86),Z952,Z952⟩,⟨Z1871,(R Z5808 u102 102),Z1871,Z1871⟩,⟨Z2762,Z6906,Z2762,Z2762⟩⟩,⟨⟨Z261,Z3827,Z7722,Z261⟩,⟨(R Z1180 u88 88),(R Z5087 u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u36 Z2049 36),(R Z6158 u116 116),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u113 Z2958 113),(R Z7019 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4148,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1418 u12 12) u26 26),(R Z5278 u102 102),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R (R Z2237 u108 108) u111 111),Z6615,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3195,Z7161,Z3195,Z3195⟩⟩,⟨⟨Z695,Z4458,Z695,Z695⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5455 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2527 113),(R (R Z6795 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3299 127),(R (R Z7310 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3654,Z7591,(R u65 Z69 65)⟩,⟨Z990,(R Z4797 u86 86),Z990,Z990⟩,⟨Z1927,Z5872,Z1927,Z1927⟩,⟨(R (R Z2804 u86 86) u102 102),Z6939,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z300,Z3873,(R Z7763 u116 116),Z300⟩,⟨(R u90 Z1317 90),Z5141,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2121,Z6303,Z2121,Z2121⟩,⟨(R u90 Z3009 90),(R (R Z7054 u24 24) u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z4202,(R u90 (R u76 Z497 76) 90),(R u90 (R u76 Z497 76) 90)⟩,⟨Z1438,Z5312,Z1438,Z1438⟩,⟨Z2328,Z6714,Z2328,Z2328⟩,⟨Z3218,Z7195,Z3218,Z3218⟩⟩,⟨⟨(R Z721 u80 80),Z4524,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5618 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2544 49),Z6817,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3395,(R (R (R Z7408 u24 24) u88 88) u116 116),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3701,Z7617,(R u65 Z130 65)⟩,⟨Z1046,(R Z4873 u102 102),Z1046,Z1046⟩,⟨Z1943,Z6003,Z1943,Z1943⟩,⟨(R u127 Z2850 127),Z6960,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3927,Z7801,(R u79 Z346 79)⟩,⟨(R u90 Z1333 90),Z5176,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u44 Z2148 44),(R (R Z6379 u24 24) u88 88),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3062 127),(R (R Z7093 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4286 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1496,(R Z5362 u86 86),Z1496,Z1496⟩,⟨Z2365,Z6736,Z2365,Z2365⟩,⟨(R u63 Z3238 63),Z7220,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4604 u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1773 36),Z5707,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u49 Z2597 49),(R Z6845 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3465,(R (R Z7501 u24 24) u88 88),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3540,(R (R Z7533 u24 24) u88 88),(R u65 Z23 65)⟩,⟨(R u90 Z904 90),Z4684,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u36 Z1828 36),(R Z5791 u102 102),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2727 113),Z6883,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3765,Z7689,(R u65 Z226 65)⟩,⟨Z1096,Z5072,Z1096,Z1096⟩,⟨(R Z2028 u111 111),Z6103,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u49 Z2920 49),Z6999,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4028,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1376,(R Z5238 u102 102),Z1376,Z1376⟩,⟨(R Z2185 u108 108),Z6547,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u63 Z3140 63),Z7136,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4348,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 Z1538 90),(R Z5401 u86 86),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u112 Z2494 112),Z6763,(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨(R u63 Z3268 63),(R Z7287 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3615,(R (R (R Z7554 u24 24) u88 88) u116 116),(R u1 Z41 1)⟩,⟨Z967,Z4769,Z967,Z967⟩,⟨Z1893,(R Z5815 u102 102),Z1893,Z1893⟩,⟨Z2768,(R Z6914 u116 116),Z2768,Z2768⟩⟩,⟨⟨Z265,Z3832,Z7739,Z265⟩,⟨Z1248,Z5100,Z1248,Z1248⟩,⟨(R (R Z2079 u100 100) u102 102),Z6195,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2986,Z7026,Z2986,Z2986⟩⟩,⟨⟨Z459,Z4160,Z459,Z459⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5290,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6639,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨Z3200,Z7169,Z3200,Z3200⟩⟩,⟨⟨Z703,(R Z4478 u102 102),Z703,Z703⟩,⟨Z1629,(R Z5479 u102 102),Z1629,Z1629⟩,⟨(R u113 Z2531 113),(R (R Z6799 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3324,(R (R Z7316 u24 24) u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z88,Z3668,Z7599,Z88⟩,⟨Z999,Z4811,Z999,Z999⟩,⟨Z1931,Z5958,Z1931,Z1931⟩,⟨(R u63 Z2811 63),(R (R Z6946 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3878,(R Z7767 u116 116),(R u15 Z309 15)⟩,⟨(R u90 Z1321 90),Z5147,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2135,(R (R Z6354 u24 24) u88 88),Z2135,Z2135⟩,⟨(R u63 Z3023 63),Z7072,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u90 (R u76 Z501 76) 90),Z4226,(R u90 (R u76 Z501 76) 90),(R u90 (R u76 Z501 76) 90)⟩,⟨Z1452,(R Z5320 u86 86),Z1452,Z1452⟩,⟨(R Z2342 u111 111),Z6721,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3222,(R (R Z7204 u24 24) u88 88),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z730 15),Z4536,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u36 Z1723 36),Z5637,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u49 Z2548 49),Z6831,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3417,Z7432,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3719,Z7629,(R u36 Z160 36)⟩,⟨Z1065,Z4886,Z1065,Z1065⟩,⟨Z1947,(R Z6018 u116 116),Z1947,Z1947⟩,⟨Z2860,Z6974,Z2860,Z2860⟩⟩,⟨⟨Z366,Z3971,Z7813,Z366⟩,⟨(R u90 Z1337 90),Z5182,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u44 Z2152 44),(R (R Z6394 u24 24) u88 88),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u44 Z3085 44),Z7099,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z4294 u86 86),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1502,(R Z5370 u86 86),Z1502,Z1502⟩,⟨(R Z2369 u48 48),Z6740,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u63 Z3245 63),Z7236,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4618 u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1808,(R Z5720 u102 102),Z1808,Z1808⟩,⟨(R u113 Z2633 113),Z6849,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3491,(R (R Z7510 u24 24) u88 88),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3559,(R (R Z7538 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z922,Z4700,Z922,Z922⟩,⟨(R u44 (R u36 Z1832 36) 44),(R Z5797 u102 102),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u113 Z2738 113),Z6891,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3774,Z7695,(R u65 Z237 65)⟩,⟨Z1141,(R Z5077 u86 86),Z1141,Z1141⟩,⟨Z2033,Z6119,Z2033,Z2033⟩,⟨(R u113 Z2940 113),(R Z7006 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z424 1),Z4046,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1390,(R Z5249 u102 102),Z1390,Z1390⟩,⟨(R u44 Z2191 44),Z6571,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3154 127),(R Z7149 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z676,Z4366,Z676,Z676⟩,⟨(R Z1550 u86 86),(R Z5406 u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u112 (R (R Z2504 u80 80) u111 111) 112),Z6782,(R u112 (R (R Z2504 u80 80) u111 111) 112),(R u112 (R (R Z2504 u80 80) u111 111) 112)⟩,⟨(R u127 Z3291 127),(R (R Z7293 u24 24) u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3619,(R (R Z7562 u24 24) u88 88),(R u1 Z45 1)⟩,⟨Z973,Z4777,Z973,Z973⟩,⟨Z1911,Z5827,Z1911,Z1911⟩,⟨Z2776,(R (R Z6918 u24 24) u88 88),Z2776,Z2776⟩⟩,⟨⟨Z275,Z3848,(R Z7745 u116 116),Z275⟩,⟨(R u90 Z1264 90),Z5125,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2090,Z6211,Z2090,Z2090⟩,⟨(R Z2990 u26 26),(R Z7035 u116 116),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z4172,(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨(R u76 Z1430 76),Z5300,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2295,(R Z6662 u116 116),Z2295,Z2295⟩,⟨Z3208,Z7173,Z3208,Z3208⟩⟩,⟨⟨Z707,Z4492,Z707,Z707⟩,⟨(R (R Z1656 u80 80) u88 88),Z5489,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2535 113),(R (R Z6805 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3342,Z7333,Z3342,Z3342⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3677,Z7605,(R u65 Z115 65)⟩,⟨(R (R Z1019 u88 88) u116 116),(R Z4850 u102 102),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z1935,Z5970,Z1935,Z1935⟩,⟨(R u63 Z2826 63),(R (R Z6950 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3882,Z7774,(R u79 Z328 79)⟩,⟨(R u90 Z1325 90),(R Z5160 u102 102),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u44 Z2140 44),(R (R Z6363 u24 24) u88 88),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u63 Z3037 63),(R (R Z7084 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4254 u86 86),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1471,(R (R Z5343 u86 86) u102 102),Z1471,Z1471⟩,⟨(R Z2347 u111 111),Z6727,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3226,(R (R Z7208 u24 24) u88 88),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z735 15),Z4552,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5661,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2572 113),(R Z6836 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3452,(R Z7471 u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3735,Z7645,(R u76 Z175 76)⟩,⟨(R Z1072 u86 86),Z4893,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1978,Z6026,Z1978,Z1978⟩,⟨(R Z2882 u24 24),Z6982,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R Z377 u24 24),(R Z3986 u86 86),(R Z7827 u116 116),(R Z377 u24 24)⟩,⟨Z1341,(R Z5196 u86 86),Z1341,Z1341⟩,⟨Z2156,Z6414,Z2156,Z2156⟩,⟨Z3093,Z7108,Z3093,Z3093⟩⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u108 108),(R Z4310 u86 86),(R (R (R u76 Z617 76) u80 80) u108 108),(R (R (R u76 Z617 76) u80 80) u108 108)⟩,⟨Z1509,(R (R Z5383 u86 86) u102 102),Z1509,Z1509⟩,⟨(R u112 Z2375 112),Z6746,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u127 Z3250 127),Z7246,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4630,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1814 u100 100),Z5725,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2645 u116 116),Z6859,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3505,(R (R Z7515 u24 24) u88 88),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3524,(R (R Z7523 u24 24) u88 88),(R u1 Z6 1)⟩,⟨Z876,Z4652,Z876,Z876⟩,⟨(R u36 Z1821 36),Z5741,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2665,(R Z6871 u116 116),Z2665,Z2665⟩⟩,⟨⟨(R Z190 u100 100),Z3742,(R Z7657 u116 116),(R Z190 u100 100)⟩,⟨Z1083,Z5062,Z1083,Z1083⟩,⟨Z2006,(R (R Z6047 u24 24) u88 88),Z2006,Z2006⟩,⟨Z2899,Z6990,Z2899,Z2899⟩⟩,⟨⟨Z386,Z4008,(R Z7841 u116 116),Z386⟩,⟨Z1356,(R Z5205 u86 86),Z1356,Z1356⟩,⟨Z2171,Z6495,Z2171,Z2171⟩,⟨(R Z3120 u108 108),Z7122,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4333 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1520,(R (R Z5389 u86 86) u102 102),Z1520,Z1520⟩,⟨(R u112 Z2386 112),Z6751,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u127 Z3257 127),Z7256,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3585,(R (R Z7544 u24 24) u88 88),(R u65 Z32 65)⟩,⟨Z948,Z4726,Z948,Z948⟩,⟨(R u36 Z1837 36),(R Z5804 u102 102),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2753,Z6902,Z2753,Z2753⟩⟩,⟨⟨Z249,Z3817,Z7710,Z249⟩,⟨(R Z1176 u88 88),(R Z5083 u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u36 Z2042 36),Z6143,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u113 Z2953 113),(R Z7013 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4138,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1401,Z5265,Z1401,Z1401⟩,⟨Z2230,Z6595,Z2230,Z2230⟩,⟨Z3175,Z7157,Z3175,Z3175⟩⟩,⟨⟨Z691,(R Z4436 u102 102),Z691,Z691⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5417 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2524 49),Z6792,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R (R Z7307 u24 24) u88 88),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3639,Z7582,(R u65 Z66 65)⟩,⟨Z984,(R (R Z4790 u86 86) u102 102),Z984,Z984⟩,⟨(R Z1922 u102 102),Z5851,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2801 u86 86),Z6935,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3864,Z7755,(R (R Z297 u86 86) u102 102)⟩,⟨Z1287,Z5136,Z1287,Z1287⟩,⟨Z2110,(R (R Z6238 u24 24) u88 88),Z2110,Z2110⟩,⟨Z3005,Z7047,Z3005,Z3005⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z4186,(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,⟨(R u90 Z1435 90),Z5306,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2319,(R Z6706 u116 116),Z2319,Z2319⟩,⟨Z3214,Z7189,Z3214,Z3214⟩⟩,⟨⟨(R Z718 u80 80),(R Z4518 u102 102),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5508,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2541,Z6814,Z2541,Z2541⟩,⟨Z3380,(R (R Z7399 u24 24) u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3688,Z7612,(R u65 Z127 65)⟩,⟨Z1025,(R Z4869 u102 102),Z1025,Z1025⟩,⟨Z1940,Z5994,Z1940,Z1940⟩,⟨(R u127 Z2846 127),(R (R (R Z6956 u24 24) u88 88) u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3895,Z7792,(R u79 Z341 79)⟩,⟨(R u90 Z1330 90),Z5167,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2145,(R (R Z6374 u24 24) u88 88),Z2145,Z2145⟩,⟨(R u127 Z3056 127),(R (R Z7089 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4278 u86 86) u102 102),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1491,(R (R Z5354 u86 86) u102 102),Z1491,Z1491⟩,⟨Z2356,Z6733,Z2356,Z2356⟩,⟨(R u63 Z3234 63),(R (R Z7214 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4597 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1770 36),Z5690,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2577 113),Z6841,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3460,(R (R Z7494 u24 24) u88 88),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3531,(R (R Z7529 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z887,Z4672,Z887,Z887⟩,⟨(R u36 Z1825 36),Z5752,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2706 49),Z6880,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3749,Z7683,(R u1 Z213 1)⟩,⟨Z1093,Z5068,Z1093,Z1093⟩,⟨(R Z2024 u111 111),Z6079,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R (R Z2910 u88 88) u116 116),Z6995,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4020,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1367,Z5215,Z1367,Z1367⟩,⟨Z2181,Z6534,Z2181,Z2181⟩,⟨Z3124,Z7133,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z656 79),Z4338,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u90 Z1532 90),(R Z5395 u86 86),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6760,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3264,(R Z7275 u116 116),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3598,(R (R (R Z7549 u24 24) u88 88) u116 116),(R u1 Z37 1)⟩,⟨Z964,(R Z4759 u102 102),Z964,Z964⟩,⟨Z1873,(R Z5809 u102 102),Z1873,Z1873⟩,⟨Z2764,Z6907,Z2764,Z2764⟩⟩,⟨⟨Z262,Z3829,Z7733,Z262⟩,⟨Z1181,(R Z5093 u102 102),Z1181,Z1181⟩,⟨(R u112 Z2064 112),(R Z6159 u116 116),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2965,Z7020,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z450 65),(R Z4154 u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1420 u12 12) u26 26),(R Z5282 u102 102),(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z6619 u116 116),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3196,Z7162,Z3196,Z3196⟩⟩,⟨⟨Z696,Z4466,Z696,Z696⟩,⟨Z1606,Z5457,Z1606,Z1606⟩,⟨(R u113 Z2528 113),(R (R Z6796 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R (R Z7312 u24 24) u88 88),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3661,(R Z7594 u116 116),(R u65 Z70 65)⟩,⟨(R Z995 u24 24),(R Z4804 u102 102),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1928,Z5954,Z1928,Z1928⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6943 u116 116),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z302 15),Z3874,Z7764,(R u15 Z302 15)⟩,⟨(R u90 Z1318 90),Z5143,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2131,Z6314,Z2131,Z2131⟩,⟨(R u90 Z3010 90),(R Z7065 u116 116),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u76 Z498 76),Z4206,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u76 Z1439 76),(R Z5315 u86 86),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2329,Z6716,Z2329,Z2329⟩,⟨Z3219,Z7200,Z3219,Z3219⟩⟩,⟨⟨(R Z723 u80 80),Z4528,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5623 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2545 49),Z6828,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3397,(R (R Z7409 u24 24) u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z141,Z3703,(R Z7620 u116 116),Z141⟩,⟨Z1048,(R Z4874 u102 102),Z1048,Z1048⟩,⟨Z1944,Z6007,Z1944,Z1944⟩,⟨(R u127 Z2852 127),Z6962,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z349,Z3930,Z7806,Z349⟩,⟨(R u90 Z1334 90),Z5177,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u44 Z2149 44),(R (R Z6386 u24 24) u88 88),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3063 127),(R (R Z7094 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4288 u86 86),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1497,(R (R Z5364 u86 86) u102 102),Z1497,Z1497⟩,⟨Z2366,Z6737,Z2366,Z2366⟩,⟨(R u63 Z3239 63),Z7221,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4610 u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1774 36),(R Z5717 u102 102),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u49 Z2607 49),Z6846,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3467,(R (R Z7502 u24 24) u88 88),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3542,(R (R Z7535 u24 24) u88 88),(R u65 Z24 65)⟩,⟨(R u90 Z905 90),Z4688,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u44 (R u36 Z1829 36) 44),(R Z5793 u102 102),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u113 Z2731 113),Z6884,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3769,Z7691,(R u65 Z227 65)⟩,⟨(R Z1100 u24 24),(R Z5073 u86 86),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R Z2029 u111 111),(R (R Z6114 u24 24) u88 88),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u49 Z2921 49),Z7000,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z411 1),Z4030,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1382,Z5240,Z1382,Z1382⟩,⟨(R Z2186 u108 108),Z6555,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3151 127),(R Z7142 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4350,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u90 Z1539 90),(R Z5402 u86 86),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u112 (R (R Z2501 u108 108) u111 111) 112),(R (R Z6765 u24 24) u88 88),(R u112 (R (R Z2501 u108 108) u111 111) 112),(R u112 (R (R Z2501 u108 108) u111 111) 112)⟩,⟨(R u63 Z3269 63),(R Z7290 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3616,(R (R Z7555 u24 24) u88 88),(R u1 Z42 1)⟩,⟨Z969,Z4771,Z969,Z969⟩,⟨Z1894,(R Z5816 u102 102),Z1894,Z1894⟩,⟨Z2769,Z6915,Z2769,Z2769⟩⟩,⟨⟨Z267,Z3842,Z7741,Z267⟩,⟨(R Z1259 u26 26),Z5116,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2083,Z6198,Z2083,Z2083⟩,⟨(R Z2987 u26 26),(R Z7031 u116 116),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z466,Z4164,Z466,Z466⟩,⟨(R u76 Z1426 76),Z5295,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u44 (R u36 Z2250 36) 44),(R Z6643 u116 116),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨Z3201,(R Z7170 u116 116),Z3201,Z3201⟩⟩,⟨⟨Z704,Z4482,Z704,Z704⟩,⟨(R Z1630 u24 24),(R Z5480 u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2532 113),(R (R Z6802 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3325,(R (R (R Z7317 u24 24) u88 88) u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3670,Z7601,(R u1 Z91 1)⟩,⟨Z1004,Z4827,Z1004,Z1004⟩,⟨Z1932,Z5959,Z1932,Z1932⟩,⟨(R u63 Z2814 63),(R (R Z6947 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z314 15),Z3879,Z7768,(R u15 Z314 15)⟩,⟨(R u90 Z1322 90),(R Z5157 u102 102),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2136,(R (R Z6358 u24 24) u88 88),Z2136,Z2136⟩,⟨(R u63 Z3024 63),Z7074,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u90 Z502 90),Z4234,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1465,(R Z5324 u86 86),Z1465,Z1465⟩,⟨(R Z2343 u111 111),Z6722,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3223,(R (R Z7205 u24 24) u88 88),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z731 15),Z4542,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1737,(R Z5654 u102 102),Z1737,Z1737⟩,⟨(R u49 Z2549 49),Z6832,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3418,Z7442,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3724,(R Z7631 u116 116),(R Z162 u12 12)⟩,⟨Z1069,Z4887,Z1069,Z1069⟩,⟨Z1948,(R Z6019 u116 116),Z1948,Z1948⟩,⟨Z2871,Z6975,Z2871,Z2871⟩⟩,⟨⟨(R Z374 u24 24),Z3978,(R Z7815 u116 116),(R Z374 u24 24)⟩,⟨(R u90 Z1338 90),Z5186,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2153,(R (R Z6395 u24 24) u88 88),Z2153,Z2153⟩,⟨Z3086,Z7100,Z3086,Z3086⟩⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),(R Z4302 u86 86),(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,⟨Z1503,(R Z5371 u86 86),Z1503,Z1503⟩,⟨(R Z2370 u48 48),Z6742,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u63 Z3247 63),Z7238,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4620 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1809,(R Z5722 u102 102),Z1809,Z1809⟩,⟨(R u113 Z2634 113),Z6850,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3493,(R (R Z7511 u24 24) u88 88),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3560,(R (R Z7539 u24 24) u88 88),(R u65 Z28 65)⟩,⟨Z924,Z4706,Z924,Z924⟩,⟨(R u44 (R u36 Z1833 36) 44),(R Z5799 u102 102),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u113 Z2739 113),Z6893,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3810,Z7696,(R u65 Z238 65)⟩,⟨Z1142,(R (R Z5079 u86 86) u102 102),Z1142,Z1142⟩,⟨Z2034,Z6131,Z2034,Z2034⟩,⟨(R u113 Z2943 113),Z7007,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4122,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1392,Z5256,Z1392,Z1392⟩,⟨(R u44 Z2192 44),Z6579,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u127 Z3163 127),Z7150,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z682,Z4422,Z682,Z682⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5407 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u112 (R (R (R Z2505 u80 80) u108 108) u111 111) 112),Z6783,(R u112 (R (R (R Z2505 u80 80) u108 108) u111 111) 112),(R u112 (R (R (R Z2505 u80 80) u108 108) u111 111) 112)⟩,⟨(R u127 Z3292 127),Z7294,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,(R (R (R Z7564 u24 24) u88 88) u116 116),(R u65 Z62 65)⟩,⟨Z974,Z4781,Z974,Z974⟩,⟨Z1912,Z5840,Z1912,Z1912⟩,⟨Z2778,Z6921,Z2778,Z2778⟩⟩,⟨⟨Z284,Z3849,Z7746,Z284⟩,⟨(R u90 Z1265 90),Z5127,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2104,Z6219,Z2104,Z2104⟩,⟨(R Z2991 u26 26),Z7036,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4178,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R u90 Z1431 90),Z5301,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2300,(R Z6663 u116 116),Z2300,Z2300⟩,⟨Z3209,(R (R Z7174 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨Z714,Z4494,Z714,Z714⟩,⟨(R (R Z1657 u80 80) u88 88),Z5491,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2536 113),Z6807,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3345,(R Z7359 u116 116),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3680,Z7606,(R u65 Z116 65)⟩,⟨(R Z1020 u116 116),Z4852,(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨Z1936,(R (R Z5974 u24 24) u88 88),Z1936,Z1936⟩,⟨(R u127 Z2834 127),(R (R Z6951 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3883,Z7775,(R u79 Z331 79)⟩,⟨(R u90 Z1326 90),(R Z5162 u102 102),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2141,(R (R Z6366 u24 24) u88 88),Z2141,Z2141⟩,⟨(R u127 Z3045 127),(R (R Z7085 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4262 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1478,(R Z5345 u86 86),Z1478,Z1478⟩,⟨Z2348,(R Z6728 u116 116),Z2348,Z2348⟩,⟨Z3227,(R (R Z7209 u24 24) u88 88),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z739 15),(R Z4590 u102 102),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5662,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2573 113),Z6837,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3454,Z7472,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3737,Z7646,(R u76 Z178 76)⟩,⟨(R Z1074 u86 86),(R Z5057 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1999,Z6027,Z1999,Z1999⟩,⟨(R Z2883 u24 24),Z6983,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R Z378 u24 24),Z3990,Z7828,(R Z378 u24 24)⟩,⟨Z1343,(R Z5197 u86 86),Z1343,Z1343⟩,⟨Z2167,Z6423,Z2167,Z2167⟩,⟨Z3101,Z7112,Z3101,Z3101⟩⟩,⟨⟨Z618,Z4318,Z618,Z618⟩,⟨Z1510,(R (R Z5384 u86 86) u102 102),Z1510,Z1510⟩,⟨(R u112 Z2377 112),Z6747,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u127 Z3252 127),Z7249,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4638,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1815 u100 100),Z5732,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2652,Z6861,Z2652,Z2652⟩,⟨Z3510,(R (R Z7518 u24 24) u88 88),Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3525,(R (R Z7524 u24 24) u88 88),(R u1 Z12 1)⟩,⟨Z877,Z4656,Z877,Z877⟩,⟨(R u36 Z1822 36),Z5746,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u36 Z2666 36),Z6872,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨Z194,Z3745,Z7663,Z194⟩,⟨Z1084,(R Z5064 u102 102),Z1084,Z1084⟩,⟨Z2007,Z6063,Z2007,Z2007⟩,⟨(R (R Z2907 u88 88) u116 116),Z6992,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨Z392,(R Z4014 u102 102),(R Z7849 u116 116),Z392⟩,⟨Z1361,(R Z5206 u86 86),Z1361,Z1361⟩,⟨Z2172,Z6503,Z2172,Z2172⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7125 u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4334 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1525 u26 26),(R Z5391 u86 86),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u112 Z2387 112),Z6753,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u127 Z3259 127),Z7257,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,(R (R Z7545 u24 24) u88 88),(R u65 Z34 65)⟩,⟨Z950,Z4732,Z950,Z950⟩,⟨(R u44 (R u36 Z1838 36) 44),(R Z5805 u102 102),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨Z2755,(R (R Z6903 u24 24) u88 88),Z2755,Z2755⟩⟩,⟨⟨Z256,Z3823,(R Z7715 u116 116),Z256⟩,⟨(R Z1177 u88 88),(R Z5085 u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u36 Z2043 36),Z6147,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u113 Z2955 113),Z7014,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4142,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1403,Z5266,Z1403,Z1403⟩,⟨Z2235,Z6603,Z2235,Z2235⟩,⟨Z3177,Z7159,Z3177,Z3177⟩⟩,⟨⟨Z692,Z4444,Z692,Z692⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5436,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2525 113),(R (R Z6793 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3297 127),(R (R Z7308 u24 24) u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3641,Z7584,(R u65 Z67 65)⟩,⟨Z985,(R Z4792 u86 86),Z985,Z985⟩,⟨Z1923,Z5852,Z1923,Z1923⟩,⟨(R (R Z2802 u86 86) u102 102),Z6937,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3866,Z7757,(R (R Z298 u86 86) u102 102)⟩,⟨(R u90 Z1315 90),Z5137,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2113,(R (R Z6294 u24 24) u88 88),Z2113,Z2113⟩,⟨(R u90 Z3006 90),(R Z7050 u116 116),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u76 Z489 76),Z4188,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5310,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2326,(R Z6707 u116 116),Z2326,Z2326⟩,⟨Z3215,Z7190,Z3215,Z3215⟩⟩,⟨⟨(R Z719 u80 80),(R Z4520 u102 102),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5599 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2542 49),(R Z6815 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3392,(R (R Z7400 u24 24) u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3697,Z7614,(R u65 Z128 65)⟩,⟨Z1027,(R Z4870 u102 102),Z1027,Z1027⟩,⟨Z1941,Z5995,Z1941,Z1941⟩,⟨(R u127 Z2847 127),(R (R Z6957 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3903,(R Z7794 u116 116),(R u79 Z343 79)⟩,⟨(R u90 Z1331 90),Z5173,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2146,(R (R Z6375 u24 24) u88 88),Z2146,Z2146⟩,⟨(R u127 Z3057 127),(R (R Z7091 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4279 u86 86) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1494,(R Z5356 u86 86),Z1494,Z1494⟩,⟨Z2357,(R (R Z6734 u24 24) u88 88),Z2357,Z2357⟩,⟨(R u63 Z3235 63),Z7218,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4600 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 Z1771 36),Z5691,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R Z2593 u116 116),Z6842,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3462,(R (R (R Z7498 u24 24) u88 88) u116 116),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3536,(R (R Z7530 u24 24) u88 88),(R u65 Z21 65)⟩,⟨(R Z888 u26 26),Z4676,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u44 (R u36 Z1826 36) 44),(R Z5789 u102 102),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u49 Z2707 49),(R Z6881 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3756,(R Z7686 u116 116),(R u65 Z221 65)⟩,⟨Z1094,Z5070,Z1094,Z1094⟩,⟨(R Z2025 u111 111),(R Z6090 u116 116),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R (R Z2911 u88 88) u116 116),Z6997,(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4024,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1369,Z5220,Z1369,Z1369⟩,⟨Z2182,Z6539,Z2182,Z2182⟩,⟨(R u63 Z3127 63),(R Z7134 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4342,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u90 Z1533 90),(R Z5397 u86 86),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6761 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3265 63),Z7276,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,(R (R Z7550 u24 24) u88 88),(R u1 Z38 1)⟩,⟨Z965,Z4761,Z965,Z965⟩,⟨Z1880,(R Z5810 u102 102),Z1880,Z1880⟩,⟨Z2765,Z6909,Z2765,Z2765⟩⟩,⟨⟨Z263,Z3830,Z7734,Z263⟩,⟨Z1235,Z5095,Z1235,Z1235⟩,⟨(R u112 Z2065 112),Z6175,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2971,(R Z7024 u116 116),Z2971,Z2971⟩⟩,⟨⟨(R u65 Z452 65),(R Z4156 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1421 90),(R Z5283 u102 102),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R (R Z2240 u108 108) u111 111),Z6623,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3198,(R Z7167 u116 116),Z3198,Z3198⟩⟩,⟨⟨Z697,Z4470,Z697,Z697⟩,⟨(R Z1627 u24 24),(R Z5474 u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2529 113),(R (R Z6797 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3317,(R (R Z7313 u24 24) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3665,Z7596,(R u65 Z71 65)⟩,⟨(R Z996 u24 24),Z4806,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z1929,Z5955,Z1929,Z1929⟩,⟨Z2806,Z6944,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z305 15),Z3875,Z7765,(R u15 Z305 15)⟩,⟨(R u90 Z1319 90),Z5145,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2133,Z6323,Z2133,Z2133⟩,⟨Z3012,(R (R Z7068 u24 24) u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z4210,(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,⟨(R u76 Z1440 76),(R Z5316 u86 86),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2330,(R (R Z6717 u24 24) u88 88),Z2330,Z2330⟩,⟨Z3220,(R (R Z7202 u24 24) u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z726 15),Z4532,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5635,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2546 49),Z6829,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3399,(R (R Z7410 u24 24) u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z147,Z3704,Z7622,Z147⟩,⟨Z1049,Z4878,Z1049,Z1049⟩,⟨Z1945,Z6014,Z1945,Z1945⟩,⟨Z2855,(R Z6968 u116 116),Z2855,Z2855⟩⟩,⟨⟨Z353,Z3931,Z7807,Z353⟩,⟨(R u90 Z1335 90),Z5178,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u44 Z2150 44),(R (R (R Z6390 u24 24) u88 88) u116 116),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3068,Z7097,Z3068,Z3068⟩⟩,⟨⟨(R u76 Z599 76),(R Z4290 u86 86),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1499,(R Z5366 u86 86),Z1499,Z1499⟩,⟨Z2367,Z6738,Z2367,Z2367⟩,⟨(R u63 Z3241 63),(R Z7224 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4612 u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1785,(R Z5718 u102 102),Z1785,Z1785⟩,⟨(R u49 Z2610 49),Z6847,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3488,(R (R Z7505 u24 24) u88 88),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3553,(R (R (R Z7536 u24 24) u88 88) u116 116),(R u65 Z25 65)⟩,⟨(R Z913 u86 86),Z4692,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u36 Z1830 36),(R Z5794 u102 102),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2732 113),(R (R Z6887 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3771,Z7693,(R u65 Z232 65)⟩,⟨(R Z1102 u24 24),(R Z5075 u86 86),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2030,(R (R Z6115 u24 24) u88 88),Z2030,Z2030⟩,⟨(R u49 Z2929 49),Z7001,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4032,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1388,Z5245,Z1388,Z1388⟩,⟨(R Z2188 u108 108),(R Z6558 u116 116),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3152 127),Z7144,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z669,Z4358,Z669,Z669⟩,⟨Z1542,(R Z5403 u86 86),Z1542,Z1542⟩,⟨(R u112 (R (R (R Z2502 u80 80) u108 108) u111 111) 112),(R (R Z6779 u24 24) u88 88),(R u112 (R (R (R Z2502 u80 80) u108 108) u111 111) 112),(R u112 (R (R (R Z2502 u80 80) u108 108) u111 111) 112)⟩,⟨(R u63 Z3271 63),(R Z7291 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3617,(R (R Z7556 u24 24) u88 88),(R u1 Z43 1)⟩,⟨Z970,Z4773,Z970,Z970⟩,⟨Z1896,Z5817,Z1896,Z1896⟩,⟨Z2773,Z6916,Z2773,Z2773⟩⟩,⟨⟨Z270,Z3845,Z7742,Z270⟩,⟨(R Z1260 u26 26),(R Z5118 u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2084,Z6203,Z2084,Z2084⟩,⟨(R Z2988 u26 26),Z7032,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4168,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R u76 Z1428 76),Z5296,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u44 (R u36 Z2256 36) 44),Z6647,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨Z3202,(R Z7171 u116 116),Z3202,Z3202⟩⟩,⟨⟨Z705,Z4488,Z705,Z705⟩,⟨(R Z1631 u24 24),Z5481,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2533 113),(R (R (R Z6803 u24 24) u88 88) u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3326,(R (R Z7318 u24 24) u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3672,(R Z7602 u116 116),(R u1 Z92 1)⟩,⟨Z1010,Z4831,Z1010,Z1010⟩,⟨Z1933,Z5962,Z1933,Z1933⟩,⟨(R u63 Z2815 63),(R (R Z6948 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z317 15),Z3880,Z7772,(R u15 Z317 15)⟩,⟨(R u90 Z1323 90),(R Z5158 u102 102),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u44 Z2138 44),(R (R Z6359 u24 24) u88 88),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u63 Z3025 63),(R Z7079 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u90 Z504 90),Z4246,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1468,(R Z5326 u86 86),Z1468,Z1468⟩,⟨(R Z2344 u111 111),Z6723,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3224,(R (R Z7206 u24 24) u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z732 15),Z4544,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1758,Z5656,Z1758,Z1758⟩,⟨(R u49 Z2550 49),Z6833,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3420,Z7445,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3726,Z7643,(R u76 Z172 76)⟩,⟨(R Z1070 u86 86),Z4889,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1950,Z6023,Z1950,Z1950⟩,⟨Z2880,Z6978,Z2880,Z2880⟩⟩,⟨⟨Z375,Z3980,Z7817,Z375⟩,⟨(R u90 Z1339 90),Z5191,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2154,(R (R Z6398 u24 24) u88 88),Z2154,Z2154⟩,⟨(R u44 Z3087 44),Z7101,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),(R Z4306 u86 86),(R (R (R u76 Z614 76) u80 80) u108 108),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨Z1504,(R Z5372 u86 86),Z1504,Z1504⟩,⟨(R Z2371 u48 48),Z6744,(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨(R u127 Z3248 127),Z7240,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4624,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1812 u100 100),(R Z5723 u102 102),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2635 113),(R Z6853 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3495,(R (R Z7512 u24 24) u88 88),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3561,(R (R Z7540 u24 24) u88 88),(R u65 Z29 65)⟩,⟨Z925,Z4708,Z925,Z925⟩,⟨(R u36 Z1834 36),(R Z5800 u102 102),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2743 113),(R Z6898 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3813,Z7697,(R u65 Z239 65)⟩,⟨(R Z1153 u24 24),(R Z5080 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u36 Z2036 36),Z6134,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u113 Z2946 113),Z7009,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4126 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1393,Z5257,Z1393,Z1393⟩,⟨(R u44 Z2193 44),Z6587,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u127 Z3164 127),Z7151,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z688,Z4426,Z688,Z688⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5409 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2511 49),Z6784,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7295,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3632,(R (R (R Z7565 u24 24) u88 88) u116 116),(R u65 Z63 65)⟩,⟨Z978,Z4782,Z978,Z978⟩,⟨(R Z1918 u102 102),Z5844,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2781,(R (R Z6932 u24 24) u88 88),Z2781,Z2781⟩⟩,⟨⟨(R Z294 u86 86),Z3854,Z7747,(R Z294 u86 86)⟩,⟨(R u90 Z1267 90),(R Z5129 u102 102),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2105,(R Z6222 u116 116),Z2105,Z2105⟩,⟨(R u90 Z2995 90),(R (R Z7039 u24 24) u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R Z484 u26 26),Z4180,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5302,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2301,(R Z6691 u116 116),Z2301,Z2301⟩,⟨Z3211,Z7177,Z3211,Z3211⟩⟩,⟨⟨Z715,Z4502,Z715,Z715⟩,⟨Z1659,Z5492,Z1659,Z1659⟩,⟨(R u113 Z2537 113),Z6808,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3352,(R Z7385 u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3682,Z7608,(R u65 Z117 65)⟩,⟨(R (R Z1021 u88 88) u116 116),Z4853,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z1937,(R (R Z5975 u24 24) u88 88),Z1937,Z1937⟩,⟨(R u127 Z2837 127),(R (R Z6952 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3884,(R Z7779 u116 116),(R u79 Z334 79)⟩,⟨(R u90 Z1327 90),(R Z5163 u102 102),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2142,(R (R Z6370 u24 24) u88 88),Z2142,Z2142⟩,⟨(R u127 Z3049 127),(R (R Z7086 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4266 u86 86),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1481,(R Z5349 u86 86),Z1481,Z1481⟩,⟨Z2353,Z6729,Z2353,Z2353⟩,⟨Z3228,(R (R Z7211 u24 24) u88 88),Z3228,Z3228⟩⟩,⟨⟨(R u15 Z741 15),(R Z4592 u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1762 u100 100),(R Z5674 u102 102),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2574 113),Z6838,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3455,(R Z7486 u116 116),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z179,Z3738,Z7648,Z179⟩,⟨Z1075,Z5058,Z1075,Z1075⟩,⟨Z2001,Z6031,Z2001,Z2001⟩,⟨(R Z2884 u24 24),Z6984,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R Z379 u24 24),Z3998,(R Z7830 u116 116),(R Z379 u24 24)⟩,⟨Z1344,(R (R Z5199 u86 86) u102 102),Z1344,Z1344⟩,⟨Z2168,Z6435,Z2168,Z2168⟩,⟨Z3110,(R Z7115 u116 116),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z621 15),Z4322,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1514,(R (R Z5385 u86 86) u102 102),Z1514,Z1514⟩,⟨(R u112 Z2378 112),Z6748,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u127 Z3253 127),Z7251,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4640,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1817,Z5735,Z1817,Z1817⟩,⟨(R u36 Z2655 36),Z6862,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3517,(R (R (R Z7519 u24 24) u88 88) u116 116),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3527,(R (R Z7527 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R Z885 u26 26),Z4664,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z5750,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u36 Z2667 36),Z6873,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u1 Z200 1),Z3746,Z7665,(R u1 Z200 1)⟩,⟨Z1085,Z5066,Z1085,Z1085⟩,⟨Z2009,Z6065,Z2009,Z2009⟩,⟨(R (R Z2908 u88 88) u116 116),Z6993,(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4016 u102 102),(R Z7850 u116 116),(R (R Z400 u80 80) u88 88)⟩,⟨Z1364,(R Z5207 u86 86),Z1364,Z1364⟩,⟨Z2179,Z6507,Z2179,Z2179⟩,⟨(R (R Z3122 u108 108) u116 116),Z7129,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4335 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u90 Z1527 90),(R Z5392 u86 86),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u112 Z2390 112),Z6755,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u127 Z3261 127),(R Z7262 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z35,Z3591,(R (R Z7546 u24 24) u88 88),Z35⟩,⟨Z951,Z4751,Z951,Z951⟩,⟨(R u36 Z1841 36),(R Z5806 u102 102),(R u36 Z1841 36),(R u36 Z1841 36)⟩,⟨Z2756,Z6905,Z2756,Z2756⟩⟩,⟨⟨Z258,Z3826,(R Z7720 u116 116),Z258⟩,⟨(R Z1179 u88 88),(R Z5086 u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2046,Z6155,Z2046,Z2046⟩,⟨(R u113 Z2956 113),Z7015,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4146,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1412,Z5267,Z1412,Z1412⟩,⟨(R (R Z2236 u108 108) u111 111),Z6607,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3194,(R Z7160 u116 116),Z3194,Z3194⟩⟩,⟨⟨Z694,Z4450,Z694,Z694⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5447,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2526 113),(R (R Z6794 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R (R Z7309 u24 24) u88 88),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3649,Z7588,(R u65 Z68 65)⟩,⟨Z986,(R Z4796 u86 86),Z986,Z986⟩,⟨Z1925,Z5854,Z1925,Z1925⟩,⟨(R (R Z2803 u86 86) u102 102),Z6938,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3868,Z7758,(R (R Z299 u86 86) u102 102)⟩,⟨(R u90 Z1316 90),(R Z5139 u102 102),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2116,Z6299,Z2116,Z2116⟩,⟨(R u90 Z3007 90),Z7052,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4190 u86 86),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u76 Z1437 76),Z5311,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2327,Z6713,Z2327,Z2327⟩,⟨Z3217,Z7191,Z3217,Z3217⟩⟩,⟨⟨(R Z720 u80 80),Z4522,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5601,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2543 49),Z6816,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3393,(R (R Z7404 u24 24) u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3699,(R Z7615 u116 116),(R u65 Z129 65)⟩,⟨Z1031,(R Z4871 u102 102),Z1031,Z1031⟩,⟨Z1942,Z5999,Z1942,Z1942⟩,⟨(R u127 Z2849 127),(R (R Z6958 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3915,(R Z7795 u116 116),(R u79 Z344 79)⟩,⟨(R u90 Z1332 90),Z5175,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u44 Z2147 44),(R (R Z6378 u24 24) u88 88),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3061 127),(R (R (R Z7092 u24 24) u88 88) u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4282 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1495,(R Z5361 u86 86),Z1495,Z1495⟩,⟨Z2358,Z6735,Z2358,Z2358⟩,⟨(R u63 Z3237 63),Z7219,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),(R Z4602 u102 102),(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨(R u36 Z1772 36),Z5706,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2594,Z6844,Z2594,Z2594⟩,⟨Z3464,(R (R Z7499 u24 24) u88 88),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3538,(R (R Z7532 u24 24) u88 88),(R u65 Z22 65)⟩,⟨(R Z889 u26 26),Z4682,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z5790 u102 102),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u49 Z2719 49),(R Z6882 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3763,Z7688,(R u65 Z225 65)⟩,⟨Z1095,Z5071,Z1095,Z1095⟩,⟨(R Z2027 u111 111),(R Z6091 u116 116),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u49 Z2914 49),(R Z6998 u116 116),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z406,Z4026,Z406,Z406⟩,⟨Z1375,Z5221,Z1375,Z1375⟩,⟨(R Z2184 u108 108),Z6543,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3128 63),Z7135,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4344,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1536,(R Z5400 u86 86),Z1536,Z1536⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6762,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3266 63),(R Z7280 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3614,(R (R Z7551 u24 24) u88 88),(R u1 Z40 1)⟩,⟨Z966,(R Z4768 u86 86),Z966,Z966⟩,⟨Z1892,(R Z5814 u102 102),Z1892,Z1892⟩,⟨Z2767,Z6910,Z2767,Z2767⟩⟩,⟨⟨Z264,Z3831,(R Z7738 u116 116),Z264⟩,⟨Z1247,Z5096,Z1247,Z1247⟩,⟨(R u112 Z2076 112),(R (R Z6178 u24 24) u88 88),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2977,Z7025,Z2977,Z2977⟩⟩,⟨⟨Z455,Z4158,Z455,Z455⟩,⟨(R u90 Z1422 90),(R Z5284 u102 102),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R Z2241 u111 111),Z6631,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3199,Z7168,Z3199,Z3199⟩⟩,⟨⟨Z702,Z4472,Z702,Z702⟩,⟨(R Z1628 u24 24),(R Z5475 u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2530 113),(R (R Z6798 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3323,(R (R Z7314 u24 24) u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z87,Z3666,Z7597,Z87⟩,⟨Z998,Z4807,Z998,Z998⟩,⟨Z1930,Z5957,Z1930,Z1930⟩,⟨(R u63 Z2808 63),Z6945,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3877,(R Z7766 u116 116),(R u15 Z308 15)⟩,⟨(R u90 Z1320 90),Z5146,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2134,(R (R Z6350 u24 24) u88 88),Z2134,Z2134⟩,⟨Z3018,Z7069,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z500 76),Z4212,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1447,(R (R Z5318 u86 86) u102 102),Z1447,Z1447⟩,⟨Z2339,Z6720,Z2339,Z2339⟩,⟨Z3221,(R (R Z7203 u24 24) u88 88),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z728 15),Z4534,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1712,Z5636,Z1712,Z1712⟩,⟨(R u49 Z2547 49),Z6830,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3412,Z7411,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z153,Z3706,(R Z7627 u116 116),Z153⟩,⟨Z1063,Z4880,Z1063,Z1063⟩,⟨Z1946,Z6015,Z1946,Z1946⟩,⟨Z2859,Z6972,Z2859,Z2859⟩⟩,⟨⟨Z357,Z3955,(R Z7812 u116 116),Z357⟩,⟨(R u90 Z1336 90),Z5180,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u44 Z2151 44),(R (R (R Z6391 u24 24) u88 88) u116 116),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3071,Z7098,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z605 76),(R Z4292 u86 86),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1500,(R Z5367 u86 86),Z1500,Z1500⟩,⟨Z2368,Z6739,Z2368,Z2368⟩,⟨(R u63 Z3244 63),Z7228,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z811,(R Z4616 u102 102),Z811,Z811⟩,⟨Z1791,(R Z5719 u102 102),Z1791,Z1791⟩,⟨(R u113 Z2632 113),Z6848,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3489,(R (R (R Z7509 u24 24) u88 88) u116 116),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3557,(R (R Z7537 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z917,Z4698,Z917,Z917⟩,⟨(R u36 Z1831 36),(R Z5796 u102 102),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2733 113),Z6888,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3773,(R Z7694 u116 116),(R u65 Z233 65)⟩,⟨Z1129,(R Z5076 u86 86),Z1129,Z1129⟩,⟨(R u36 Z2031 36),Z6118,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u49 Z2932 49),Z7003,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z415 1),Z4038,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1389,Z5247,Z1389,Z1389⟩,⟨Z2189,(R Z6559 u116 116),Z2189,Z2189⟩,⟨(R u127 Z3153 127),Z7148,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z671,Z4362,Z671,Z671⟩,⟨(R u90 Z1545 90),(R Z5405 u86 86),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u112 (R (R (R Z2503 u80 80) u108 108) u111 111) 112),Z6780,(R u112 (R (R (R Z2503 u80 80) u108 108) u111 111) 112),(R u112 (R (R (R Z2503 u80 80) u108 108) u111 111) 112)⟩,⟨(R u63 Z3273 63),Z7292,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3618,(R (R (R Z7561 u24 24) u88 88) u116 116),(R u1 Z44 1)⟩,⟨Z972,(R Z4775 u102 102),Z972,Z972⟩,⟨Z1897,Z5823,Z1897,Z1897⟩,⟨Z2775,Z6917,Z2775,Z2775⟩⟩,⟨⟨Z272,Z3847,Z7744,Z272⟩,⟨(R u90 Z1262 90),Z5120,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2089,Z6207,Z2089,Z2089⟩,⟨(R Z2989 u26 26),(R Z7034 u116 116),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z481 u12 12),Z4170,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1429,Z5297,Z1429,Z1429⟩,⟨(R (R u44 (R Z2265 u12 12) 44) u48 48),Z6659,(R (R u44 (R Z2265 u12 12) 44) u48 48),(R (R u44 (R Z2265 u12 12) 44) u48 48)⟩,⟨Z3203,Z7172,Z3203,Z3203⟩⟩,⟨⟨Z706,Z4490,Z706,Z706⟩,⟨(R Z1655 u80 80),Z5488,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2534 113),(R (R Z6804 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3327,(R (R Z7319 u24 24) u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z113,Z3675,Z7604,Z113⟩,⟨(R (R Z1018 u88 88) u116 116),Z4836,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z1934,Z5963,Z1934,Z1934⟩,⟨(R u63 Z2824 63),(R (R Z6949 u24 24) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3881,(R Z7773 u116 116),(R u15 Z320 15)⟩,⟨(R u90 Z1324 90),(R Z5159 u102 102),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u44 Z2139 44),(R (R Z6362 u24 24) u88 88),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u63 Z3035 63),(R (R Z7082 u24 24) u88 88),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z512,Z4250,Z512,Z512⟩,⟨Z1470,(R Z5341 u86 86),Z1470,Z1470⟩,⟨(R Z2345 u111 111),Z6725,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3225,(R (R Z7207 u24 24) u88 88),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z734 15),Z4550,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5660,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2551 49),Z6835,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3451,Z7459,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z173,Z3733,Z7644,Z173⟩,⟨(R Z1071 u86 86),Z4891,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1977,Z6025,Z1977,Z1977⟩,⟨(R Z2881 u24 24),Z6980,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z376 u24 24),Z3982,(R Z7820 u116 116),(R Z376 u24 24)⟩,⟨(R u90 Z1340 90),Z5192,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2155,(R (R Z6399 u24 24) u88 88),Z2155,Z2155⟩,⟨(R u44 Z3091 44),(R Z7104 u116 116),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u108 108),(R Z4308 u86 86),(R (R (R u76 Z616 76) u80 80) u108 108),(R (R (R u76 Z616 76) u80 80) u108 108)⟩,⟨Z1508,(R (R Z5382 u86 86) u102 102),Z1508,Z1508⟩,⟨(R Z2374 u48 48),(R Z6745 u116 116),(R Z2374 u48 48),(R Z2374 u48 48)⟩,⟨(R u127 Z3249 127),(R Z7245 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4628,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1813 u100 100),(R Z5724 u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2636 113),Z6854,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3496,(R (R Z7513 u24 24) u88 88),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3575,(R (R Z7542 u24 24) u88 88),(R u65 Z30 65)⟩,⟨Z936,Z4722,Z936,Z936⟩,⟨(R u44 (R u36 Z1835 36) 44),(R Z5801 u102 102),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u113 Z2744 113),Z6899,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z244,Z3814,(R Z7702 u116 116),Z244⟩,⟨(R Z1154 u24 24),(R Z5081 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u36 Z2037 36),Z6135,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u113 Z2947 113),Z7010,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4130,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1394,(R Z5259 u102 102),Z1394,Z1394⟩,⟨Z2215,(R Z6590 u116 116),Z2215,Z2215⟩,⟨(R u127 Z3165 127),Z7154,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z689,Z4428,Z689,Z689⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5415 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2515 49),Z6785,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3294 127),Z7296,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,(R (R Z7566 u24 24) u88 88),(R u65 Z64 65)⟩,⟨Z979,(R Z4784 u86 86),Z979,Z979⟩,⟨(R Z1919 u102 102),Z5846,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2790,Z6933,Z2790,Z2790⟩⟩,⟨⟨(R Z295 u102 102),Z3860,(R Z7751 u116 116),(R Z295 u102 102)⟩,⟨(R u90 Z1268 90),Z5131,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2107,(R Z6223 u116 116),Z2107,Z2107⟩,⟨(R u90 Z2998 90),Z7040,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4182,(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨(R u90 Z1433 90),Z5304,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2316,Z6695,Z2316,Z2316⟩,⟨Z3212,Z7178,Z3212,Z3212⟩⟩,⟨⟨Z716,Z4506,Z716,Z716⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5493,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2538 113),Z6810,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3376,(R Z7396 u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3684,(R Z7609 u116 116),(R u65 Z118 65)⟩,⟨(R (R Z1022 u88 88) u116 116),Z4857,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z1938,Z5978,Z1938,Z1938⟩,⟨(R u127 Z2840 127),(R (R Z6953 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3885,(R Z7784 u116 116),(R u79 Z335 79)⟩,⟨(R u90 Z1328 90),(R Z5164 u102 102),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2143,(R (R Z6371 u24 24) u88 88),Z2143,Z2143⟩,⟨(R u127 Z3050 127),(R (R Z7087 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4270 u86 86),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1482,(R Z5350 u86 86),Z1482,Z1482⟩,⟨Z2354,Z6730,Z2354,Z2354⟩,⟨Z3229,(R (R (R Z7212 u24 24) u88 88) u116 116),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z747 79),(R Z4593 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1763 u102 102),(R Z5678 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2575 113),Z6839,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3456,(R (R Z7490 u24 24) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3739,(R Z7649 u116 116),(R u76 Z181 76)⟩,⟨Z1081,Z5060,Z1081,Z1081⟩,⟨Z2002,Z6043,Z2002,Z2002⟩,⟨(R Z2885 u24 24),Z6986,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z380,Z4002,(R Z7831 u116 116),Z380⟩,⟨Z1349,(R Z5201 u86 86),Z1349,Z1349⟩,⟨Z2169,Z6463,Z2169,Z2169⟩,⟨(R (R Z3118 u108 108) u116 116),Z7118,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z622 15),Z4326,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1515,(R (R Z5387 u86 86) u102 102),Z1515,Z1515⟩,⟨Z2381,Z6749,Z2381,Z2381⟩,⟨(R u127 Z3254 127),(R Z7254 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4646,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1819 36),Z5736,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2656,(R Z6866 u116 116),Z2656,Z2656⟩,⟨Z3521,(R (R Z7520 u24 24) u88 88),Z3521,Z3521⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28021 ok28021)
