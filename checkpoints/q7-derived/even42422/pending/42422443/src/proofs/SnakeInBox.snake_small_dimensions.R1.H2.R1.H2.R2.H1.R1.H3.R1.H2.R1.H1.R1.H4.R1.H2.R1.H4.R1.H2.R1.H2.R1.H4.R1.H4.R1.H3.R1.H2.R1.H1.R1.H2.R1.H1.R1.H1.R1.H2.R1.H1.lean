import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s30226 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 57349) (lf 57349)) (node (lf 1288047087359016974) (lf 1008922877850550356) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 46734412161093) (lf 7822284278442500816950) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443613413) (lf 9002893903664964468772) (lf 16443613413) (lf 16443613413))) (node (node (lf 79791760605864921497911300) (lf 3522875) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57728185999399) (lf 116558702215196) (lf 57728185999399) (lf 57728185999399)) (node (lf 42336231399437) (lf 5460866824533992112136) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129722662989) (lf 127555697705016) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 13892968591) (lf 3342701) (lf 13892968591) (lf 13892968591)) (node (lf 12685041829) (lf 7822239234749645635624) (lf 12685041829) (lf 12685041829)) (node (lf 121510330785989) (lf 9002857859474782650376) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104933028053) (lf 8707773031077955321912) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14429905047) (lf 1134999476013858856) (lf 14429905047) (lf 14429905047)) (node (lf 12953526441) (lf 12885524544) (lf 12953526441) (lf 12953526441)) (node (lf 68725718556749) (lf 127552744914956) (lf 68725718556749) (lf 68725718556749)) (lf 70926889558077))) (node (node (node (lf 1597575) (lf 3326221) (lf 1597575) (lf 1597575)) (node (lf 10805813393) (lf 9150341744470226436112) (lf 10805813393) (lf 10805813393)) (node (lf 47834058006599) (lf 105560633081920) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911015) (lf 103365233573926) (lf 16040911015) (lf 16040911015))) (node (node (lf 1138699) (lf 3162439) (lf 1138699) (lf 1138699)) (node (lf 828755251310133384) (lf 7600923335263932383260) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 13893198023) (lf 6789068426640514777096) (lf 13893198023) (lf 13893198023)) (node (lf 7584211023) (lf 115462009143366) (lf 7584211023) (lf 7584211023))) (node (node (lf 1543675923) (lf 3424633) (lf 1543675923) (lf 1543675923)) (node (lf 846777896962130068) (lf 7822320299542938452008) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 1540295949585793046) (lf 129751499767816) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 16712130791) (lf 134153036005436) (lf 16712130791) (lf 16712130791))) (node (node (lf 3959660571) (lf 14228414548) (lf 3959660571) (lf 3959660571)) (node (lf 138001394393267) (lf 138551887888456) (lf 138001394393267) (lf 138001394393267)) (node (lf 9298167940976811344028) (lf 127553281785876) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 141304224719085))) (node (node (node (lf 4630683653) (lf 3473695) (lf 4630683653) (lf 4630683653)) (node (lf 1466531) (lf 9150368766067990708240) (lf 1466531) (lf 1466531)) (node (lf 57729259987013) (lf 8043735289215570313288) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835915945) (lf 115459861659686) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1155085) (lf 3539279) (lf 1155085) (lf 1155085)) (node (lf 1053944579064422562) (lf 8265069172313467502620) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 50033618231379) (lf 91268592222216) (lf 50033618231379) (lf 50033618231379)) (node (lf 1990771) (lf 1933420) (lf 1990771) (lf 1990771))) (node (node (lf 46731190509587) (lf 3473791) (lf 46731190509587) (lf 46731190509587)) (node (lf 101717107957911) (lf 9298167911833444024360) (lf 101717107957911) (lf 101717107957911)) (node (lf 12765561280206010400794) (lf 93467883945996) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 13872528070710259417144) (lf 129755660517446) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 33537050976269) (lf 95662612267043) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953559227) (lf 138552693194836) (lf 12953559227) (lf 12953559227)) (node (lf 106994141370981130044981282) (lf 120956211920916) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1056887))) (node (node (node (lf 4764803079) (lf 3260715) (lf 4764803079) (lf 4764803079)) (node (lf 96218610196615) (lf 6862945485923151052828) (lf 96218610196615) (lf 96218610196615)) (node (lf 15638012041) (lf 1117015860944044108) (lf 15638012041) (lf 15638012041)) (node (lf 7181262891) (lf 8707755008982864412714) (lf 7181262891) (lf 7181262891))) (node (node (lf 85771370446980) (lf 3408225) (lf 85771370446980) (lf 85771370446980)) (node (lf 1071952929991475342) (lf 102265856147496) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8043744303020015894674) (lf 1114120) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727597867123) (lf 8117477217419641045042) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14295408773) (lf 963859940924637212) (lf 14295408773) (lf 14295408773)) (node (lf 1405189058262908968) (lf 116560447045686) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 53332555817045) (lf 8707691942095406694412) (lf 53332555817045) (lf 53332555817045)) (node (lf 8255332411) (lf 134155988795496) (lf 8255332411) (lf 8255332411))) (node (node (lf 121508719763613) (lf 102265521045562) (lf 121508719763613) (lf 121508719763613)) (node (lf 1441222253865271328) (lf 900815588086579246) (lf 1441222253865271328) (lf 1441222253865271328)) (node (lf 8929278100447367282850) (lf 107763145932836) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 8658067553)))) (node (node (node (node (lf 155655) (lf 3285391) (lf 155655) (lf 155655)) (node (lf 1269911) (lf 1135026963804553306) (lf 1269911) (lf 1269911)) (node (lf 97926681115941660810297348) (lf 9150539923744552026166) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 120957285662756) (lf 16443547813) (lf 16443547813))) (node (node (lf 9731907719) (lf 3375425) (lf 9731907719) (lf 9731907719)) (node (lf 57727112224777) (lf 10469900316) (lf 57727112224777) (lf 57727112224777)) (node (lf 59929625468997) (lf 6936606350433440595976) (lf 59929625468997) (lf 59929625468997)) (node (lf 13429788193594314408012) (lf 115461338054716) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 1224996691971784716) (lf 3441009) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 16443138213) (lf 8264979106917989695528) (lf 16443138213) (lf 16443138213)) (node (lf 117112149942421) (lf 8117450172732132589576) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712114389) (lf 9003056044246666379320) (lf 16712114389) (lf 16712114389))) (node (node (lf 10805747849) (lf 12482723875) (lf 10805747849) (lf 10805747849)) (node (lf 1531963) (lf 119859653066816) (lf 1531963) (lf 1531963)) (node (lf 123709890978005) (lf 8707854071681992327180) (lf 123709890978005) (lf 123709890978005)) (lf 68726792364093))) (node (node (node (lf 1335443) (lf 3490065) (lf 1335443) (lf 1335443)) (node (lf 1581217) (lf 105562780467216) (lf 1581217) (lf 1581217)) (node (lf 98531217785703672605851654) (lf 954868681635692608) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266164902) (lf 1359910) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2885902347) (lf 3375433) (lf 2885902347) (lf 2885902347)) (node (lf 1044936279962468488) (lf 8265006121918684200988) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 13893165199) (lf 7748299118475156291592) (lf 13893165199) (lf 13893165199)) (node (lf 16040943823) (lf 115462277578826) (lf 16040943823) (lf 16040943823))) (node (node (lf 5570256915) (lf 3539321) (lf 5570256915) (lf 5570256915)) (node (lf 1098981675118133396) (lf 9150485872852442087464) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 135804116066455) (lf 9003074032256896827400) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880247) (lf 115461874925636) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537361555) (lf 15033172003) (lf 10537361555) (lf 10537361555)) (node (lf 138001260044443) (lf 14630469708) (lf 138001260044443) (lf 138001260044443)) (node (lf 1843297) (lf 7453286327881157722132) (lf 1843297) (lf 1843297)) (lf 141304224522429))) (node (node (node (lf 11074084997) (lf 3195173) (lf 11074084997) (lf 11074084997)) (node (lf 10773348921001831055364) (lf 9150404794865009737744) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1477220814650114056) (lf 9150593976835685220424) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 128108474212521) (lf 9003056034351061729318) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 15944059559941) (lf 3391829) (lf 15944059559941) (lf 15944059559941)) (node (lf 25841409253391) (lf 954848890426392604) (lf 25841409253391) (lf 25841409253391)) (node (lf 63228026183699) (lf 7231889363602151653384) (lf 63228026183699) (lf 63228026183699)) (node (lf 7718199347) (lf 134155183489116) (lf 7718199347) (lf 7718199347))) (node (node (lf 1243039678052057092) (lf 927831143100301328) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 135801968418983) (lf 102266258800686) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139091) (lf 107761535320076) (lf 138003542139091) (lf 138003542139091)) (node (lf 141303956283625) (lf 127556905664586) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 85837127537679366701088780) (lf 100066497495094) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 16980091067) (lf 138552827412566) (lf 16980091067) (lf 16980091067)) (node (lf 1876163) (lf 8560280123490093989908) (lf 1876163) (lf 1876163)) (lf 974959))) (node (node (node (lf 11208302727) (lf 3457327) (lf 11208302727) (lf 11208302727)) (node (lf 100617059360903) (lf 8043537106642709839900) (lf 100617059360903) (lf 100617059360903)) (node (lf 99740291179273090748661770) (lf 1135043453861691468) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726059) (lf 101167015591986) (lf 15906726059) (lf 15906726059))) (node (node (lf 1140973575) (lf 3514795) (lf 1140973575) (lf 1140973575)) (node (lf 11289920813158002606098) (lf 113260972589096) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1744981) (lf 134149546344456) (lf 1744981) (lf 1744981)) (node (lf 68727597867093) (lf 120958225186866) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1237015) (lf 11275624488) (lf 1237015) (lf 1237015)) (node (lf 1515703) (lf 138550679928886) (lf 1515703) (lf 1515703)) (node (lf 51133398294605) (lf 8707709956493916209164) (lf 51133398294605) (lf 51133398294605)) (node (lf 16980599019) (lf 9003074085033454960744) (lf 16980599019) (lf 16980599019))) (node (node (lf 121508719730829) (lf 113262784528460) (lf 121508719730829) (lf 121508719730829)) (node (lf 1153027620096901280) (lf 954858784151928878) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 7047258181) (lf 127554355527716) (lf 7047258181) (lf 7047258181)) (lf 8658034753)))) (node (node (node (node (lf 1106053) (lf 3178761) (lf 1106053) (lf 1106053)) (node (lf 1318945) (lf 85771570872336) (lf 1318945) (lf 1318945)) (node (lf 125907571875973) (lf 1116994970222952506) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047274567) (lf 8707908128071660404772) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731907717) (lf 3506497) (lf 9731907717) (lf 9731907717)) (node (lf 92919941079177) (lf 7822203199355556839452) (lf 92919941079177) (lf 92919941079177)) (node (lf 12249124504285601153092) (lf 7748263089678137262088) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 138554371817700) (lf 129754989428796) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 9731956877) (lf 3539313) (lf 9731956877) (lf 9731956877)) (node (lf 16443220153) (lf 7822284270745919422504) (lf 16443220153) (lf 16443220153)) (node (lf 134704470204565) (lf 8560181037701221892104) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298276040563618513108) (lf 8707746011679214305340) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 828750302433935496) (lf 13087801408) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 32439015923739) (lf 138551351017536) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510733455517) (lf 91269397528596) (lf 121510733455517) (lf 121510733455517)) (lf 114852565098911132447113276))) (node (node (node (lf 872488965) (lf 3277077) (lf 872488965) (lf 872488965)) (node (lf 15101075617) (lf 116557896908816) (lf 15101075617) (lf 15101075617)) (node (lf 127008023109831) (lf 9150593972437638709312) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642341) (lf 134151559610406) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11476770955) (lf 3342667) (lf 11476770955) (lf 11476770955)) (node (lf 58827831894059) (lf 7822320292945868685340) (lf 58827831894059) (lf 58827831894059)) (node (lf 15101190289) (lf 9002677715489687502856) (lf 15101190289) (lf 15101190289)) (node (lf 16040714415) (lf 129755928952906) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013707411) (lf 3391869) (lf 12013707411) (lf 12013707411)) (node (lf 65424767508519) (lf 1116985074618302504) (lf 65424767508519) (lf 65424767508519)) (node (lf 135254360244374) (lf 81373255860236) (lf 135254360244374) (lf 135254360244374)) (node (lf 9150697582724241866934) (lf 134153572876356) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12550627475) (lf 1335408) (lf 12550627475) (lf 12550627475)) (node (lf 1126003273486385306) (lf 16912449612) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1585337444088905760) (lf 103364025614356) (lf 1585337444088905760) (lf 1585337444088905760)) (lf 139104127525053))) (node (node (node (lf 13221601413) (lf 3326245) (lf 13221601413) (lf 13221601413)) (node (lf 15369314469) (lf 900799095412162576) (lf 15369314469) (lf 15369314469)) (node (lf 13490512069) (lf 981901273039798348) (lf 13490512069) (lf 13490512069)) (node (lf 1049465172316979368) (lf 115460130095146) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9887797105876965343236) (lf 3490135) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1360147563759845390) (lf 9298140883638609985564) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 102158438020456222074355730) (lf 8707628889501600137224) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16443662515) (lf 7748479285549995622450) (lf 16443662515) (lf 16443662515))) (node (node (lf 1220755) (lf 10940022812) (lf 1220755) (lf 1220755)) (node (lf 1107986675685277846) (lf 116559910174766) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 138003542139035) (lf 127552744914956) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445854497302812360888) (lf 120960372670546) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 121506572230805) (lf 1135007172595253302) (lf 121506572230805) (lf 121506572230805)) (node (lf 139101174472861) (lf 15033303136) (lf 139101174472861) (lf 139101174472861)) (node (lf 1892547) (lf 6936723459416915230756) (lf 1892547) (lf 1892547)) (lf 2105583))) (node (node (node (lf 11208417415) (lf 3227955) (lf 11208417415) (lf 11208417415)) (node (lf 8486285992611741450374) (lf 9297915703657241051164) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129206509461643) (lf 9150593983432754987092) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846250155) (lf 1458226) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956875) (lf 3260771) (lf 9731956875) (lf 9731956875)) (node (lf 16308953267) (lf 123156577386536) (lf 16308953267) (lf 16308953267)) (node (lf 64327135158341) (lf 8560117987306438590472) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724936101522781798484) (lf 103366441533496) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1237139) (lf 837761900606865448) (lf 1237139) (lf 1237139)) (node (lf 12416639145) (lf 113262180548666) (lf 12416639145) (lf 12416639145)) (node (lf 51133398229021) (lf 8560172032700990390284) (lf 51133398229021) (lf 51133398229021)) (lf 16846315707)) (node (node (lf 8117414157133615939724) (lf 123158389325900) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 581699) (lf 1135002771931103278) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 7453286336677250744356) (lf 7315693605) (lf 7315693605)) (lf 17249050873)))) (node (node (node (node (lf 1597573) (lf 3326217) (lf 1597573) (lf 1597573)) (node (lf 4362346513) (lf 92368640737296) (lf 4362346513) (lf 4362346513)) (node (lf 1026930679425286276) (lf 9150485886046581620800) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577798375) (lf 6936741474914936373286) (lf 16577798375) (lf 16577798375))) (node (node (lf 13490069641) (lf 3195205) (lf 13490069641) (lf 13490069641)) (node (lf 101716168319113) (lf 7084369465202851627036) (lf 101716168319113) (lf 101716168319113)) (node (lf 1695823) (lf 8707493781512778776584) (lf 1695823) (lf 1695823)) (node (lf 16913375460) (lf 120959433146436) (lf 16913375460) (lf 16913375460))) (node (node (lf 10805715085) (lf 3309941) (lf 10805715085) (lf 10805715085)) (node (lf 12684927125) (lf 9150449844055423057960) (lf 12684927125) (lf 12684927125)) (node (lf 1098995421161226388) (lf 8707809033486695284744) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7986896951) (lf 8707773033276978577468) (lf 7986896951) (lf 7986896951))) (node (node (lf 101165808402568) (lf 622659) (lf 101165808402568) (lf 101165808402568)) (node (lf 11585104750433446281242) (lf 119860189937736) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 139103322218653) (lf 103364025614356) (lf 139103322218653) (lf 139103322218653)) (lf 139105067245757))) (node (node (node (lf 1409392645) (lf 3490077) (lf 1409392645) (lf 1409392645)) (node (lf 417827) (lf 9664593936) (lf 417827) (lf 417827)) (node (lf 8486430125394151096454) (lf 963880277192048712) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500509225) (lf 9002839861568947552294) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11476885643) (lf 3408207) (lf 11476885643) (lf 11476885643)) (node (lf 129205167055019) (lf 1008892084881031196) (lf 129205167055019) (lf 129205167055019)) (node (lf 15034073232) (lf 90169080578056) (lf 15034073232) (lf 15034073232)) (node (lf 1657386792662171752) (lf 129756465823826) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 12013756563) (lf 3359103) (lf 12013756563) (lf 12013756563)) (node (lf 11437512781245968695334) (lf 9298113868637915480104) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 67626206978131) (lf 8707601870102859120652) (lf 67626206978131) (lf 67626206978131)) (node (lf 13872528070710259515496) (lf 9003074065242245660740) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14698373275) (lf 16644595832) (lf 14698373275) (lf 14698373275)) (node (lf 68723839311931) (lf 138552290541646) (lf 68723839311931) (lf 68723839311931)) (node (lf 140752589652128) (lf 9002902902068126203924) (lf 140752589652128) (lf 140752589652128)) (lf 9445872513899808129212))) (node (node (node (lf 7231862348606289805445) (lf 3309863) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 30239724199943) (lf 954842293356625936) (lf 30239724199943) (lf 30239724199943)) (node (lf 128106595147913) (lf 1135023662652096588) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925227) (lf 129753781469226) (lf 1925227) (lf 1925227))) (node (node (lf 702640716170477700) (lf 3490139) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 96218677297294) (lf 1134992876326748188) (lf 96218677297294) (lf 96218677297294)) (node (lf 133605361361107) (lf 107761266884616) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846315699) (lf 108863597101106) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537312389) (lf 107212853313564) (lf 10537312389) (lf 10537312389)) (node (lf 35737953558569) (lf 138550143057966) (lf 35737953558569) (lf 35737953558569)) (node (lf 1126020867820241050) (lf 7231952416195958210572) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 1153058410180968632) (lf 127558113624156) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 88521223348365) (lf 107214866579514) (lf 88521223348365) (lf 88521223348365)) (node (lf 1441187618913452064) (lf 16912449648) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 1925283) (lf 93469494558756) (lf 1925283) (lf 1925283)) (lf 140754267586798))) (node (node (node (lf 22541129293831) (lf 3359031) (lf 22541129293831) (lf 22541129293831)) (node (lf 31338833174565) (lf 105563585773596) (lf 31338833174565) (lf 31338833174565)) (node (lf 1053962173196812426) (lf 1117015860944175200) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 68727060930667) (lf 103366441533496) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11745222795) (lf 3260777) (lf 11745222795) (lf 11745222795)) (node (lf 12685090995) (lf 7822203205952626606120) (lf 12685090995) (lf 12685090995)) (node (lf 51132995510293) (lf 7748479262460251439112) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712114419) (lf 8707746009480191049784) (lf 16712114419) (lf 16712114419))) (node (node (lf 12282159251) (lf 981877088682983464) (lf 12282159251) (lf 12282159251)) (node (lf 16711688377) (lf 12483166266) (lf 16711688377) (lf 16711688377)) (node (lf 53332555767837) (lf 8117477196528920117260) (lf 53332555767837) (lf 53332555767837)) (lf 9298289549712696230074)) (node (node (lf 270351) (lf 138551552344140) (lf 270351) (lf 270351)) (node (lf 1630403) (lf 9298167915131978907694) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 9002839860469435924516) (lf 15906709733) (lf 15906709733)) (lf 17249018049))))) (node (node (node (node (node (lf 90117) (lf 3195139) (lf 90117) (lf 90117)) (node (lf 1319067) (lf 1135023667417153620) (lf 1319067) (lf 1319067)) (node (lf 55531042054213) (lf 9150485880549023481910) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906676933) (lf 108862657576996) (lf 15906676933) (lf 15906676933))) (node (node (lf 9740205152082650513412) (lf 3178813) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 57727112241161) (lf 117658213859356) (lf 57727112241161) (lf 57727112241161)) (node (lf 59929625469003) (lf 6051162634893771505672) (lf 59929625469003) (lf 59929625469003)) (node (lf 68727060930637) (lf 129754720993336) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7600842263877932630150) (lf 3285391) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12685041813) (lf 7084387486198430908456) (lf 12685041813) (lf 12685041813)) (node (lf 134705007206611) (lf 7453367386077380771848) (lf 134705007206611) (lf 134705007206611)) (node (lf 16980582645) (lf 115461069619256) (lf 16980582645) (lf 16980582645))) (node (node (lf 10134659209) (lf 11678277678) (lf 10134659209) (lf 10134659209)) (node (lf 136902151184553) (lf 113262583201856) (lf 136902151184553) (lf 136902151184553)) (node (lf 51132995575837) (lf 129751768203276) (lf 51132995575837) (lf 51132995575837)) (lf 68727329366109))) (node (node (node (lf 1204363) (lf 3375377) (lf 1204363) (lf 1204363)) (node (lf 12953329821) (lf 95667175669776) (lf 12953329821) (lf 12953329821)) (node (lf 56630687899719) (lf 1116998268757835840) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577781959) (lf 107763280150566) (lf 16577781959) (lf 16577781959))) (node (node (lf 1812045835) (lf 3260743) (lf 1812045835) (lf 1812045835)) (node (lf 1044936279962468516) (lf 7822284264148849655836) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 16040714443) (lf 6936642379230459625480) (lf 16040714443) (lf 16040714443)) (node (lf 7584210991) (lf 1622086) (lf 7584210991) (lf 7584210991))) (node (node (lf 1812111379) (lf 3449251) (lf 1812111379) (lf 1812111379)) (node (lf 1098981675520901284) (lf 8043681228427855724584) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 12618104419007622332438) (lf 134149546344456) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16712130775) (lf 8707854098070271393852) (lf 16712130775) (lf 16712130775))) (node (node (lf 6107144219) (lf 14362632278) (lf 6107144219) (lf 6107144219)) (node (lf 103916399583387) (lf 13825065036) (lf 103916399583387) (lf 103916399583387)) (node (lf 1135030266232520860) (lf 129752305074196) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 141304224719069))) (node (node (node (lf 4630814725) (lf 3490079) (lf 4630814725) (lf 4630814725)) (node (lf 1351717) (lf 9297942718657935556624) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 954873079682203720) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108608430249) (lf 120957419880486) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 15944059559947) (lf 3162451) (lf 15944059559947) (lf 15944059559947)) (node (lf 1053937981793255562) (lf 9150512887853136592924) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 63227757764691) (lf 8560036922513145774088) (lf 63227757764691) (lf 63227757764691)) (node (lf 7852679251) (lf 1998964) (lf 7852679251) (lf 7852679251))) (node (node (lf 1243008891726479364) (lf 3506559) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 101717107859607) (lf 1116985074618597416) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765696388745191374874) (lf 97865930522636) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 13872528070710125199416) (lf 134153707094086) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 51129237020685) (lf 95662612439086) (lf 51129237020685) (lf 51129237020685)) (node (lf 106115557187741) (lf 123159664394326) (lf 106115557187741) (lf 106115557187741)) (node (lf 1892581) (lf 127553281785876) (lf 1892581) (lf 1892581)) (lf 1056879))) (node (node (node (lf 4765048839) (lf 3309867) (lf 4765048839) (lf 4765048839)) (node (lf 127005338443943) (lf 7084306414808068325404) (lf 127005338443943) (lf 127005338443943)) (node (lf 1044945627757707400) (lf 1135030259721961548) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040960235) (lf 127554758180906) (lf 16040960235) (lf 16040960235))) (node (node (lf 85771571798148) (lf 3440993) (lf 85771571798148) (lf 85771571798148)) (node (lf 1466419) (lf 105564391079976) (lf 1466419) (lf 1466419)) (node (lf 8929188018558074372242) (lf 120955406614536) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528306159701) (lf 9002920932959310135346) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1745045) (lf 1008913529384468508) (lf 1745045) (lf 1745045)) (node (lf 1405189058732695592) (lf 123157516910646) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 53332555817037) (lf 7231970430594467725324) (lf 53332555817037) (lf 53332555817037)) (node (lf 8255135803) (lf 134156257230956) (lf 8255135803) (lf 8255135803))) (node (node (lf 103914386137229) (lf 1116994973108994106) (lf 103914386137229) (lf 103914386137229)) (node (lf 141300197728441) (lf 8265042160611307880494) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876069) (lf 115459727441956) (lf 1876069) (lf 1876069)) (lf 8658067521)))) (node (node (node (node (lf 548871) (lf 3293443) (lf 548871) (lf 548871)) (node (lf 1269903) (lf 1135026965952036954) (lf 1269903) (lf 1269903)) (node (lf 97926681115943859833552900) (lf 8265105215404137693238) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369543845) (lf 127554355527716) (lf 15369543845) (lf 15369543845))) (node (node (lf 110510650499207) (lf 3408193) (lf 110510650499207) (lf 110510650499207)) (node (lf 57728185999369) (lf 136349911810076) (lf 57728185999369) (lf 57728185999369)) (node (lf 51132458639373) (lf 7231754255613330292744) (lf 51132458639373) (lf 51132458639373)) (node (lf 13429788191944845590604) (lf 1540156) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1224996691971784712) (lf 3457393) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 16443138197) (lf 9297996775047603634216) (lf 16443138197) (lf 16443138197)) (node (lf 134704470319253) (lf 8707745983091911983112) (lf 134704470319253) (lf 134704470319253)) (node (lf 16980549861) (lf 7453367414664683094076) (lf 16980549861) (lf 16980549861))) (node (node (lf 12416458901) (lf 12483584058) (lf 12416458901) (lf 12416458901)) (node (lf 33539064487979) (lf 123158187999296) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103322218715) (lf 8707908114877520871436) (lf 139103322218715) (lf 139103322218715)) (lf 114852675792889672658419804))) (node (node (node (lf 1597587) (lf 3522833) (lf 1597587) (lf 1597587)) (node (lf 1843361) (lf 109960827043856) (lf 1843361) (lf 1843361)) (node (lf 98531217821732469624815622) (lf 9150539929242110165056) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 120957419880486) (lf 1908841) (lf 1908841))) (node (node (lf 5033517067) (lf 3424585) (lf 5033517067) (lf 5033517067)) (node (lf 1044936279962452104) (lf 864776897878818844) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1071970524325265550) (lf 81372987424776) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16040943791) (lf 1654858) (lf 16040943791) (lf 16040943791))) (node (node (lf 5570453523) (lf 3187075) (lf 5570453523) (lf 5570453523)) (node (lf 1098981675520786580) (lf 9298059825442386935848) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 135254360342726) (lf 6051198665889813790732) (lf 135254360342726) (lf 135254360342726)) (node (lf 16577781975) (lf 120959433146436) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537361547) (lf 15033720928) (lf 10537361547) (lf 10537361547)) (node (lf 846779546229620890) (lf 15033172044) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 193522637217884) (lf 97866467393556) (lf 193522637217884) (lf 193522637217884)) (lf 139104664527069))) (node (node (node (lf 13221568645) (lf 3227941) (lf 13221568645) (lf 13221568645)) (node (lf 10773348921001831055364) (lf 864770298393133072) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12101532526851584983048) (lf 1117002666804641864) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 136904835670185) (lf 101166478721066) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 42332338626565) (lf 3424597) (lf 42332338626565) (lf 42332338626565)) (node (lf 61026049810471) (lf 9150539909450900865052) (lf 61026049810471) (lf 61026049810471)) (node (lf 102158438020456222141603906) (lf 7453250292487068925960) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577896691) (lf 129757942218856) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182981046450943836164) (lf 954852740864573456) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135801968320663) (lf 105564793733166) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510733439131) (lf 111060070252556) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905641238713) (lf 129755928952906) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 85837127663781805736280084) (lf 927841589735833654) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139100906021021) (lf 14630649946) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876131) (lf 9003056024455457079316) (lf 1876131) (lf 1876131)) (lf 1720445434587955310))) (node (node (node (lf 13355786375) (lf 3506479) (lf 13355786375) (lf 13355786375)) (node (lf 127005338427527) (lf 8264898035527627112476) (lf 127005338427527) (lf 127005338427527)) (node (lf 99740291233316286277107722) (lf 9298113889528636407886) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943819) (lf 103366038880306) (lf 16040943819) (lf 16040943819))) (node (node (lf 3154255887) (lf 3539297) (lf 3154255887) (lf 3154255887)) (node (lf 11289920815357025861650) (lf 116559507521576) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 51132995625029) (lf 6936777487219280986120) (lf 51132995625029) (lf 51132995625029)) (node (lf 112434676557187077582389332) (lf 127555295051826) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 3691175955) (lf 11274838056) (lf 3691175955) (lf 3691175955)) (node (lf 16711622839) (lf 105565599039546) (lf 16711622839) (lf 16711622839)) (node (lf 68725718605909) (lf 7453367388276404027404) (lf 68725718605909) (lf 68725718605909)) (lf 16980599003)) (node (node (lf 6936696433977169445004) (lf 116561319460940) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 140750441906336) (lf 963865983540887598) (lf 140750441906336) (lf 140750441906336)) (node (lf 7047258149) (lf 129753378816036) (lf 7047258149) (lf 7047258149)) (lf 8657969249)))) (node (node (node (node (lf 1138821) (lf 3211529) (lf 1138821) (lf 1138821)) (node (lf 2214830097) (lf 7084252365015470014480) (lf 2214830097) (lf 2214830097)) (node (lf 125908377182341) (lf 9150539925943575281722) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047274535) (lf 9003056033251550101540) (lf 7047274535) (lf 7047274535))) (node (node (lf 11342520453) (lf 3522881) (lf 11342520453) (lf 11342520453)) (node (lf 128104447402149) (lf 8264925057125391384604) (lf 128104447402149) (lf 128104447402149)) (node (lf 12249052438445024641036) (lf 76974940848136) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 15906717924) (lf 134153036005436) (lf 15906717924) (lf 15906717924))) (node (node (lf 9731956873) (lf 3178869) (lf 9731956873) (lf 9731956873)) (node (lf 12416491669) (lf 7896071247040891846696) (lf 12416491669) (lf 12416491669)) (node (lf 1098999269653364932) (lf 111059801817096) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2023543) (lf 108864268189756) (lf 2023543) (lf 2023543))) (node (node (lf 87970997764232) (lf 13423108168) (lf 87970997764232) (lf 87970997764232)) (node (lf 67623924949035) (lf 13422395464) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103053766813) (lf 93468420816916) (lf 139103053766813) (lf 139103053766813)) (lf 114852675792886373586534460))) (node (node (node (lf 1409359877) (lf 3293461) (lf 1409359877) (lf 1409359877)) (node (lf 303139) (lf 117657408552976) (lf 303139) (lf 303139)) (node (lf 118211393151111) (lf 9298167925027583557696) (lf 118211393151111) (lf 118211393151111)) (node (lf 66528037642313) (lf 97867675353126) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13624254603) (lf 3391821) (lf 13624254603) (lf 13624254603)) (node (lf 10994736874783047434250) (lf 9150485866255372320796) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 15101141137) (lf 6125057697579801018376) (lf 15101141137) (lf 15101141137)) (node (lf 1076488969238724782) (lf 1720402) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14161191059) (lf 3416479) (lf 14161191059) (lf 14161191059)) (node (lf 30239992635415) (lf 8265096200508301541416) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108003719927611542) (lf 90169349013516) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2039929) (lf 8560280149878373056580) (lf 2039929) (lf 2039929))) (node (node (lf 14698111123) (lf 917571) (lf 14698111123) (lf 14698111123)) (node (lf 1126002723126591642) (lf 123159127523406) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 193522637217824) (lf 107762072190996) (lf 193522637217824) (lf 193522637217824)) (lf 9445872513900345131228))) (node (node (node (lf 11074183301) (lf 3162407) (lf 11074183301) (lf 11074183301)) (node (lf 1026913085091496068) (lf 7822320286348798918672) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 128106595147973) (lf 1008922871206674508) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150634525732254580904) (lf 1392682) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 9887797112474035109892) (lf 3359067) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 96218744414351) (lf 9150593952646429409308) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410953392339) (lf 97865662087176) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880275) (lf 103366038880306) (lf 16577880275) (lf 16577880275))) (node (node (lf 14295408787) (lf 10469531676) (lf 14295408787) (lf 14295408787)) (node (lf 1107986675685179542) (lf 123156980039726) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 120410684874907) (lf 134149814779916) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153058410315284664) (lf 127557442535506) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 103914386186381) (lf 864793393975787578) (lf 103914386186381) (lf 103914386186381)) (node (lf 16980091037) (lf 136354475212896) (lf 16980091037) (lf 16980091037)) (node (lf 1892515) (lf 91270471270436) (lf 1892515) (lf 1892515)) (lf 2056439))) (node (node (node (lf 13355901063) (lf 3277107) (lf 13355901063) (lf 13355901063)) (node (lf 8486322021408760414342) (lf 95667980976156) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1053962173398212802) (lf 1117009263874408532) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15772246187) (lf 120958225186866) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731956871) (lf 3309923) (lf 9731956871) (lf 9731956871)) (node (lf 12550824083) (lf 11275206696) (lf 12550824083) (lf 12550824083)) (node (lf 46734814781461) (lf 7231970428395444469768) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724936103172250566740) (lf 8560136028093227171896) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1237127) (lf 864783498371137576) (lf 1237127) (lf 1237127)) (node (lf 16711622839) (lf 116560715481146) (lf 16711622839) (lf 16711622839)) (node (lf 68725718605853) (lf 8707745985290935238668) (lf 68725718605853) (lf 68725718605853)) (lf 16846250203)) (node (node (lf 8117414155484147122316) (lf 10939662412) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 614467) (lf 9298086850338686091310) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 97867541135396) (lf 7852564549) (lf 7852564549)) (lf 17249050849)))) (node (node (node (node (lf 1138823) (lf 3178765) (lf 1138823) (lf 1138823)) (node (lf 6509830161) (lf 6715371526736136437776) (lf 6509830161) (lf 6509830161)) (node (lf 8412670170696942895236) (lf 954868679756578880) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257863) (lf 8707628905994274553894) (lf 15638257863) (lf 15638257863))) (node (node (lf 110512261177481) (lf 3260741) (lf 110512261177481) (lf 110512261177481)) (node (lf 128105521160357) (lf 7822239228152575868956) (lf 128105521160357) (lf 128105521160357)) (node (lf 1504262753983479878) (lf 6051198663690790535176) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 1957999) (lf 127556503011396) (lf 1957999) (lf 1957999))) (node (node (lf 10805715081) (lf 3342709) (lf 10805715081) (lf 10805715081)) (node (lf 16443220133) (lf 9298023796645367906344) (lf 16443220133) (lf 16443220133)) (node (lf 1098999269653250196) (lf 9002956938666584981512) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 7986798647) (lf 115461338054716) (lf 7986798647) (lf 7986798647))) (node (node (lf 101165808386184) (lf 1597516) (lf 101165808386184) (lf 101165808386184)) (node (lf 11585104750433446215706) (lf 123158724870216) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 139103053717661) (lf 107762072190996) (lf 139103053717661) (lf 139103053717661)) (lf 139105067180253))) (node (node (node (lf 2483134469) (lf 3522845) (lf 2483134469) (lf 2483134469)) (node (lf 1351843) (lf 136349106503696) (lf 1351843) (lf 1351843)) (node (lf 8486466154191170060422) (lf 109958679593032) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807456308923179341512744) (lf 103365233573926) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13624369291) (lf 3440975) (lf 13624369291) (lf 13624369291)) (node (lf 129204361715851) (lf 85769423781916) (lf 129204361715851) (lf 129204361715851)) (node (lf 123159128375440) (lf 8560027915313891016712) (lf 123159128375440) (lf 123159128375440)) (node (lf 1657395039200723052) (lf 134154512400466) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 14161240211) (lf 3383707) (lf 14161240211) (lf 14161240211)) (node (lf 11437512781245968695318) (lf 8265123222106065813544) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 67626072694859) (lf 91268860657676) (lf 67626072694859) (lf 67626072694859)) (node (lf 113643749955258445950943288) (lf 111063962566726) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 8043618171440365453450) (lf 16912449571) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860061) (lf 123159530176596) (lf 68723570860061) (lf 68723570860061)) (node (lf 876645) (lf 111060607123476) (lf 876645) (lf 876645)) (lf 9335178535360133824700))) (node (node (node (lf 1105927) (lf 3424553) (lf 1105927) (lf 1105927)) (node (lf 56628540203047) (lf 9298113855443775946768) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638012101) (lf 1008926169741606988) (lf 15638012101) (lf 15638012101)) (node (lf 8255283307) (lf 134151828045866) (lf 8255283307) (lf 8255283307))) (node (node (lf 702640716170477700) (lf 3539291) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 130853629149350) (lf 9298275991627431346204) (lf 130853629149350) (lf 130853629149350)) (node (lf 120410819158163) (lf 108860778528776) (lf 120410819158163) (lf 120410819158163)) (node (lf 16309182643) (lf 8117459203021131530290) (lf 16309182643) (lf 16309182643))) (node (node (lf 1286293) (lf 927831143905607708) (lf 1286293) (lf 1286293)) (node (lf 66524816023607) (lf 105565330604086) (lf 66524816023607) (lf 66524816023607)) (node (lf 1126020867820175514) (lf 7453313345080875483148) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 2056315) (lf 129757136912476) (lf 2056315) (lf 2056315))) (node (node (lf 121506840682645) (lf 927843788759089210) (lf 121506840682645) (lf 121506840682645)) (node (lf 1441222253865304120) (lf 138555109113976) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 1990851) (lf 97867541135396) (lf 1990851) (lf 1990851)) (lf 2105473))) (node (node (node (lf 40133315338247) (lf 3424567) (lf 40133315338247) (lf 40133315338247)) (node (lf 22542605918217) (lf 109961632350236) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634058124478159274122) (lf 1135030259722092640) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129722712141) (lf 107764488110136) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 13892706443) (lf 3178861) (lf 13892706443) (lf 13892706443)) (node (lf 12416606373) (lf 9150368779262130241576) (lf 12416606373) (lf 12416606373)) (node (lf 64327672045589) (lf 103363220307976) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980549875) (lf 9002893914660080746552) (lf 16980549875) (lf 16980549875))) (node (node (lf 14429642899) (lf 1008898686447255592) (lf 14429642899) (lf 14429642899)) (node (lf 1515689) (lf 136351925076026) (lf 1515689) (lf 1515689)) (node (lf 68725987057741) (lf 8707773006888699510796) (lf 68725987057741) (lf 68725987057741)) (lf 2072701)) (node (node (lf 221207) (lf 954876381639639118) (lf 221207) (lf 221207)) (node (lf 1663171) (lf 9298276001523035996206) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 107763145932836) (lf 16443580645) (lf 16443580645)) (lf 17248821441))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (node (lf 1319063) (lf 117658683834454) (lf 1319063) (lf 1319063)) (node (lf 46734143692805) (lf 954863182198439990) (lf 46734143692805) (lf 46734143692805)) (node (lf 15906676901) (lf 111061680865316) (lf 15906676901) (lf 15906676901))) (node (node (lf 9740205152083120300038) (lf 3277117) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 31338833158153) (lf 119857237147676) (lf 31338833158153) (lf 31338833158153)) (node (lf 51132458688525) (lf 6272523563778688778248) (lf 51132458688525) (lf 51132458688525)) (node (lf 13429788193594314408036) (lf 134152767569976) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1187857) (lf 3375473) (lf 1187857) (lf 1187857)) (node (lf 16443220147) (lf 7379535391378320605224) (lf 16443220147) (lf 16443220147)) (node (lf 121510330785941) (lf 7748515291257270468616) (lf 121510330785941) (lf 121510330785941)) (node (lf 136905641205973) (lf 127555697705016) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12416376981) (lf 11677491246) (lf 12416376981) (lf 12416376981)) (node (lf 16711688377) (lf 116561118134336) (lf 16711688377) (lf 16711688377)) (node (lf 68725718556701) (lf 134149814779916) (lf 68725718556701) (lf 68725718556701)) (lf 68727329366077))) (node (node (node (lf 1335435) (lf 3440913) (lf 1335435) (lf 1335435)) (node (lf 15100813469) (lf 100065222246416) (lf 15100813469) (lf 15100813469)) (node (lf 47833655336967) (lf 1135012667535753280) (lf 47833655336967) (lf 47833655336967)) (node (lf 16577781927) (lf 111061815083046) (lf 16577781927) (lf 16577781927))) (node (node (lf 2885787659) (lf 3293511) (lf 2885787659) (lf 2885787659)) (node (lf 1044928033423917192) (lf 7896071240443822080028) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13893197967) (lf 7231790284410349322248) (lf 13893197967) (lf 13893197967)) (node (lf 7449927727) (lf 120959567364166) (lf 7449927727) (lf 7449927727))) (node (node (lf 3422724115) (lf 3473785) (lf 3422724115) (lf 3422724115)) (node (lf 1098981675520901268) (lf 8265042157312772997160) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 135804116164807) (lf 8707854069482969071624) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130743) (lf 108864805060676) (lf 16712130743) (lf 16712130743))) (node (node (lf 3959644179) (lf 14362894422) (lf 3959644179) (lf 3959644179)) (node (lf 102816351084699) (lf 14227767372) (lf 102816351084699) (lf 102816351084699)) (node (lf 1135028616763703452) (lf 134150351650836) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 141304224653533))) (node (node (node (lf 9463472261) (lf 3522847) (lf 9463472261) (lf 9463472261)) (node (lf 1315073083908046852) (lf 7084369458605781860368) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 57729259986953) (lf 9150539933640156676168) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835899593) (lf 127554489745446) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 42332338626571) (lf 3277139) (lf 42332338626571) (lf 42332338626571)) (node (lf 1053944578863022218) (lf 8043735265026314502172) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 47834460741651) (lf 93467615510536) (lf 47834460741651) (lf 47834460741651)) (node (lf 7852679219) (lf 127558113624156) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182981046450943836164) (lf 3539327) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135802102669479) (lf 9298275998224501112872) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765696388745191309338) (lf 101164465455116) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 136905775554793) (lf 115462277578826) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 51131384569877) (lf 107214061273134) (lf 51131384569877) (lf 51131384569877)) (node (lf 139101174472891) (lf 14362214486) (lf 139101174472891) (lf 139101174472891)) (node (lf 1925349) (lf 129752305074196) (lf 1925349) (lf 1925349)) (lf 1007735))) (node (node (node (lf 9597689991) (lf 3326251) (lf 9597689991) (lf 9597689991)) (node (lf 100616656707719) (lf 7379454319987958022172) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663051) (lf 136347495825484) (lf 1663051) (lf 1663051)) (node (lf 16846266603) (lf 129753781469226) (lf 16846266603) (lf 16846266603))) (node (node (lf 1171471) (lf 3473761) (lf 1171471) (lf 1171471)) (node (lf 63225878437907) (lf 109962437656616) (lf 63225878437907) (lf 63225878437907)) (node (lf 8929206032956583854226) (lf 127552476479496) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727329415253) (lf 115460666966066) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10537312389) (lf 1134996726765027356) (lf 10537312389) (lf 10537312389)) (node (lf 12953526455) (lf 12214730806) (lf 12953526455) (lf 12953526455)) (node (lf 68725987057755) (lf 7453331359479384997900) (lf 68725987057755) (lf 68725987057755)) (node (lf 114248065300118170422165562) (lf 8707908158857985982556) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 121506572181645) (lf 1135012670153392192) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115490054304) (lf 9298059828740921819182) (lf 106115490054304) (lf 106115490054304)) (node (lf 7315726437) (lf 1343524) (lf 7315726437) (lf 7315726437)) (lf 8658034801)))) (node (node (node (node (lf 155659) (lf 3318163) (lf 155659) (lf 155659)) (node (lf 1237135) (lf 136350381572208) (lf 1237135) (lf 1237135)) (node (lf 125908377215173) (lf 963870383332311094) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074085041038983332) (lf 129753378816036) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11342520455) (lf 3440961) (lf 11342520455) (lf 11342520455)) (node (lf 10920940896786378440712) (lf 138548935098396) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 59928551661581) (lf 7305541231908302716936) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429788193594314358860) (lf 120958896275516) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 1224996691971768328) (lf 3482023) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 12685090981) (lf 7379562412976084877352) (lf 12685090981) (lf 12685090981)) (node (lf 134705007206597) (lf 9002893888271801679880) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980549845) (lf 107764756545596) (lf 16980549845) (lf 16980549845))) (node (node (lf 12416360585) (lf 12482797626) (lf 12416360585) (lf 12416360585)) (node (lf 67624059232299) (lf 12885819456) (lf 67624059232299) (lf 67624059232299)) (node (lf 123709890977949) (lf 90169885884436) (lf 123709890977949) (lf 123709890977949)) (lf 114852675792889672658288700))) (node (node (node (lf 7158066364012550996100) (lf 3178773) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12953329809) (lf 9664299024) (lf 12953329809) (lf 12953329809)) (node (lf 118211393167559) (lf 9298113881832055013440) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642343) (lf 127554489745446) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9597722763) (lf 3162443) (lf 9597722763) (lf 9597722763)) (node (lf 1400875) (lf 9150449837458353291292) (lf 1400875) (lf 1400875)) (node (lf 15101190345) (lf 8117233999950018412552) (lf 15101190345) (lf 15101190345)) (node (lf 16040911055) (lf 120959835799626) (lf 16040911055) (lf 16040911055))) (node (node (lf 10134659219) (lf 3219847) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 954855485617045544) (lf 1499191) (lf 1499191)) (node (lf 118211594469526) (lf 81373255860236) (lf 118211594469526) (lf 118211594469526)) (node (lf 16577781943) (lf 127556503011396) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550643867) (lf 15033172035) (lf 12550643867) (lf 12550643867)) (node (lf 1126003273486450858) (lf 917580) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 193520556802080) (lf 101165002326036) (lf 193520556802080) (lf 193520556802080)) (lf 139104664527037))) (node (node (node (lf 10000375941) (lf 3260709) (lf 10000375941) (lf 10000375941)) (node (lf 1315106069256880132) (lf 8265006115321614434320) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1477237857281687560) (lf 954876376337989708) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 1117020816129425608) (lf 103365502009386) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 42333143965709) (lf 3408215) (lf 42333143965709) (lf 42333143965709)) (node (lf 1360147563759878182) (lf 9298113862040845713436) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 102158438002440724053245970) (lf 93467615510536) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846332147) (lf 134155988795496) (lf 16846332147) (lf 16846332147))) (node (node (lf 1243039678521843716) (lf 756694358065217564) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 828762948696850582) (lf 109962840309806) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 138003542139083) (lf 1146892) (lf 138003542139083) (lf 138003542139083)) (node (lf 141303956185273) (lf 134153975529546) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 85837127663781805736280076) (lf 954863187500105782) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953559197) (lf 136354072559706) (lf 12953559197) (lf 12953559197)) (node (lf 1925351) (lf 91270471270436) (lf 1925351) (lf 1925351)) (lf 2105595))) (node (node (node (lf 11208351879) (lf 3522863) (lf 11208351879) (lf 11208351879)) (node (lf 6715398561535624495238) (lf 756690506821730332) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 129207314800843) (lf 8265123246295321624660) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943787) (lf 107764085456946) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301739535) (lf 3162467) (lf 5301739535) (lf 5301739535)) (node (lf 12550856883) (lf 117659019165736) (lf 12550856883) (lf 12550856883)) (node (lf 64327672045651) (lf 97865662087176) (lf 64327672045651) (lf 64327672045651)) (node (lf 13724936103172250681444) (lf 129754318340146) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5838659603) (lf 13087604776) (lf 5838659603) (lf 5838659603)) (node (lf 106115288719529) (lf 109963645616186) (lf 106115288719529) (lf 106115288719529)) (node (lf 51133398294557) (lf 107761535320076) (lf 51133398294557) (lf 51133398294557)) (lf 16980598971)) (node (node (lf 8117288054694580748428) (lf 117660831105100) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 140750441873568) (lf 1008901980485681198) (lf 140750441873568) (lf 140750441873568)) (node (lf 7852630117) (lf 134151425392676) (lf 7852630117) (lf 7852630117)) (lf 8657969217)))) (node (node (node (node (lf 1204357) (lf 3227913) (lf 1204357) (lf 1204357)) (node (lf 4362346525) (lf 7822122127965194256400) (lf 4362346525) (lf 4362346525)) (node (lf 1026937276696404162) (lf 7822320312737077985344) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 6912794663) (lf 9003074047650059616292) (lf 6912794663) (lf 6912794663))) (node (node (lf 13490004101) (lf 3547567) (lf 13490004101) (lf 13490004101)) (node (lf 101716168335497) (lf 9150368772665060474908) (lf 101716168335497) (lf 101716168335497)) (node (lf 12249124504285601153036) (lf 8117197971152999383048) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16913375466) (lf 111063828348996) (lf 16913375466) (lf 16913375466))) (node (node (lf 88520417976457) (lf 3228021) (lf 88520417976457) (lf 88520417976457)) (node (lf 16443187365) (lf 8265006128515753967656) (lf 16443187365) (lf 16443187365)) (node (lf 990909030104334484) (lf 8707773004689676255240) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8121147479) (lf 111063291478076) (lf 8121147479) (lf 8121147479))) (node (node (lf 101165808402580) (lf 13423370312) (lf 101165808402580) (lf 101165808402580)) (node (lf 67623924883483) (lf 116561655005256) (lf 67623924883483) (lf 67623924883483)) (node (lf 139103322218709) (lf 97866467393556) (lf 139103322218709) (lf 139103322218709)) (lf 139105067245805))) (node (node (node (lf 2483101701) (lf 3326229) (lf 2483101701) (lf 2483101701)) (node (lf 319523) (lf 119856431841296) (lf 319523) (lf 319523)) (node (lf 8486466157489772093634) (lf 1116998268758130752) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 66528037642281) (lf 101166210285606) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476787339) (lf 3490125) (lf 11476787339) (lf 11476787339)) (node (lf 10994736881380117200906) (lf 954848888547278876) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 15034073288) (lf 90169080578056) (lf 15034073288) (lf 15034073288)) (node (lf 62129856946281) (lf 120960372670546) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013723795) (lf 3506557) (lf 12013723795) (lf 12013723795)) (node (lf 65424633258023) (lf 954855487496159272) (lf 65424633258023) (lf 65424633258023)) (node (lf 1794139) (lf 90169349013516) (lf 1794139) (lf 1794139)) (node (lf 66528440295481) (lf 8707908145663846449220) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12550627467) (lf 1597552) (lf 12550627467) (lf 12550627467)) (node (lf 1548349) (lf 13825343566) (lf 1548349) (lf 1548349)) (node (lf 17248821469) (lf 8560172037099036901396) (lf 17248821469) (lf 17248821469)) (lf 9445872513900345131196))) (node (node (node (lf 13221666949) (lf 3227943) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 954842291477512208) (lf 1368103) (lf 1368103)) (node (lf 15638012103) (lf 116555749425228) (lf 15638012103) (lf 15638012103)) (node (lf 1117020816129196200) (lf 120957688315946) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 86321394720907) (lf 3391835) (lf 86321394720907) (lf 86321394720907)) (node (lf 131403384971431) (lf 9298167905236374257692) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605092925651) (lf 101164197019656) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880243) (lf 8117414167024857743410) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537312403) (lf 864776894657355804) (lf 10537312403) (lf 10537312403)) (node (lf 1107986125593821334) (lf 11677859886) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1126020867820241098) (lf 6936777489418304241676) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1121531563521933496) (lf 129756465823826) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 121506572230797) (lf 900822190994817082) (lf 121506572230797) (lf 121506572230797)) (node (lf 1135012671898730652) (lf 138553498501216) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990891) (lf 8560036937906308562980) (lf 1990891) (lf 1990891)) (lf 2056431))) (node (node (node (lf 13356032135) (lf 3309875) (lf 13356032135) (lf 13356032135)) (node (lf 8486322024707295297670) (lf 100066027552796) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 981897982089117834) (lf 1117010363386036310) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9224444023324234301610) (lf 127555295051826) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11745239183) (lf 3342691) (lf 11745239183) (lf 11745239183)) (node (lf 16308986035) (lf 136350717116456) (lf 16308986035) (lf 16308986035)) (node (lf 64327135158293) (lf 7305757404690416893960) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028083) (lf 7453367412465659838520) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1499287) (lf 900812295390167080) (lf 1499287) (lf 1499287)) (node (lf 12953526441) (lf 117660227125306) (lf 12953526441) (lf 12953526441)) (node (lf 53332555767885) (lf 108861046964236) (lf 53332555767885) (lf 53332555767885)) (lf 16846250171)) (node (node (lf 8117414157133615890572) (lf 136352529055820) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 680003) (lf 9150539919346505515054) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 101166076067876) (lf 7852564517) (lf 7852564517)) (lf 17249050817)))) (node (node (node (node (lf 1204359) (lf 3244301) (lf 1204359) (lf 1204359)) (node (lf 6510092321) (lf 7084306408210998558736) (lf 6510092321) (lf 6510092321)) (node (lf 1026937276495052932) (lf 981890277923455040) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257831) (lf 97867675353126) (lf 15638257831) (lf 15638257831))) (node (node (lf 13490266249) (lf 3293509) (lf 13490266249) (lf 13490266249)) (node (lf 128104447385737) (lf 9150404801462079504412) (lf 128104447385737) (lf 128104447385737)) (node (lf 1504262753983479822) (lf 81372987424776) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 7584211051) (lf 129755526299716) (lf 7584211051) (lf 7584211051))) (node (node (lf 720655664502898824) (lf 3252619) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16443220117) (lf 900812289551695912) (lf 16443220117) (lf 16443220117)) (node (lf 1761367) (lf 120955406614536) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 127555966140476) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 13825761358) (lf 1269787) (lf 1269787)) (node (lf 11585104749883086422042) (lf 13422690376) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1135030266232520916) (lf 1212436) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 139105067180221))) (node (node (node (lf 4630618117) (lf 3359007) (lf 4630618117) (lf 4630618117)) (node (lf 1368227) (lf 138548129792016) (lf 1368227) (lf 1368227)) (node (lf 8486466157489704943750) (lf 1117002666804346952) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807751456828358694338600) (lf 107763280150566) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 13624500363) (lf 3457359) (lf 13624500363) (lf 13624500363)) (node (lf 129205167022219) (lf 1116978477548535836) (lf 129205167022219) (lf 129205167022219)) (node (lf 15034024080) (lf 91268592222216) (lf 15034024080) (lf 15034024080)) (node (lf 1657395039200723048) (lf 1802332) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 14161436819) (lf 3408255) (lf 14161436819) (lf 14161436819)) (node (lf 11437512781245968597014) (lf 1008898683024703528) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 67626072694811) (lf 6936723446222775697420) (lf 67626072694811) (lf 67626072694811)) (node (lf 13872528070710259515448) (lf 115462009143366) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1286173) (lf 16912769148) (lf 1286173) (lf 1286173)) (node (lf 68723839311901) (lf 14227996756) (lf 68723839311901) (lf 68723839311901)) (node (lf 942181) (lf 9002920916466635718676) (lf 942181) (lf 942181)) (lf 9445872510601273245884))) (node (node (node (lf 1543577607) (lf 3162411) (lf 1543577607) (lf 1543577607)) (node (lf 88859811120682653817520134) (lf 92369446043676) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490495625) (lf 1135026961187029068) (lf 13490495625) (lf 13490495625)) (node (lf 7315742795) (lf 97867943788586) (lf 7315742795) (lf 7315742795))) (node (node (lf 79174300680324) (lf 3318163) (lf 79174300680324) (lf 79174300680324)) (node (lf 130853629149326) (lf 95668786282536) (lf 130853629149326) (lf 130853629149326)) (node (lf 133605361377491) (lf 111059801817096) (lf 133605361377491) (lf 133605361377491)) (node (lf 9224480056519836713138) (lf 9002902918560800620594) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14295474325) (lf 954852741669879836) (lf 14295474325) (lf 14295474325)) (node (lf 66524279136297) (lf 109963377180726) (lf 66524279136297) (lf 66524279136297)) (node (lf 1126020317460381850) (lf 101164465455116) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 8389615707) (lf 134155183489116) (lf 8389615707) (lf 8389615707))) (node (node (lf 103914654638221) (lf 963872585778118714) (lf 103914654638221) (lf 103914654638221)) (node (lf 11806492703664571351072) (lf 819750797209681966) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 1990819) (lf 101166076067876) (lf 1990819) (lf 1990819)) (lf 8658067577))) (node (node (node (lf 40134926016521) (lf 3277113) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727112241189) (lf 10469605404) (lf 57727112241189) (lf 57727112241189)) (node (lf 51132458688581) (lf 9298276029010826690656) (lf 51132458688581) (lf 51132458688581)) (node (lf 68726792478797) (lf 108863999754296) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 11745222791) (lf 3244397) (lf 11745222791) (lf 11745222791)) (node (lf 12416606357) (lf 7379517376979811090472) (lf 12416606357) (lf 12416606357)) (node (lf 64327135043605) (lf 8117414143935113560072) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662549) (lf 108863999754296) (lf 16443662549) (lf 16443662549))) (node (node (lf 12282159239) (lf 92369916395560) (lf 12282159239) (lf 12282159239)) (node (lf 16711622825) (lf 138550948364346) (lf 16711622825) (lf 16711622825)) (node (lf 53332555702301) (lf 115458116829196) (lf 53332555702301) (lf 53332555702301)) (lf 68727732084845)) (node (node (lf 221199) (lf 963883580894396494) (lf 221199) (lf 221199)) (node (lf 1728707) (lf 7379562420672666271798) (lf 1728707) (lf 1728707)) (node (lf 15638241477) (lf 8560172045895129923620) (lf 15638241477) (lf 15638241477)) (lf 1157563659344150720))))) (node (node (node (node (node (lf 286725) (lf 3260675) (lf 286725) (lf 286725)) (node (lf 1319055) (lf 119857707090010) (lf 1319055) (lf 1319055)) (node (lf 97926681079912863791333380) (lf 1116992771199696950) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 115459727441956) (lf 16443547845) (lf 16443547845))) (node (node (lf 9740205152083120300036) (lf 3350935) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 57728185999397) (lf 123155772080156) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928551710733) (lf 76974940848136) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429734148749317144652) (lf 107764756545596) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1224988445433233416) (lf 3408241) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12013838485) (lf 7822257249148155150376) (lf 12013838485) (lf 12013838485)) (node (lf 134704470319301) (lf 107761266884616) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712114405) (lf 134152767569976) (lf 16712114405) (lf 16712114405))) (node (node (lf 12416376969) (lf 12215148598) (lf 12416376969) (lf 12416376969)) (node (lf 16711622825) (lf 117660629778496) (lf 16711622825) (lf 16711622825)) (node (lf 68725718491165) (lf 8560280119092047478796) (lf 68725718491165) (lf 68725718491165)) (lf 68727329235005))) (node (node (node (lf 1597579) (lf 3457297) (lf 1597579) (lf 1597579)) (node (lf 1319057) (lf 102264245534736) (lf 1319057) (lf 1319057)) (node (lf 56630687883271) (lf 8265096213702441074752) (lf 56630687883271) (lf 56630687883271)) (node (lf 15503777959) (lf 115459861659686) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033271307) (lf 3342663) (lf 5033271307) (lf 5033271307)) (node (lf 8560118005452542083208) (lf 8043645193033766928412) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 16040714439) (lf 7453151213295266594824) (lf 16040714439) (lf 16040714439)) (node (lf 7449731119) (lf 127556637229126) (lf 7449731119) (lf 7449731119))) (node (node (lf 5570207763) (lf 3506553) (lf 5570207763) (lf 5570207763)) (node (lf 1098979476094877844) (lf 900812291967615016) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 118211661586583) (lf 9003001974662858768392) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880279) (lf 111063828348996) (lf 16577880279) (lf 16577880279))) (node (node (lf 6107389979) (lf 14631067738) (lf 6107389979) (lf 6107389979)) (node (lf 138001260109995) (lf 14362001484) (lf 138001260109995) (lf 138001260109995)) (node (lf 1135030266232471708) (lf 7305712375291212873748) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 141304224653501))) (node (node (node (lf 10000343173) (lf 3178789) (lf 10000343173) (lf 10000343173)) (node (lf 1315106069458231330) (lf 7896026197850478526480) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 57729259970569) (lf 1008916275210747976) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835899561) (lf 134151559610406) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 42333143932939) (lf 3342675) (lf 42333143932939) (lf 42333143932939)) (node (lf 1433647) (lf 8265096193911231774748) (lf 1433647) (lf 1433647)) (node (lf 63227757748243) (lf 6936741458422261956616) (lf 63227757748243) (lf 63227757748243)) (node (lf 8255332435) (lf 129757136912476) (lf 8255332435) (lf 8255332435))) (node (node (lf 1243039678521843730) (lf 10939924496) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 100617327796375) (lf 100067235512366) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439179) (lf 103363488743436) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905775456441) (lf 120959835799626) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 51131384569869) (lf 837769597188259894) (lf 51131384569869) (lf 51131384569869)) (node (lf 12685107357) (lf 136353804124246) (lf 12685107357) (lf 12685107357)) (node (lf 1990885) (lf 134150351650836) (lf 1990885) (lf 1990885)) (lf 1007727))) (node (node (node (lf 10134560903) (lf 3359023) (lf 10134560903) (lf 10134560903)) (node (lf 127005875314855) (lf 7822176177757792567324) (lf 127005875314855) (lf 127005875314855)) (node (lf 50033081294923) (lf 138546787516492) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906726091) (lf 8707908131370195288106) (lf 15906726091) (lf 15906726091))) (node (node (lf 1140973579) (lf 3490145) (lf 1140973579) (lf 1140973579)) (node (lf 11289920815357227327522) (lf 11274911784) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8929206034056095482002) (lf 129751499767816) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867109) (lf 8560235103986494619698) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14295474325) (lf 11274616867) (lf 14295474325) (lf 14295474325)) (node (lf 12416639145) (lf 136351656640566) (lf 12416639145) (lf 12416639145)) (node (lf 53332555816989) (lf 103363488743436) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599027) (lf 9003056064037875679324) (lf 16980599027) (lf 16980599027))) (node (node (lf 121508719730837) (lf 954873083104755784) (lf 121508719730837) (lf 121508719730837)) (node (lf 140750441906360) (lf 927837185985052718) (lf 140750441906360) (lf 140750441906360)) (node (lf 7852597349) (lf 120957285662756) (lf 7852597349) (lf 7852597349)) (lf 8658034785)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326211) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 87971266216078) (lf 138549404860528) (lf 87971266216078) (lf 87971266216078)) (node (lf 117111478853765) (lf 1116992771199991862) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 134151425392676) (lf 1892455) (lf 1892455))) (node (node (lf 13490004103) (lf 3473729) (lf 13490004103) (lf 13490004103)) (node (lf 101716168335525) (lf 7379481341585722294300) (lf 101716168335525) (lf 101716168335525)) (node (lf 59929625468941) (lf 7453115184498247565320) (lf 59929625468941) (lf 59929625468941)) (node (lf 138554371817700) (lf 127555966140476) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 79724190736521) (lf 3506545) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685090965) (lf 864783492532666408) (lf 12685090965) (lf 12685090965)) (node (lf 121510330671253) (lf 108860778528776) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443547861) (lf 8117450201319434911804) (lf 16443547861) (lf 16443547861))) (node (node (lf 12416458889) (lf 12886237248) (lf 12416458889) (lf 12416458889)) (node (lf 67624059232283) (lf 136352327729216) (lf 67624059232283) (lf 67624059232283)) (node (lf 139103053766869) (lf 90169885884436) (lf 139103053766869) (lf 139103053766869)) (lf 114852675792889672121417788))) (node (node (node (lf 1089541) (lf 3195157) (lf 1089541) (lf 1089541)) (node (lf 15100813457) (lf 113259361976336) (lf 15100813457) (lf 15100813457)) (node (lf 113812943986823) (lf 1008911877164236864) (lf 113812943986823) (lf 113812943986823)) (node (lf 62129454243913) (lf 129753513033766) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10403029131) (lf 3293515) (lf 10403029131) (lf 10403029131)) (node (lf 32438747488267) (lf 9298023790048298139676) (lf 32438747488267) (lf 32438747488267)) (node (lf 13893181585) (lf 8707529810309797806088) (lf 13893181585) (lf 13893181585)) (node (lf 16040911023) (lf 127556905664586) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403094675) (lf 3342715) (lf 10403094675) (lf 10403094675)) (node (lf 31339772796967) (lf 92366493548584) (lf 31339772796967) (lf 31339772796967)) (node (lf 135254360342678) (lf 7305577262904345001996) (lf 135254360342678) (lf 135254360342678)) (node (lf 16577650871) (lf 129755526299716) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698127515) (lf 917539) (lf 14698127515) (lf 14698127515)) (node (lf 1126003273486450842) (lf 16643981388) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1585337444088905760) (lf 8560117993903508357140) (lf 1585337444088905760) (lf 1585337444088905760)) (lf 139104664395965))) (node (node (node (lf 11074117765) (lf 3309861) (lf 11074117765) (lf 11074117765)) (node (lf 11342749829) (lf 9150449830861283524624) (lf 11342749829) (lf 11342749829)) (node (lf 1477237857281671176) (lf 1117005965339246668) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 1117020816129425576) (lf 107763548586026) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 9887580933094851559428) (lf 3424599) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1360147563759878158) (lf 8265123215508996046876) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 102158438020455122562727954) (lf 8117333079141820743688) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443662547) (lf 134156257230956) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537312403) (lf 10469269532) (lf 10537312403) (lf 10537312403)) (node (lf 1107986675685277862) (lf 11677564974) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 121510733373595) (lf 120955675049996) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153058410315284712) (lf 8707908148962381332554) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 86322065875085) (lf 100066497790006) (lf 86322065875085) (lf 86322065875085)) (node (lf 16980123837) (lf 138553095848026) (lf 16980123837) (lf 16980123837)) (node (lf 1990887) (lf 6789149506826970382372) (lf 1990887) (lf 1990887)) (lf 2105591))) (node (node (node (lf 13355835527) (lf 3162419) (lf 13355835527) (lf 13355835527)) (node (lf 8486322024707362447522) (lf 9150341751067296202780) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 120410416439435) (lf 9298140914424935563348) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846250187) (lf 115460666966066) (lf 16846250187) (lf 16846250187))) (node (node (lf 5301985295) (lf 3228003) (lf 5301985295) (lf 5301985295)) (node (lf 12282388627) (lf 119858042454056) (lf 12282388627) (lf 12282388627)) (node (lf 51132995624981) (lf 101164197019656) (lf 51132995624981) (lf 51132995624981)) (node (lf 13724918087124272316500) (lf 134152364916786) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 5838921751) (lf 819747502097350696) (lf 5838921751) (lf 5838921751)) (node (lf 12953526455) (lf 12482871354) (lf 12953526455) (lf 12953526455)) (node (lf 68725718605901) (lf 8117450174931155845132) (lf 68725718605901) (lf 68725718605901)) (lf 16846315739)) (node (node (lf 8117414157133615939732) (lf 119859854393420) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 565315) (lf 1116988373153185838) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 7305712384087305895972) (lf 7315693637) (lf 7315693637)) (lf 8657838145)))) (node (node (node (node (lf 1335429) (lf 3293449) (lf 1335429) (lf 1335429)) (node (lf 6509830173) (lf 8264843985735028801552) (lf 6509830173) (lf 6509830173)) (node (lf 954873085387358340) (lf 900825486107148352) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040927463) (lf 93469628776486) (lf 16040927463) (lf 16040927463))) (node (node (lf 11342585993) (lf 3178821) (lf 11342585993) (lf 11342585993)) (node (lf 128104447402121) (lf 9297942725255005323292) (lf 128104447402121) (lf 128104447402121)) (node (lf 12249124504285601103884) (lf 8559919828922833928200) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 138554371817700) (lf 1605700) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 9731940489) (lf 3277173) (lf 9731940489) (lf 9731940489)) (node (lf 16443187349) (lf 864783494948585512) (lf 16443187349) (lf 16443187349)) (node (lf 1098999269653364884) (lf 115457848393736) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8121147447) (lf 8117477222917199183932) (lf 8121147447) (lf 8121147447))) (node (node (lf 101165137297544) (lf 1335372) (lf 101165137297544) (lf 101165137297544)) (node (lf 11584825526706189451290) (lf 117661166649416) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 123709890928797) (lf 101165002326036) (lf 123709890928797) (lf 123709890928797)) (lf 139105067245789))) (node (node (node (lf 4630585349) (lf 3391773) (lf 4630585349) (lf 4630585349)) (node (lf 352291) (lf 123154966773776) (lf 352291) (lf 352291)) (node (lf 7896134315035445444742) (lf 954873077803089992) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129453998121) (lf 8560118003799113007142) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13624270987) (lf 3359055) (lf 13624270987) (lf 13624270987)) (node (lf 102816082649227) (lf 981870486714155036) (lf 102816082649227) (lf 102816082649227)) (node (lf 13826064528) (lf 6789140484234552836104) (lf 13826064528) (lf 13826064528)) (node (lf 13577380161132323242088) (lf 127557442535506) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14161207443) (lf 3539325) (lf 14161207443) (lf 14161207443)) (node (lf 65424633159703) (lf 9150539916047970631720) (lf 65424633159703) (lf 65424633159703)) (node (lf 51133398278219) (lf 8560027917512914272268) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528306077753) (lf 9003056050843736145988) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14698111115) (lf 16644333688) (lf 14698111115) (lf 14698111115)) (node (lf 35738222026781) (lf 136353267253326) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101304993) (lf 108861583835156) (lf 15101304993) (lf 15101304993)) (lf 9445872513900345000124))) (node (node (node (lf 13221798021) (lf 3260711) (lf 13221798021) (lf 13221798021)) (node (lf 30239724216359) (lf 1116971880478769168) (lf 30239724216359) (lf 30239724216359)) (node (lf 13490512009) (lf 1117009263874179148) (lf 13490512009) (lf 13490512009)) (node (lf 1117020815994978472) (lf 127554758180906) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 86321394720901) (lf 3473755) (lf 86321394720901) (lf 86321394720901)) (node (lf 131403384938639) (lf 1116978477548830748) (lf 131403384938639) (lf 131403384938639)) (node (lf 118211795902611) (lf 103363220307976) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846315731) (lf 107764085456946) (lf 16846315731) (lf 16846315731))) (node (node (lf 14295408787) (lf 864776894858919964) (lf 14295408787) (lf 14295408787)) (node (lf 1515577) (lf 136351119769646) (lf 1515577) (lf 1515577)) (node (lf 990912328639266970) (lf 97865930522636) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 1153058410315186360) (lf 134154512400466) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 121508719730843) (lf 102265520750650) (lf 121508719730843) (lf 121508719730843)) (node (lf 1581121) (lf 16643981424) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 9002758795676143108132) (lf 1925315) (lf 1925315)) (lf 2023663))) (node (node (node (lf 1122313) (lf 3326259) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 102265050841116) (lf 1384489) (lf 1384489)) (node (lf 1053955576127045770) (lf 9298167939321234718810) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1941613) (lf 129754318340146) (lf 1941613) (lf 1941613))) (node (node (lf 13892722831) (lf 3211625) (lf 13892722831) (lf 13892722831)) (node (lf 8929061901273685835922) (lf 138549740404776) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327672045637) (lf 7453331357280361742344) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905641320661) (lf 107764488110136) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1761431) (lf 954855490918711336) (lf 1761431) (lf 1761431)) (node (lf 1581241) (lf 123157785346106) (lf 1581241) (lf 1581241)) (node (lf 68725987057749) (lf 111060070252556) (lf 68725987057749) (lf 68725987057749)) (lf 16846119099)) (node (node (lf 270359) (lf 138549404860492) (lf 270359) (lf 270359)) (node (lf 1614019) (lf 9150593962542034059310) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 8560118002699601379364) (lf 6778560549) (lf 6778560549)) (lf 17249018081)))) (node (node (node (node (lf 1335431) (lf 3293453) (lf 1335431) (lf 1335431)) (node (lf 1319069) (lf 7822176171160722800656) (lf 1319069) (lf 1319069)) (node (lf 1630279) (lf 1008911876090331200) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 101166210285606) (lf 16040911047) (lf 16040911047))) (node (node (lf 7379454313395251101828) (lf 3342661) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128105521160329) (lf 864776895462899740) (lf 128105521160329) (lf 128105521160329)) (node (lf 1504262753983447054) (lf 6567707497755597504520) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 7584211047) (lf 134153572876356) (lf 7584211047) (lf 7584211047))) (node (node (lf 1204243) (lf 3375481) (lf 1204243) (lf 1204243)) (node (lf 16443023509) (lf 7600959370658021179432) (lf 16443023509) (lf 16443023509)) (node (lf 1540295949585891350) (lf 127552476479496) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 16712130803) (lf 129754989428796) (lf 16712130803) (lf 16712130803))) (node (node (lf 1946378259) (lf 13826023502) (lf 1946378259) (lf 1946378259)) (node (lf 103916399648939) (lf 136352864600136) (lf 103916399648939) (lf 103916399648939)) (node (lf 1008927827197329564) (lf 120956211920916) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 139105067049149))) (node (node (node (lf 2483200005) (lf 3408159) (lf 2483200005) (lf 2483200005)) (node (lf 1400995) (lf 8264925050528321617936) (lf 1400995) (lf 1400995)) (node (lf 1646665) (lf 1135017065582264392) (lf 1646665) (lf 1646665)) (node (lf 136904835915977) (lf 108862791794726) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7453250302387237781643) (lf 3490127) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 837765199679471754) (lf 1134992876326453276) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1728595) (lf 6789149491433807593480) (lf 1728595) (lf 1728595)) (node (lf 1657395039200706664) (lf 1900648) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1220629) (lf 3441023) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 9150593959243499175976) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765696388745191374922) (lf 93467883945996) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 13872496543863466164280) (lf 127556637229126) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 33537319477269) (lf 16912449603) (lf 33537319477269) (lf 33537319477269)) (node (lf 1423205656064114716) (lf 136353669906516) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 942115) (lf 115458653700116) (lf 942115) (lf 942115)) (lf 1056891))) (node (node (node (lf 2617319431) (lf 3244331) (lf 2617319431) (lf 2617319431)) (node (lf 100617059377319) (lf 6715371533333206204444) (lf 100617059377319) (lf 100617059377319)) (node (lf 128106595131529) (lf 123152819290188) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742763) (lf 107763548586026) (lf 7315742763) (lf 7315742763))) (node (node (lf 85771571798154) (lf 3375457) (lf 85771571798154) (lf 85771571798154)) (node (lf 130853629116558) (lf 100066832859176) (lf 130853629116558) (lf 130853629116558)) (node (lf 8929206034056162730178) (lf 115457848393736) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2007157) (lf 111062620389426) (lf 2007157) (lf 2007157))) (node (node (lf 1220741) (lf 954870333855924252) (lf 1220741) (lf 1220741)) (node (lf 66524816023593) (lf 12214435894) (lf 66524816023593) (lf 66524816023593)) (node (lf 1810525) (lf 8560117989505461846028) (lf 1810525) (lf 1810525)) (node (lf 8389615675) (lf 129757942218856) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506840682637) (lf 981886984287633466) (lf 121506840682637) (lf 121506840682637)) (node (lf 1441222253865304096) (lf 864786793483468846) (lf 1441222253865304096) (lf 1441222253865304096)) (node (lf 1597603) (lf 103365099356196) (lf 1597603) (lf 1597603)) (lf 8658067569))) (node (node (node (lf 9740205138888510980100) (lf 3359035) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 31338833174537) (lf 113260167282716) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928551710789) (lf 1135043453861691504) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930661) (lf 1507384) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13892706439) (lf 3309933) (lf 13892706439) (lf 13892706439)) (node (lf 16443187379) (lf 819747496258879528) (lf 16443187379) (lf 16443187379)) (node (lf 12544308438262509764628) (lf 8707709954294892953608) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 139104933028069) (lf 111063023042616) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14429642887) (lf 1116985077504344104) (lf 14429642887) (lf 14429642887)) (node (lf 2039993) (lf 109964048269376) (lf 2039993) (lf 2039993)) (node (lf 68725987057693) (lf 120955675049996) (lf 68725987057693) (lf 68725987057693)) (lf 68727732019293)) (node (node (lf 188431) (lf 981901280086278228) (lf 188431) (lf 188431)) (node (lf 1613893) (lf 864791189114060854) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 8707745998485074772004) (lf 15638241445) (lf 15638241445)) (lf 3162371))))))
set_option maxRecDepth 524288 in
private def p30226 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36fc27e8f2889c70ff427150b38af2429a858c23b0092418c2e180e2a15f08541db90ad8342072a855c1b701e2083a854c21711d6072c41dc8951075429e10e9080a14b069c3b184c10a85428e04c90a1844e064284fc76d07594276025841aa13705d41a650998fce16bc39c909791c624864918920a12b085c2bc85aea123424484a81c5038e320284accad03823252849c61d0c9d42466518c89038633f242fc60b10bd423e3e787d30f6542361f78041029223bc20444e38db6138a845c3fd07ee1462844d07b1515421e4139063210b1cac2984ebb9d3e36942798ebaa10708ac0ca44e3827a138a840c7ef0b5e3f741ef507f834613042a0507d87f619cc2f0507b971e0edc5bd50798ba20084139507784561fcc2dc5075840608240c85073845616e2432c65f014a170415988f5110e2192838c057083941be82f906d843e08240f7506b82661392834d06120c5419e70384eb1bf5419617b802d056e06d41d8506380d209ca830c6250c421f62174c23905d1417e10f819098272b2c60983b7185541761fe813309c5416e3b683aea0b31fd41f4505787fa138a82ac60501c5205e46e8816a0a708f430e826e915b08a41e783e890cf22b4433505181d60b42827c76d0761413633980bd0589412e2cc84bca093088c1f2504785b6411635786ab0bc13cfe11b80a50569362623184a7087935e66bc8f2d088a3c926bcc44708863cfa6b7c7fb07d935ae6b58d791ade11fc6c44d799ad635e423e8d729af7111c2f484089af3120c6b5cd7b1af212246b550438fa61f343ab504182ee14ba81fc03d207140f61018209032540ee11b80ab056940e62f7840a90bb12342f7865f07de08dc052803d056a2174205489d91ba227281bc2030412066281ac127007e13d47d68f799f4e0522419c8dd106523be44f8835910e20d242fc05701c521562e685cf0ef1209e3138f7884d71f5413582e08e331fec11883e88c27086c3f586a301d60e2446f88e51276243441e88671272209c485903105a2042408586bb0d7a0ab4309805f014a00c432f85e5056a218c42f88dd123a202c4778855001e170412e816b0e3208043e5819d0eb60ec2819c7fb04620faa818c6a301d60b3a817c6bb126224cc48343d187a240b63fa83eaa0571f8c1ee50298fd616c2813c5ed0f0a1a2a812c5f10cbe08dc0528fc10566408e7cc8846a04321bc416474d8ed21fc43ec47478e8e1d343ec501f81560aca437c92b10dd40765d5868317a9406e80d85f50be23ce280dcdff0bda38020cdcde104f6388a0cbc197040a066a80cc1630a35405e09e84e69133204c44c50158bfe038a809c037080d40461fc806f020210f2807c33f1ef140362ff900b809e038a804c0b308e9401e44490059276219a801cd8d04f63642800c5b103923ffe4708837926620da7fec2291ff705dc0cc4ff9915a22da3b4c7690ece1782129c66b0d65038e11d825281bf037c00980e29fef08f41384ff5816611da7bcc23d1ef13fce337847708e600943b785e09fe317ec3a5864e9fdf07f40844fed8ed6164c3dc4feb834615127f4c6a30d793f9e351825705a13f9605984789fc717e47f0c6670d253f7e7ed85b11fbb2244473c8e911cd3f6e10e83e09fb3095c35182d103fe0cf27ebc04d025a00b27eac17504520dbc0cc4fd38ec6069c1cc4fd18b2e16e20fac0f5045a04720f9c1f3040607d27e7c4fd024a052a125c5eb04953f3611381989f970204496c849102724b44094fc9822e118404f4759837a16923aac7590f9e1d527e3c7b10d293f162e485c308ae10e27e1c78309f61bc27e0c233007609327dfc23304993ef611481949f77087c0ca4fb981b2073c0ec820e91fb247447e4fb58f0a1bc242ecfb510b9202640489170de13ede397818106a13ed649588969f6706240c1820e9f6317cc02084fd0815176e2ed85c708393ebe27a812702953eb62fa824c9f571cbc0c0852e9f53052c7d3c84d1063240c418483f84022354499883e9f4b1d143a487d89f47014420c468d840e081416f87d706a51a261fd8fa28b771a342dd86889f4719cc05e84769f3f1dd41d6412d825e04b41074f93806a04147c98de500663e7c017860b07ee107407181671b393e86437892b12253e7e01b8033005e366c0ad80e28f7b1ac425547bb8f761f343de4f9d82ea0da40c848a591ba22927c7cf8f10b93e6e3e586bd127222b649d8904914324ac4564801900222827c9c0311a99001e00380051f2522be1fb88ae9f3324ac42e4f9789063a627cac177041d231640488c491ef18442144805900a23da7c9c38b0d8a0baa439c80910e53e4634588ad1f1f24ac47d4f8d8fbe1af27c5c5fd07ee116c20c48af8c0e144420e480d901a22ba7c4c7e50e79214e495885290e321c47c3c91d10bd3e160868f8391ca1a66486882682f705ec0bf802c8d2b1a642e286949f0305f40bc802c9eff05cc0b8802c9efb1dac0d785589ef703ac0854f7980ea09ca7bbcef709d63c0a7bac21f1ee705d40cc4f01835606bc23c4ef59ee63c042468ef49ee7121c2408ef89ee3123478541db83a2076c1074d0f8882111c6874249846609227b7c06d00e2083a695c0510839320e6418f6f006200d46954f6f9906326c01d8c80990700cc01c803f19053db67b68d8309163d6a7b6c48d091235fa7b5c21d07b9) (ReplayFast.packedGroup 6 0x1f842d850d38fea434a8c2c8e512161a6446f900501d61a8c7f490510506042a8c1c7d507610e6e3af839aa30319a4160517f87be1e3c8bec917111545ee0ac814f005945e63fd8fcea2ef05740cb5175a22a1aea8b9c051082d455e3f69156a2e30b6416f86ab0589456e0fe915aa2df214444f516d812e089c8b1820d032145ae2c585b8a2d31d8c2338544a2cf3e041a951658eee15727e7c22907020fb238dc71d02de1482352c75f034215fc3f0821711be238443f8837122e0e6c1cc81cb039a1e3c3c68fcf014a197c3628125019a1a1c47d8f9910de23b415982e90e361a944785163812e4586113811ca24f1a84893515f81d6456a8aec04d01b5456e1ef9137021145663519157a27a446435d51438d061f7c2c381a30eba119c3c791430a8924de3c7883b907624da8aac207041a064a8a9c17506a545460348ff69fdf3fbc0e6514f8c3a3fda8a6c6030829452e0d7855aa2931a8424e51478c4e10ea8a2c75d0a89450e4438934a2831eb428d513f843e05740f646bf83721ddc2ad46b98d7e1f0c35c513d842a44ee3f683dea2731e3c3e386baa26f20a4448513589a63df2899c0f505b944c62cc9112a25f1fbc1ef512d83863682895c8e710d544a60ba8194a24f03b424e5125a22a1af2891c90b0d79448605980e0a23f07347ff85b0a23b1dac2ad511b8d42108424f51199126244288bc22f0b71445688685b2a22708942dc5111a1e2027a887c6a10d794436473890ea21722dc41151098d620b7275dd0b51d75441e2fe8414a20b042c881d0690d7944064818806a1ff1d742a150fd841a066287dc91711c143e687490f79f06042a87ac2831bd1392e0a9819490bb3a0c7258e7b10ba3512879c22307d943c60328067041d43be4058842a1cb17e43274f859f0a43a2871c20111e9435e06686830fbe084c843c1090d7641a64158910a0cb17cc86b503f8bf2424a81cc42d0a6140d63ae8feaa03f03b408550139bc217cc6f650018fc215fc2d74ff381f20b62440c88111d53f3e3c685ed0f1d3f2612090649f7301347dc4865846e21927e1c23d21c93eb611e90e284e308f41384d7b847a421a4a2c23d20d1250e10b900092831f9c2d7493f8bda3f0a49ec5f51f6924ee246903e926700dc6bd4931846640d2495c3ef2071248e1f79012923b198480f48f787e223da486c03f1f5923a62fa8fbe849708cc12548dd87f63fca46cc0411f9d22560228fc8848b08cc12242b5846e0ad2159c237056510ae10c8f7a84bb0fc42154235846a0972234c3f308d1091e119824685d708e417542e784720b9a203c3ef080d102e1f7840a899b0fd4266442987e210a2265c3f5099513461fa84d0907b225441e4893912a224a440c895110121b644a886c90572254415420191d2080241cc8e9107122d647488b4917f23a445f488791d22362414c8e91051003e443800e90a3221c4284821910e208240cc887103121de443887690172374405481f91ba207a485c90d121522f648688bc90d3243443448cb9246232a467c923119d22ae49188aa922f24cc49848d592662352464c933119122ce49988b291e324ec478480f9276203a469c93b11a522de49d88b690ff24ec43f4879927621e2481c903122d2216481888490fb240c43e481d923a2072476c92b11d91ffe49587fe918724ac46147cb92821f2a49cc9450f9524be49e87ca91eb250c3e548f3927e1f2a478c9390f951d9649787648b8323c42e048ed91da1702422c8f50b81210e47985c08403210c10048419082080241ec8450401203e41e8200801f203c007480b9016003a403c807001d200e401800e8fff1ffc007424d846617b412650ed80aa143c20e446b87e611aa267c3f5099d433e1fb90cea17b087485e50b1852242c284ec3f7213935be1188d6ea0c708f48314d2b87ee34aa838c3f720e141f611f907ca0d70ff483550eb86ee22b2807c627201d43a610d90289fb71fbc7ed503b8cc240ea135c0fd04d540261fd9008a02f1b6c80b4fe587f63f927d8c3ef1f613f062f88fc09fa308947e84fc580d63f127fac3fb1fe9176e02885da9f470fdc7d14f7d8b263df215fc23f057d0b0e11f82c2858308fc160441b87ee106a20cc3f70831105e1fb8416883b0fdc20e441587ee105223dc3fb08f511d61fd847488e70fec23944df87fa137a139c23d04e509be11e826e84eb08f413a42c5847e0b12273c3fd09cd13861fe84e084db08f4136443b87f210ea17bc24105ed10f61fc843c88730fe421c443587f210d221bc3f9086d11de1fd847688f30fec23c44e587fa1392780c3fb1e0143261fc90c8a1830dcc86050798c0a402a826c23f2099177e2ef907887a3088c1e850e780a23e2a457c055115d439613682730c420b72871c82704e6187423150e18a96083a138c5c30bfe432c13850df8082102286ec14b21b723bc204485b9246216a843c177210e064a468c8e911a121ee491887aa1b301dc0c950d78dde102486ac89d12314236092908ca1a708a41f550d190662462867c603083943361158198a19701a403a846285af1f6416b820ea19301d4313843ca18f09043b6876705ed431607e80f9005910261f78408a18700642e480e2a1831c9485fc17506a142f63f785aea17716542dc50b99b3e3a340e08d4ea16f0edc85950b5a16a13d42788db2a16b)) (q (ReplayFast.packedGroup 6 0xbac2de8fbea5eb151c83552f383260a7c0ca52f192064bbe17588d907761bc2976c7e907ba24a439e52eb90de211a974c21523754b9e205889f10a23efa971c12b25c54b962fb80431f7d4b8e36484cea5c311fc32e868a801b003417552df8fd21cf41f08929912624a296ec86f11054b6e3f483e0a5b30ef45be52d78b8a175438852d58046005406e52d380360372968c02301c14b3e2fc864c9f6b13d43618fb4a59b017c04152cb8e6e1bba943c38b250d18ee308863aa5931b3c82b52c7849245bc20352c583c60382961c1e501b54b062fc8692914b00dc20488990101210e4528842818f031c3ff52bf913e206404152ab902e4aaa95ec5cd0d1d4aee3868694a573180438885d50d1d4ade2e192b58b9a1a4a959c13105ed4ac61ac8c08a55f0dfc3ab52ad89fa4232955c06101054aa636781330a16415a33ec67d11d94a9e8da8248a54b19ec47652a3893223da8d0c65f11d923162e6847691472314451424b8bd6468412552a1806a092a93dc12524f54a7e24c8105096d4a76405884ea5370bdc19352998c4e01d413a529788e611d42e6801b04e94a568dc81caa527128434452918a8e3f92947c06b087549b6303928e88bf117c936528f8a1a34aa946c13d0db60bda945c04b08314a2693e80d0a50f000c00282b510e20baa942c6c5024a4a14174887510660522942c35d029243443775283814a034a940c38b24ff197c79f527d903a212a93dc1491f4e092a12ec4450c22018412e5279813a066293bc03f02923e9c12452758c3610ea939c6c902561332938c903109949be025845f083149b62fe909ca4d71b3c835526982c60652933c06904d9499635186baa4c71d7c4784939912624e2930d16f0491497e11f823d05b5468e36c91a2a4bb1d7c3c7525b819a084c0e652598c0e3e8a92bc22b02ee16e43e78530a4ab1c5439c52538cd21a3a353c0ef0d4d49460bb8192a49f1f9c39e51ed843603b48f685b2a49b08a41f2524b806a0a142fa892d810624b4124524983721ddc2ac52478fe21c043a950fb8fc243ea922c7f70ea5490e07880f3005949060d581a9247f0244044802ca47b44dc1f0523b83421d7c1cc52378fde392a907c21b236d392e10d85b287d71c740b7833c87070e0c91b41f5845a03d40fa8e4b05ba0b643e883eb07da0f341ba920e9c970ddc725523190a22112916c57f167148261428de89c9707d411f80b11c9608b407a923107da1f3c1f283c1058a17342eb923b079a48b47eb920904e548ee02280692466418a904c175241148e61bc92378ff20fb249bc3bb126d48d666a8e8105123772919cf81005a0bbc1a8523185be1f441f583c122e148be35086baa45b00440704fd7816208fc7eb522b81620382914c04d032d407680e8bd09c9708b41ba83ed0ff20f940fa83cd0782475490880b1058a175c2ea85c5047e038400a804d009e0bdc1938e4b0e21458e02782aa83eb03d48b181f4a44f1c5c19e50998dd242625e7d227179e159c54652278aca15fc542510f8c6a443a299c1810a65489638a873ca44706a40f55221827604dc10751a79e96469c6c152158d062f6a909c6831ebd07d60fa822d01ea484c90a904d07820ddc1f2521f88ba471290ac3772429487609c8fc8a42b48543fd81f501ea1f4416f87cf045a0f9404c84b50956209c90dd0bf02ea0c0c0ca521988c2195290bc57b0afa15d45665215845a0ddc1f64d6ba32e35aa909c2dd05b21f4435783ed06ea0d948315211879e40b2907c3651f864836008801b01c1482e1e68377209148261bb8190a40f06b41e381eaa40b06b41075203835a0ec2900c15d032547fe12f82e0a3fb02c48d7c66905850f2e1e591aea25f087489751fb843240c43f6900511120f8232bc2130fbe033484346558caa170c32b4fef842620a441c8feea0030334109900123f33e0c08451f782a605840164841908204228fac4d30a5d478635891e0a3e70b641068354a3e31fec2dc4ad3842e400255ecabd15a6161c6304abd8afe15ec55e51ef82f20d328f6c49d23d722f447251e9921e1aea8f3c1810a6143ee2d790fb0f19479686282dea3c70ff41fd8556a3c3040416f51df835a07ba725ce4b0332065c0b08f7e9c9702340498f7f1c9600b28eec83d1181476e0d9820ea3b301dc08551d7a216042a8eac36d07da1f3c3e891d4926f06843af8937039940e60bb9038901b127c24e8611101a11aa8eac25f05be08341a951d3834a0e62884c10122114746410889ea39f0ad402f880b10c5473612a862b0551472e02890cea393011c878802ca38f43ec2d751c58096105a8e1c6230875470646788e2a37f087c0f851bd91aa23828ddc3df039a46e641c8890a36f03b408451b5a2de1022843c683210d44c63f99130873706841cd51b3835206ac01651b182ee14c21cdc3bb073540b6116902c90831a6442048b991aa22e28d7c1ad209d46b63e787d30f7146ae3458901904224028d4cd4f1a9211f46a551a789023a728d2c4670d4f1a9c24e51a38daa1f628d0c63d233f2014424519d908e1b14476519b9e0212aa8ccc89111ce16ca406c80d1085465e8cb848b090a3a528cbce99232b120475651938eea0ec28c8c21f0331463e26985590fa614ba8c6c76b0b161ee2843c0eb0d46421a8c5c3bd0fc60f7a352c3bb0d4946260758108a30f) (ReplayFast.packedGroup 6 0x25063ee89409f6b17b47da527b807e49ea90dc369243545663f69158a2bf08648af42718c1609c29b0c61726c13c3e10b8f0ea3f3086c8fc52e78bee4b9a98dc03b04914c4601f8248a5c300f498d51a5807a4c428b4c5ef25c103be07791a4834f069c8b4518984324622840c21b210141fe2b6907e880f17dc2034ca382ea328a97bc04325ed48ee1dd923aa31708548c5537784563fea9bac7f3217524ee1f7893a92670fbc499490d846624327ecc35d0e2e3f627b5c7ef1ed54d560249354a4d7142c93550eb8fea43aa203c043080d4dce0289120a67b13d499e42b3814a197c15953718a8e11e29b7d171057d479e39791e6a6db185c30c87d8a4df17f4937536b854217fc1545369816202b416e53678046005408c81df01b5480610f9200a6cb01cc21b5363841208140f6447b8cd611ea9b0c6630bf217829afc61f08714d763eb817f0a624d6e037820ea4130a2c9044dc989ee13f46e4535986d60df41374fa9824a3ea29abc2fd05f207ba9aac29d20294d4e8308f6f04e53c5e07b820e9e1f159c2d74f0b9e16122423f8f169e173c3c2418f0aa6a31aa42f051f981d647e4874534f81da1a8424f51f1846247c29a6c0bb0a9e11e2973c04325cd4d2e05882c4a6931fc43a751db844e42ac8ed923e9b7b1fe46de53478e121d529a2c6a1253d45b610f916d012e035c06a8f7f03214d0e1bf8194a68342948de85aca67f1f9c912533d807e3eba99dc6c505d14ce61b78194a66f1b3c2734fa9807e3ea412453358b9a0b02999c291013d2476119890d20462472998c4f326354cbe16e8274905f204c417532d807e052214ac29520c54cae2ea85c70d2d4a9e02192a6a65302c416148f789d611f447b4f8584363e128d0c2370bca4682375c7830dd541c63059070a3a3102c8e880d2a64f0c7c18c87b4a64b19a41624fdf843a1fbc7ef51dda3ba1272991c055219d4c8688686ba91e71ce449088f29f5f1b0c8688faea63f425c3a048099012226a95ec5c325794c7630190eca6371204205531988ba4a2a98bc5d509cd4c06980889ea60700e409383f509e64c0c49d531587a61ed2989c9210e814986021926108154c46245840aa1a34344378530f8f720c443d9530d86a20d4c17882670bc14c268dd85b0a60723bc0a252f18fda1a8410c92a1a2460f8294fc7eb21d246ee88686bca247448c44751a9a2fa1e3247cc90311f1465e09984e0906b1b140928409112e227c44d886f106a4bc280bc3fd202d45fe3338472a2b701ac21b51478b0e033410987df077a456c8dd50218eee06e41d84f618fc61d748bf4f43a32e46a26dec229070a0fb26dcc23d04760a8a656c075228d25062bb86e91282425c39e4cab8792416a651c37106a5326e09286c502921a1e81082ea8b831a1c2e0893119353286175887124fd327e7d48fc09937012c02a8caa927f1dac2aa48f78a6e3142450c6690d251d6633384768d0f012c02b8cb88c5f19cc23c45c18096348a265c8511f8111ae028804b00ae015430386030822104c2fe807b002600bc23584f51d8511ae6e18cab0bc634c423585c50bc6363c6dd847705120924423880109324c2c2508db688d711ac6e244c985124a82235cd8f090e029c1448249108e213c450881f08d24a7c068407b805e004c0088f610b821d646968dc50b8a178c2e18d8f051209244238801099601ec6de8477094212649858db880f70a24124884b11fa213c40f8847114208cc1fa80a70cba121c03d862f099211aa265c2890492212c47e884704660fd436184cb1b7618be32e848711da1a1c3178c3689971b0c1448249108e230c400847908ee14d424c84cf0996002428e843b11ee36da234c0a70cba11a23acc5c50bc632bc64d8cb119021b0c7e08847109e2134461881f12061bc4377893d0ef61e0c39b8ca3195a328417c8c9f25c614d423c85a5194e06f4053848701a517062e285e30b8600bc00980111e864c0c65c86c3024e0fd4119893f19324c2426684cf0a3a14d421d8479191a323c308865d0a6e170464a890310621bc47d7877b0eb14c2611988c710a2243249fcd210d86049c7e08847109e213446188331206133c7d786f1127e14d40de877b0b4a3472981c6c3024e17142f183f526064c2411982890492211c427884d118620cc40f8903099e3ebc3788535037a070c3bd84790b4a3d6c03d8f46a61317142e19308a6171844222806108514c26985882d11864c22985c12702913ed67da81c1123220cc7d753098d86049c26684cf0a3a14d421d84791c1a38147018487088a30da981c6c3024e34d41448249108e213c42688c31066240c2678faf0de214d40de877b0ae64c0a983c33f04e54c163b687b4a60716946bf4f439e8636127a6c611088a18f27a1cf631a46049c2f1802f07ea383c11982890492211c427881f1e8601ee05384870ffe034403d8c369e872e542228f4d25f23d0a234c48708d123de22288f69ec3370c7b081270bc600bc3618f5f1c1608cc981890d099e213c42685351066240c7d786f1127e06f43bd85a51eb14c0e98088c69ef33de47e05301906a052297fc48d080d4bf63e987cf25f71c2c3da45338e5e14ca97cc5c50b86128421c801b08ed3e46053865d090e3e4423452f7807600d464552eb82560bac9758fbe8b7b00fc1c58125056a21847cc8873108e))) (q (q (ReplayFast.packedGroup 6 0x535401654ef85560a8c0468274a9db3dfc0cc531f8fce4c7aa75c42d23cd53a609e84e4a98f05d4a63477d924223c43be8738a93b0bb4a4e83aea6271c5c1ad9312a9cf086c9e754e5894e46c2523c715148d538e00b802501b5538632f90ee85e30bc436e54df9b1e00ec69854dd9dfa3c142208ef6a9b71eac88b51c78afe471aa6cc7ab2571535e300868ea9ab04d409c54d3808600fc6d954d18ba617643594c1d8ace3072a67c70d0f6d53366b38f1509023c32a65c61f087930be3f387e9185d4c4e3f49312a99300c40198d30a98f01c4a5b4e3f80c2017c71f4c0d8e2a1c5c60654c58bf65192a61d1170969530630f8434a75b08149d654bb8b8652ea040c47f01011a36368868c9b13362430f8462a97f187c2538434a97b17e4a3254bb8b8a1aca605c717181552e62c3857318b551be2e8946ea96f1f543e894a8a96b19ac23b517d842a45f2a59c0af015a083aa58c06f087135e638a84211af21482a57c57d165952b605c820ea957443477a54a9a0c209d2a41cf7f290600b2a53c7b306361ee2a52c21f02b60dec83781ef012602340d481ab005a08ec1208320a947073c07054a18bba1392a4fc2ed1956527610483508d1b1a3428c549b888e324aa4cc57b0b5d525e1e09032a92b05a41aa54938cda0b02a48c57d1285523e37d86dca63f509438a931ea3e708fc11e824123e514ce3eb8181291e14cc1fc9045047a09041aa548f8d561abc3eb83fd0d1a411411e8354a91b26544c985e0a917185c3285489813a51d2a43c15f01c152161bb8d6ea90705440c85481847a08ec150544186d25102a3fc59907a61ee2a3ec5cf0baa1aca96ed2dd077d51ee1a8834f02fa3fdaa3cc1b5058551de2be8baca8eb0deca26547382b6065aa38c7030ea54fae34193eaa8df175c359546d8cc61a429d4c70d275151ae11e8241069d51a63369328a62b1f543e89314925f235449754678c2e193aa32c6170c99518e3318692a6a31ab49a8546185ea0ebaa2fca89077a2f626b4cf191ad23c42a2ec019004e0382a2dc37d0df249128bec5830fca1ba434183bd0f2645f41ee545988ae0aaaa2bc1ad195551561bd9376a8970d9ca255453862a1ed2a25c25f289513563ea87d709aa1bf436e54518c665022a27c30f0f6951261c39448a89b058c0cb544b85e20d3a295d1eb093505fe297852b02fe10e28eac3fd07f214aa346c24107fa1b6c2f0436d86da475412f868ca8931f443eb94478c961d5a456c375115926de4db89b90bc151161b490bea8870dfc3a9544185e242faa1fc36b0ea51f06319863915e51d0e11f823d271d137626e859e8e7f1d0c3e0873ea87b13547d5543b802209d2a19c7e1286550e62bd8b80a7b30dec9ec543787721d7ca1ac6e90f194f760bb93dc8207040c1074a13842e284aa19c57b0b5550c62ba85771761069e05a82c281df069c45c80eea38f471c92e542fa6520b0c05a811ca85b0ef4543542b8c72113aa14c5932295509e1cf82c0a84b1f9c2d95423819a29eaa10c2ed1f6d507e0c08354a83b121c690541b82de147aa0cd3b322e142a685485b0a82f097c151529b87824a6aa0ac3cf0d29504e1e08b78a823080c2ac4f6b8afe0ef47b5540f86ce0caaa06c5950a35502e8988694a8130d6c44c54078802113aa02c25f06ce0a8aa01c2ed1955204e10483549007204c40154018fd616ca77ac7eb0b5535e60ff849e9a1f35e4687424b8c22092a6b0c3a5041d356e5e0857b174904e609c820e9ab33bd46b08d5908fe356a9ffd3ff1a2a120464c53ff88fe344a9fec47f12554fee0dc81b109c94fe601a84c9088a01847e553f783020d4a9facd6f09794fce2a38472a7e31c2c30652c780864b1a9f7c879067940ae10a83bd20553d7e7af93ed9b02123479653eb88023cba9f4c8d511154f9e91084e4a7cb348479784431e814f8e6de8a8aa7c308bc3e885b8a5f71f543e892faa7bf033457353dd883e14c2808d0c920220b629edc43901fa0b629ecc25105554f5e139938ea7ab01c413953d38b1247c29e8c0b301b94f3e3f3939aa79b06e41d953cb80ea3fda9e0c07127814f2602f8080a76703e49d953a98faa1f449d453b78e2e2502687cd1f1a1e341a6e5c20b276e0b626dacdb51b92372a9e3c6b109694c4e1ee931311194f163e887d70ead4f0e8658272a7830d0c13953bf97421a0c5c953bd890e12729ddc0af03a603829dcc7d10fae1c1c3a953b7874602e48b853b5841a3dfc9d9c0b105b14ec60f4851aa713128c3449388a75708749d553af8b36037a78bcf17275b083408e4f6ba17a3f747b553ab8fde46647b553a98b2a1eca9d3c22d07d94e962cb84b8a74707a406f53a1a442139a9cfc7d10fae1d3a9cec16306554e6e98f85b2a733097c1a9539784be328a78bc5c50b864e2c08e8f1701ea1aca44cc7170e81020601b80811132248a9cad0970b654e4e57b868315cd4e465c68b910d062e029c7c0f505b135965718af707722b826b1cd6508fe358a6b4c4811ad14e3605880dca717080c105811ca7131acc7f98476a70f045c9c2c04501b94e0e2518ff4a70301ac21c537f8d8a0494175537d894e3f129bdc22102394cee092933aa6f32bdc52e83bd15c53ebe27a8faea5d71b249754c9f8076327a7bcc03b1ef14b2e2f392caa68315849a046eb8bda1baa998c0412661) (ReplayFast.packedGroup 6 0x43d67168ce5299e32d2716ce2d21ea3732716c28904f638b22f1c17f0c0617e42e4920d0bc636227d5d235241233941438cb48bc705fc30185f908c6483473e817f0e16180ca8781190b92178c7d585272966038402681929f5703d47d585191f5a3f5c9c745e38fae17e473e817f20f2180ca8792d1023217143588ff501ea171c2f1843f2082149c272820f2966152c070802f1c6a3794124884f19c2227474b89231d5611f475e550f82fe12bca5d52d1802a4b42a67c28904fa32f2a47c6c30de1523613d9550a8ff1c0c32944df8b1646c426f53c9a8d24f220bfc17f1cfa195438187d10fae510aa34cce11c5209ec6f251fd894e479e7518e9708863382582c1b9195505fea67817f1cfa2c147d1925922e6170c98a93a9241a12d457286b11fee4f82582d4cf02fe2c141e9931528fe4bec37d84b50d521ab4a464b0582fe04648fe8111299e39f4a2e952d241a2c1435586af0d62220425a83c915ca4d2c9c782732a824ea43ea87d10f66162c8f3952f19c23afca47828b1cfd2c1690694cf1cfa2c1425a86ad1fee4f845724b0582fe04648fe8111299e1f443eb93a9096251f458291b128d2536e3ea87d10f72162c5ca8b99172e4f9c2608eb2a8d31ebc88b473f8c6a1cfa582c17f28d2483408c8111299e48440608e7d0faa1f443eb87b50f660ed41e4855f26922c1490d8fc327c14f5e73e87d70b86171497d94bb27e20f24186830126960d449eb54cf82fe47f49aecea319c2111475f51fd894e12d49af947f241905fe9ae84b50d3639f49088677239605fc1da83d328c6180c35885c3241a3fdc2538d0f23fa4f866708ebf050638a29aece7d239605fc3d893e0a3fb2c34593915714c9472e30b85f90ca122963eb934882ff05fc25a86b123fa129c33193830232044473e90790d2622943ea870b0b8e4d72452c1350faa1f4438587b70b8e167c81087d7236254543ea950f2a16415c194855d02be02bc07041358faa1f4438587b70b9617242e383cb01ae03540f281d50652083c09a8f8105ed05fe3e894db0faa1f443db85990b16533c1178663022212c434991cb1cfa41e42e185e30b8e1724a5d93e702fe483468788a504e654561b481752a292296082938f1fae33846f28e2904f6229271acce11bca0a2475f4cef99de37d413d8e34960b2ca45868a652a6e2c12a9ac3b72a692c2658a8a6b076e2c22aabc97712f625cc4a690b712e155565c68fdf17a1554e3f59308a91f220417c830d291e183482255498052090484f81ba9e0b38d4782828319dd4d760b1903d032e0da419495312a1510d6381934882ff10d49af817f2a92152c9ae4c658c7218dc6324fcb80be3f2aaa8c05f2a99553e3e887d728e155362f88fcb806a3f2c124554b9e5e3d8c2788f54a9e30904a785549a6be05fc00e84e4a9d30bfc3da54c78db653a2a53c5f104914c9e3ea87d1264d4f6619087af064d46ae32f80a5235603429b5c5ef203546767608e531d863afc6a68ea31bca367473885e5046e197c01c83f10c2246747df4e7da7b20414113809706f64dac25984af03324eb41bd8ffb033205cca65819702be056c81b9475087e09dca96945d01c202cca538e7d1102116c18e8080a94f05c41bd87d528fa531c82b82a10aba167ca53536b86f6025c11387d127b204143eb81991ff64eb4a5f947128ea45cc1bd819704ee4dac11e94c70d564e0c73e94c519c23a5c7518443010139f60ad837b0556517418c888099ab39ec73e844319a9551e7518e9708823afaaa2cce11d463b0c6f28e7f00c2492a040cec119c23a8c7618e971d5601842f6808091031f543e887b525f62202aa1cd331a5a354c6a5891d1a7d55063858880aa7f54e45bf53c99d823aac9e4953d88fe3a5aa53c7d50fa2529a9b5d36b28ca0aa2987c7d50fa24c3aa37c4af28dd44f63f591baa2471fb4891913caa77159c628553994f60edc5b655378fd254d60d092e8aa671c342cf553187920ec2870c3b716dd06067d5818121c11cfe3f4873f07c154be91084e0aa37546c544552d802e0094070552ba80218cc8dd55298c661af2a3fc7d50fa251fa0bfc7d70c3e05fca6053c99bca38a474b8ce10bee4f22a47c7d50fae523a9ecc663012e4b049ec552784a21a4aa92c7ed07c1302e38a8c0aa58f353474b8eab1bca120485ac5f7258d0ce638b8338914b3a5c7518ec319c2018485a88a491ef3af474b8eab11ee3aca9ecd3d90d25443688686b8a33346647ed55239cfe3afc39b8ec2a2eb1fac8ba5321a64216b2a90c21d0fde16cc7ee912eaa335464543551f8fa21f5c3818750aa3b446489d551b876e2de2a8cc3b716ed4c361b3946b261951e684f947920b5545e79087371e3954560c89487a966521aa89c7ed0d755446a5980e0aa1f542c0968328aa1b0fe41fb8462827b04f428c550ba9aa0bdaa84c2f70651220637d904487372b4c440839aa9cb1f5ca7244d989b2169a9cac09d05514cfe3f39395267d541e3e885b90b16540aa82c209041a02fc7bf55038cd6128c23941fb83f60e62a80c13f032d447e10d911ea1f71ba42bb90faa23f03342be911e8e7f24a439f54ff80c608d2a7ec68324b953ee2ca87b6a29716348a54c6f8b0e15c42c18c6ea9f324a491254cf8faa1f442ca94cea84b086ca1254f7843a16caa7ac09d055553ce48b878aa9e3)) (q (ReplayFast.packedGroup 6 0x83a71bcce50fa21ec4a614cb19bca3afc714827d196136966d28f589c5b379475f827d1c513696721827d1c11339604c8080997b180c9454cbb80d23442636c2090ab12ca62b8857d18d92c3e05d855303752c066a8827d1a752bf657e8da509ee366a57ec4fb09f23a7a452c7d50fa20c5ca2746ed86b62c02336c62104dd0de63f5932085af14048384253961a2ca41ad8afc845f32eca924081997a08bc7f6932701024eb4850422f997a0de49d4822f05ae094c0408e7d09623c5c08e841501e603d49af8d1129160a0c6878ae486f30b5c1bc954f05ae094c73e86551f550de616b954f05ae08b41298e7d0d362b945718af315ea2bc43f68633043a449216bc25305ae0de411780811cfa1f5c336437981020b5c65e825320260de43768e7d114a185c32885fd06ae4c3c2af8b0f23fa094c25a48a5a61e0d5c3bd8ce48ddb094c0408e7d0dda185c3289059045e3c5a376c2d70e06229216bd2110dda094c73e8655202632f4987835701021dec3ea87d10fae4e2c9d690f519ca08bc08e82d701e63442672c55f2aaa2c3c31b8de91aa212d42f8849909463e447574b0f96fe3f7c5cd42d585aa38da57fcb0d1fbe2c92376c2531cfa195465e80810dda08bc9d484b1023a3c5c57284151a1e03cc9af46ed9cfa32f4987855f06ae32c2336cf17291610d22efcae315ea0d6c56f42b396622c3c1ad8afe84a70204129866d044e047407a942e84a702049d68253095e0acc9c7946f29a2089c851815102be490c08e42b3810239f41598d1101e64582159c081275a4e2c3ea87d10fae089c16b4253997a02041298e3701ea4582129ccbd1fda12bc21f8ce50c2e116c1598105271e094a159ccbd1fda404c6728e7d0c2e3fc422d87d50fa21ed4187808119064dac257877b020a08f47bc8fbf108e21347cc89031c5a1ccc1b593590c8a177c13982c7208a006c36094b50dda550c1598e5a9c5b185c32794bb058e394c8128d4c99cb32f488084b3261e157c1ab87d7086a38b49088ce52aaa18d45c78fdf17a538b665e8fed220238b40408cbd1fda404c8808e7d0c42395c1b4826e9caf0b1c72b8de4a20312cc82cce7d197a0d5c987855f242232c2809ccbd1d813fb63ea87d1061a514a71bc7d50fa238da7bccdd91a66378424691aa9caf0a246a890251cad38de3369493079253a4a3c4e2f824a3de26ead3ad1f991ace30f84a70d65373ea8c8b8a9a37089c678d3ad0325336e65d913a9987087410b8a62997f18e431b8c72997b518c04082271e2d32ee88c9512996f546c5c64cb3970a2a041db8b7299632b8c7ef8af096b748741944a69a442415a48dc56114d108b611686f3879e416236ec60328c514ce7bf90a089bb4b942fb8043236911ee2f98e1285e30d7c1ae8b5a8303089c0c9417fa5ca45bc203413586560cfc19440818faa1f4465f818101021ed493687b8810314cc0c083d300a20fdc65f80811cfa402c0bf843f0ef604143ea87d10fae1ecc695920d2a5a038487684e90a020284178847b0e664d243a9845305f23794119813519d2336c65e8c9d19a617d437983f100c600fc0929100826b38a409a948d0bea3b3a23dce7d010206041fb83d30fa21f5465f87b3241a54b4695850105e2014407080a121da402c0bf843f0ef60414a3384511bca137423d8ce9197a339464e8cdf0bce246a23dce3f08f6553471744dd9c5a533c672447b826a52342fa85eb1ed10bc63ea87d70c4209cc68882f1208906060bf87d1197e020473e900b087e04143ea818109ba1ed43819467095e1b747f680d508f64f2236ec4630c3e54343e887d50f6a1bec21f952d208a094a299c311063a065a26ec3c9010232fc0c0817f1cfa402c2998617087e041425781112832094e12993c889ab1f543eb86b1208a532c36e84d509b914ce1e9817f08c612bc08c920d29963fec1879250830339f480587d50fa2060468d87b8830318840bf8e7d07a614cc0c086fb0e060c1418894672a1a373a0c0c62102fe39f43ea87d10fae1ecc0c0943f0c9d14ce906827283031884259950d21963624088811904e634440c08533287a167a141c283196232ec6598281196d32c6658828704f2330a658ccb119e10a0e141828b04fe0a146ea4dcf8fae08f4310904528f609ba141ce371b9e0a0c6fb4e37851209ec71b4e118bde17a47084fcb8bd617c42fb8f349a3739f43108d1b044207940ea8111041e4f049ea83470641346e11e945d241a2204688c6211fed32fe0409462996309f465f4ca9a02617d42fb8e9e92370fd4119803f024e13d4a47891312361ffc4288063049209f46884ca59a36329465484f11961346e7e584fd09e6346a7e5cd0d09ea341209ac27b1f95020609a92fb0fa21f5438587b3262a171c0bf87d701021034028937325a24eec259859f0aba415c8d8817f08a202063858135262a4bec2e285c302fe39f4040804f0bfe0c341808463095e483407086b329964f5c9d98fb727a9247636286f081031c2c09a92fb0b8a05fc21f8105246a247418793831bca338404082851cfd24760bf81350b8a4bec1e4934b0e16170c25793830d660b1c48e8de4a46b05fc09a845527e124767558ec31ca624746ce52099d2e178e76184fd1b3904d638585cb0b9239f43ea87d120f2543c07a81190bc60f4c06b87b7026a075416a93b5041d) (ReplayFast.packedGroup 6 0x15728b2c1b922c91dbe3b787730bc1106e02a841aa9b702ec23c54d18cce1782173c6c505cd533e282906aa98b02cc01654c380261072a60c60b083152c6099802c834b1c8c82040a99f3202a415a81a50ffd0ba636482e887cf1fd41f344e18a9613942708727236152360448fcca8ff1284228943ea383211c26448a7914e21442644521a8024704290547d8afe0ef4840547b8fee41caa3cc7850bda1a12999c04900d24ccaa37c6f50dfe4d42a33c7250fb118be05e862ea87f01d4a1f545d87a61eeaa29c017004a0372a27cf6f04e9512e2eb85c90d2d51066b68d7508823602a1fc6270871408e8118fbea87b17342e286528da71b5c36987d8a85f03e416e46cd8c3a09ca365c6cd0d961f62a14c2190fd253e41f0541982aa0594862414d8fde05329fbc7210e3e17827f4c7ed085641a47f4523d843248f29f8c3b520653c1e7818f0709e23bda9ebc17504561c948608373032a0c2c92253cb843203b43f686a122094f261bf837b0ca94f1e1b99152a47b48f408553bb8e4a4e5a9dac7f9274d3f9e31f8fe69c971fac72553b388de12aa7f3c6450ed11ece3f887b290cf18d43f280eb1fd2219c7f342318e4608c41c2817723624ddc0ca80472753115c896538b8fca392c47188e51242242c39c93838f921af29bec5751fbd4dae29380730875021e3918530810b021c0008084a6b317cc46c86c521a14cf61e39202a24b338475f84471d2d2d6e5bf835f173d2bfe57f8b5a9643449459053378c461f628d5d1ab0ca94c9e30e82a0a64340f40f6531b8c16106a987ccad05be1ac4a6053098fee16e24bacd0f12e94bee92f802d218a01a416f529d847a0b8266dc21919b548d628d93370a29487610c83dea4231a8c168886723fb1f94a944d798d421f9431986bd1212243c4678d78904b248441251cba47a04228dac17503213e9e01f824902873e9c0a14d79917e35e28d5c2a1233b187432651998b9e19328cac6330e81264e4c98995005945be2e794b095fb2bf474c8ec909fa367a5adce8116b6377289ec7310fb144b6035809ea24b2cdc3198b34a2333a6475a84f31b3d445e02a8416a20319bc239433b8cca1a420fdc88d111221ec43f81fb067543862cd87ba99bb338c2418cdca1771f94a9550a38f9a1f4c3a750a18fa61e5c9a4507b8fd2053610e9198828f17dc279812724ed00160a68005028d416630d84590ca1404e2fc85cd0cca1d1c3274feda53a09127dac7eb042e4c2235bc4670d421f7c341856f0eba1adc4878887117e15145a0c1fd093929861dc8a609677070c0e38d98963744b46a84b0394c62c6c1dd8b0294d72cec5a0857314d5246e2bc891a9d4b3b1475284411d313c5e31b86b89cfb17d499e4e5780723ed2708c5f71c2138e633b936a9b971db4a984c2f8fca30ba456c7f511593626394944a99cb08ac85d4c4b8be24c6a603c7292881300e3b5942897ff1cbc9fb49458c4e4f2a310d50d1b11022e3ea87d10c2e472c60187b4810333940458e7d2a9e19543108ce50116020473e822717fe251442f8113251647140b18dca928b022c310822717fe0204044954f19ca08b473e8df9128a551c1294bff8faa1f443eb90bf02ea486c0ca830b0f690ace1598c0717fe308a603c35906be301a5ffc35d17fd300e385947e97fb44f4a00425384a62ace601835d06be2ff2310cce5011608b40408e7d0fa21a6c33b836b2396547c3109117226212c436e946302261ec43d58cb11cae551c2e485cb064604c4a91923f1f6630646258ab3036a41ec8ab4621811639f467291cb2a3e02041b5822d0fae1b740448df92a8e39fc31091531c5a094a601cc0306b23062310c621278e45426fcc4a726bd372e2e3870b06560c9c1e4950a99631ec43d5832a96b709f470f4aff95fe0a1c1408dd295ff382c13c8e44928b022c73f48a58d620fec78b94b491033cac8ca8d7e89bf38e413e8df889ab4224745436b80924152045c08b16b64c3c2af8fed06ae020473e836b0d6232ec875837f09621954658436b81162d6c7f6930f06ae020473e87d50fa21f5c72b836b0e161bec38687030622531484e822721d60da48d8894509aa044caa394da89ab427472b855f2a8e13521b5c08101162d6c1b5804b096a4ea420b436b96b602040458e57261e157c4528fed06ae39f43eb836b197652eca3e948b2a8e22049d484df1d762e52440c7d50fa21ed41e784d59c5a2bfa1b5c0f50faa1f445ad87b5010239f4113818706d2083c4a28dca867f2d8412b8b508117022c230808081172d6c7f6808b09664c3c2af83571cfa4844658408b81021174040846101150b56146885b1119022e73e87d501021f444a2836b011634445ad823d05aa220475f89b9136a18d44b642d596b63fb445282d51cfa1f5404087d1128a0cfc98783d306224fc473e80810116344411e84b309aa045c8ce44d587f213527c8c66b08e53de65c090e114f93c5e01290449cb74b9c7964e5780d64d7a71bc187041d2d6ea3186050e1617242e3808116b603dc71b8227012206340c383690112083c194950b036a53c271bce7d16b6020407b94630c061c2c2e585c90b8e33948e587b1061e146c1138091030e476c10793e727763aec9be84a32a8e3d0c61b4b5ba8c6181438585c90b8e02043ea94bb01ea38dc1138091031a061c1b4808916b6)))) (q (q (q (ReplayFast.packedGroup 6 0x3b7618f87549be719a46f94edb8be64ab276cc3cd2091397607b80f108ed38ce36282ea943b4da40704a1b943a0d6c50d400d8716003415a4df3a64a0b0405a82de8523012414880e29be317dc9534def86ca08a490d924c9b571fdc39187569b5303d416f446b882e11ac20a4da78e4614ba676c0ed223647ac725490d8cd24d2a47ac7632379231638b88f4914f05d49ea4005a1b60012451c72f283d131e03083f510021ffc263825c8cfb508c515465989424d922e0c60901c51336317910908e9109e05b84a508e9104e2e785c70c99047e2a6910080b7123476b848f00b6047c6d591170a1e3ba208fc4871dbe016c6d5848f1dd222bc22d90ed0a1e17142e3860b25ea3bac22e845b023e0fc424386111dca3bbc6f98ced114e1b0c05e91c12342397208fc05b090e123c2e0811f00f6369c0638eda823f3b846d480c78a1e445a03dd2f9094210640088013118a10e202dc07b0b82121c02d801300f6106476f92f91db101ee02d807b0072121cada8501023e031c6f994c12b5239bc30885ed07e2028409386c31dbe117405e8ced1cba018411b94e0818f047c03d95b50a020fc402d801309d208cc4868847109a230c48186590cfa049c36180c70826109c266467d9f163b9a32cc3f10c223b94209c5ed0d8619f4a47411f80f656d42868eee80b701ec247811f1dca104c02d865900f600e4243848f07ea049c45180611bde5304ad48ee91dbe1794308850d0ce63bbc72e86c3046e02948774def80f613a42478ee91be614340638eee91473b6402d848f090e01ec6f784131c66228a6f7c5c50b9a37bc2288419002210e42508ede9bdf3b6c2868edc914717142e68451298210646f88011099f128421c441380b61714267405b80b601ecada85011dc9016e2478ee900b6104c267d31919d9104e209843f00f6143409384e9090e37bc0308eef1dbe56a423c84770c2214d424c84291146133a6f7c4130b83114476c441380f613a428694c100b610642e08413090e37bc7198ee327363b72719c07b09d2121c063805f1c663b7ca3f8ed89bdf37c49cd8dee88270184ad38eee80b7181c777807b091e016c772811f8a023ba202dc3f700f6104c2e5811f005a016c30584e92b4f37cc063c12707ea00e4119890d193e031c423411f80f6181c30584e9090e123cad38edf023e11e429a8df31dde243442388c3099e3b92ad3c50109b611e4770407b80f6005420e85fd0b8a105c01195a720e2121c453c8a71dd501eead795ab00f6569c838845b08a23bac01c8df31dca56c476c407bab4e01dc838813f0cee030488384152a1a105c03d8ee4ab5756ac243848f2b5956d62478ee8ab67116c88355afab56121c24795ad2b4e41c401c8df31dca08cc1fa812709ea3bbca8695a908a21324ad78ed8ab6308cc26483f5024e56be03093f9108e03143ff55ad9dbe569477455abab4e41c42ea85c7083a105400984872b52229e2288ed91be63b7c23b88a709324c2aad4c45b1dd5569e90f8cecab4b151c2725279845605d41b89278a78f1c949e355a38af23f7a89bd137020d465638a9194aa330e0492641cd83420eec0e647f98ff254628dec2170ace40a48de8542a7f30a249fc55a183de49b40f5468f8bf21a3aacfc8d9037a0382acec5cf0b8e194aacdd1a305ed56663008692ab2f181415555958a364dc428c55938a1a52c6303841ca34b14a421e41f989d607e2110c22103dd07e62fb91a4821b011ca584107820e07e408653838fca2234447892112164e0c3a055918dce19fc3c5558f84120eba464c5af09fe232447052e98fc6068c2b992e8ab1b158c233958aa3af086407691d7269d562e2d891bd0a893e5e23f8f96a8c31dc4a3054fd8fbe53f2ac4c3c106ea0f92ac3c0f5271e0b7410786af27a9443688690e8ab0b0404ac1c6d327cd560615f94ad816a52b2abfc35f1fb555f63818754aaf71c943ab55798d4655de3f59575a376392aab9c63505190ba609582e899771f5c65d8352aae3199c23c55138c82191c2f054a1aa260c8a93ec13b294246ca7b4c5ef0bd217cc7b4447b8bd211ea067c03b1f7e49f4067556f8bf255b43474ef79dee3c0c2798daca42b48545eb556d8b9a1714327556b8ba2172432755698ba6172c32755678bb2172c34755658b8610eaab1c5cd0b8a193294ec23f2539558631a86b6827305e409c872506a1557e177834caabb46cc0f5555b813a065a9f7c0390382034a5afcb5f17020d6c5d7539b894211da6e2cdc51e5e13cc7aa491f86d2454a0fbc7e70c720d7412b88992736247c0fb93eea8871c0ca21555986b2387e12b8e1eaaab197c3454b3b967634b40e28d46aaa32ad462c857f18a555360299014a983015ca60554389e24b8486a948ea58b0134962519f824e13d4267c6c3099d3f762f582890992467c7a64fbd87023ef246ace4b1fba54922b5c56b2149233607588408e0b235446646f78e0a1bdc2f05541863a0c440ca41b3836e06caa62c045298954de05b8476aa6305dca96c21f032554ae14b8654aa530d9438c551b83724594271951aa493169c924551f8372546e3bb83aeaa330e1411483e8aa2b186c947473b92521ceaa89c5cb0bba1c42a87c5fb0e2154363038414a9a30fec30094d0a9f3015420e41b3836600b2a78c37f032d510e3f8944287bb46e41ee54e98416) (ReplayFast.packedGroup 6 0xa7c1224021887e00ac0108019013e03444da8245822e3572068c02b07ee0fe408b944080c7010c4d28407087e00ac2e483f70ba20fe41fd83fd00c638146fa820309020a7c329818d0e96363c84589ea80c7101c4d280630882010c21f802b004200641fd80d11e923bfc14f89b9013d03464d28407007a10fc01580210032120405380d104ee027c082899281a3029c4d28481007a101c21f802b004200644c8884f103e0344082809f06f6010c73f42359b5a0a7c6e14063934a00f40218407087e00ac010801907f20fec79d8efd0902029c03180d1020a0dec04f4063934a0fe470185f700863bf41fe8f3d07f63cec0158821113e4cc40c68db68087101c1fb83f92a8e101c4d295b703f200ac1fc83fd1bca3acc75185f70086091413b8097052e09247148847109e018c30a8853113a08d41978e71028e367418586971d86353427892e0848b10fc4b642039c06110470541f9880e10fc015802107ee00641fd83fd1d7a27a404f827703f23c9c7948dfb0a6e09141fe83f71e520fe47928019087e0084015809f04ee13b42778f311b6606347bb830b1dae100c2f58f2d052e38f4101832f10ae21cc174440387fa0fdc794843f00420064015809f09da3cc42778db306163b5c095818d1eee09dc1fe83f71e520fec793853707f23c9401085d10d92091c423885310de230c10182e909a238f4196842104ea569c4cf420380c6185411a832f06163b5a0fcc019080e10fc010802b13d2027c13b8ebd07ee0fe41fe81f920ce13ac27b84f90806101479e8f571b7e22041248441108e3d4c42982971c82018c30a8235065e0c2c77241f98032101c21f8021005627a404f82771d7a0fec1fe81f91e8a381c23e851283f30064203843f004200ac4f4809f04ee3af401383fb040638142fb80430492213c44e81f9270e35da101c2031d79144e2fb9260840714dc10183fd07ee2762122c2030a261454185831d1dae3c3497186c90256231c43b885105d609141238389071600ec2f88e5f1ada2434797420387f60ff44ff893f23c6523c2aa8a0304061f342dc895e93d3101c21f802b0b92174404b8651138927660b18514938b0fdc1fc9546937300ac04b89b5887e17242e8837f0ca5264e068881f109e4b924acd1a713263c9c2438d6c910300ac1fe8f03031a36fa309d1850c251a5e01380192585175e7a284f31b75101e4d28de50056172401385d707ee0fec1fe84dd25ca213c44e840712b24e1c4408993234e1a5c3d58eb309e23b0a4c9c47f132526961fb8e96932712346bb496d8b921744328477d85da0d3c1a687d32b1d084628c87af0a2900ae10883f707f2479c015453b89023532015c0270056008400c899284230fdc1fc843f08c6084413b8ce10a76430c6f2453b87ee3a5c01b827700421744142827b1cfe38a429d93071ce114ee1fe8eb30d920fdc74b85d12ad63fc43998ec309e24192108c3f907ee118c4b689b504221df429d49918bee09224acc3fb07fa11f42758f448efb17242eb95bb0d263b0229dc64b0c5627c44fa89b90fca269429d944b13f21af476089090efa241229dc9b92b5a27bc1fd83fd1d663aac29d8f9a842326d41fc83f708c618ac3f58211137227148dd87eb29ee50044c8821707a225624e2c9b5042226e41fc83f708c625b432589f50fd616a431589f9138a53dc77a8ad3132215dc4ac89eb070245da4e2c9f9134a0fdc1fd83fd11c6237c49087390dbe1ba44f585132116059c2d1916524c627624dcc6a30d422714ad389e8934b1c4c38a91d513d908461fc83f708c625b432589b9136a1fac4b68211124e239ca1994f71dea26442af85631f9e0fec1fe87cd0fea1554505421184221c4c38a91d5134908464da87eb07f20fdc231862b07fa1d0439c83570dbe54f4a1994f728023bd44c882110abe15d41f685130fea280aaddc3f707f656e674b847f1d5554f61fb95b711ca242ca9e83f907ee118c31586b9136956de1fd8eaaab6b1f4c3e68752a8e31fc4a3854aba9561af2a7fc61529fd56c63e987b4ab5f086c1bc55ad8b1624fa882c7e52209452634c88e50b61441607686a10c6a44121a2c34504e53fae10183e894031f9c2d54963858a0b7249fc3fb07fa24fa4afc95f0b0a15fc500495f92be15dc4b148b9a29222e47f555ab85da0c8a28fc7ff098b05b4262851eab5303347c255a78d620fe41fd81010955550e7a88f2b09e23d72a70c1770a59523e0d791e28f7b04043de547f843e056c0f754238be6550aa0fc1a902aa07ba9d8d173222e07b2111c223079a07ba9cdc37322514d0e3418378a40b087c9024a6b82ee4d0a48dc91b14d54d7e8f0935f05bd396e72d8e0aa60b1e943cd87d8a5f31c1c3aa48f5834223d297ac6d309c94ab6311872f251d0dbe1b7909a83ef1c5c0fb52a79f6607b290dc377032947ae2b1857d0aea2b128e0c17724d146f619f8aeaa34319c4161511b8c461c8c94746658cc619943ec510186ee493286dc6cf065137be1b48def04521f3c1f64d61a08a178433482dc868f0d1c6b050498e4a491a7e5c7f10ead3e2e383860c9ddf0aec35591329b1f37ec70384f31b1d384636784e49bff02d405b86748dff3f2c7088dff0bca37f237ac6f50dfe1782775c15103293ba610381949dcf47843444ee38fea4c12770c31b27613b7e6be84f11b09)) (q (ReplayFast.packedGroup 6 0x1fa41ab802b141907ee122898f0592084c07580d9048208fc003909f047a0b2c42081a3066e27844e78a0d0ec61fa41ad8717243a22440fd82010666388219bc1a30a6a091410980eb048208fc003909f0bba00a435187ed2276224444488390402401443f903120a223a449f89c7066e0ccc4788ed50a7213442728ed0927f0914351913b11124014828903110fe1fb40758fd3066a261a474c1a3042609140758241047e001c84f855f24b6275c4e483351fa521064c780d91082269c16482450d46001c06c88db8b7a19dc8ab4841800e1fcc503858b20e50b2e4c782c9000e03643f982cb0cee210446d8a070ed6162c38187b691b745641224841859619dc122898f059245644e781a30592084c08294e313e6033442042cb9362263c46d81a10595236e00380d90b7a090411f909f13c2277c0d182ca8b7b1fcc8c642cb84260b2489d889110720b2406c822b2612157c92d899685930b2416583b7131d0b2e120823f000e427c164894913a50b2681980d884af0e4c4ec40d981b2090411f8007213e091411e898b12a226ac0d0821711d22764710839305960b2412b89870b7a434c4c74257848a0b241658257066a25a43f788da91d3090411f8007213e2524875898e8b7b090411e87ef225e224444482010b7a23c2420c24501d6090411e8d3d1aaa0ccc42048db915a263a06cc007004a005c46d902d128e03644a8823f1a7e03344cb48db848208fc003909f131e2524726481391220f6219bc889200a2244075821920a20cdc100400790260dec0034813800e36e4315823d04760a8403b8813048a025c4a38fe91361204e11a898e8cc30dec1904007846a263c1228969000e08d42ee82410476172c2ec823d0ba608fc4de898b0cc21f8c7108ddf1c9a095c1658279130e0f6c45188891346498c38a93c7136d19864ad898e8b7b1c4ca4a40ab843e05740f74007846a090411f81b9075a0eac409875b033a06b447489e513022744504896506b2085400380ab0a8a15c44fb40ab91b6224ca928a0e800f23a44c0881313a20e241228257046a2794120823b047a08fcaac8e211b9a385c70e903b0cc202ac2de88611f3236444398847062e001c71848e9848208fc1d581ad127e2542003c00711d124fe11a893f077a263a4edc6c9250e4baa49fc24513b624fc12b896893b7204c4c3493f847a08ec6e88241047e38641d581ad075a1d6c0dc8389046a263c4b489a712a20d642b9821525d224fc7b0803b0bea408c93f4813848208f411f83ad07561f4c40942358ff208d24c1c20507d10dbe120823d06dd09164c1823d047e4e3c12249cd84fe374a4b7d09b12dd08d6120823b06ee43ac11a94a0810f05dc04348778fd61a84881920e848b260c43b824509710cd61c98333066a438a4e5c3d328fd2586389835492bb03b491e495b8772262a4a5c63710e125264a883b7131522e61af863510e122961dc921c90ef0404358929c8e0b1c148524245932e08fc11e898305b2497c10380e50fa21a6c8f087430bba172c45288770b7209142ca88b8848b260c3a1823d23c208fc92f87d105b2081c2ee85cb114a21dc2dc80e50d3609142c588b9936225444a390d7137909162ee802909ca269c2e589830e8608f48f0823f24be1f443ea82d90416081c2ee88a504820ecc43b85b90abe1f5c8f9820d01ca1a6c29788b9048a13047548467139625244ed895b02de084c0d0883f214909164ae894b139a27ec109816f048922e64ee8961140a27f43b18467117121de3e885cb002e3f4420e91130faa452c2cc956728a626744d3846710ed27ae3b587b693d315f485349d9848239aa4e2c2410476231e0b18326837306e44634793844a165c0f647918f261efc3c849b98fa61f3c1e08feb075d22663f38898936b1ac4a5a4859888600dc19794ff255621624d2c61d052e418a4cfc0410be64a124cdc0190e021f4c7f39348932b0dd476c4993816645722f4c5f70bd237a24c8c27d24f518a6390862892db445c0c9495f8096027a49fc7e323520f6a497cb3b2171243610b821504262932463c241047e1ddc1d948818aba155c3b585a690ef352c74a848d1d6121c63f692a090af17cc20445c98e3a1722410c6a31041214e315934690a31fdca23482184aa0b42166c2ad05991cf638b835b0e79207e7638f971d59200e3e987b68e7f0d7c39f46979e163c64788847d1e45194e40180828c2b1c5449790a48ba31a8c7cd45c98982506a2aac35b1fbd14de1ad907a8a2718e41ae94e689a31fcc6724441843643da210c8bf110e119c5a09144880f0f1c8ef4405877642b2201d4f311c10ff66ee90b51cf5009e364802687f7087c0f583f98412065207bc4b5097a03dc25543f7870e556a1a7c7e324790ba63f686bc848b068c23391dc846b058c1bb832084074eb40cc41f9819a47e20a3c4672069034613d8cd281373b7c6b640639bca09e4714404388c21942015c725069d00661fb8e972b6e0064240899a804f04ac010c38b05d621c481d40198042430c01580430032026c4ca4019804e006406e8d4c80870084015829d1389008601583fd080e07e44d2804300c6008413b80d1048a11041018f031bea357434b81470469080e13b802b07f20ff414f818d04063d4c0a38dc2848b00ac1fc83fd1e7a380c77e818d028e36da068c02b01a2) (ReplayFast.packedGroup 6 0x17cc86f4fed89fa23644778856868f0a5c90c41398236044c0ba83732182083c4eb8139068e273c05c81ba9fd70df43aa4fe7a77e2e727f0cded1d9a0a246744fd7870e065a7e9c1b5041d3f3e8cc87109f931434ad94fc18fba50d21eec215076e0f748574fa1843e4d8c0ca4f978da64e827c0c35f1fbd3dfe4f887528ddf374421c463d8bce1bbc47c863c9efb0e7c176932e9eef079406f4f6180d20a5c8a74f539aba0bda067c1c1019d3d267e0803b25113cf62e785c70ca11b2642488050c750bae36482ea9e5b171c327432f8d8a0cbc99d8fa125953c96a3085e09e3307049814f0b891a42d2417c82f26593c0e30e865093b70e2c4ed4145905e0512002c041000924762fa891c9dff18cc31b8a6e9dfb3ec402093009deb0d7c9584edf91ca1a647014c1d983a2a7a76ac04525a6027a768c01b013d2ade2b3857f18b92ad655a85792a752ad655b856115693ac62ea85c70d253ab630186929d5300449694d898d62561241fc7d70fa21ab43548e170ea5051e0d180ed107e051a4dcd40504be3624127825102f2268c50149838e3a506a1b2c365137252741a887cd13053a5605c8e37831e38da726c16329e1385e38386f90bc137d636285ed0f0a197c37889131f3221bc0064cdb8536217a495c5f309ee12243c18809125526f617b83052041263e17b82f92041251e4a3898f000e0f3c1e98e171361263e4de8947132e336c4c789b099b7001c12289b10cae37d24c7c2450d46001c1da898f19b6265a70bc98f132e385c4a84e41891e3a7271ec57b214d38663ef868324c9385e3f68007076a0914066915e9c17206c9414e078e461d4a4b7c241047a25ba1fcc21f227e05741fc4e03843604226fdc683045d2d062b98b4083f315f40fc4cdb8d06336a6fac3cd12a128260928a089bbb35ac4cb4dd392c2064a6e8c07326b53736322863f0bc1370e0668fee9b7727d40f64db9817a19cc1614db7843e41d40f54d6181fe00b26aec369225135561e981af0b2651fa6a5d06104e519b6137866d0c4a1f6269fc21f02b6064a69ec21f041207ac672c0d501ae2582055c591035e02aa367c7af0d9e4fec82d4b41834643fc9f4902a9677068c10b958a9653086c87c4a4d8c063f82421c843085128360268a0c941f1dac3da4a0d815e528a210c56f0d421082505c75d0aca23c446f9186941308cc7f64a078b1216e410291f4940b15ec9a140438c3a0a5c021461f8c3e4cda382c7050b91006600c8d608deb006437a4a03803247924ffc01924f9043600c810c93fb0064a8946f780321bda4fdc01929891dbe00c876e836700640d949f9803255724fbc01925f527d600c91b293e700647f349f180324fda4f7c019283127b600c916693cf0064a3749e5803253b2299c0190a65278e00c950493c3006498649df8032520a4eec0192949276600c935093af00648ed49d5803245b24e9c01926c1274600c923e939f006492049c98032490a4e3c019246526de00c917a935700648fb49a780323f5a4d1c0192089267600c91c8931700647e449878032411a3a6c0190e991da600c876892cb00647c0496180323dfa0bdc01902f500b600c802c8bc300642f0495b8c664952266c689099a3e44a1749498dae152427348e9847608f457f800712920c3c4744949847608f457f8007061e364249fc23b047a38b2474cd8d04fa368246dc72314d60c743a948d58c6a4e0a452c241047a0da484d48a381324a2a420c20d02b60652199c21706650b2e2e382ca8d2f1f7c843468d84320f82330c7e31149051e2b7814685d31a8c17445138e2e144a2dec3bd25d116663f291948a73087446a450b8c46469223dc5f708f511de0b9948c87270864a92417982f2557a03dc45100f50e4602b931a866f0064163824521890cd610b90a886671f848e342cb8b9e1a32164c7e928a1095e3f19436846b160c59441fb8e3e516a06cc7e9281100ae8849010804b177401490571d76279a003c1fb005626c406c8235131e00944d5912f1122239c10e80070b9617643498997205215d42b189a1134e44d412b402583f60b2406c85cb004a176400b84b109661a4c4cb847708321a5a164c007005616642af823501b2263c85389aa84af00ac00385dd00523df42c981af20ae1eec285822083f700ac00383d101b227640fd8245048208f411f89471362263c07586a304321fb489d8e4d1c4222241c88393101e0cd4478816912c2261a0fdc241047e001c84f898a81b307ec06c8007048208fc84f823b047a38b47298e71071625c20fdc02b0482001c11d81fb0e06056c19441fbaad2036601582410476056c330402b92a200ac4a380d9096226744cb8241047e001c84f898b048a172c2ec86930b7a269c2b880ee805703648198245131e0b2410980eb000e0364120823f213e08f40fd82cb04ae27840d08333101e22240154333848208f40b483690699095e1208245042603ac003823f213e1a8c3f6913b111240148188257101e068446d89de84af09143518241047a05a41aa871311e2095c120823f000e427c4ef858b20ed0b2e120823d03f6228c122898f0592084c0758105000e036411f909f058e007c0128535034655244d886a30fda44ec4468891111224841008169069a0d541ab87130e4a23c43b189e313ba46544ea822b095a040a015d21d07b2))) (q (q (ReplayFast.packedGroup 6 0x1382990c21f2641404e3319012938f51ac4e35433a8662e3a795cde502fe3a5a432c6c510c936ce7958f3109f636ca77acec11ce23b0c6fa8e5298033bd4600835d18553b468568ee880c73a5c6f28063216930ce28c851b0b22139a613c4f31d6530960098ed0983f30cc60f8581184d2a7e612857f153d528600389b7238d4ed63ff88970811388690492e693db51ac4f64b0b9d7a35342428eaa8ddb2cdc3768b1096074ed41074aad800e2722538caad06ba2a62531ce2105023a3a530ca6116060ef41db8b0a94c329c45308a629e3f0bd41d64f159e2a3c7c23f8f0c9c0b34d42438e04a93b1eec507859ea93705ec2974e2b8aee3092671cce31c5609ec6f352178b52485ca4d45158a2a488491a5329a652146aa4dd5510aee15e455f4aaf8af615f455744038fc2100c2d854958af615d4616548f973e2dfc1ad8b5ca60f025ca409306a91b548c5cf411b8236044c107433387760ccaa0dd41b1715520e5cd814d16fd51be1138f9ca8b70c9c1e482f6a8a702ec23a545196c22e14aac8b50a897035406b802ca5cf3a5c9738de4a88f356c5dd5439a8722e42031c0631cfd51169048de509ba3a5aa1bc21507c12dae1dd8b6aa86b06d47ca543395160ef45ed52d9876e4b62846c37f211950c62bb8fdea85f056ca78542d829a2f4a3dcc7d50f71506ea168bd4a8332e841de8a7a87b71fa41ed540982be05440165405975654845c041b183622742178c2f1171e0d645b3538793ea4e1a9fbc28504f233029f4cb7f2a422e6a916c61f2511356ea188d5a83e3001c0f881f3008e27d28c0d22d14cd0e9e1d39180817f082405f8964a79b138c75d53bf836e06d43bc53b58366536a9d0c329240e0bda4bbc93f12ed47ae1ea8c5b85da5112629cab518b6314c2b68ab8956b47ac55a539f8af252ba724c2791c912c0605f89f5036a0f52537cb011a65066e0cd8cd894bf29bc52f835b14c54a760f1929ca71f01cc0bb843c825b04b49108518a53b0c0c94e5387a0ea0f529b0c5c30b9e1c42914d22913c91dde1ea82f90eed4d6e4b0802d025a0652338c67105813dc633887d8964b2c340a68b249ac73dc46b153518c0e10629a4c7092a193dc62438f70a68711cc9a18474857f0b0415f93438b8a004c071533782c6445a998c57d1fbd4cbe8c89510a65b377c747828919ad4ca64a48518a63718643985311aa8e094c73f530d8612548a983c15b13a91b6636c8322865f367475f8e291d860cbc7384d439a86016c73b53038e5242fa774c20d1dd14c06186935525c14bee2ea934a9dfb13f477e52e98a4a1f62971d2e30541495692a83d4a25302e416250e5a1ca55ba26cc4d90b45373633292c08eeb1dd43b88dcca1cb44a48724e39a6da3fc270ac7e50e8131ee3f387dd18f517de2f985f71c723852972c0b309554b8e30e944e93bf057c4ef52e18632065a969c6650d2504665068118a29f17e48a752cb88fa3d2a961c72328e14ad63eb87d10ea54ac63b8877513f9421630d9084a3f30c4428d4e958fa63a5208ac10f022a01144e780d523f146be33384aa9d2b19d439447778eee4f32390c72104e9069e8d78669034e3a52955cdd108794a9e8658274a5433edc656529d87660f521d0c3a107654a266e8843aa50f3dbc13652418f3e490208cc1190222083a1d0c7d307420d424fbc01b13ed4a162e79056a5072c349d58b24a4fb209c23152618fe2519a92ac2f9076527de00889f6a26744cc3e893a6a487013c9c652418f521f6291fc3190a3548ce27e84fb1e5548ae30f84388e531cb439485e087470b1c12282b7074647e64b0820ea3ef1dbc8f9c1b30ab547962ea82f68d5f0b1c12286af0d561bdc9cf51e38cde1f628efc21f254d18f6308863ca3bb1e743d387d8a3b74ca42e2900aa3ab081c10690ad03214726040946c8a5301cc29451c7843e07aa868d0d10295398e6668e63088e397a8e1ccad1a1d46ee6c0949b1ad93f2ea8b8ef09e4b0ec43ba8f248c4b469c3e98fca868b18941a24edd9dba0fda8d1d1a3069246ce33285e0a353432423151a78e0646963f887b4a3330ae47925195809e48aa792c00704a23c924fbc01d13ed4636105820703dd460e0ef81d5041d01c6058807122b945ee36591a3065101c60588fb903b201c44d35177843e3e528b6c9f10e9945ae25584b8a2cf014406e515f831e061ca595157808a4e328a7d2b50c994516a5980dca27f27d41074d398f061e247494d37a27e34e42f28d36a27f17ac2f88d8a9f7725847dd5135945228941ad8a3aa2531e749b65103817e00b287fd3b50ca91afe35f928ca1f317d498843f587e20fd475050f18dee3dfa871c0bb016e3eca86fc08107a90b5616a83e0a1af1dbc2ad46bf8d7e405a83ac1b5036200b2294c5292385073e0268183031252cc83a80db039e43c24ffc1af13fd431635191fca18705d410750b9a042531a856c15102be0cda854c22701ea083a846c1630e1253c419593550ea91dce236877329d212aa845c36923210d9617683c106c9421e15b81b523060b7283dc603003141d64a394b3009a26dc06d50678fe645aa2a5c5250a92152c833496da38a25b2833c7d91ba237e27e0c5851f814196115904782ee0652822c33705c140ee2829196a06b018414584450066020a816c5f7211940ae84d8bff09c5408e02485c0a023) (ReplayFast.packedGroup 6 0x4b0425584552a093dd610f815903323f8c4f141c78bf219a492989f10fe21d4c7b6936d0de9018e1f6862b14360a0c81b80631b7a19148848f7522c22bc45798a1915c62b7410d86a305d24a7c48789110abe20a4449918922760ed40e391bf14b93dd632283ed1436065c81b804d207e12bc7e68227277205dc7ba8ab325ca038281fc1971ffb056c06f46458c56286c141864522c22bc45798a1915d21fac35095748c8b065c31582831ffa3f347ba8af115e62974574864515cd3ff60cb862b0506037c0ae8af115e62ba45738aeb0fd61a842ba94aa9eeb078c0038ce48c8b1a84a51406387da065caa68a1b206e08fc7fe90cb0fea40fc7ba821f02ba05640cc89e502e602f4366908500c64ee455984aa80c710fc322841d12b2018a842d0cb097140fe86583ed207e191425e503fa1960fb46de823f050612e481f8db90ce64784358861d22da1a4281fc19705060fb48658a1b0fea12e481f93b90ca2186c255503f88b625645734ffd87da286c141903702ee3ff43918087210a45dc7e684550ca217ec3a987f10d232bc45718a1914ba51f457b43eda5a60fb414186911e573f340ba8f048d231a440cb954d0c560a0c7958f7501be2bc45798a192af24252795c3ed05063c1657a8ae315be37ce1ad8e7e8d23065caa69037047e3cb432a843f21963cacab7903f13a637cc348905b06163c12865c23f1436065c8b08fcd009a3ee605889609e57195421f81972a9a286c3fa845b1b223caa3fac23f009a02c44b08fb887db065caa682291faa06641f681730fea1b347968655087e058ca878f059c5237947618e7f19c2017c9254e4588aa45aa50dc20721f90a1650d8a208507065c141828507492ace30d928885070a0c0cb9037050a3eac42f830702b60c649268ab3217e1f4c1d78cc1a24a54fc7454ab3850a3eac0cb8319249a217c1419125156639fa141c197050a0e941428197050608f47d5885f063e0c1c029846321963eb40ad815102c60c6485f905501c600b44a292fd0fae4da42d38db529ce548c62b4283850a33040cb8283060e426c1788f04850b065caa682849983065c1148fd5033205cc7228fab1982217c7d64e45aa9a1b344e646a58d4a2b4a65accb509ba3362142c2851cfd347e23c895899df4db42f049cd939a33ba660cf051a3e39146604d1f850209fc68f4e45851609fc7224c9b8fb2187c398407f9d3e366c64d8e6c806f00dc03f53f78c12402a8bac7a30fb13fe62fd864e874b3fe43aa41bb874a06ea7fcc31f1f553b969178ff9269d0a1667082851bc927369fb89cc9973181c286841498331a8c8ba49cd939a32e22a9c5530a2d305e09281271dc9175e2eb8f26958f306431a8c168a83150421d4235846a2b1aaacc1b328a538f65c28fdf1775262ea6a898a96732ce45888e3d1665150642a861e840b068c2a041e1841208120ebc1e103ae083aa62c43f288943960d9855c8d2355b42fc90e50f4e1a429b8c7090a354c5e0ee81d3041d47bea6a91ee9d2b1f5c74a50dd8082437234bc2190d2d478e386832a98bf1fdcabd4b1798be2c5a5cecae5173e18d45ce4f6d8c0219943ca86909c834dc42ea95a498cb3a5c6ce84f91d7930ee28c851b2b2a151c98b4b2f987631945978633166137262d192349b6b3db46a48e411d31313652a8c55183631343f6895c8ea31fc43a84c219b6a372461051dd8cd6478a851c04b2b2534b6a628041007a34b23ccc79921451d363a691dd000d04f6098813c92ff548c4bf44d989b21462969d56d25811d3e34a87f125a61d3a7b3cec11d56121c6a6468faa0a1a3a62fc63918be30d258bcc5f162d37266da8dc909f23d9aaa8d41916fd55263fb874eaa7b1fc43db553b88ae45aa582c2ed1609545ea8f862eaa2b1fdc25c5513a0ae3aea6c8ce971a9a1234760499f9b223a6c7668da1133e39d2826d109209a1ef26c8c2811c3a388c6c8899f1c614ee69dc948aaa0b17342e28650984f3a5c6138d9ca9ff35446d08ecd1cea3a6c0e087851e3d53de3ea808124a93cb62e78f2ca9e7082c16e54ed89d63d5a583cb0716220ee459c54e99b22388c2798e26a9cf3b0c74b84f71d79538e2fc846115ad3bfe2fc8ad78ca21734960427d84fa3a6a536ceff15ae18e453654d393460b7aa62cd490072366a633cddf216a3a1a61dcb1d187a18d461d4c5f8c6e18cc58c4c219e6e13ec7994abb9576308462f8f6b18cd05fe6ef817f1d0d4b4e30087a125a509f6711827d1bc152d67f68ddaa95f24bc53e40f580d2499c07a8fc2a027404c96053cd8a3614642c484e68057189c0155359975a2b9c31a8baea60f13a49e6525fa9a634d6a6f80391a6914ee755853b1d2d42566f28e531a9a40947604205840a07aa83dc74320f52cee2b38b3a93730d9c4dc48db86fe236a00cc74300313b860f18ee093f3001c4fc508786f64c1a7f6c0411fd92ade2be8ab68d9f140c367473d8fd21cf24dec6d1137934f60038d3c933f13f44cf495b8fca256a501d25f14053c7e27e93588597175416549878e86261a3b8c7711e3d31ee3f28c7a8ee71aa43b940f981f2421a845c175211532f63f3909488b31164a8a450b88ba32f2039c0730a151d0e3a189468b7f151c28085c508f2008c2e384e4898f16fc26340a9846e02a2887c7e5221d52963f29590a94715f47da44e18276)) (q (ReplayFast.packedGroup 6 0x29161af835d1489361622e90ed032d34c66988d8509ea35f22b8d4b90ae13f7600a80552a113d467ee8de49cfb367476184fb1d79314e62984bc94130fc40308a089ca708ac92849319bca367476189311d6531762b68c5c9c0336746f28ec31cfa3aca6fecdc11eba13d47a84df9928e114485c84b898a711448b540279ca63a2c7558e71004e3aca23dcc5308f638042f38dfc98ef086c99f49b5a3c226d2631c4e9153531360d9876e936b3fcc4da4c4380d6115c6fc4b359d3636847668edb1ce92cce621863518892c4629d8c4c87c70f8c3fe491b92362cca57cc227000e261e9d6819302a2057c3ac4437a53244244c340fda61e03f40808436930f261ca1f85c327b5299e6f68e3104f633a250fcaf9166a299c50f8b110d46084c117457198c615c463b50ada15a0b7a71cc7951c7113c669184f11a2d28569049305203224bc50a524ba4fa43d276fc7c706f116ae76f85aaa45304b461951d78fca1aea7a7c7ab20ed1b4e57c8a1f16223d3c59a45498da61522856d0ad22a93f767518ebf1fba33828eac5970a3545bea66817ea23347846d484b69fe71a247f94c05a21218bc3de4ab5a23213ae75984eb1d2d2abe0c58185041d08d655a8c0504692a7e5578a9ea1af41748cb85cf21ad040e7b783430205261e884943f130e45bc16c51a9993a33646698fed19d14606105820703d5440e2548462866f0cdc16e47599392458205bc0b70eb1436e25691a8a1731acc2554d6198f61f843f58c7e8d6703ec6b046658cca1acc3ec4c7593b212da48ec2fd059517d697b85f51f7e49c448e4c0fa9aa566a401c7cf1005303638b92de8e3b3034607871d18e942569a69094a127076c0c94ad18c324c122a4d4cf0a924ba45684a9b86522a6c75d442f897210bc25484a122053d3e10c8f4e9eb344c425e47698ed21eda629c47b0bea17ac79b4ad18da6417254eca9d2a8515a62c085830ad22b4254ecc5309ee2a72629d4ed1e612cce8c08b32846b2ad411a8c52875b4084a6383ac9c8709ec14486d79eb2424c72143ad875a0eac36b93fa9e9f1a8c1174e2b8c6a1ae2602cc530ad2160c5674c018aea38aa587d1851c9504ee09d8b0e97d303340834b038cce536a564c4b915221ef254ec4ed1e512a6e85c928c9523199c2528b0290cf2fa452a8c0518ae31544338b2c942b2b2c5648a9b152228544338a6694e3531c86d84e4890312042468f4e83b30bb462d87d30759059606f816503b245123b7c76f0ab9297e5388a5e8ddb30043764a7194e20d7c1ac8a9ca37f28dc0668a86a2ef2e2c5e9835b16c545b6236859ea2bb1da43da46ef9ba2083c37780fb0059450e33e953f1a8d45061ad8b46a1fb1ca48a950cb96c22efc1ad8b84a193475417050afa966457233ec67d17254256252820ea10b2e440a68bd4a1031e145d84e939d263a443c18e8c8db31b6431f503f815a4b927e6d0b51a653f2615080629ee33dc49a540bf841a02fa795c0b7041d3c1653c80cd145130be827902128a52cae571952115e12c8e571814d15e127365888fdf166522ee3d8914090db516c195482b94ce2c44599939f1fbd1d96a5980da8d8f1b2ca8746459e423c342788f1a8c7f0c8c959832a8bbf56e4760453d8bfa106a291c7ab0d290e960299054871f22bca91406380c618fc1c780a381461d521c7c63f00c6217c7d58af52a46028e457819680c718fc0518197224a018c1d28ae480c7286c81b80630456430c6b79125173a094c74042f185e2177a094c63717ad028e31f806308c612cc256841f1ade4ddc81b8197143608ac86690c3219219146e8816915fe532c4b3896b15c62bcc50c8ae715d22b7c57682df0fda086435080ed23ae4d3c38e8add1176230445b88bd119e21b4449882b107a24143e5852305a244ec08480a3071e499470c865b0d8e14f4094805f0196003c3b2463f80c618fc4e685fd0caa194430c92451f9251ea4e6c0630c7e4ddc81b8197143608ac0cc90c3156655340b986cd139a479c57248c9a7262bca31fc62b00c635bc46484b30c7e065c86684ad2a9a229c4e68ae315e62b9c50c8ae90fda086435080ed0d7a243c414815b0212033452e48c980c635bc81b8197143608ac86690c32a9a05cc36689cd1e091bce384841487db0a0c2dc42bf87820afa1d9cb2b22862c8a141c7f30d29018e03182830eaa1c0c1d94283a8e60a0c57a83ed15c62bc40cb813f206e29740b18aeb0af232f447088eb106e224c8578ae11fb6462c1ad8af728062b7a348c62111910fb611486f307671a540cb815b07da36f434890372196018c82181970eaa0c2c1d9828315e229745718ae1076e27a4573469187da065c0318755063a0fb46de80630506189434843ed87da018c1418197185e2bd2785c579210130be18e95229193326c23143ed8506065c81b924d07da2bc452e8ae311921a44827816315c242dc57548c985063caa1f6d24d000e018c1418197027e0fb45788af514ba330c61795230dbe0c7c0b18aeb0af2232475f8ec11a9a33846f284471e153dd69c7846295af01544f2464590be014c07184630b864e3a1f6ca1b032e1fd405882272451071e29484aa80c7018c2fc8645038e12bc56b41c787da018c3228283032e251c0e38fcd1eea19dc3158af115e6286452e910d0afa2b9a7e6c5f91436065c02693d128c6) (q (ReplayFast.packedGroup 6 0x2144518196836306d40d8433ba8da4af419d42218c6e3122042c0850a22181c7d1928b1a3502162868511013240f4110850d0a22089c04c8193207a103c28380850aae0c440038dd301664eb2042c50d09661c34042857106220ddc34a901d28363c8a110c311044102162d785a90a22026481e82ff087e1434283860709d21c34384831106f60c54a3f8abd020a34747048e43010916be2888099087e143428386070e1a0ddc3f387330b524554113903d218649441ab86df0dae1c74927892711ce0c44a3f8abb0b5e15ec2be8ad88b5f42f42d7821715551b5e2d4903d05fe0d5c36f84e906220dec18a947f0dae15c454f951f043a1cfc5308cd68daf1ccc0828d1d1c12021413d86350dad02166e08d1d1c12305c4178084954f16a460e857d154d33a674e8ecf1cee3fb46d14a479d3a37c46f549658e2e291a1aacecb29fe3a3a081c94712ca040c1aa4cd399a6327476d8ce89c4f3de40bf4e25976229f45c08b411751388e2e38c3299af4eaca1c4cc5998a335c6748df519a537b669484891a4d09f66858d03090e322a0f8c1f1013a09f22f4c5e91bc217ac74d4d618046135ca4d4d3b9d3e37c46f64c9b9bca300e85a8e9698031eac78d4bcd81be077c8a2456784be47821d3cbd30ace2f3213ec69519360c5c1888c0103e20df41b386fb0f561e543d0870d0c02251c1d385cd0cc6199c6b084b91a7641b40f98c0304fa4b5497a842d0a5935868898d3b81be39e21d3c3a70bc241841524c9b980207c41be8157061e09dc21f9209143d307e7e68d48980307c41be8315061a055a59ccc1f292a306c6008c1e95931ba4a144a6f9c4a38c47118d3b2846389a50fce971be23792398c7311d31219e6ad858117a920ae4158de11b363ea4736482b9be22ce46f647319be2379a0f8c37f03e109f68bd8731236507c634a827d0f4207c471c882a83e31a5413e87ab0f5a3ac4047818d031e251c95b8d6129a23d0c0f894ae90571a5413e8f4f0f421e541b486fb193509f6969882b06d602540478187031e1a5478d901906d232eca73907706ae19dc95b8157159235849e183d310ce287c6d28a6f091609f2415c82b061e055a415d03d0d2a3c6c4e58cbb241240641b4907706ae055c415830d24953c6e3d881569dc714642c7891d027a139a73cc92f1e8629f26b0c18f24e132eea0a90d30d2903be5738add15c22ba40778aee967337c4a5a8d8c95ab2b549534adb967243f2165c1630596231a55ecabd15b631a263ec08f1ba52b56a1d841c959f0a8c23082a0957341c499183208c4f189c23145718ae22f3c55c8ad50ade2b3a26cc4d90b4d062e0c5804d030a056c3b24c2f9f8643d256dcabd15b615f463e4b3993a64c0a596cf211e3613d46d84b07965a2c1c59c4aa79552158c5534009902e00240414ab78c961d5231ec6c30c7915c655b857096231a246174b018fe653ea3a1c74329a526e63a189b8952316a46b043c5878a3b8a531c01b1601184e3f58612827304e49e3484387e2210a50ad1991e49274e12091a28ed317ec7e741478426051a34eca631cf10cee995833b0ffa44f226ac69d0d3e23b2217c72720d50e9e2fc86430bc10e9612f904486a307bc0d481af09cd055e1a892b71d621a544a381570fe6134411583a50c06217c22e8769219e228481e8f9d1b963f721d2c69502ae1fcc25689eb22fe44c406f822b20ee1344875835125a64adc7588947085e057c0a883a5299e274c0c6808f08ae548c191802d29c2135417680f9036a1cc46e583a71141274e34a89eb06a20e94256913101be4b4c21f806308c60da441390f522fe4b1a217d2091aba1bb479580771621055e25c842f08ba114475686dd02ae45548d7442f89721a541a892d3256e3ac42178605074a41541b5907928c622840088013032e118c881903d05ba52841b4842d0e622852217c4b906a23ac44a3842f02be054435989d3031a060c047818906462b240168a911f6654ec0da8cbb2a15274e0b1815b0d2a43ac1a892d3256e3ac433b806308c60d5c1b484a7085a209c82e8731215a43d49328a1e885f12e434a83511d62251c904832b06520da42178187012a023c0c78ac913a6219c7e9853b271a27827e9c9471521274e28c813d251a1acc7e9802c885f0da425c869506a24b4c95b8eb108c640f4253900f085a42b439893051396037c50a43518d2a4adc758894706f6522404e81972646274c1bd809d032e056c06f9489264605440af8a1b206e0d44302952728c622843338e45085d274e04e87f320ee49e43cd8ff286a30dec04e8a1b1d62251c1a889d31fc639121a8c37b29e902fe05f8350a5d329e45438a890a722842972c0cd1461055e02a93231d5a1b740ab86671bf14ace602951f20994aae91193a0a4fb163c27349e1a5aa037c1e582f6874f0e9c4f04ff39fe64ddc4e9913c8ed3180c87687689e5740f4231925125552b264a384571591326e23184b9094e10b464d49eb8fe6162c4f54ee79dce36e2581cb031e5655c2938c187012a451263cc371236930d663c814d186931c604a8c13811e00b242ccc13159630ac63889e918ad09fe13f8858a4cb4c1454e516b8afa56a2509c21b14252786a5d87d8885f251c21784628e5305d439489e0887b118c256843ca1730bdc07c82748a9314142a44ff3845612b47bacf750331) (ReplayFast.packedGroup 6 0xf541c481531a9632a403f813d087e12cc669840909b2227c348881908aa38fc01b413d8caa04f20a9c5b507c504f687a912502a504ee1e492fb042249f44b8412d8caa088459a40e1809e0382067c227027604b400380cf041a03c407988a2819f04ec11391c10276089c19d813b025a493406782bf22c2025c0489055025a04ec846813d2739033e09d8227019e0cee0ba9268819f458404c8097012204ec0968085044e033c81180e302c6423428c85c3032a4dac9268354819f04ec096924d22c2026404b8091025a001c09d8085044e04140b1908d032a195409482f112c21bfc6fb8d5f1b5e3bcc05080ce857f134434a42419b423a6c6a88ecb1d6e3c64747413d8c021c3419d412d825a134434a8241022604f411390c3027604b41208d6f09a2026404b80910112021427483d502c60654832817109624d941b783a3057e195479e870927990e8e18d80e30b8e4f321b7c22721860e8cac342bf84da2bfcaa381539fce291a096c241012204f409d812d057e089c0ba836f2186054c0ca42bf825a07d409e812d0482046c0488097013204ec87f822702263e5447a8961274e1f340b88fb3045a02146e489790aba156c4f18503057e0e7c463412d848204f40968175023504b6042812d1f8e1a543d69018825b090404c8097012204f409d8085044e044c26d8709256a1d5409689c51e7a046c7d98f9512c2146422c84e7276612d226dc241027a0ed409d808509af025c04c8113044e046c7ca83550cb225ea1aac6552621090609d8dd482a7054c4e441b99eea189c153413d841204ec11392688253155c5ce87c1025104ee4c081870236260409e823b031a021418a8519036204ec0dc80850122025c04c93c920aa0bec1bf8315031a2564597835483730c3409ec37706d226040dc8241027a0dfc003822726ea1a540488089030e0d5c04284b109ae12fc28184db1c4a35acaac811a89af02640488089010a1cac08d94e12ab2256426b4241844e26049ba8099012e02440448187031a0d5c04293c90622146c28c8589097e1c749c3811a83730da44c08187023606e40038981027a1c3c37e870d06fe026404b80910112061c0c6820b036206cc07a87430482168c497424194e6297453d8a87151607dc53a413d800e02440c3818d010a089c1948519123a04f417b8241139206c47ca41b9930202649e481b88f5322ec34a41b99302061c0c680850622146c28c87a90b4606e41ea47a9831a021418885190a360be41bf8099012e022404087a90f3e49044c895470c3e149421d4991973a2cd24c7c54f28a51d6611d87589303058c68d497f8a4a199200fc01f087525f6152823d0eb125ee4ac94049013358c6b445718be62022110c2210ae22c94584814d162d122e2458d711b1612246c3448b92f63cd42458f6492f7123c2468f3292f312d42378dc892e71c341948ee30a3525c688e8514929b4954a7b87a90b1e3e5a2adc55b0a2924fe3e987cd1ed90e9e4b088a284071d5411e8aff12fd0216101809929820e9c04281632516170c04b926f044e4be46ae906312632bfc493d52315e9228e4d581948e57456c9c0872b2081080e10180511146182c07194891f45228e1d3806304060e9c87382aa8407089c1d38202873f0e7c8f29426874f228c1d38099030e4a2c2e589cf023523d649f896891470e9c45180d501ae05741138dd3047608f487382a521ea25a2451c3a702ba346a1d3c163074d20be32f89da837702e40dd4777891e12147a5422184ee08840a683b28ae34a0c2b88b3f162a2cf41ed87718c664e0a2b8ccc3275615c239fc7710bc115c65898b19162e4c7a1d9cb17158d08861d9822118690ece31c8635188d0e9e39f90e706f61cfc1d983a7010a217c113800700a2374c058819322aa40f4194837710be03040b9822721860d5c2b88fa31f8643d42598b228ae30ddc0b885c30b8e229c17b898f1b9643d457b8a5d15c616f4577455795ea1f0457243b3861a0dec11383a70326155c9e483b30e7e43d445385c31f450ece2ab93c906ee0dec11383a7032640f492891550ae21cfca7b9373076a05cc1138fa30b8610ec25584b526ea1ddc9ae83b28e7f0e9c68d4571844e08fc68d80510162374a2abc30d06ee0dec11383a7032605cc8aa903d2186103c22d85710aae30ba36bcb8f15162ebc4f48bd28ae30ed42598b2a8aaf089c0c9823f1ba602c49d643a7813253041d38501010a24c226bcba7175e2e4c5d68d7917450ece58f8b2714ca0ecc58e43a7813202440c38085044e145c1b483a7000e15c426b89c913a2155ca1a928c8ae3021428b80990482155ea608328874f02649e4836906ee0dfc0428517097e025c0c3835709d20c3417c855709a6135c39f86d707920e9c49f897d129a25e44b888f512f50e9e4e88571012e026411394b30a160e9c6f48e751b422c6c6a88ecb024a327a1d3cb9d0f820e9c53645718ae23b146f38e7324f6367a36bc0970e3a1b5a39fc0990962495c7e2928a8e3b24fc4a6897312f22d044c046d7812227240448227270e3e522abc0850a2e061c2ab45af8b5e3afa07ac09701e916be7148de51ce226446ce4571812e369407ad26720c603d485485cd2251155e04c82272516044c2e385cb2442275c27341b98372136a120c241202e136e11384db21562742042c6070a22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdc113808102ee3e5427091b129c206543e78727027e4e9c9fd855711d2555a040c02b0132024401b84170056044c08b809900aa089c04080f502ea08fc86180bb036a37bcaa3953f022a55048b741158eaa523207ac0550056045c08980810132025c113811503063ecc1089541000e06c407a81f4842300ac08981151f66060c02a81170102026404b803704061d544eb81b101ea2bfc1aa8d6f045a246c2d08ea515c9045602a802b022e044c0408099012e024423b8037044e06541048171022204549e2904324724be438186f90422001c190935b13160bdc93383b10c520af42f04211844e06541048099012e02441ea836f24ce07d657f954715c9045601b80550056025c04c8117022602041aa8d6f045a07d49338aff0252177457541118eaa0c9c98386271ade07d408a40818132025c0488477006e089c11d902306d6038c9ad85c30b8e008c5348111032a35749ea8080822300dc11380970122038c2e38a6908ee08ec9ad8fb306320c1c05d80b9004d02063aa8037044e065475d82090ab6090401b808106de280c0fa90de810319646b781148057015411390371ff600ac040845515650206088822700aa06640319481032e11dc01b8a1b13be01344d3802b083605d47fd90370dfa09fc26c9133143a3bbc3ea80812582054c94e821084ff1bf402a8063032e089c23b80370056106c7fd903705260c1c18c951904fe054c0c046fd822201540319481032e089c23b803713be02cc0cc804d0056106c0ba8ffb206e12cc32486430dfa136450e80810b4e47dc86b88f68dfb0154031802b0c96190c32481112902065c1138477006e286c4ef80b30332269c20d81751ff640dc149830706320c7c79295190dfa1a5475891c914d24c6c9828a9d196609fa37ec27f0bbe3de213fcf1319f63b4c7788f0d04fe38ea20dc45b0a7908d6aa8813b8eda04763f987b4805701540318227033205d47fd9037032e286c23b80370222269c15482ab060e0c6418f9519023a00ac94c411d8eaa018c155907108c604740c08fcb173d0476231813a8223375402ac037044e08d402a845f0bfa439c22d841b19e1015601b8235243e00dc11a805522e6089c37e405586ee08d411381110e3a061402a951102391c761b48111046a12cc01b907106f60d5c1138193207a1c74113819302e609b487a8b228e3b0b1c1228175044e4584ac380511f71044601b823522aa0444a7c85cb0e3908d611a809927920dec11a809906fe1c3e0948ebe8e0b0c4417c86cd966a48242ad4235846a4f2436644e1a4ae1384a70443b8c3e10ea366c6cd022208d41bd8705224a38d45724705806e089c18993f72016494481e837f05f6170c2e38a6925123aec8f3855b16691b361bd8227275a064c09f8235224a2b94474871c846b0dec382837f2ada3cb4ab48369095e12cc21f8037044e1c3c38e8111241a3fd43668235030a28341074235a4a240f453488810b3e08d455a8ce30e611c7611389868e1f089c806954d19e11c1625784b306f61c141b4924b06ee0d5c5914705844e0c4c0c98f2b275a170c8054025a7920c3c18892511ba6449401246fda75a25b213ed3ff04f91a4684b8e14816f04746da80b71e85196632a86278ab61bb474045f789c60c9a2aec5d30b96194211ec23d0ab9156e2ad8b208bbb0f8c57a8a5d15e22b7c57b82170e2e42622aec23b15fe25a22adccbf1665155e01b822713ae4f9a26dcae315d62bc45768ae115de08749a044d9a5c60aaa08acb9515d604545dd43e387c615e42bb8a8c89af4a6c19544898bee406a1f1cbd50b0a2a1a1d1c5c308390cee303841a8597511c90b8867175507de5c18a7f076e2dc208acb5116c207dc5df410f977654845c2408596da2e545ae8b970e0a2e6201bc33b022e0cec0448227006e057404889f9021e411c04b8085032a05c408a831b1c46038a08ac037021e3b6419d8227006e0574087904707f2165c044809113f23f1c0ca817502e208241da808509ae1c241658c3281fb03f4602410f8676061c01b83a3021e4c5c0038114874700dc19d818702260224113815d012227e4042954103ae146a19dc227006e05744c080d701aa374c9008171010a494469e81970bba0c4461940cf82e6196421d85d313c500de0678117006d08fe0488089044e4d6c11e8097065a089c8f78aff12de274201bc16328de033c08b803684433314673413d9ed204f479b85ed1e6904f62f285e71e7104ee8e182a8825b3e7c39f4037a89a0d5c01b8007019e0214113837b0276013c18a901501c60c4c17d8dd306fe0ddc80c85190b8e494481e801b004602c44a484e7279a0eac2c787fd224a1a44096413b86ee02141bd813b019e48347d684b306ae51a4591413b819e089c09e81770276494209ec16306f600dc04284e906fe4f241bb89730d2a04f44138d0f042355447f38e90830354fc82d955082c336646ef8e87205a39aa0a9d1e724ea449209dc1612a2100de0b18037022e033a01bc19702c602143d4803680ff1224965403782c6033c01b810f041a060201bc0cf044e00dc0c380912a2100de0b180cf006e02c40578023010a089c928837706224064994894d0a3100de06792c5019e02142748227020a49441bd830d032640f40b8817306fe0ddc17c831120321464994894d047e374c0178c3b0276) (ReplayFast.packedGroup 6 0x117ea1288eb112629f41d88a792afe1156a448a5c88631a64472942488372adc03143b19512007c1b390eb15190dbe1da925d06c50d9e2bd87e11422086c2d888e1122e0d9c508857b0fc2086c2d888e512161a0c50287c708061dec34a836f06eb1fe4545436f8d7238ac39b8a5d06ea3a0a1b3c3b529fa0d8e1e08a7686c31a8c53943458cce566219fc65f05690cc67d286c685a7547417442c18fa21ee215fcf83020d09fe949895884df065c1158ad684a7186c22a84ce848316242698a070b721f4ca08423fa0ae417409b8194847b023481b407185a601c2116c0351259006600c81a7044f116c0f841a780323bfc00c837d229d007600a801d013d00660d380190a1607c425e41a78032142c0f881a706f63b520d3c0190a1607c41b483570cee1a5495b84b70ef61fcc898829506fe0ddc1bd822b031a1344612836b0b72419c10891e11f8e53643cd9571251e25fc0d38a9b14de0cfc3694211aa8e07d2101c0cd288106c66be92eb1aad006600c92d50362080c0f886dd149a01446fc40198362006418a82ff062208441b3820303e20a94228860109721a5495b92b30e1a2b52108c0190c020c5c18a83110d2a1c343d587a10f2a07cc10181f10dba10743ec8011068a43d44978a5c840712f40d8c019025b3d3c34a4043886214c200cc01901be04b40f884510dba29348b380ad0956502c25c401986f6010c0d8915506d204b40f886031d624adc00c826e825b0dec1bf81b1040644940968fc70a361c12096c20306ee04b425e4043836245541bf804303e21b74756869502ae199c78d87a720e6314a021c377207a080c892920904220c3417d91c70085084689290f5143d080e8a682bf097907d633e8d4c825b1a5489892b7128e07d430282fb114204b466041f58d2a27ac0d8940d0652531c75d91251729079ea0584bc83630dec187837f02ae1c3a0c0c213019a072204dc09b19bd04463f3811082f716543dd411b9aa6123474f41139fce3b02088c7eb17ad03d63e493ce81e7120c79340f18ade31bc56240d7aaca106206ac02305e64c92067ca872a4229e205bd42d171d026e75084451d6d0266a2f8b8c812f146c8c1817b245102463c38d391d9d022676387851d91014e75e8d4d091e3b02015cb6b172100962f685e51d99007e015815b0112014c015802501aa035c00f81971f76025c2ae408980a64f2400f4053804a00ac04c80530112001c0f181968113014c04c802b004a035c1138ce5265d014e04c802b004a035406b822706f6014c003815b1ba5014e0158025003e035406b822703c6374c1bf9568806f26dc0ca4025804a007c0158227006e157479e95050caa06c40488113139e046c7d991df2186061c8e389a50136481c1e985fb1c2e1d143a4948b0e861f6416088550a9a278a01bc09915f2007c04c845b095e00ac113937b01e203cc8aa89b703ce02dc4cb4025812e007c015803726f64eb407880f3004a106c0ac814f030226dc2ec92c11cba3772012c097275a089c979801f803e045c015815b003e044c0128099012e0244044802b006e089c4fc83b500a6481c1e6823d139e046c8618f9501ea0444aa3928f104e4d7c99a80ce8223408c088904315ca2bfc9a987f727d1044605d92c904a63bdc31340f5844e044c0158097011202444fc823d139e430c04c80370eaa044404c8097012200dc18080e30b864a3caa386cc80a700dc90f4025803e061c0c68099012202240158037044e045c089811b13f2075c4e789ff0b96427401b8ab51341007e0d8802b01ae009411380f501aa056c00f402583ea00dc07a81b122e600ac06a80d7044e056c84385c1004a00dc07a81b122e600ac06a80d700a63eac4ba853283eb00dc07a81b122e600ac06a80d7044e00940fa401f9ba649442e9801e804b056c01280071ba507d601b80f5036245cc01580d501ae014c0ad91910a6634f44bb81e915f906c6015815b1a3506060f38aad03b504663e887d50f6903d6015815b095e00ac01b82270326346c06b8ce50ba6172c20e8f2a80a700aca4082ab13aa014c0a7811901ea05cca2541399fbe2e3208cc02b029e056408c80f58eb225f205dc1711dd502068dc81c880ab4c1c193404383023a2a015c037044e015423b802b0122025c04c811702260204315845f24323cf4a82855d21fe1ccc9ad80f514d2405405d85fb0e8a1d24021948b21fa1d0c3ec875b1eda1c0c9df8fb3022a34b46f28e7f29d2371413c94a7109a21f41b0836306622bcc56e87ed0ba102ee01580970102044c90c80990aba045c02a92b501363d844d2813905b9026e95a8097013243fc1138477012215749ad9015006e3cf407a8a690142541422f8105278e36a40fa8fb3036202ec05c863f14c61deca388a6f13e217e44ac91bd1bca552c7a4809a83eb3aec08ad45115d503d60bb85571b4d0206015811300aa089c0408c4301ea05dc7ca811503ea089c0bb81951f2a024423b95410616001c9ad89d7017602e4935802683eb089c0ca812f012e024423b82030eaa548c9ad80b9066e251457f8af4822b015411380f502ee065401581131f2a025c04080910476408c071831903621d54a918fc5249a422425886d681eb00ac04b8081022e02640488055006e456c656928f0942170c20b92b701c6256457f8ae6810300ac089809700aa)) (q (ReplayFast.packedGroup 6 0xb2412b80431516007c508821b2802239448588df0b5225441b38a7925d2033c1ab835b076a29d41b1817506c20ba49c586b914e61b7c33b939925fa1f3c396915c86c329dc53c835b14ea40143f5801f142218ac39a89b914e61a8c818838d11e10b2612b80431516007c508821b280223ac4498a5d2afe12ba12bc2c914ea2a3400f8a1104365004475889311be40143f5836904ae2a0c3978bff090a09541b28361272e1f2422f4365951a0b2453a836904ae2a0ca108a770ebe1fac00f8a110436500447588930e5e12141148fb705c6010c54588e51216237c43f8a5d230a38ac31a938b093e29cc3c28a7f02020e640ce8f9484af0b2453a8a8d00862a2c00f8a1104365004472890b11c6248438a825714f64314676895b14e629fc37486e10dce159c0218a8b003e284410d940111ca242c34c88e31156254c4a78a5d1c5601f485d8683020e50ac26a803d112e102a12bca8d00862a2c00f8a1104365004472890b04ae297427f8e2a84af0b2453a8a8d00862a2c00f8a1104365004470891711be1fac2d4948915020f8c1b08a79019e095c53b83b506c70da400f8a110436254c4a786130efa097c539436186ca0db41b08a7685932a340218a8b003e284410d940111ca242c4718921119e0b24541871b083e10b41ab835b06ba29e452e844d14f65224540836306e50d861b09262889b007c50890c519da29cc53f924d07824132216c01f1422086c44c93b70b3218d454083ad88aa29ea164c177151a010c545801f1422086ca0088e3124216a416483b506c62a040b180cf0452486a1b1c3b5003e284410d86e921f61cf43af836314f10b2638b8a8d11c6248446f87eb003e284410d82c914fe1a848f692631416119453b8a8522ca134c1b98a80859305dc38b8a8d11be234c47189210fd6007c50883ad14ee498c35182c8875b05dc54688df11a6238c490801f1422086c4a9894f0c260b2653983731502058c1d6852d085a29ec164851314f23ef452e43ad82022a3425f84d3150a2f3c3ae85430a7e06742328f950f7a08a42168a79059229ea1b9c01f1422086c37493b70e7a0d5c9268a788087007c508821b280223ac44988df11a622dc47188cf11561fac2d48953129e25441b98a7506ce29e4974921d06ae0d641da8a5d211a133c546866114ee184c539851f150605dc3918087034a107c1d6934f057229fc81c804314f6385c3aa862b13fa1134a308077206d147e54089830b9212fc9248a84899f007c508821b280223ac44987eb06ce29e490e83b511be234c1b98a750b524ba48468a8106ae238c46787f10e06381c54185c9150a1dac507953d0cee157c886862b0ea90d9e875801f06ce2a321b9c72506e636f424243738e4a43041b9837924c2491c3b6876b150229dc54294c70ac242940d28a82890b29e400f8a11151a198462d8a7686cf0d9c53e44778d8a049486844319ef629ca214c6a11bf50de6544847715160de453d869b0fae47f448788bf003e28442148d7908624d3a23bc379003e12dc2428a87003e51ec06f83790fae128c53e84772a921d3c65c895888ef133c3588a73003e2844544862b1fd211da267c485150e128ca7286a90d5a007c508947b06f229ec3eb895100ee01f452e83871fae49149e2903725521bdc2fd89e70ede1692242ca89003e284410d87d10d361f5c2428bfd0c561d5a242c01f1422086c1bc8a7b0d360d5c1c2838714f2252c52e44779b7a29e2218d3dd15050de6544847714fe1f4434d84850fca0de4543907314fa10c454084d10b122a345428683084247a2218c379150e133c21844afa1d629e2218ca7d090a1f9423b8a7f003e28443eb8a8d095e1a0c8d8841f1dc90de6242847714fe007c50880ed043610c41bc8108899f11dc53f87d120e608ac2c5950714fa2a142338eaa895f12143e8869b151a1ba426784af1212475c27fc68314f9133e2af907307c512be2428a830fca1c5449087390c6a297404e862b244a0d5c46584af150e556c866813f02e613fc1ff8620895f12143f2847714fe007c50880ed06f216aa117c22f112220a445f93bd021112165458a89099e18ac2578a8115121f4423b8a7f090a41cc268858914fa2a3435b8a84899f133c54544e1895a29fa257c64b0c56007c50884af095a29fc230806306ae0e149788a78895f007c508862b0d361f5c543929f28860f8a242c01f142203b45438a890fd61a6c25784cf0c561af443b890f117e12742428a7c899f1f443eb92ae895f512452e8a870fd6007c508821b0d3640a494f91850c561abc539449f8fd64454887447789321ac42568a8708ee10a424f447788ee127e00f8a1088ef2a2c54487eb14e6086ca248b0f14b910a653f86b114e603ac23b8a87085210c470144778d6229cc54487e50d361f5c25694e514f62a0c8fe863324221c544848f9b04aa24842cc835722a629d406c8a79292e43ac53b875f151910a653f86b114e603ac54487e50d361f5c10d90bb14f640e454194252af2238c46f88e5230a18b446790050d322974828810b04aa017c01880831946204453a880108521c6a1bcc21b0862407c07687e70d3650948f688df116e127c20f806106f1117e8288a7286f3509447188cf014e00c43eb8953129e46c422f8a8315021c541bc80d30a3e206a1bcc21b0d3615d424383791511) (ReplayFast.packedGroup 6 0x37c30186050c0217e42e585c70b860d8c151806901aa3f1c2da869506460cac3cd8131008e00b485c9417069207d4332954681ab17e4302836306ea03540c483ec81ab0dd46b781bb06da007c0f386030c0a18042fc85c70cee146c1958327076a0dbca0b869510da12dc06a910886eb0db41b9c01f09790dae359836b13d906ee0dd869486cf011c0ca41bb803e0db4031801d184a18042fc81e70c0a172c2e184bd096e1fcc11590670b723f1c6588323133a06ec884836686db18042fc8755003e0db434a87f31e3641ca1b2c4e906c90db61b6869486df1d54a73952317ea30ac639915915950db62fc86010c06079c00f87551e36055c3aa83c9079e539ca91901910b10d9682b8a9c83cf007c301836503e2079a1b5c7d7255a12aa1b3c75522a224c21b2c6950c0217e43aa9131097a0f4c0ab43638556018a1b0c0410be63eba146c1f3125e010a068cddb01a2387212bc19b195246a4002900283730dac0314101a046018a067cfa325164c82021ca89019e2a040218a8704560d8400f8a1106f229f40dc8a79051a2a2c12b8a7b080218cc174844f27963fa41ab835f06b622a44558a7f14e6297453a887f12120404861825f23fe47f40ce909b055a1f1c17182ed073a29da12bc043150e095c27043478d2a0cf63418ec084af0a3454581b914f21fb400f8a110432010c543836112ba441412b428d803e28440dc8a79043229f40218a8704560d8419e8683151a419c542828d14f612b453f901f08ce208c45b9126851b033c0218a87045629f419e8683151a419c3fb81b914f20d8400f8a11087e12dc1468fe914e636240d280fc851b29f419e8683151a19dc0218a8728f618ac35a8637214229741c3828d234d0cf60678a8100862a1ca3d81b914f21fb453e833d245e1ae453f862b095a29ec2008f1714ba0e1c3aa950d06ce1eac797433d819e2a040218a8728f6157c00f8a11037229e410c8a7d06c2242448788ab105222d480f843114fe12b453d8401092211943de841f089106e653e80cf150206e43e187c721d62a342c08683067a241c48b878f0f160ed43748374867b29f48758a8d0d06010c54381b90d4229fc2568a7b04561ae478b863314ba0e0c54541b980862a1c0dc8a8b05930e146b7428d80862a1ca3d855f076a29f43aa83630dbe2a3434187df205e1e420dcc0cf00862a1c14686350c66297453d809d24f20b240dc428d8fca033c5408043150e1fec53e822b06c2007c50886bd1212243c48388ab105222fc48b8107280e29ec256907314fe157c8938467090e2a148338a8d06ca0dbc1f440cf851a2a2c1c680cf14f20cf40b183471d020d6c53a8d5d04560db21a3c28d15162a2431a863307590cf60678a7906c2007c5088a890c564f2c53f828d071a1fb40b18197067a48f41a380eb07310cf60678a7906c2007c5088a890c564f2c53f828d15160d7c1ad8a5d14ea159c7f48a72851b0e3454480cf14f20d8400f8a11051a0dcc52e833d14fe0ec43158fe914e651d414b91e0867b214c9e5428d9512033c53c87ed003e28441b0828d12ba29fa146c01f1422033c53c821915125494448882906c210c4446885b071a0cf452e91e104aa214c146433d803e28441b080cf14f22a243f6923d03fe0864a928891105210c4446887b277629d41d8862b10e21f2419e825523c10ec69a3838d871a0dfc5454399a3c229ca1c6c36d003e28440678a7904322a241ab9525111e242c2688a8d14fa1a0c715837b14b90dce0678a7906ae0d6453a837306be2a2a1b9c725209247ac84640cfa7c6033c8bc836c819f1ccc52e80cf14f618e40218a8709a229f45468a890caa1a5490940cf86e62a3426880cf150d0dce52e8a8914fa0ec43418a871c564f4c48784ad150a108453f4361803e284403b836106e6065c0218a8709a22a341c6838507024f4c5458a5d150a29f403e8a7b095a2a24ab08a7e871b01dc1b09475071a2a2c1b08043150e13445468a790fc6007c508821900ee0dcc0cb835714ba0f84447890b14fa2a243418e2a871b01dca78837382c60d821b6c043150d0d8603b801f1422010c5438a8906c206e453d807d14ba0db4545837315064ddc1ab838105d229e21b9ca8900ee2a041b081b914f6007c508807d14ba0db45458633151a1ba44ad8925121629f434186b886db06e453d8a811fae445c1b3ca8d151229f434a93ea83732a345408043150e08ac1b2937700c6556c541927914ea0d9c545864b1dba2adc25688af03710d9e0218a870dd235bc00f8a1114f20d6ca144365951a0d5c54487df00862a1c00f8a11095a29f453f8683245e2444449839306ee29e21b0ca8900862a1c03b801f14221fcc1b08a5d00fa29ec83984ad0b16018c53e8a7f150a0d5c07686a108ce127446088b7112624141c9910f14f20e14545436180ee2a241648043150e08ac1b88f7285d31dc41c942c9950229d41b0838707022a2c53c82e905922a0a1b0c1971502010c543937715060d841b28a8b28f6192c2c595b314f629f4542919708021304794436594ea2a0417484ae86c32a041b084ae86c751ec3d7875486c3010c5439377150629d41748a8b0eaa0c7c15542e9803e28440218a870fe60d6c1c9888d119e1724839858b15090b260219455150d095e52e835b24f229d2021c0431511033e1d88a7c8087))) (q (q (ReplayFast.packedGroup 6 0x1e1c41688311a4a230c44d8fb10d9209f4317838d0a6a467c68c42d7862a1b5c14c8d290d520004a608d0b09fa12c41868cff07161a1c9bf8c9910ea013c41988d9037a00848908d14838b06f40e091951931000636b82991a420a641868cfb087e12c414c86d70d520c3418a831309ea1ca436285ed0f0a15c40e28001191607042b3838509f633246848221871a09f40538d0280031e142f686c5087e41c416b84e90f7642440f98df50de2159c23b8abf1226321464a800109062004647845b08a21a2464b92a319190716354843f0e5212c436287850ae213d414c8221037a07148ca872d20e20b5c2748df5199d15c602084fd0ae11cb68ca8cc900421b1c68142218e521e1421f84b105321aa47f682210d923324395c38b0e4d1c763c285ed09620a643548d0909f61c72110c2990dae0c3417d831520e21b2427482208e530a6418a8d2289eb12c414c86a9062a348c68b84f51cae37d464986c91999159e01c81c108ed025e0ef80b30a8e4a442b384270baa025a258c2fb1ce1036e0279009016612c406d4727a5ba4dfa390c86f26fd029e32e80a7204e24049f7428f851e209a37bc4fd0ded16ee3c286c50de2245447e85ba8e3b3c7c23b803319b11c3e67d81c119251c162f685f31e211bf66fe84fb09de3d5a37cc21525b513e66d9923309f23d72343c1c100720494362838b0d0e052a37bc5f3024a1b1497746e19dae3cc479380211cbd0a6600f829910be4d5402486e10dcf10fc89695468dc3063c0c3837f0532012407185c510be4d5436b82fb062a0c4c370920915d62efc59a863517791b861bf801f2032146459a914526b2256484a93f28dbb34046798fed19d507c600f81f08ae315c442b46d7803e0062357c01f01bd13de2f3878709ee1aba369c5ed0de2435449d400d9f3221bc00646cd85364032006c6c500191b2600f92428d8f013c89046738ce6545c9a546b791da183c32846af8de2435449946a98626367234dc343250d19f680288791fb119c66dc95810ce2524c0dd87d885a31a8c168466b8b9e301c13945bf8b7e140420e8013002a39020e7c5f1105d002601f90f924ee00244274117822e073a2c9c59b0b26531a010c1250d8a0082227c007089d199645287288cc300546b046158c96185232cc01f0fe908c600f8230893b007c24e4101862a04020ddc7d70375191e07d93b28c73087400f8a128c53004c53146138436184a05fd46b017d189e33593888c431f845054615870e3b72300c01f1431177638087b28bb31fdc3ab8c5f0e41172e3ee87170f950b0ea5682c28b93010c9ef8a1888a7035445043098b920c243d685cb08a6174e13b8c9a8ba3286c2554453a4de114caa245cb8f621eb4838831915fa2e92184c01f0b92192c96085f911420f9c0ab83090b962e92184c5c90c96007c0ab87a10f560f9c2fc946311424adc758830b051a27844e98ba50b92192c00f81570bf2228496085cb06122b3a2e5c7ab04ee3e7c55c85cb13ba3de22e5cc671d0e3a3418f84f91b311726809852d9dfe118403144398a5e14b431184388b43087c6dd459989d2544a2c0c04506f6027a2b7d409065515b687a82a515c9159e94885470baa109c2729367244110062ff84008ac31d1c031455d8c164c622abc04527a115362fc94bd0c9a2b4495e453f9e0a03341db8a268a670a8c83094ee8a3f0574aad40919f6e274c5ff40899d260244044417d82fa0d320a9c43f02a514460f287ba8677144419d42e58ec20b948e9451384ce43f227fc03d23a1138609284db838a13e4205c041029623bc20544cf803e12da24fc197093e0fea260c37f01dd115e10f801f128e471c9118c71207902be10f801f128e07bc0f9903d015e06a40228c1281df065c22b801f07ee087c0ca82090982410c9cd81ad01de499c9a9904d2a2903be260875507ee04046de819708ae007c4a3821f032a02544b08177041a4f140d6862915fe03bc9d984ab095a11c437b84da81df13043aa83f702022bfc0d6821f27364f1400f8947032a065c04a896108ae03bc0b9849d02e205dc21f84cf26c61ebc29193a5259213564648dc5148d133e00f93a328f612e2077c101043e06540b88173041a08240cb801f128e07bc1fd855f13f602c49b484ab1f8612e457f858d01dd1306230942e84af32a412b882a895f01449e841ad835a12bc0ad83c7285e0dfc9aa832a835b12bc0ad81ad043e007c4a3874b032e481c022938d267a4ac43ba9110895f087c0ad837f20864cf40cb9207093f007c8ab449d88ba257a248c01f128e26744f24485809e0caa22fc5f30de10c8e4e9832288ab06cc272444fa0ea413a226c2730b9e542a224c56d0ec61852222c3750c4910c638187f1293910b61068165228a01148aa41c78be2071a210c4fd202110061498f0287db070402143e98bd60a2426484450d910f8e2f583b185121114030822c875b063485f439d8e4a1d4204fc01f013d0e6676882de871b151c31740d3814a3e1c40e88fd24fe034c1dd9554870b4a041c58861110a0efa1c1d13707250de6895903086eb001c3f886410c8e45721b7c7cf2b610db63d187970e064db432741f5800e27cc8d341e78f461e5c3658cee838f017c13d822c80772bf44154035807600d464341bb841a071a098d2e51749035600f801906ea06ec1b681e7003e) (ReplayFast.packedGroup 6 0x556a086d0e302191206315806688ff32746d19003119111ee34a8ec088ef0b44803802088bf4184a5485e1134619d2221cf8f2aa9108e0218215042628a2205c6fd1bfa371c2768dbe87ff1b7c3dd43efa3ea134c63643bfab3a543a1d9c15b1f750e4617186df027e07120e6c57f042e2b4c7ff81cc871b087ca598220845f086435080ed045e0e4a1c2c15b07f500ae02192d900550cb67488d47091a3a1a194c91f05650c4e3aa952316862cc458c8b4515f61a5c51042fb87662c5c58640f5a17618cc07a42f38426085400f8a4a85af1bec38585e0856f1c2495a42b5881e016214dc21f227d0a661158d5c851f08ac7ce423b8096117498c921f184a44442e2860708f24d342a940679c5a000411d806723c209fe00f84b880cf08ec8f0801f096e09dc9f08067045635bc11d8049003e251c0478ed1073226d416c935b20aa02c405c82b7295a25642e0827f1f6607847bc869c847709dc42f823a80cf117424e839100ce058c841423b84ee4f841478307000208ec13f924d0d3a012407185c70eaa548c14c9089043e02ec7a9429984ee000411d93e100924154071827f051e0c1c14c91db2412548c3aa924d0b8e007c17982ed204204f428d851909ce05dc5e64299a412548c3aa8277249a1a7400f83fb21120e241768299055a0bc45ab8b8f147647ec5eb429985e22172147c27727c2000411d827f249a1a7402480e30b8a09f40c1818902b61d54a9182c30517422484f943284ff4f840248319060209f613b93e1003e267c7428e7b1b2e39a43738eda847709dc81193e08473000423d4221843e27e2001c38b0be21e2432f83bf110622147cc884d056a000c7df41c5865200041924191811a0642098c1310085052e60d8c2d0d0630a20a4ca5b14b21a0c52a413d8dda2cdc6048e1f17e9036e0288764814f02340499074812f17c42f58eca8083030c3ff4033811a024c01640218fda50da006c73705163d32000c02119b60004006827c8003003401085ff0536025c02086a9000200cc25882990dae0ffc05384fd0be620d2053c43f0ca2186c9f2400d804217fc14d84b1012e1b1402082390d5217b43c2800d014e244c48c889d027a036c1f785711f6210fc33d86b6827b008414d900d0d5212c40e28096814f12c402080970bda1e1436286f109d241c404b86a909fa029c258400d812e0104258813d0cbe0034110413d8d5212c400080970bda01043c2802105361b1436b813d01b613f42b885670b76110c8068d4104fe35d209eccdb0041036e35484b1012e029e0208021062a0c4c36685ed014e35b2010c13d0d52000404b84b10d8a01040108785029208ec06d82fb062a052c0de86c90e56397a0a5d1950d8e1b820a4c13d0082025c010878501b612c436282990d52052427e85711e3e37d40de91951cc5052674d813d8082036c36b82fb062a1b2483884e91de9008606d804109621b5c364802107163992010c13d20e213a406d86c90962025c02086a9000200cc09286d726fe21d4419814b037a399401093731e9504f606d804f012e12c436b86a9062a04f413e814901420a3c9bf88751066567a147c0db0962025c362804100021b5c354838b0d92399c223823b07763fb20a4c0970d5213f40208001006612c409282390dae0b5c1c2805f029221bc99d937f065a0e2c3648e61051e386a0a4c4fd006620b40a4438587de049411c87ff100e20b448988730ded0b5e1f7806108864ed213ec6d71e5d036e36b827d0d520a6425880010082025c06d8315027a3cbc16b81c1024a13f486e840b0d0e343c22384812526399a16bc6c5006604946c58d7309fa111c27b90dd081208ec0df88970f0224dc390427d8dae0c5406d813d0962025c362804105321aa41898785014e46ec2b88d6c814f1e140e08567070a029c78f84f91d763c9c1c68e5e8477111c2b840a7890e029a110c8fb28f1036e35484b1012e036c0e2c5ed20e213a402087850ace353206dc6d71d81025e18a8ec280830c3474540018d5212c409282990dae0c3417d8315000253040e280db1a021c1467984fd0082025c6448673232a33dc0de847f0815025e092848d1df9010614c800129820c3406d8cf3062a340435484b1024a3bf40e2830d01b60a64663865f0002530467983151a021aa402084b10d8a24ac67e86d70e0a0bec246847f191233dc027809719f244846808cf309fa0fbc3628239037a077c0ea86dd11b220b446188ed24e6183c28e8423251233d204bc04f0532036c1868001298233cc0e283151a021aa402084b10d8a24ac67e83130476025c89040db85320c5418986a9096200040e282211a46530436285ed0f0a036c02084fd1e3e37d42b3845f037a321448c804f113a4ff48908cca81b71e143628125199237d41c5802109d213ec6528ca10e4e340c6848547191606f406d859e8443071400094c10d5212c409282990dae0c3418a8313044209f43c282d71e3e1c7216bc1bd232a424213ecd0d1a4e37b42f784da84430a6418a8d23038a0004a6084b105321aa436285ed0f0a088448986f109fa341a110c1c50002530425882990dae1aa446186c904fa322c72b82211a0909f63c286c509fa117c369891511fa45a4647862f071a14d48cf8c90838b0004a6084b105321b5c354830d062a34a467f8d0b05ae33440e28f1f11b2)) (q (ReplayFast.packedGroup 6 0x3e8a0f6c9472811079e2fd9463256e24fc7d292ce83b746fc5d541d784821f3c3e683ee83a3047c2da87d8835311a426588b082cb1fdc70340f3803e4cca01ec03d0bde4bfa045d43d2b3a001ca8785fb0116079a03fc07f01e63cba0acc067000a050e00f811388c212f2067d2b50cc61bd4a36409b8022006c63e4097812e3e9a037c03f02863efa016c219239500160ad802d043e00140379541022501be002802d0982087c6ae806f22621a5421f817302e205dc04d83a7032e556c9b092c9012a09cca5884d51ff22bfa04dc17702e6082401684c12262087c1bd8311030e02bcad0859726c23fc421e4005843e357401691310d2a026c1bd8005019e02bc089859702e6078469585c30bfa09cc0338148819f001400f809b06f600b410f8d5d00de44c434a83c7019e08241068173030e0564207879308b64e347e190f5029105660b9820d02b24f047e185c30b9a530c1624159830e1a540a7d4690293232476040cf800a00b422e952c800b026c1bd802d043e357403791310d2a06f42449209000a044c8ea80ce800b1a5421f8173030e3eb423f80051d3a066c4644113843e007ca96808f012a451411040cf803e026c1bd802d06ee48241ab821f1aba01bc8988695087e06f44a383b505f233a40a5814904320f644488829019e54b403b808f012a0a6c072810a819f482421f8173030e3eb412b409b805a130410f8d5d00de0e9c0cb819520ca556c05d832b064e023c04a820d078e0bdc22685c71e5a548c57f841d00aa2cda037c06f260200b410f8d5d00020c6c18083a7032e03bcaad9071012a42c413e952324122cda037c02d2262087c00f90331aba00040cb81952ab60e1424f90b126aa083408080c105b2019c1894037a38e06ac22b402d819e502c016801f043e44c403780370b2e16340c6811306ee0da41bf837b0136053c188818703ae03941ab8077241228c45e0834f1709053e612801d000229c40a792ab1d76175468f8ba4829f4d841df829500ce35941968ae6822701bc0168187031a087c00f9205085a481a04dc04503aa4442016c21f1082133c10f806f006e026c0a7819502ea16342cb83f92a5e033c016801301260114024858d01fa499c6b785972262044c34a8959022a2b9c6c78ef704f253a2089d26708f255c42e69505022a4a3caa38158805b00dc04d806f013e087c0a7819502e2007c4a3802d02ea16342cb83f92a5e033c89885b521e6044c07e816507f6127c0d481ad24061f5481f9275251e4d8475d9523177d06a617b85410b9e171c36881fb0c9a3aecaa38b9482cb07a41e3839f0c52540c6074113806e16d404d806f013e087c0a7819502e2007c4a3802d02ea16342cb83f9019e44c407e8165053a06a434a8112835314a42a0928f0eae0f1c9b083248227551c08941658b6a43cc2c685972262087c00f8947064e0c840f483c70ce218a4a8184710d961de4198853282b33f9c6e2409b803e251c008801b02e6076c7dd4037803e251c04d80370022006c1d9403780de087c00f84b7013600dc1d385b90f9a033c4a38367029e06547d0817113f6452ca9788f6829f007c4a3815903060a6a01bc21f003e251c106806501f600da04dc21f00de063404d820b00ca16040f6409b80de061c0c68357043e007c25b947b23e2033c8988e37035206bc04d84a11e022c0c92b85c50baa558c28a87110b32053c0ae855b1daa122a0aec01f128e024c046829a829f30dc60d8c5718aa0ba452a409b80de061c0c68357043e16e43e887db003e12dca3d91f1019e01dc89881bd0956107c04d8093008a19540f983b5029e08e428d815d0d2a35aa0aec655165e308461b8c1b18ae315452a83db070648f444680e7115613fc225414f80de06340c3821f003e12dc2dc87d10956026c022954103e5033e037821f003e4714025815d1fa20e9c25b87d1030e026c067808d01fe08ec25540cf843e01bc8e2859702ba012c00f83a7128e16046dd409b803e251c254806b053501be10f806f0136053c0ae9531207a033c2e1928882bb057488b414f8136087c0a7815b2a6240f4559414fa24a007c03784b7013612848988695029e2e4c6b58ea924ea05dc0b29530829f007c03784b701361284a3d91310d2a3f9c0a78ecb1d3a3b1c03f8b2e829f0deca39409b843e007c03784b70b721f4492b815b032e54b48aa932102e241b4255903f27a2014404d83111875026e037815b2642087c2dc87d1003e12dc8aa84ab2a5a4f44028804f22621a540b8903d24ae1f34a3d809b0ab24b242718a690912104ca968173032e06f41bd866b23ce43d401d409b8b721f4425b84ab27a201448988fe50baa4b5c1b291e7172901be2cb858d013605dc037853129c210bca98409b82b6065c1bf815b2a5a05d40cb809b043e165c2c6814f0abe44c4000837b172a07448b992070109074675d9361077e4f0487a8ae48137056c10f85970b1a053c81e809b03a240f404d91e683a340f410f8ab32249026e20a910708d6170c944809a829f40ec8aa952e80df05dc00f8947043e54b4849814f02b2074403786b30dde10e42e794ce87f3056c83243a7803e251c10f85971fa2057482383f90f9a1f440cb8195008a05cc0b883a713f6452c91a845d096e035c81f436782ee087c14d83671ff512c63368066893b34ac231448d82b6) (ReplayFast.packedGroup 6 0x1ae48348be8800f035400382bd08a6024496782a30f621e943d58457064502463d2879b0f564ad4a3340078f56001c1ce8293278d001e00f80070f561e943d8879b06a5001e22982bd0c0a1934a6080030f620f9c00f80070f4a1eac22f930515b60244334866701be0d24956829100920234815909b189a0c1c2cf8ebb02625104225434985520d246568f9f1a1e450a22fc60508af198c3324453803e1ec43d581570c960e72225c595172910e631c890d155110de28c9017038910be3098e4a881f103c967442da0e20d8a20ec1e12981074625681d087ef1fa43a089290d190ebe1d7802a87b32374a2984751f2237fc10741d78b12075a184c177231d0b0642a936c80830f6400f845b0bfa106400b83f7061210743fb84150c8243c42ea842f085a004425b84372b6a1d4c0209467058241f43de8274886f116c2fe86f3061110be22d85fd0832005c00f8c74885b0fdc22d94c10bfa4a2c15043d987ee0f6220ec45b06e5103e993865487f31fa43f18c7e86130fdc22d830887ef116c9e44309a98217f494591aa808312f425b92450fee442439294a8807300e40a08040844f3d0c18441e1803e078434a90710e1a116c000957d0a160fdc0ab41e18dae142c0f04113a6da187c2314019803e04b429183ef00321d54089841a825b12cc00c8227025a1d5425986950fe60fe21fdc0030d290a0e04e9036844f0a0c2598dcd08c2089c031864b0f9e12cc1fcc3ef20e50fde03183630632556a1f7cc010d290e9e2fc9596850b0a1452283a687b7058c29e43d9a4de018a1e8ccad05410f2e74e8d9b1cda37847178d48877f03ac085910b0d4d0ece61d9056874f28845278359149107be0f78694857b007c4a385c30b9a144a133cd5d05e106d601581b528c2178415e919281232ffc1338090873f0c64745438b8f2e45d21c2c387003e12dc04e885107ee192c55b90cd115e01cc231437da6aa018a1b0c4df1e110a061408dd686a72c043db8f1b09790d3e29d931d16150cc61148175267100262f3828900110c967e18066862713a45348eba85ef2f44a908b8c85d3189c4ac42bf857e509216cc4630c0e1272160c7d30e4610ea032c06509550a567028e0c83df000c06f41e58456430a0f1d4c70d9d078622d8362825317ec9b68650824b41847fb40dd820e022e7c18e4a80db0b1c12289a2809f17c4092806e808b06140c180628007022c02786fb07a6078c00f821f02b6000c19080dd008a01b424f89e0808b056c10f83d3235a41b48c6840720de52cca858045138e01a41a940dd87a6056c001821f0116013c00f87ab20da41bc02291448007007c00c804f05fe515c1b48d5502b6087c045870d07a6078c06e81bd02521e8c836918d283e52cc538800326964dbc2e690632a5904a602782ff28ae35540ad821f01161c341e981e3037a04a416091ad231a560c7b88003839e07846f18e891d7239bc0018e5083c307bc0f08d8d1bbe37640f28dda83df368c7488e771cb20796277838b16e507862f881e11b2a36c40018d9283c3049c03741cf9bce3ad47638e551d1a073c73941298116007c89883d103c60f4c027870d02b6157c9368d5525aa29c41ab8c271c79022e027870d0e060f4c06e83d12262056c0f987ab03e6157c8e381ab03c2087c22b808b12da04a47af8ae7175e2e047c08baa83c70374080804e81bb013c06e87ad0f56277209ec6fb0e16276206ec3d313ba056c06e804f0f5e087c0f091810279037600f8f7701ba0dec0f19355032d078e00f8f77043e0dec036804f0f461e5c06e936d0bf6075496a894703c61b444f082f70bc24e3415c804509b1078e02787af064103761bd80dd008a458a06ec01f1eee087c036804f1d521e5c3d18947271a037405981e50c121bec22f81e30551079600f82ab03c70274825404f82b6013a081d07103bd013e027859b0206078c83883d3038a164c3bd81bd1d863acc74b83611b39078e1e9832a809f013ca2e41df88b61174155404f87a6040c027801f1006077c00f8f5883bf055c325875082ab4424266413d82ba424a081c37b009d01b68da8175008a2f32027c06d009e0f4c1c2406d82b60f4c0e2804f03e6164c2cd855f00020d5c00f83d1226238f48258ebb08ba56cc71a8b22809f0f4c00f806d00a2013402781c506560064a2e859307a23aec2af90e106ae44c471e406d87a604f40aa859b020600041ab806d003e0f44898855f038a4e344f085db18c638f20aac3d3027a0714036801f28ba114c75889e0827b040c00f81e28207056c03683d3003e0f440e2832b20f251748709315248607540ef859320e20f2c0818c0f05ba542c3f892871e5a3aeca91813c82070f4c195907928ba007c1068bcc80db0f4c00f8947052a082c103820d05b2040c0f780ad07a607944db880300da27b2081c2d9052a02b4103820b07a6007c4a382e903ca055417e89ef10061acc08142e985b20a54106820704160f4c00f81ef979a07ba16cc295040e082c1e983d122620114028804d009e071409a81ef0b26157c2cd946906560d5c75d89cc852b0f4c16c8295009a121214ac01f128e0a540ba829a85b3007c16c81e38032078a16cc3d3003e07141a091830032517214ac01f1d51095e1be862483c7078c2884241aa462eba03fc07f103d08ee9508436847308a4928422188a2)))) (q (q (q (ReplayFast.packedGroup 6 0x237c47088e511a622cc34c8109020e483c07280e901d6039c7c98ae915ba1ac40ac8171092e070c093800f113e24cc8868af28387150c3e395af15e505c6232867715ce314c4ac4159842e16c447088b311be234c0d1894309d21dec59d8205092612543ad87c70cb6049c2f786771016003c1be88ff113e2bd434290bb081104a69aa9522821f09dc19240d9800a2e2a059c15b043e411a01bc15b006d02c62788d06812f00ec058800301660f1c774821f0136007c4a383670176065404e8d5d05be025c193950b089a3cb4068c067124d025e16f81bd060a4b2496b936129ae229c7fc80671bca367460b80968167087c05d8d5d000a127c1958321137a1672058c059043e026c6ae801f128e0004aad8ee906ce217c07182bd0202171c97c83131db21bb473f403b803e251c10f809b00b227d46ae8005080e088c05785a1139600ec04e80b110be0af418d80011dc20c048588afd04fa2c1a058c03b013a007c4a3821f013601644fa89cb0b42088c2038d5d000a02c436f80b3041a05c40c3817713f60c9c35f844d0a2e102c0ac8b068167007c4a38059043e026c1d440b1803e251c02c821f013616848a280b30076027400f8947043e026c02c89f5139616841118961112a02c2059c0af0076027400f894700b2087c04d89f50446357418880ef05e239fa058c21f080e357400294b3015a457c0598177064e1afc22685170816070c583403b803e251c10f809b00b216846ae9155032e374c1bd80b11f8602bc0cb801f128e016410f809b0b420c444fa9357000206f473e803b21ce16ba01dc43f2352034401d4059843e026c6ae8005037a10fc04a903d032e04a41bd837700b2101c99080af13964d5c02883111f5a2bf428d8b0723520346533819b01a23b6c8014059812a065c10f819306f60ddc09494f1207a4554009809b1aba001406c9207056a01640f5841107a60c441d9810f04de09cc335826b0b9a258a087c3b5032e0d5c21f810e876753c40e3c01f07dd043e08781c681b302540cb83772a62087c1bd81290136357400281e900a23eb406c80030b3a0ecc74594691ac90ece8108ee72a35036604a9531032e014406c81e90abe0ddc1ab94f1000a164421b86df07663f7c5e1942917a50ece5c78b8b18ee2e1a06cc095032e0ddc00f8a29012a03640cb409b803e251c04d40d986f60da41bf8005003e03621d4d1450b4103661ab8a371fb622344908a3b144a286406c863514710c264738a00835f06bc184401d803a19520e3ce0f1a463d8c0e38e46872f0f0c926423da89e08f413a438f8baa4c6c8ee437d8e0246921b0c46703460d84ac685450f86235c45e849a86c31efc3e3852b1e1d0c8e1c38ab685c3001406f40898f7602246da8bb0803b118400e41e38a06078a16fc15b098106460b9819084df082434d4137826e09ba094c00102510b663f683f8857b00041be42b7803e4ea2014c0290cc10ab61b882bc807732a401d4281837a14fa0c5c01f031509e6176834c83870d840e18287050109be293928526d5070e7248e12834f0a4451d4145864640da078c7e12931015e2b480f11599009e021802718ba3162006c057001a4cda02bc00d2982028c137928b238a170c3039523064e0cac00f8a57076a0b8c03b8ee927ea308c10c805711222224414887f203e042c2158c4f03fa2fbc35889f705be44247be82ad072e304202bd21d225e1f8c63084d118d1003622e8451034e09bc838805709d2003445795930a0e39fc7598ebd1d7e33846ce94c91d463534093903503860512006c45d032e548c22e826f20e213a422880170a12143c73f8eb31d7a3afc6708ec31d823a8c2f2800d0d8623e4375426f8146065c1c7826e834f114422e80a3034e41c416c952304dd069e228845d087e13a40d388af0a12548c03182771d663afc761863d1d4509be1558fab1661069e22e81968147069c22e8041014509ae0368d10834f01049a48754802f180c127812d0832005c009850b04de093c096801f034d093e0f08372821f02dc84286e9021d047e25084b5131e047c2db85b51ba248aa0e7c5031c2104a6127804900c504562758ebc81ef03ac10c87ed243a0b4c444862b200a208415340278b0a15cc628401d803e114c79e801f184a0074937837f004e058c15b87090a321d4c70383b322364f3407b4027803e0dfc79e801d08d21c1ca458f0320b24f1c0439057004e3ba46de846b02520df49378d8f1dee007c7748c2500ee04541cc91a0822b18ac17094e904f2180456e8ae31fd22bca013cf3d003e0074234870720b2021c82b8f03278e251ca828e170e0604a41bf8c2524de062418f830b133a502418e87f9039e09ac34780270229073e1d487790aa2115a013c31d2a0a13ac0e7934d004d11a600f837f1e7a5414612801d24de251cada92b51c0e519c4d2846903122674a04847506ca4d3403284b688eb0dfc6de820b08d511a600f837f256a56d4a3389a5128e54147bf85ff1e7a007493784691dd2135c235c2df022911a62cc8ebb15fa021c70384e5031e152a22fd0e32811115ea3d84bc88a71fdc25e444ba9be00fc69a43758e1a41c212bc70306ea095a1f3c7e90fca2e32100c0e5040102fe74a80be873b17ec326406580d601921a9c4cd252d0d262ff861b0c990c8e047809520e90a4606680428123) (ReplayFast.packedGroup 6 0x6600c84bc8383391425e416188c2192c03140af806e3f22055c6830af6443201bc0af0bf61d2c1bd836d1e5a1c4428684e90c9e0ddc18b82ff06224f24000801f0dae00dc06f800500b202ac0ea87fd05824e341d54037887e058401b83cb008613746c681c11a6502be9e48317003e0c4414680af01bd0afe6e18812856b086410e8a3682670d9454e813315f90a7e6c892e684e7195c5d2426b86fe1c0cabe954f2b6a033c2b042398afa16aa118c07700c5089e06f920902623532111c06b087506460ad821f032236dc04989f8834b02740d241f3887e0dca0f8c55f211e40e205ec37f2af902d605a80bd0955079e105919a83af007c17041ada51e40dc9444143803e07bc0f381430c86148c0d6864b2576007c4a3843f25720b5c3338226835b148c2fd86950f5a1c3469594f9051906960ad8fd6828f11641e841438c56051a067c461003b050c00f82e1019e0a7c00e40cf8286075c6b780cf003e49bc03b862b034a12dc251829723c225640d641d7828635bc00f80770c5607c40eb9119035907c64d293d72a55075e00f8143000a037c067926f1b2106be00f81432262037c6b781a5052e12dc8f080cf24de01dc3158d91035b021c5c08b4f1fd228b2067c143025a538c00f8947053e033c8a786950bf24adc3a6911b03ce3f8c14e84b700ca12ac10380fb26123f1c2b740cf8bf2185c067946483570fbc2a641a588c200720c0c377072d03be0ad80ee82ef0f3c38c416f8abe0ed4853414d80062a8a07bc89101ee20a48ec41478a4604440f8869503ce0d143d68ec51d363abc23e82ff0002044429183171d8a3a6c7478e751b4217a4270411180823afa083d2c90bed03f6107922108a903063aa8af480af31bc02b40998006010a043c0fd00860b3c07e8043000a2f4404c8bbd010e2e340a682f7043e056c00f8a390aee0ee45bc81ad240e2f5c060855506be0afc5b28af300ee31e2043c0fd00860f3407e8043010e2f143fc8bd70e2a007c51c800517a2086c0ad8099177a43ac5ec826b128241b4a3f81f306ae417c0d5938481fb007c51c81bd01be088c6a64099803e28e408384d117b204445eb87dd000a03f404c8b8d243a22440218bad0273161c6e140fd803e28e408380050086084c2688bd9010e2f149e98bad04462f2c0d1816306622d940b78147119a2ed45aa84ad01f9044600f8a39020e001402184d117b251ec2c48bcb044616f41648b8c820f041c1148377003e28e45e890eb17b20f941e683130085041e5e88107171a04442af90a682232f440838111171a44bc44888e702c6007c51c942517ae53c49b8926f268d04465c6912f111a21ec00f8a390436021c5e2835706d20dec1bf8b6515e62f5c1f5825509024c4a083cbd1020e2e3408883570299044608383b502c62f448468bd7171a39fc15a835b043e35745b24107876a4402059d14917d1021e00f8a3901662f440028043010e2ef426881d717b22f2c0838b8d044616f2083c0b317a2021c5de822b02ee041c0b18e531f7a0cc46bd921900ce2bca083d1f102ee08c40d285051f79021e0598bd1010e47c42af87fb003e28e40028043042608ac8758377292e40cc5ec906516f20ed446d813f0ebe10145eb883b1f81021e115810717ae51ec0d287f7010e0dfc535937718861522083cb8d07ce041c002804317b2462c4488839111221fc4458917064a04441ab835b06b104465c683e7020e00140218bd92316222c48b801f1472084c2c280990dd21e343e292de820f0014021822b003e28e40bb906720ee2f2c5d682230abe068ca9a8b7904e61be4448883910520604083813f21b102ce0598111177a04e40218579035e08e45c68fdf06ae510c5eb8555216e2d94a4f8b78847343ac05941af8af202cc397872316ca2f5c2aa90eb171904e600180b2822302cc00181af0166007c51c804305be163c5e58bad0446068c1b0872302225244787813f11ca1a645f48077032e08e41ab813886c3010c00f8a3901660b7c2d48bad0b1e2f2c0d7821b02ee14c420f8361176a40e425e42df835e007c51c80df0446353a0d7c0b300060b7a059cbd90166157c2bf85770aca010c5de81af179502ce5ec80b306ce0d5c05980430fc2007c51c821b0b6623ac449918b171a08a418983e486cf010c5ec8f6b171a0ddc73f40b381660d5c7ef837717190d66a108b64864b010c5ec8585171a1f8c04c821516f20f543af840524760e443c64313936626bc352941285bf51dc02142cf80062f6215acb8d196e02641ab827d056a500c5b2835906b62bcc5eb82bd813a1c0c20d42b586ae26c40a2427d8b520dca139c35728422d941ad92c317ad09ae27485a92416169a111c2911759083690a8bae83d72ef45e08683174907961af863511720f843e4873a82e305c400181c38d2a05220b8c01f0b92037c6a64127a06e286c0f24105824e010c57882170abe041457187ef214e3f7c1db85b1076a4de41ab8ae111c2163c58288b315ce0bc43f884310e06007c33b8e070b921254232951a820b43ac0824159a0a2473c167410580862bc457b8ad311ca1a643f0810514322b9c2e4900117d207f403b9491027e0ddc0cb4105820a1802093c6010b3e04142d1804315e2172406f81270fd62bca093caf115ce13a40828aef0346085c4b3896b0abe447c4a185b1076a)) (q (ReplayFast.packedGroup 6 0x69c0a7950502f21c0c0dac36f2885069e381957d086a1b5c1b741798dae17e420540f7842603da0abd39503b9053e07f81f4825b1b5c65840078dae001a092c6d7074d045633383d881370ed40da40598bf60db201dc33102b60dec0018d3f00b2087c04d803b06d200040118005003204542c8814900ce209c1378c0504fd045600c814f1f5a0e8c453402386fe0dec198803706ae033c0ad8f2d08b6482401d855f00b2001410f9531071a008c6198e3c8117022c70140ad86ce18e4056840e81ff04b400c40fb8882392a06ac1a7175d006600c86950e1a04941b981c7049e006428d827f01f60354349866728c609fc0ab811506e61b5c0e09459095503ee07f80fb0639055e1b981e100321a543868695024a0dcc1f38019247e055a092c11500320dcc36b8ab70e021a5208ac695022a1c3400c41158dae14b436b81b900321b5c1b987550d2a249c36b8fab00ce023c0b18ee923c619ac3d3879d1176418483d8124821b250c0fe85aa80330dcc00c81e102f20454a738c6524d624fc18f81ed008e023c08683da83db1b5c031814306c505e61fd8179026235320f4c6b1296d077615180c1055104d609a905283a7028c231410f81d620f206bc229070202747fd40ad843207b2050c0030d5d00a601486af03d2056c8fc86d70d5e07a4014815b18ca000c0564029a1ce0c34014845d014102b60f58ec0814302b435783a9014209dc014815b08a20be42158d9c815b1abc00186d702921abc0e981dd00ce3dbc033805107520e441e380ad0686043a014c3730d5e07740e9805103d24ec492c815b0a2e3e8c2e180292226133c3e8903f075100a66e880d70a4a149c01483b8885b48246f88e9688573794670803f1ce22824751442399ba339a06fc0df18e1007e00f93ae83df007c0f7407f803e01fa108c01f0421024e06f8092856b007c15a4019803e00620e0c01f038100ce06f8032828b037c0a24227803e089a0d5c01f035503f606f80fc85af037c16b40bf81be02fa20dc01f27e9104606f845e834f007c0d3440f803e10e2205c0df1efd102600f84ae821b037c08641b581be06d2203c01f0845076e00f81da827b037c09e4131803e04c214dc0df0535036e00f80da814f037c053440581be41d2201c01f1ff90a0600f82808803007c2ab43f981be50221b5c0df06d501c600f807087df007c7bb43e7803e3c6a1f2c01f12c90f6e06f91f287ab037c8724157803e055a1e9c01f18a50f4606f86b2879b007c78243cb803e264a142c01f05090f1e00f91448773037c37743b3803e44d21d5c01f18490ea600f9166874b007c9e843a181be385a1cbc0df107d0e4600f938c871b037c6e9437d81be266a1b3c01f12190d9606f89fc8367037c0d9436181be27d21acc0df13e50d5606f89f0869b007c896434581be279219dc0df13b10cbe00f93a2863b037c4d5431b803e28c2180c01f14790bbe00f8a3685db007c51442eb803e28ea16fc01f14490b4e00f8a26858b037c2f042c3803e288a156c01f14850a9e00f8a3e853b007c5174299803e294a14bc01f14b50a3e00f8a348517007c5204269803e28ca0f6c01f142d03ce00f8a2c81bf007c4a340c1818203cc745833101be36741f68d4c81bf007c19880de81e700040798301063603042ae93551cfe482419740c186320c7c9aa80f300ce06340f69523018107b60ad818d249a0234745829d0eaa548c0c4801f030607b418394ad0515099622c8cad054509162fd91aa840f1ba438a92ec83df30fc61e8a5118722b2461b419184aa489a03fd3d100fd05e600f81ee812f056c04b4093812608ac046935a81ef03348db40138026523c1ab801f02ea22940c8817906762d340438a2b16fe04ac15680f7076a503c190839d05da0bbc15182ab2a7200cc1328093071903de10c80eb01ee0f7a0c8c179291e0d5c19d8b9f055a0944326930d069a03cc0cb417986ae523c0bc8307063e0d34200948c82f3004ca47835702f209dc0c882070456062415582a105be09941228db90cb24b1a122c15b02be0914a9f93e8832305e4009801f02b6057ca47835703220aac150862b2ac609941618245169a021c5bf84232a7e0b4a0c8c15b003e42bc156827702be05444528033011a117ca568245173e54fc0c8829707b64b3c84d830305d5091645282ed03b241d41d04191811a548c18e81911d1505e600f83570caa2b947d58067184a01a40f6401380260d5c0318013003e3094a47817904d207b414c837282f3523c1ab91530fae0e62009d48f04be007c163834506ae523c122825f02f205d49cb822b0fae0a3c00994ad07490a3e9cb87d704be05d413c909b02f200cc14790c9060e0b14ab182a6868b478425d433b96b62b92198c01f000a12f2101c20314bd064604981912aa2113ca9f40a386fe028a192c6d7081d0c4e76f8402823f10fc08f8d0e85ef547435c42eb9e2a319a170c6410ea904ae3f683e7171d015e09582ea804f015c01342df8bfa4672167c2ab15e903d60758b28816f02dca4180f5171654943b880b685933f9c319820c803b537400e8cd48583128c26741d5808210b20d7c189008e063400f894721c612949ad417d808e06340be81d502fa06340d7875483ab027c034865501a105f6023809f00d2007c896818d06760c2c0be870321d60d52068c75501a1) (ReplayFast.packedGroup 6 0x133c2e284a5269a38da068c2330c22179426483e9254a211a042c051008203446a6402f80a201040688d4d00a2564c01786070a1a105483890a3008204442f2848708a2379471a8ce1010a3aac7518233189619ec2df83f10c224fe442388ed1d66031426340d1a4da00fa028c0411d7e0344028803f0c0e088406c8ea280a300fc028935108ba22bc000819681b3379433b80d1007e01449a8845d08120f8c21140d181a2353201fc00d0dae100c07e8d9d00021abc00180d908a2117476081eb081200fa07ec00d0dae0004201802901fa1abc0de811f0a02380208fc0d9081a047c256800d00521abc2018051231a145c0e286db06760e941e9411f801a00a4357840300a209fc112811f0b2e41b41e3411f801a00a413f903300a200041d286af00061b5c20180d908a2117476083571b3a03f408f803f9d7e3b040128ec31bca3aac7a88233007e09341f9865d010a18b43719230823f2e940438c6b029608bc14b40fd9d823b0c3c28e8a81b300340288373082e106420180290b8a171c3578597231a41b41128fd10a2e133c10783510fa20d8421981e6801b548c3aa800d0a163b0402580d906e6105c268820c81b31174006c00d04861d54a918fab059d00366f2841d1d8203646a6800d01a253043058d8481b31574201819681a3123c75e40b98f063f7a00ec01d032d02d63008ae9077e2b72059cac115423e04561409f8afa02ca049c0e9021502166708de507d23a8a040c0011bc901ae38181b480d303645544065870e0af2019d4730159009e003818b031a03fc4ac845b08a2009c689941d1925009e75f818b12b200cc6ba8d831aee120c0138d7e80673afc4ac877700663d6c7a0850f20e20f8c7064033890e3d1c79d80278a1e41c41f18e04800f0074013800703164cdc36b8958800f00740c28005079600cc0138007266e01a436b822b00d601946da406ba8f6047c160874680cb047cab1806480d308ac3e6866f20e601969a690952a6e083a019c027003a00141bb9337061e062c01986d7065900cea9f8317061e1b5c11a4027803a001c9e49337224a2e4a00ed33702c6001c9bb822b033240dc093801d28f641dc8f88e7f2196523c0138d0f251204dc9b08a9c804f104c3b48132803b001c0b1822b02be0d1400e80270abe049c81b8199266e4ddc09f80050b6a133c019806521d6419c8cb80691a1e523c7838ba5188a3054558829918821be410a80cd03460202034d4bf245a12842949241260a1db42018069174a432c6ac406992b23de40dc4065899e00cc00381630456057c1a2800502f24cdc9bb85a500ca32b40ee8007266e019c8928ae480cb049c687864703d207740338ae48067001c0b1822b02be0d1400e8027000a05e499b9377082606ac93a823f00661694323846f0faa0f52019c65502c605e49bb92750456057c1a28127206e419c01986b102320c6426c40338abe02d46e591e70109009e50d9377045600143fb819f0eaa4ad4922871f099e191c25585a508e20d94135401d8456001c0af8345000a058c9bb801d0fee067c38185a5099e0e5c323401d863e001c122822b03320aac02240078456063402380071f6602ec1e884ce800f063408b8047000a007483984cf018e00cc013800702fa058c04f8069019e16942a78065278a1ab417492b901a1001e0198027003a41cc063818d099e082c06780c1022e001404990e3036e02e488481630b4a2564003879b0a6500ce0c6841a804f0074839818d019e011c0028163004e01a40d984050b4a3de4abe8e8b0f5e0902013c01d20e6031c0c684cf019e03040028163054604bc10580cf0182011c1a683ab02fa16942a784ab06d64f14159954700ce0ff200ec12f041606340678117000a1f3c3e887f30ff61fdc2678027236212ac87181af006601a48a98163266e01ac0e08329003901ae73f82850406523a013c163008e01ac0d9822b0306063426782b7014e12842da87fb0fe61f3c3ed820b033a045c09f8005222e009c07e8d6b00862e047bc82f3252a0f7a07ed2bd265606b407e852e83832e0400981ee8373191488b8b2c833f06b430d86230ead056632a8ebe81a70dfc9a340a98152382c07580d28107017c04140d38342067c0ac40838cbe029401880830ca6204440a8f9911da034c172833e836b03fc0a787b306b21e620d3c37d0bb90646abb94010f921a420b2c7150a4207fc045411d86ee0bb2016c3570b06085401681a702ca08ac04387ed0042224444784ad110e22fc485829d0d4210a435d8301090e419c24d828f083e081483f84bf29c209a2016c3570b064df408e81bd052208541ab8087045e451c3f68393057e00b45d98bd5111a0ed40ff80eb10f6053c1b48b5317a62d8c0c891e0823b06f410a83d70dae0d5c043822f228e1fb415f84ad076a07dc5dc814f06f61db45db8ae9023a1b7c0f241a7842a160c0b280870042224441c8887116a069c2569073053a10a4180858b051e068c23381c9092613cc10241a78fe61fdc180917d05d50596ad182ee817b1c0c0b280bd03e613440a780030e06069c1878226834f02f40f987030fe2381c067815302f3004400d822b068902f602080bc82cb0dfc3aa414f8e06053c36b81b4829f053c3818445003203fc0b28385045655f495a82e103f60d9406781ad0cce17420a7c7030fe2))) (q (q (ReplayFast.packedGroup 6 0x554c351801f1702029400c8f6700f62d2a04fc21b013d02a617d815881231a0c04840a5802a028634a80ae81270de47254061a04236e4a8d405d8ca60174030852080f30064028869480e7083431a88c880bf111c06e405b8272243c49a913880b303dc834910e80af157c1ff40558d4621ac48790510d7a09543158156808f01e4049402f8c5a1a7c7da402d821a039c0748f93028207cc3294027819a08e200dd05100be029401880a8802b006c1bd90eb20ee006c00a858b000e12b40238027087e0634017913100020c3c0168e271ef22b9c020932c808f109c4c78aae805f005418b801b802a41dc2db87f30036011c3cb802f000e49e4141809d02263fec071831f09b1011e83b84d1002a011c838801b03be031a023c01b002a41dc2c585b70fe6011c21380550f3e001c191927905060044256809d1f2a11cc1c780c080ab014400a80fd000d011e0bb801b00a2005483b858b0b6e1344003832324f202747fd8a1b2a5e0fbc4ac8ba516be3c1a016c051079204ea00dc051002a41dc2db84d1000e006c3d78063243e011408b80cf1cfe023c306957d0606060c02390eb07f2104417894ad017d006e00a9077000e01442db91310e3203f402a802d0f2e0c7c02b805b0176057c02c80a10922006c0398ffb018101ce21f811700e502860af843f04125444039c9591c4d016e0a2905a80af0c2c00a402d80a204ec02a801520ee001c07e87190fe6162c01684d12262100c06c89591ef10156028801520ee13443f9802f243e41c409d87b5024e1b62028c01501fe001a016d4cf24d61d9c3da401589a241dc0288055002a162c0f1802d07120bfc050803700e6000436b844b1d7e0a542f58fbf108e21bc0d8805b1dda015c7aa405b80b6121c02b8f44805b0bfc65580a1006e01cc00086d70ef62e94225802d243e40f2016c6ff1b1e37147df884b11fa1a2c32e85d6802b41dc02a87030b161344898802d01a2564ca8680ed002a12b40e78ba50086021c5d78ba916de2e8c3f286a1089253845d340d1805a44c40288055006e0c443818001010e2ebc0808f1d0c6605fa016c05100aa41dc05080730dae2564028907700aa028401b831100e61c0c36f80010dae0d5c2af84d12262487ca8680ed190610fc14a80d11d7e010c2f5870f1f7e211c4248801100a034c1488131005a0472069cebf051217ac6b38d75037e034c9fc40d18dae034406d8d811a6e0ec469740db86ae0a4406a82d3010e010c3f283dd023903466408ca7090e32ba02ac0510dae44c43f984d120ee16dc2c58055020603440e2813b298e2cb406d8101a1d63de206dc0510dae44c43f984d120ee16dc2c58055020603440e2813b298e046406d9033165a34c4140804281a301041e783c901a249043898407002e021c36b835717022ea45b78ebf1d8254943f687630d6a24e2068c79f0082487c000837b24a2064c81e817302020da49a980d08207015426880171749036e96880db0682566a02ac0510dae41dc2c585b709a21fcc8989209174a01541e79529078a07143da8119218e303c968842712b1015690480510dae1344898805502762e9436b86af19660cb202ac0010dae00a414f4051a0ee16dc26887f302ee040c08280bb1aba065c8328045019e04b419593d900aa55f41e4959b174a432c19780511ab1041690f81d4820713443858105243e10540818062820b41dc03987030f5605dc2db9131020a3574aad8e7f02220aca082d07700e616dc08241118d5e2562082c4cf027a0e2c0dd819481831fcc089843c808b01140604101894e532a07ed07700e601441b781d081db1144a8640e38e060b5c37d86ab2279014e35780528093011421f800d28890116022809d0201011602280010251011600093550eaa0bac04380450aba03fc03b8ec100922f4c1068003008645ac5d7404981fe3b04024940d04190126024831902f501261068ec0808b03b400093550eaa027457a804901c6170c9aa855d00ce4824047804503120fe413893c3060e0544a5683ad0fae0cda076c00126aa1d545df40d98c8a20245d240d384964c2c12e863b01da1c547c48825021100fe873803e816b3f8469d408d86fe0232051c19702be0d12046c01d1742033c05187f7208636ac11195468023004400d808d0689020e04182d0815f4e4476040859fce11ea040ce4d019e034a03dc62f02a901ce0398373010a000c04080af00ce041404e82a480e701441c5858b0b6e109c03d84a100e6263c107407b810202143d7858b0c5e02bc00186af2066014416d80d121463a2c06c8077015e019c00186af080e119458880b51ef201ec15140d180ce4d74152856d15ce005c23140af819e02ba042c085099e09fc2c5831f26860004aad408580061b1c040805107161284042861901a20dd406cc4ad042103460338003020a00040ab40858c12000c3d180510d960b1423683752a66000c35784a10e0612b404240818f4601441c587970f5e1eac83092fd0e1a0b5c00180810b1616dc068835306960452068c7a30f2e418438682d7000602043578703094212b465c8085873a0842040d16d04fd014625180512a0501ee36b8d9080a3162c13f402f8c0e43b200bc02f002e3b02017c041005e00340288111010a121c7558ec30b7e01ec1fa8eb31d461b0c06c80d101010366670845d2632) (ReplayFast.packedGroup 6 0x26341698b7b1c9603ac10d808b0e2a237c5028c1911e21dfc017401b803e013c04e80d70702014c021851f1ab61d7c3f586a30036086c01282df0612231200dd19102d21fac3518a05230e237c475900524c6015c075808b012603d408782370562266400d405787ca0baa029c7eb070215fc1dd81a12ab604fc19a404f813a3f52024c09d1faa035c5bb8bd505de2d8c075875f0fbe1a8c21f8bd3135226b45e18c0b118a172c4688887117e21a4485948905a240c470c8bbb04b6096415886e911e61c6c4c182af0ad618c4261880d108500be07586a321d24a7c07a88df0bca18b4802887f010640c2016c02d002a007c0438005008645e457b86570c0100b68bc8ae6803f007c0168b57005e2d4a016c0150091007e016801f04f900b6016801f009e02345fc404f802a02f45f1401f8092007c0328adc80932d64016c08700f20cf45a740278af21fac066916b005a009a017c04f169654841da801f15ba00bc001837b009e2d2c0248043168e0edc5a49403014e40da027c04f005f00bc5ac404f803e22b456e4049843a16a400c871706b64b7c02b8fde805f0b0c5ab8049005e086c00f8add02b6013c0298ee91c9623ac44980591696450496d405982b6087c0ba815d2369014e00f837b15b9013e00f8add17be0dec0ad821f0436007c56e853717ba05d48da807702ba039487b9236809300bc00f899515b900be021802f009251f45c0402f803e2b745ab82290afe021c4c290e9005e237c470887f122e013cac48b48809f15fc3f0875f077607341cd833324761e34a5288648093007c04387e1013e40047c980e9019a15fc086821b01e22384459868301560c4c24b805f257e108200fc277009e2d5c13b801f169e021c31a8049058602ac8758b588093021c13b8b4f003e01241538015055a1a0c65d8ec0809301245a98087169e00540028347152d01265a7808700ce01f402c806b00a601cc0244053802a014a039c27727e2007a035c277003e2d3c00c808721d60cf45fc4067810e2d3c03380191d820b0c5a9868322d602645ac406784ee521400f405397e612b45d0404f9b7a007a023c0cf00cd007e00f8005010e2b741618053003e005400782190c6e013c4e08bf11386010c8c583bd111a0bdc42d804716a2020456e82c300a601f421f800f0caa02545f7404f95ba014c31b82c300fa10fc00f8015001e1a547608683152e03341c1835f011a013a029c01f002a0b0c007808700d6014c5f08be5228e2a3a029c06b010e007c00a800f15ba01ec5f880432316223442d805300ee033c047806704aa09b401d93d717dd014e007801f002a01ec5f8806b0086462c447890b112222fc04382c315ba014c887934f00e62fbc20f862b03a501ee00f80150d2a3b0403580870586003c56e8683152e12b45f98059045e2fec1ab809080d7001400f4053895a2f9a00fc08700323b041b9800f0586086456e87ed00a61a0c5f6947d008601ac5f7801f01720792035cbed28fa010c29c835701dd014e5ac800f0fda0dcc00c82c304322b74001805317da010c13f806b17de18d41af931f03ca3f7c5f586df03e101ae0a7807b076a3c2c5a8405386e6003c161821900a6053c1da913b1122239c035902900f615d45a8406b829e0ed4001837305862a4c6e1855f00d5014e001800f00322b7404b80a115263f7c2af80528143003c16182190fda2b7404b83e1266223545fb409786be2d5a023c63700fa08643f6918b077a19fc33c85851122222c8918fef107220a448b87c70d3e030c064804702161e340fe86e50166072a04ac06704aa00ea048c7f702c2317c82184b080f716a400c814f02de069a039c6a11f1901be3418ba080b731ec16c8a91186100f601e8923190d013e1458a9517f601f4048403b86be55ca012cbd304360baa011c01f004a008c73f4025803e39fc043800500323b040018073000a0064760815b037a368401282ff062a39d40278de8804b056c6d0805b003e021c095800f000a0ad41f0889100323b040de8025000200ec6f48095011e061c037829b02460484100405b801e001415a8087016e007e198801f06ae025c057401f82ce087c133400f85da02940508003015a007c03d800f1702158c054400f80f614d400780a1014a053c00180ad076a007c0fe8b81154e016a03dc0a50142003c00180ad003e006403d870317121dac5c087b30abe02a62d688e50d320f34084407b801e02840528003015a007c00c81fd029e0ed43818b890ed62e043d9855f00b716b4470883724b6010a024c7df0d06161c02d401f814a2e2a007c0a517162e3c1768b81003e02940078575167215f40a6400f8436021c5718635003e02a40529029221a4a7c47188e50d0219ec3e4869f119e1a64023807b01960334062827f017e0d749c586df00922a8c4aa895715321b8ca758845154a1314007404986ae056c0579219009102fe10d808715c618d40c8407b95c6021c31a821b0322021c5718f8500ee007c05480a500f602be84582f080f718d49c5835d06ae3e1403b87eb00f602ba059c14121dd02be31a929f0d3e4d1410d843f016625545518a990dc653ac4218165154901eea80810c803f2e3c0528b8b01422e040528019003e163c03d401f81422e040528019003e01ee0018052803f021c5718635014202942af859b015a)) (q (ReplayFast.packedGroup 6 0x7a005c2bb003d0026131801e8007000c6f2400785ba007a001c07900060024024400386fe009401080370082000c0e284030112157c09f800b06ae002432a843f06ee005c13d80870012003c01184070256549402183dd111a21ec76085f1000e00d47df884f113a211c43780271b2200f2013c0031cda3a7c6a482e71c6603540b592268043008400540259d82001c0148311061e021c00580030042010401692091a86046c34185f48043001c1218e3480170d5c0048ec106ee232400a8b2280130dec0018243001600240a18327004a100c010402580160064028800306f6090c00485f924a6001c07f823b05410086005801900060dec1218009028617e4193803b248a0d54333834f0012001c02091e70049002e76080210016009c015804d07de01fa015c02700163642013c02700420dec0018007048610fc01580090c360a840a38075047650fc7db827500e2094c24c8eab03523532015c00b000e479a013c00b004b090c2e9402186f600ba00bc00719c1000e0018041002e0084012924c80430ddc00bc021000600fc00b802186160bfc01740178006010400680270042003c0018041000e090c1ab86d705fa0a342af80171d823f7c5738bab265a3f8400a9080804f001c17c8303032d0086001800b80820026121800706f60aaa001c2430006008417e82ff00160022010c2770091000e121800900060bf417f800ba98a4f22001c04906f6001c02380310486001c150825f04c60084001801900a24cac092804b0c7d000e0108243065600c400382a104c2000c07c83f88007090c2448247109a240c0048021010e00c400382a104be0984119863f251a1b54a8c947528e6410402181530072013c0b090cb07661914058802b045a3a5c00a80030016009c85a404f972a54fc3224009809e0bf417f8008809f001c121836280970bd4162806d057253cc8c940398042090c31f928d0d823bc47838df1007100c60188021000e090c17f82fd009648240048135009e13740cd842c809f10fc9e44009a412001c89280070486137465a80b51b36002474d404b86f600c6018815b005d00c60188049800e018a018c0070062011e18581968063090c00382ab0542187413b8021249a011c94c823d0456006400d8e7f23ce004c5bf803102fe053ca0c40478486493400382ab0c56007cad58127015a021c3518e8b17fa373a01dc007048603fc19240399df224f477d402186060c140108029005d00c604383731d820054037402f800e065a016c2431c41008603c8e970486178c14f4007805a001c22e9336800f00b40c481510306056c0108243290e001c21f808f003603fc06f8411058e3b04a568f67183e42d48128e4e800f00b40038372805b0084016837b02e100b6016845d005a10fc0108c0301fe177c2008d90805b033c016804b26a20032016c373002a033c010824304661a540eb86ff24be0924423800520ca00b40428ec1010e010c0e182c927da09946a88da11d4e396c5d380f31332109401c402da0ca08ac002947b268e3e2c05d8107099e36ac3fb80150b4a410c3ab82230ee60d52010c02d04ee00bc043818d031e0d5c007807706d20dfc01180430042223442d887b008e021c13b82551af600ec5e383eb16cd00be1bb802d805a033c75f402d850e39fa012c3050019000e745825505de43ac5c5814f010e2f4c001802506ae0dec1b4839315e22d8c413888d111218d433e887b25e2007c19c8bb305c64aca012c25505de2e2c10c808702562f4c0128af106be18d411882d4804b09541778bd3010e09dc012801f003603ac9088b9a804b373c12a82ef17162f4c043825f01f209845b1917707f20e4c6d6888d07da21ec6a2833901c20b8c190401b803e021c01680150006010c00d8601004a2bc200dc02d00ca522400d80870256027401680150006010c00f86a3005e0dc40ba803100920bb4175831b216632f485b83b511be0b4c802827903b20954166403186e200545c582ef010e04ac001801f00aa20a40ed9188805f00bc1bd80eb025601245c58bd322ee2d8c23b8717239a0fda017c2ed05de0eccad1831a805b006c043801f005a027401781bd000a056c0d2821f18f252241bd803105da0bbc18083b328620c6a018c05b009201a48bb8030809301247254031856a14e45ea8bd316c62eec3748c0c805f006c0168087003e52241bd802f17220c043f6803105962f54874804991ce0152018cb91013a08ac93c828309b22da430a8df317b500be00f801b010e010c01782ed0cae2e02017c01b0086007c043802d291200bc2c2837b080e02748c583bd1122222441c90052ab604fc0e581fd05a209541cf8fc8805f0c6c1398bc0805b03fc0a4401b803605c2012c1f915cd006e4568dbd010e00b400d802517aa060402182ef003e195c5d540258036007c0128389003e1a8c21f802f01d6086c725808b012603ec60c88df0cbe3cfc018900510c60b4440b92cc805f0bac06b82690e2a0e042468043042e1884a4483c100c20a3a012c389137626fc18080eb043610bcabc808b012630641e185e50cbe3cfc14884428037007c35180d7005a10fc02487eb00362df45e489bb17b626fc180871501d6086c725808b012603ec46f82af006223c402e839502da203a00dc01f005a01243f586a301ae10fc00d898916ea) (q (ReplayFast.packedGroup 3 0x2c321801b002e007c007811901363a2a005c087016e00a4a47400980060dec0228197060e0c7ca399037000e4c0400c82572b6a0ebc745400786f6055c015822b004e0d8c0cb937701460c7c003800d2a46009486d8b9e800f0dec115801102ae3fac01193c500420024003800b074100ae1bd802706c6065c81b944d28e60c7c18c830700863faca9182eb171e2f4c5df802b0af2416c84490a680572e3ca3e8bda8027101c0098b7f173e2e845ca8b972aa2081a014c041008a0d248f34027808a000a012c00d22490006000800280370b1c00d401f8732007a011c2c70bb10086768801e802f285400f400fa2e2) (ReplayFast.packedGroup 2 0x8377249a000c02292e080030004002802700c500161bd80070082002400a822b000a0044013944d26ee028c0a9800b00261924321809b00064c04745400b804e001c1bd800902c20072004c00706f609dc00c8003008a09441499301032e40dca398a1b00660c7c183909b0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30226 : (runProg 6 (evenMask 217) (s30226,get4 s30226 0) p30226).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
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
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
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
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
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
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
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
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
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
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h40 h44 h76 h86 h88 h90 h102 h108 h120
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6381 u24 24) u44 44) u88 88) u108 108)
  have u95 := (R (R (R (R Z6382 u24 24) u44 44) u88 88) u108 108)
  have u47 := (R (R (R (R Z6383 u24 24) u44 44) u88 88) u108 108)
  have u111 := (R (R (R (R Z6384 u24 24) u44 44) u88 88) u108 108)
  have u104 := (R (R (R (R (R Z7547 u24 24) u40 40) u44 44) u88 88) u108 108)
  have good : Claims4 f s30226 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3318,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R u15 Z741 15) u31 31) u47 47),Z4660,(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨Z1723,Z5601,Z1723,Z1723⟩,⟨(R u113 Z2572 113),Z7256,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z164,Z3596,Z164,Z164⟩,⟨Z979,(R (R Z5081 u22 22) u86 86),Z979,Z979⟩,⟨Z1931,Z6713,Z1931,Z1931⟩,⟨Z2765,(R (R Z7509 u24 24) u88 88),Z2765,Z2765⟩⟩,⟨⟨(R u79 Z346 79),Z3817,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1319 90),Z5240,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2167,Z6838,Z2167,Z2167⟩,⟨Z3003,Z7665,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z557 79),Z4250,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u76 Z1437 76),(R (R (R Z5364 u22 22) u86 86) u102 102),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2365,(R (R Z7028 u44 44) u108 108),Z2365,Z2365⟩,Z3190⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3380,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z786 79),Z4782,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1770,(R (R Z5722 u102 102) u120 120),Z1770,Z1770⟩,⟨(R u113 Z2633 113),(R (R Z7309 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z194,Z3642,Z194,Z194⟩,⟨(R Z1017 u88 88),Z5140,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u104 Z2004 104),Z6736,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z2814 63),(R (R Z7533 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z408 1),Z3860,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1335 90),Z5270,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R (R Z2214 u44 44) u47 47),(R (R Z6876 u44 44) u108 108),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u127 Z3049 127),(R (R Z7726 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4286 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1480,(R (R Z5381 u22 22) u86 86),Z1480,Z1480⟩,⟨Z2397,(R (R Z7092 u24 24) u88 88),Z2397,Z2397⟩,Z3214⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3464,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4811,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1821,Z5769,Z1821,Z1821⟩,⟨Z2682,(R (R Z7383 u44 44) u108 108),Z2682,Z2682⟩⟩,⟨⟨Z247,Z3688,Z247,Z247⟩,⟨(R Z1071 u86 86),Z5168,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2084,(R (R Z6774 u44 44) u108 108),Z2084,Z2084⟩,⟨Z2912,(R (R (R (R Z7559 u24 24) u44 44) u88 88) u108 108),Z2912,Z2912⟩⟩,⟨⟨Z466,Z3884,Z466,Z466⟩,⟨Z1370,Z5309,Z1370,Z1370⟩,⟨(R Z2317 u47 47),(R (R Z6941 u44 44) u108 108),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R Z3096 u44 44),(R (R Z7789 u44 44) u108 108),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z688,(R Z4333 u102 102),Z688,Z688⟩,⟨(R u90 Z1527 90),(R (R Z5402 u22 22) u86 86),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2524 49),(R (R Z7163 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u63 Z3233 63)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3522,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z949,Z5061,Z949,Z949⟩,⟨(R u104 Z1863 104),(R Z5812 u102 102),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u49 Z2719 49),Z7459,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3759,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1181 u95 95),(R (R Z5196 u22 22) u86 86),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2131,(R (R (R (R Z6801 u24 24) u44 44) u88 88) u108 108),Z2131,Z2131⟩,⟨Z2966,Z7608,Z2966,Z2966⟩⟩,⟨⟨(R u76 Z500 76),Z4166,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R (R Z1418 u12 12) u26 26),(R (R Z5345 u22 22) u86 86),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2349,Z6980,Z2349,Z2349⟩,⟨(R u63 Z3137 63),(R (R Z7847 u44 44) u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z713,(R Z4502 u120 120),Z713,Z713⟩,⟨(R (R Z1631 u24 24) u31 31),(R Z5464 u102 102),(R (R Z1631 u24 24) u31 31),(R (R Z1631 u24 24) u31 31)⟩,⟨(R u113 Z2540 113),(R (R Z7205 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3324,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z747 79),Z4706,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1736,Z5636,Z1736,Z1736⟩,⟨(R u113 Z2576 113),(R (R Z7283 u44 44) u108 108),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u76 Z172 76),Z3614,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z986,(R (R (R Z5085 u22 22) u86 86) u120 120),Z986,Z986⟩,⟨Z1941,Z6720,Z1941,Z1941⟩,⟨(R Z2777 u22 22),(R (R Z7516 u24 24) u88 88),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3828,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u90 Z1323 90),Z5254,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2171,Z6844,Z2171,Z2171⟩,⟨(R u90 Z3007 90),Z7686,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z4265 u22 22) u86 86),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1447,(R (R Z5368 u22 22) u86 86),Z1447,Z1447⟩,⟨Z2375,Z7032,Z2375,Z2375⟩,Z3197⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3397,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u79 (R u76 Z790 76) 79),(R (R Z4788 u22 22) u86 86),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1788,(R Z5735 u120 120),Z1788,Z1788⟩,⟨Z2645,(R (R (R (R Z7315 u24 24) u44 44) u88 88) u108 108),Z2645,Z2645⟩⟩,⟨⟨(R u1 Z211 1),Z3652,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1021 u88 88),Z5144,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u104 Z2010 104),Z6742,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2846 127),(R (R Z7540 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z424 1),Z3864,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u90 Z1339 90),Z5275,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2235,Z6883,Z2235,Z2235⟩,⟨(R u127 Z3057 127),(R (R Z7754 u44 44) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4297 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1493,(R (R (R Z5385 u22 22) u86 86) u102 102),Z1493,Z1493⟩,⟨Z2454,Z7099,Z2454,Z2454⟩,Z3219⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3489,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z887 u22 22),Z4836,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R (R Z1840 u40 40) u44 44),Z5784,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2689,Z7396,Z2689,Z2689⟩⟩,⟨⟨Z258,Z3708,Z258,Z258⟩,⟨Z1141,(R Z5175 u120 120),Z1141,Z1141⟩,⟨Z2102,Z6783,Z2102,Z2102⟩,⟨(R u49 Z2932 49),(R (R Z7563 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4018,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨Z1382,(R (R Z5315 u22 22) u86 86),Z1382,Z1382⟩,⟨Z2327,(R (R Z6949 u24 24) u88 88),Z2327,Z2327⟩,⟨Z3108,(R (R Z7809 u44 44) u108 108),Z3108,Z3108⟩⟩,⟨⟨Z693,(R Z4434 u102 102),Z693,Z693⟩,⟨(R u90 Z1533 90),(R (R Z5407 u22 22) u86 86),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2528 113),Z7167,(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u63 Z3241 63)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3540,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z960,Z5068,Z960,Z960⟩,⟨Z1894,(R Z5816 u102 102),Z1894,Z1894⟩,⟨(R u113 Z2733 113),(R (R Z7489 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3763,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1259 u26 26),(R (R Z5200 u22 22) u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2136,(R (R Z6805 u24 24) u88 88),Z2136,Z2136⟩,⟨Z2977,(R (R Z7623 u44 44) u108 108),Z2977,Z2977⟩⟩,⟨⟨Z512,(R (R Z4190 u22 22) u86 86),Z512,Z512⟩,⟨(R u90 (R u76 Z1423 76) 90),(R (R Z5351 u22 22) u86 86),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2353,Z6990,Z2353,Z2353⟩,⟨(R u127 Z3152 127),Z7852,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z717,(R Z4592 u102 102),Z717,Z717⟩,⟨(R Z1655 u95 95),(R Z5474 u102 102),(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨(R u49 Z2544 49),(R (R Z7212 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3351,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z758,(R (R Z4752 u22 22) u86 86),Z758,Z758⟩,⟨Z1754,(R Z5678 u102 102),Z1754,Z1754⟩,⟨(R u49 Z2597 49),Z7290,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u76 Z178 76),Z3618,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z999,Z5095,Z999,Z999⟩,⟨(R Z1945 u40 40),Z6725,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R Z2801 u86 86) u120 120),(R (R Z7520 u24 24) u88 88),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R u104 Z383 104),Z3832,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u90 Z1327 90),Z5261,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2182,Z6853,Z2182,Z2182⟩,⟨Z3012,Z7695,Z3012,Z3012⟩⟩,⟨⟨(R u76 Z612 76),(R (R Z4272 u22 22) u86 86),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1464,(R (R Z5372 u22 22) u86 86),Z1464,Z1464⟩,⟨Z2381,(R (R Z7054 u24 24) u88 88),Z2381,Z2381⟩,Z3202⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3417,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z794 79),(R (R Z4792 u22 22) u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1808,Z5748,Z1808,Z1808⟩,⟨Z2658,(R (R Z7319 u24 24) u88 88),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z226 65),Z3670,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1038,Z5150,Z1038,Z1038⟩,⟨(R u104 Z2065 104),Z6747,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z2852 127),(R (R Z7544 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3874,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1350,(R Z5283 u102 102),Z1350,Z1350⟩,⟨(R (R Z2240 u108 108) u111 111),(R (R Z6896 u44 44) u108 108),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3068,(R (R Z7762 u44 44) u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4302 u22 22) u86 86) u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1497 u95 95),(R (R (R Z5389 u22 22) u86 86) u102 102),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R (R Z2478 u40 40) u47 47),(R (R Z7123 u44 44) u108 108),(R (R Z2478 u40 40) u47 47),(R (R Z2478 u40 40) u47 47)⟩,Z3223⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3496,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 Z905 90),(R Z4859 u102 102),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u104 Z1845 104),(R Z5797 u102 102),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2696 u120 120),(R (R Z7405 u24 24) u88 88),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R Z270 u22 22),Z3722,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R Z1154 u24 24) u31 31),Z5186,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2109,Z6791,Z2109,Z2109⟩,⟨(R u113 Z2947 113),Z7582,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),(R (R Z4126 u22 22) u86 86),(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,⟨(R Z1390 u95 95),(R (R Z5320 u22 22) u86 86),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2331,(R (R Z6956 u24 24) u88 88),Z2331,Z2331⟩,⟨Z3119,(R (R Z7833 u44 44) u108 108),Z3119,Z3119⟩⟩,⟨⟨Z704,Z4466,Z704,Z704⟩,⟨Z1542,(R (R (R Z5412 u22 22) u86 86) u120 120),Z1542,Z1542⟩,⟨(R u113 Z2532 113),Z7177,(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u127 Z3250 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3557,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z966,Z5072,Z966,Z966⟩,⟨Z1913,Z5848,Z1913,Z1913⟩,⟨(R u113 Z2744 113),(R (R (R (R Z7496 u24 24) u44 44) u88 88) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3771,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1265 90),(R (R Z5204 u22 22) u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2144,Z6826,Z2144,Z2144⟩,⟨(R Z2990 u26 26),(R (R Z7638 u44 44) u108 108),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4206,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u76 Z1428 76),(R (R Z5355 u22 22) u86 86),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2357,Z6998,Z2357,Z2357⟩,(R u127 Z3163 127)⟩,⟨⟨Z721,(R Z4608 u102 102),Z721,Z721⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5480 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2548 49),Z7219,(R u49 Z2548 49),(R u49 Z2548 49)⟩,(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3359,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z766 15),(R (R Z4768 u22 22) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1761 u102 102),Z5715,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2622 113),Z7296,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3633,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1010,Z5116,Z1010,Z1010⟩,⟨Z1977,Z6729,Z1977,Z1977⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R Z7527 u24 24) u88 88),(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u104 Z394 104),Z3848,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u90 Z1331 90),Z5266,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R Z2186 u108 108),Z6872,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3031 63),Z7710,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R (R (R Z4279 u22 22) u86 86) u102 102),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R Z1470 u31 31),(R (R Z5377 u22 22) u86 86),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2390,(R (R Z7084 u24 24) u88 88),Z2390,Z2390⟩,Z3210⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3456,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4796 u22 22) u86 86) u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1814,(R Z5755 u102 102),Z1814,Z1814⟩,⟨Z2667,Z7342,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z237 65),Z3682,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1064,(R Z5161 u102 102),Z1064,Z1064⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u120 120),(R (R Z6759 u44 44) u108 108),(R (R u104 (R Z2080 u102 102) 104) u120 120),(R (R u104 (R Z2080 u102 102) 104) u120 120)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7555 u24 24) u88 88),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z449 65),Z3880,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1363 u31 31),Z5297,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2301,Z6915,Z2301,Z2301⟩,⟨(R Z3092 u44 44),Z7768,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4308 u22 22) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1504,(R (R Z5396 u22 22) u86 86),Z1504,Z1504⟩,⟨(R (R Z2503 u108 108) u111 111),Z7144,(R (R Z2503 u108 108) u111 111),(R (R Z2503 u108 108) u111 111)⟩,Z3227⟩⟩,⟨⟨⟨Z87,Z3505,Z87,Z87⟩,⟨Z934,(R Z4886 u120 120),Z934,Z934⟩,⟨Z1854,(R Z5801 u102 102),Z1854,Z1854⟩,⟨Z2700,(R (R Z7409 u24 24) u88 88),Z2700,Z2700⟩⟩,⟨⟨(R Z294 u86 86),Z3739,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5191 u120 120),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2115,(R (R Z6796 u24 24) u88 88),Z2115,Z2115⟩,⟨(R u113 Z2956 113),(R (R Z7600 u44 44) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4156 u102 102),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1399,(R (R Z5326 u22 22) u86 86),Z1399,Z1399⟩,⟨(R Z2344 u111 111),Z6972,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R Z3123 u108 108),(R (R Z7843 u44 44) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z708,(R Z4480 u102 102),Z708,Z708⟩,⟨(R (R Z1627 u24 24) u31 31),(R (R (R Z5416 u22 22) u86 86) u120 120),(R (R Z1627 u24 24) u31 31),(R (R Z1627 u24 24) u31 31)⟩,⟨(R u113 Z2536 113),(R (R Z7188 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩⟩,⟨⟨⟨Z147,Z3572,Z147,Z147⟩,⟨Z972,(R (R Z5077 u22 22) u86 86),Z972,Z972⟩,⟨(R Z1922 u102 102),(R Z5869 u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2755,(R (R Z7501 u24 24) u88 88),Z2755,Z2755⟩⟩,⟨⟨(R u79 Z340 79),Z3797,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1315 90),Z5215,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2154,Z6833,Z2154,Z2154⟩,⟨(R u90 Z2995 90),Z7650,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z550 79),Z4234,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 Z1433 90),(R (R (R Z5360 u22 22) u86 86) u120 120),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2361,Z7012,Z2361,Z2361⟩,Z3175⟩,⟨⟨(R u15 Z728 15),(R Z4620 u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5505,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2568 113),Z7237,(R u113 Z2568 113),(R u113 Z2568 113)⟩,(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3319,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z742 79),Z4672,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1726,Z5615,Z1726,Z1726⟩,⟨(R u113 Z2573 113),(R (R Z7260 u44 44) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R Z165 u12 12),Z3598,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z980,(R (R Z5082 u22 22) u86 86),Z980,Z980⟩,⟨Z1932,Z6714,Z1932,Z1932⟩,⟨Z2767,(R (R Z7510 u24 24) u88 88),Z2767,Z2767⟩⟩,⟨⟨Z349,Z3823,Z349,Z349⟩,⟨(R u90 Z1320 90),Z5247,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2168,Z6840,Z2168,Z2168⟩,⟨(R u90 Z3004 90),(R (R Z7673 u44 44) u108 108),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4254 u22 22) u86 86),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1438,(R (R Z5365 u22 22) u86 86),Z1438,Z1438⟩,⟨Z2366,(R (R Z7029 u44 44) u108 108),Z2366,Z2366⟩,Z3194⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3392,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z787 79),(R (R Z4784 u22 22) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1773,(R Z5723 u102 102),Z1773,Z1773⟩,⟨(R u113 Z2634 113),(R (R Z7310 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3647,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1018 u88 88),Z5141,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R u104 Z2006 104),Z6737,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z2815 63),(R (R (R (R Z7534 u24 24) u44 44) u88 88) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z411 1),Z3861,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1336 90),Z5272,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z2215 u47 47),(R (R Z6877 u44 44) u108 108),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u127 Z3050 127),Z7728,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4290 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1481,(R (R (R Z5382 u22 22) u86 86) u102 102),Z1481,Z1481⟩,⟨(R Z2398 u102 102),(R (R Z7093 u24 24) u88 88),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3215⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3465,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z864,Z4812,Z864,Z864⟩,⟨Z1822,(R Z5771 u120 120),Z1822,Z1822⟩,⟨Z2683,(R (R Z7388 u44 44) u108 108),Z2683,Z2683⟩⟩,⟨⟨Z249,Z3697,Z249,Z249⟩,⟨(R Z1072 u86 86),Z5170,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2086,Z6776,Z2086,Z2086⟩,⟨(R u49 Z2920 49),(R (R (R (R Z7560 u24 24) u44 44) u88 88) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z3885,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨Z1375,(R Z5310 u120 120),Z1375,Z1375⟩,⟨(R Z2318 u47 47),(R (R Z6946 u24 24) u88 88),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R Z3097 u44 44),(R (R Z7790 u44 44) u108 108),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z689,(R Z4335 u102 102),Z689,Z689⟩,⟨Z1529,(R (R Z5404 u22 22) u86 86),Z1529,Z1529⟩,⟨(R u113 Z2525 113),(R (R Z7164 u44 44) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u63 Z3234 63)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3524,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z950,Z5062,Z950,Z950⟩,⟨(R Z1868 u108 108),(R Z5813 u102 102),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2727 113),(R (R Z7480 u44 44) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3760,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1235,(R (R Z5197 u22 22) u86 86),Z1235,Z1235⟩,⟨Z2133,(R (R Z6802 u24 24) u88 88),Z2133,Z2133⟩,⟨Z2968,Z7611,Z2968,Z2968⟩⟩,⟨⟨(R u90 (R u76 Z501 76) 90),Z4176,(R u90 (R u76 Z501 76) 90),(R u90 (R u76 Z501 76) 90)⟩,⟨(R (R Z1420 u12 12) u26 26),(R (R Z5348 u22 22) u86 86),(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨Z2350,Z6982,Z2350,Z2350⟩,⟨(R u63 Z3140 63),(R (R Z7848 u44 44) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z714,Z4506,Z714,Z714⟩,⟨Z1645,Z5469,Z1645,Z1645⟩,⟨Z2541,(R (R Z7209 u24 24) u88 88),Z2541,Z2541⟩,(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3325,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u79 Z748 79),Z4708,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1737,Z5639,Z1737,Z1737⟩,⟨(R u113 Z2577 113),(R (R Z7284 u44 44) u108 108),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z174,Z3615,Z174,Z174⟩,⟨Z990,(R (R Z5086 u22 22) u86 86),Z990,Z990⟩,⟨Z1942,Z6721,Z1942,Z1942⟩,⟨(R Z2778 u22 22),(R (R (R (R Z7517 u24 24) u44 44) u88 88) u108 108),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3829,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u90 Z1324 90),Z5257,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2172,Z6846,Z2172,Z2172⟩,⟨(R u90 Z3009 90),Z7689,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u76 Z603 76),(R (R Z4266 u22 22) u86 86),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1452,(R (R Z5369 u22 22) u86 86),Z1452,Z1452⟩,⟨Z2377,Z7034,Z2377,Z2377⟩,Z3198⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3399,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u79 (R u76 Z791 76) 79),(R (R Z4789 u22 22) u86 86),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1789,Z5736,Z1789,Z1789⟩,⟨Z2647,(R (R Z7316 u24 24) u88 88),Z2647,Z2647⟩⟩,⟨⟨(R u1 Z213 1),Z3654,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1022 u88 88),(R Z5145 u120 120),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R Z2029 u111 111),(R (R Z6743 u44 44) u108 108),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u127 Z2847 127),(R (R (R (R Z7541 u24 24) u44 44) u88 88) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3866,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1340 90),Z5276,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R (R Z2236 u108 108) u111 111),Z6884,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R u127 Z3061 127),(R (R Z7759 u44 44) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4298 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1494 u95 95),(R (R (R Z5386 u22 22) u86 86) u102 102),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R (R (R Z2475 u40 40) u44 44) u47 47),(R (R Z7102 u44 44) u108 108),(R (R (R Z2475 u40 40) u44 44) u47 47),(R (R (R Z2475 u40 40) u44 44) u47 47)⟩,Z3220⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3491,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z888 u26 26),(R Z4850 u102 102),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1841 u40 40),(R Z5786 u120 120),(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨Z2693,(R (R Z7399 u24 24) u88 88),Z2693,Z2693⟩⟩,⟨⟨Z260,Z3710,Z260,Z260⟩,⟨Z1142,Z5176,Z1142,Z1142⟩,⟨Z2104,Z6785,Z2104,Z2104⟩,⟨(R u113 Z2940 113),(R (R Z7564 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z484 u26 26),Z4022,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1387,(R (R Z5316 u22 22) u86 86),Z1387,Z1387⟩,⟨Z2328,(R (R Z6951 u24 24) u88 88),Z2328,Z2328⟩,⟨Z3112,(R (R Z7810 u44 44) u108 108),Z3112,Z3112⟩⟩,⟨⟨Z694,Z4438,Z694,Z694⟩,⟨Z1536,(R (R (R Z5409 u22 22) u86 86) u120 120),Z1536,Z1536⟩,⟨(R u113 Z2529 113),Z7171,(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3542,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z962,Z5069,Z962,Z962⟩,⟨Z1896,Z5822,Z1896,Z1896⟩,⟨(R u113 Z2738 113),(R (R Z7490 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3764,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1260 u26 26),(R (R Z5201 u22 22) u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2141,Z6807,Z2141,Z2141⟩,⟨Z2986,(R (R Z7624 u44 44) u108 108),Z2986,Z2986⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4191 u22 22) u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u90 Z1424 90),(R (R Z5352 u22 22) u86 86),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2354,Z6993,Z2354,Z2354⟩,(R u127 Z3153 127)⟩,⟨⟨Z718,(R Z4596 u102 102),Z718,Z718⟩,⟨(R (R Z1656 u88 88) u95 95),(R Z5475 u102 102),(R (R Z1656 u88 88) u95 95),(R (R Z1656 u88 88) u95 95)⟩,⟨(R u49 Z2545 49),(R (R Z7213 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3352,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z760 15),Z4757,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1758,Z5691,Z1758,Z1758⟩,⟨(R u49 Z2598 49),Z7291,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u76 Z181 76),Z3619,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1000,Z5098,Z1000,Z1000⟩,⟨(R Z1946 u40 40),(R (R Z6726 u44 44) u108 108),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R Z7521 u24 24) u88 88),(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u104 Z386 104),Z3842,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u90 Z1328 90),Z5262,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2183 u108 108),(R (R Z6858 u44 44) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3018,(R (R Z7700 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),(R (R Z4274 u22 22) u86 86),(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1465,(R (R (R Z5373 u22 22) u86 86) u102 102),Z1465,Z1465⟩,⟨Z2384,(R (R Z7068 u24 24) u88 88),Z2384,Z2384⟩,Z3203⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3418,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4793 u22 22) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1809,Z5749,Z1809,Z1809⟩,⟨Z2664,(R (R Z7327 u44 44) u108 108),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z227 65),Z3672,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1046 u22 22),Z5155,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u104 Z2074 104),Z6748,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R Z2855 u120 120),(R (R (R (R Z7552 u24 24) u44 44) u88 88) u108 108),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u65 Z441 65),Z3875,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1355,Z5294,Z1355,Z1355⟩,⟨(R Z2241 u111 111),(R (R Z6903 u24 24) u88 88),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3071,Z7763,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4303 u22 22) u86 86) u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1499 u95 95),(R (R Z5393 u22 22) u86 86),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R (R (R Z2479 u40 40) u44 44) u47 47),(R (R Z7132 u44 44) u108 108),(R (R (R Z2479 u40 40) u44 44) u47 47),(R (R (R Z2479 u40 40) u44 44) u47 47)⟩,Z3224⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3498,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z913 u86 86),Z4861,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1847,(R Z5798 u102 102),Z1847,Z1847⟩,⟨Z2697,(R (R (R (R Z7406 u24 24) u44 44) u88 88) u108 108),Z2697,Z2697⟩⟩,⟨⟨(R Z272 u22 22),Z3733,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1167,Z5188,Z1167,Z1167⟩,⟨Z2110,(R (R Z6793 u24 24) u88 88),Z2110,Z2110⟩,⟨(R u113 Z2952 113),(R (R Z7583 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4127 u22 22) u86 86),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R Z1392 u95 95),(R (R Z5323 u22 22) u86 86),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2339,(R (R Z6958 u24 24) u88 88),Z2339,Z2339⟩,⟨(R Z3120 u108 108),(R (R Z7834 u44 44) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z705,Z4470,Z705,Z705⟩,⟨(R u90 Z1545 90),(R (R Z5413 u22 22) u86 86),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2533 113),(R (R Z7183 u44 44) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u127 Z3253 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3559,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z967,(R (R Z5073 u22 22) u86 86),Z967,Z967⟩,⟨(R Z1918 u102 102),(R Z5850 u120 120),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2745 113),(R (R Z7497 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3773,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1267 90),(R (R (R Z5205 u22 22) u86 86) u120 120),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2145,Z6829,Z2145,Z2145⟩,⟨(R Z2991 u26 26),Z7640,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4210,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u76 Z1430 76),(R (R Z5356 u22 22) u86 86),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2358,Z6999,Z2358,Z2358⟩,(R u127 Z3164 127)⟩,⟨⟨Z722,(R (R Z4610 u102 102) u120 120),Z722,Z722⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5487,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2549 49),(R (R Z7222 u44 44) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3372,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z767 15),Z4771,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1762,(R Z5718 u102 102),Z1762,Z1762⟩,⟨(R u113 Z2623 113),Z7305,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z186,Z3637,Z186,Z186⟩,⟨Z1011,Z5120,Z1011,Z1011⟩,⟨(R (R Z1998 u40 40) u47 47),Z6731,(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨Z2806,(R (R Z7528 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u104 Z397 104),Z3849,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u90 Z1332 90),Z5267,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R Z2188 u108 108),Z6873,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3036 63),(R (R Z7718 u44 44) u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),(R (R (R Z4280 u22 22) u86 86) u102 102),(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨(R Z1471 u31 31),(R (R Z5378 u22 22) u86 86),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2393,(R (R Z7085 u24 24) u88 88),Z2393,Z2393⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3458,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4797 u22 22) u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1815,(R (R Z5758 u102 102) u120 120),Z1815,Z1815⟩,⟨Z2670,(R (R Z7348 u44 44) u108 108),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z238 65),Z3683,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1065,(R (R Z5162 u102 102) u120 120),Z1065,Z1065⟩,⟨(R (R u104 Z2081 104) u120 120),Z6761,(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7556 u24 24) u88 88),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z450 65),Z3881,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1364 u31 31),Z5303,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2312,(R (R Z6918 u24 24) u88 88),Z2312,Z2312⟩,⟨Z3093,(R (R Z7771 u44 44) u108 108),Z3093,Z3093⟩⟩,⟨⟨Z669,(R (R Z4309 u22 22) u86 86),Z669,Z669⟩,⟨Z1510,(R (R Z5399 u22 22) u86 86),Z1510,Z1510⟩,⟨(R u49 Z2510 49),(R (R Z7147 u44 44) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3228⟩⟩,⟨⟨⟨Z88,Z3510,Z88,Z88⟩,⟨Z935,Z4888,Z935,Z935⟩,⟨(R u104 Z1856 104),(R Z5807 u102 102),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2705 49),(R (R Z7410 u24 24) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3741,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1177 u88 88) u95 95),Z5192,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2116,(R (R Z6797 u24 24) u88 88),Z2116,Z2116⟩,⟨(R u113 Z2958 113),Z7601,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z4158,(R u90 (R u76 Z497 76) 90),(R u90 (R u76 Z497 76) 90)⟩,⟨Z1401,(R (R Z5341 u22 22) u86 86),Z1401,Z1401⟩,⟨(R Z2345 u111 111),Z6974,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3124,(R (R Z7844 u44 44) u108 108),Z3124,Z3124⟩⟩,⟨⟨Z710,Z4482,Z710,Z710⟩,⟨(R (R Z1628 u24 24) u31 31),(R (R Z5417 u22 22) u86 86),(R (R Z1628 u24 24) u31 31),(R (R Z1628 u24 24) u31 31)⟩,⟨(R u113 Z2537 113),(R (R Z7202 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3264⟩⟩,⟨⟨⟨Z148,Z3575,Z148,Z148⟩,⟨Z973,(R (R Z5078 u22 22) u86 86),Z973,Z973⟩,⟨Z1923,(R Z5870 u120 120),Z1923,Z1923⟩,⟨Z2756,(R (R Z7502 u24 24) u88 88),Z2756,Z2756⟩⟩,⟨⟨(R u79 Z341 79),Z3810,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1316 90),Z5220,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2155,(R (R Z6834 u44 44) u108 108),Z2155,Z2155⟩,⟨(R u90 Z2998 90),Z7651,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z551 79),Z4238,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 (R u76 Z1434 76) 90),(R (R Z5361 u22 22) u86 86),(R u90 (R u76 Z1434 76) 90),(R u90 (R u76 Z1434 76) 90)⟩,⟨Z2362,Z7014,Z2362,Z2362⟩,Z3177⟩,⟨⟨(R u15 Z731 15),Z4622,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5508,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2569 113),(R (R Z7252 u44 44) u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3320,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z743 79),(R Z4682 u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1727,(R Z5618 u102 102),Z1727,Z1727⟩,⟨(R u113 Z2574 113),(R (R Z7267 u44 44) u108 108),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R Z166 u12 12),Z3602,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z984,(R (R Z5083 u22 22) u86 86),Z984,Z984⟩,⟨Z1933,Z6716,Z1933,Z1933⟩,⟨(R Z2775 u22 22),(R (R Z7511 u24 24) u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z353,Z3826,Z353,Z353⟩,⟨(R u90 Z1321 90),Z5248,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2169,Z6842,Z2169,Z2169⟩,⟨Z3005,(R (R Z7679 u44 44) u108 108),Z3005,Z3005⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4255 u22 22) u86 86),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u76 Z1439 76),(R (R Z5366 u22 22) u86 86),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2367,(R (R Z7030 u44 44) u108 108),Z2367,Z2367⟩,Z3195⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3394,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z788 79),(R (R Z4786 u22 22) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1774,(R Z5724 u102 102),Z1774,Z1774⟩,⟨(R u113 Z2635 113),(R (R Z7312 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3649,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1019 u88 88),Z5142,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R u104 Z2007 104),Z6738,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z2824 63),(R (R Z7535 u24 24) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z414 1),Z3862,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1337 90),Z5273,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2229,Z6879,Z2229,Z2229⟩,⟨(R u127 Z3051 127),(R (R Z7736 u44 44) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4292 u22 22) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1490,(R (R (R Z5383 u22 22) u86 86) u102 102),Z1490,Z1490⟩,⟨(R Z2399 u102 102),(R (R Z7094 u24 24) u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3217⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3467,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z885 u22 22) u26 26),Z4827,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1828,Z5772,Z1828,Z1828⟩,⟨Z2687,(R (R Z7389 u44 44) u108 108),Z2687,Z2687⟩⟩,⟨⟨Z251,Z3703,Z251,Z251⟩,⟨(R Z1074 u86 86),Z5173,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2087,(R (R Z6779 u24 24) u88 88),Z2087,Z2087⟩,⟨(R u49 Z2921 49),(R (R Z7561 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z481 u12 12),Z3886,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1376,Z5312,Z1376,Z1376⟩,⟨(R Z2319 u47 47),(R (R Z6947 u24 24) u88 88),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3099,(R (R Z7803 u44 44) u108 108),Z3099,Z3099⟩⟩,⟨⟨Z690,(R Z4336 u102 102),Z690,Z690⟩,⟨Z1530,(R (R (R Z5405 u22 22) u86 86) u120 120),Z1530,Z1530⟩,⟨(R u113 Z2526 113),(R (R Z7165 u44 44) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u63 Z3237 63)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3525,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z951,Z5063,Z951,Z951⟩,⟨Z1871,(R (R Z5814 u102 102) u120 120),Z1871,Z1871⟩,⟨(R u113 Z2731 113),(R (R Z7481 u44 44) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z300,Z3761,Z300,Z300⟩,⟨Z1254,(R (R Z5198 u22 22) u86 86),Z1254,Z1254⟩,⟨Z2134,(R (R Z6803 u24 24) u88 88),Z2134,Z2134⟩,⟨Z2971,(R (R Z7618 u44 44) u108 108),Z2971,Z2971⟩⟩,⟨⟨(R u90 Z502 90),Z4186,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1421 90),(R (R (R Z5349 u22 22) u86 86) u120 120),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2351,Z6984,Z2351,Z2351⟩,⟨Z3149,Z7849,Z3149,Z3149⟩⟩,⟨⟨Z715,Z4550,Z715,Z715⟩,⟨(R (R Z1653 u88 88) u95 95),Z5472,(R (R Z1653 u88 88) u95 95),(R (R Z1653 u88 88) u95 95)⟩,⟨(R u49 Z2542 49),(R (R (R (R Z7210 u24 24) u44 44) u88 88) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3326,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z751 79),(R Z4722 u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1752,(R Z5640 u120 120),Z1752,Z1752⟩,⟨Z2593,(R (R Z7285 u44 44) u108 108),Z2593,Z2593⟩⟩,⟨⟨(R u76 Z175 76),Z3616,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z995 u24 24),(R (R Z5087 u22 22) u86 86),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1943,Z6722,Z1943,Z1943⟩,⟨(R Z2779 u22 22),(R (R Z7518 u24 24) u88 88),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3830,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u90 Z1325 90),Z5258,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2179,Z6847,Z2179,Z2179⟩,⟨(R u90 Z3010 90),(R (R Z7692 u44 44) u108 108),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4267 u22 22) u86 86),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1456,(R (R (R Z5370 u22 22) u86 86) u120 120),Z1456,Z1456⟩,⟨Z2378,(R (R Z7039 u24 24) u88 88),Z2378,Z2378⟩,Z3200⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3412,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u79 Z792 79),(R (R (R Z4790 u22 22) u86 86) u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1796,Z5737,Z1796,Z1796⟩,⟨Z2652,(R (R Z7317 u24 24) u88 88),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z221 65),Z3661,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1023,Z5146,Z1023,Z1023⟩,⟨(R u104 Z2061 104),Z6744,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u127 Z2849 127),(R (R Z7542 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3868,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,(R Z5278 u102 102),Z1341,Z1341⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R Z6887 u24 24) u88 88),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R u127 Z3062 127),(R (R Z7760 u44 44) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4299 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1495 u95 95),(R (R (R (R Z5387 u22 22) u86 86) u102 102) u120 120),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R (R (R Z2476 u40 40) u44 44) u47 47),(R (R Z7113 u44 44) u108 108),(R (R (R Z2476 u40 40) u44 44) u47 47),(R (R (R Z2476 u40 40) u44 44) u47 47)⟩,Z3221⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3493,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z889 u22 22) u26 26),Z4855,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5789 u102 102),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R Z2694 u120 120),(R (R Z7400 u24 24) u88 88),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z262,Z3718,Z262,Z262⟩,⟨(R (R Z1151 u24 24) u31 31),Z5177,(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨Z2107,(R (R Z6788 u44 44) u108 108),Z2107,Z2107⟩,⟨(R u113 Z2943 113),(R (R Z7565 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4122,(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨(R Z1388 u95 95),(R (R Z5317 u22 22) u86 86),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2329,(R (R (R (R Z6954 u24 24) u44 44) u88 88) u108 108),Z2329,Z2329⟩,⟨Z3115,(R (R Z7811 u44 44) u108 108),Z3115,Z3115⟩⟩,⟨⟨Z695,Z4442,Z695,Z695⟩,⟨(R u90 Z1538 90),(R (R Z5410 u22 22) u86 86),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2530 113),(R (R Z7174 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3248 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3543,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z964,(R Z5070 u120 120),Z964,Z964⟩,⟨Z1911,Z5843,Z1911,Z1911⟩,⟨(R u113 Z2739 113),(R (R Z7491 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3765,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1262 90),(R (R Z5202 u22 22) u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2142,(R (R Z6813 u44 44) u108 108),Z2142,Z2142⟩,⟨(R Z2987 u26 26),(R (R Z7625 u44 44) u108 108),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4192 u22 22) u86 86),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1425,(R (R Z5353 u22 22) u86 86),Z1425,Z1425⟩,⟨Z2355,(R (R Z6996 u44 44) u108 108),Z2355,Z2355⟩,(R u127 Z3154 127)⟩,⟨⟨Z719,(R Z4600 u102 102),Z719,Z719⟩,⟨(R (R Z1657 u88 88) u95 95),(R Z5477 u102 102),(R (R Z1657 u88 88) u95 95),(R (R Z1657 u88 88) u95 95)⟩,⟨(R u49 Z2546 49),(R (R Z7214 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3353,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z761 15),Z4761,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1759 u102 102),Z5710,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2610 49),Z7292,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3620,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1004,Z5100,Z1004,Z1004⟩,⟨(R Z1948 u40 40),Z6727,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R Z7523 u24 24) u88 88),(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩⟩,⟨⟨Z390,Z3845,Z390,Z390⟩,⟨(R u90 Z1329 90),Z5264,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R Z2184 u108 108),Z6861,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3024 63),(R (R Z7707 u44 44) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R (R Z4276 u22 22) u86 86),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1467,(R (R Z5375 u22 22) u86 86),Z1467,Z1467⟩,⟨Z2386,(R (R Z7082 u24 24) u88 88),Z2386,Z2386⟩,Z3208⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3420,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4794 u22 22) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1812,(R Z5750 u120 120),Z1812,Z1812⟩,⟨Z2665,(R (R Z7338 u44 44) u108 108),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z232 65),Z3677,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1048 u22 22),(R Z5158 u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u120 120),(R (R Z6750 u24 24) u88 88),(R (R u104 (R Z2077 u102 102) 104) u120 120),(R (R u104 (R Z2077 u102 102) 104) u120 120)⟩,⟨Z2860,(R (R Z7553 u24 24) u88 88),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z446 65),Z3878,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1356,(R Z5295 u120 120),Z1356,Z1356⟩,⟨Z2295,(R (R Z6912 u44 44) u108 108),Z2295,Z2295⟩,⟨Z3080,Z7766,Z3080,Z3080⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4304 u22 22) u86 86) u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1500,(R (R (R Z5394 u22 22) u86 86) u120 120),Z1500,Z1500⟩,⟨(R u104 Z2494 104),Z7134,(R u104 Z2494 104),(R u104 Z2494 104)⟩,Z3225⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3501,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z917,(R Z4869 u102 102),Z917,Z917⟩,⟨(R u104 Z1850 104),(R (R Z5799 u102 102) u120 120),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2698 u120 120),(R (R Z7407 u24 24) u88 88),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z275,Z3735,Z275,Z275⟩,⟨Z1168,Z5189,Z1168,Z1168⟩,⟨Z2112,(R (R Z6794 u24 24) u88 88),Z2112,Z2112⟩,⟨(R u113 Z2953 113),Z7584,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u90 Z491 90),Z4145,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R Z1393 u95 95),(R (R (R Z5324 u22 22) u86 86) u120 120),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2342 u111 111),Z6960,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R Z3121 u108 108),(R (R Z7835 u44 44) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z706,Z4474,Z706,Z706⟩,⟨(R Z1550 u86 86),(R (R Z5414 u22 22) u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2534 113),Z7185,(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3560,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z969,(R (R Z5075 u22 22) u86 86),Z969,Z969⟩,⟨(R Z1919 u102 102),(R Z5860 u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2750,(R (R Z7498 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u79 Z334 79),Z3774,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1268 90),(R (R Z5206 u22 22) u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2146,Z6830,Z2146,Z2146⟩,⟨Z2992,Z7644,Z2992,Z2992⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4214,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u90 Z1431 90),(R (R Z5357 u22 22) u86 86),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2359,(R (R Z7004 u44 44) u108 108),Z2359,Z2359⟩,(R u127 Z3165 127)⟩,⟨⟨Z723,(R Z4616 u102 102),Z723,Z723⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5492,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2550 49),(R (R Z7233 u44 44) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3375,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z768 15),Z4773,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1763 u102 102),(R Z5720 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2624 113),(R (R Z7307 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u76 Z187 76),Z3639,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1012,Z5125,Z1012,Z1012⟩,⟨(R (R Z2001 u40 40) u47 47),(R (R Z6734 u24 24) u88 88),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u63 Z2808 63),(R (R Z7529 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z400 u88 88),Z3854,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1333 90),(R Z5268 u102 102),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2189,(R (R Z6874 u44 44) u108 108),Z2189,Z2189⟩,⟨(R u63 Z3037 63),(R (R Z7724 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z618,(R (R Z4282 u22 22) u86 86),Z618,Z618⟩,⟨(R Z1473 u31 31),(R (R (R Z5379 u22 22) u86 86) u120 120),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R Z2395 u102 102),(R (R (R (R Z7090 u24 24) u44 44) u88 88) u108 108),(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3212⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3460,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4798 u22 22) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1817,(R Z5759 u102 102),Z1817,Z1817⟩,⟨Z2671,(R (R Z7357 u44 44) u108 108),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z239 65),Z3684,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1069,(R Z5163 u102 102),Z1069,Z1069⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u120 120),(R (R Z6765 u24 24) u88 88),(R (R u104 (R Z2082 u102 102) 104) u120 120),(R (R u104 (R Z2082 u102 102) 104) u120 120)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R (R (R Z7557 u24 24) u44 44) u88 88) u108 108),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z452 65),Z3882,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1366 u31 31),(R Z5307 u120 120),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2314,Z6921,Z2314,Z2314⟩,⟨(R Z3094 u44 44),(R (R Z7782 u44 44) u108 108),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z671,(R (R Z4310 u22 22) u86 86),Z671,Z671⟩,⟨Z1516,(R (R (R Z5400 u22 22) u86 86) u120 120),Z1516,Z1516⟩,⟨(R u49 Z2511 49),Z7151,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3229⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3517,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z941,(R (R Z5057 u22 22) u86 86),Z941,Z941⟩,⟨(R u104 Z1857 104),(R Z5810 u102 102),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u49 Z2706 49),(R (R Z7418 u44 44) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3756,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z5193 u22 22) u86 86),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2121,(R (R Z6798 u24 24) u88 88),Z2121,Z2121⟩,⟨Z2961,Z7604,Z2961,Z2961⟩⟩,⟨⟨(R u76 Z498 76),Z4162,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1403,(R (R Z5342 u22 22) u86 86),Z1403,Z1403⟩,⟨(R Z2347 u111 111),(R (R Z6977 u44 44) u108 108),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3127 63),(R (R Z7845 u44 44) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z711,Z4490,Z711,Z711⟩,⟨(R Z1629 u31 31),(R Z5440 u120 120),(R Z1629 u31 31),(R Z1629 u31 31)⟩,⟨(R u113 Z2538 113),(R (R Z7203 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,(R u63 Z3265 63)⟩⟩,⟨⟨⟨Z160,Z3585,Z160,Z160⟩,⟨Z974,(R (R (R Z5079 u22 22) u86 86) u102 102),Z974,Z974⟩,⟨Z1929,Z5871,Z1929,Z1929⟩,⟨Z2761,(R (R Z7503 u24 24) u88 88),Z2761,Z2761⟩⟩,⟨⟨(R u79 Z343 79),Z3813,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1317 90),Z5237,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2156,Z6835,Z2156,Z2156⟩,⟨(R u90 Z3001 90),(R (R Z7655 u44 44) u108 108),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4242 u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1435 90),(R (R Z5362 u22 22) u86 86),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2363,(R (R Z7022 u44 44) u108 108),Z2363,Z2363⟩,Z3182⟩,⟨⟨(R u15 Z732 15),Z4626,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5598,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2570 113),Z7254,(R u113 Z2570 113),(R u113 Z2570 113)⟩,(R Z3316 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3323,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z744 79),(R Z4698 u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1735,(R Z5623 u102 102),Z1735,Z1735⟩,⟨(R u113 Z2575 113),(R (R Z7278 u44 44) u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R Z167 u12 12),Z3613,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z985,(R (R Z5084 u22 22) u86 86),Z985,Z985⟩,⟨Z1934,(R (R Z6717 u24 24) u88 88),Z1934,Z1934⟩,⟨(R Z2776 u22 22),(R (R Z7512 u24 24) u88 88),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3827,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u90 Z1322 90),Z5251,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2170,(R (R Z6843 u44 44) u108 108),Z2170,Z2170⟩,⟨(R u90 Z3006 90),(R (R Z7681 u44 44) u108 108),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4262 u22 22) u86 86),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u76 Z1440 76),(R (R Z5367 u22 22) u86 86),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2368,Z7031,Z2368,Z2368⟩,Z3196⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3395,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u79 (R u76 Z789 76) 79),(R (R Z4787 u22 22) u86 86),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1785,Z5734,Z1785,Z1785⟩,⟨(R u113 Z2636 113),(R (R Z7314 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3651,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1020,Z5143,Z1020,Z1020⟩,⟨(R u104 Z2009 104),Z6740,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z2826 63),(R (R Z7536 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z415 1),Z3863,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1338 90),(R Z5274 u120 120),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2230,Z6880,Z2230,Z2230⟩,⟨(R u127 Z3056 127),(R (R Z7743 u44 44) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4294 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1491,(R (R (R Z5384 u22 22) u86 86) u102 102),Z1491,Z1491⟩,⟨(R Z2400 u102 102),Z7098,(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3218⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3488,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z886 u22 22) u26 26),Z4832,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1834,(R Z5783 u120 120),Z1834,Z1834⟩,⟨Z2688,(R (R Z7391 u44 44) u108 108),Z2688,Z2688⟩⟩,⟨⟨Z256,Z3706,Z256,Z256⟩,⟨Z1129,Z5174,Z1129,Z1129⟩,⟨Z2099,Z6782,Z2099,Z2099⟩,⟨(R u49 Z2929 49),(R (R Z7562 u24 24) u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R (R Z3986 u22 22) u86 86),(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨Z1381,(R (R Z5314 u22 22) u86 86),Z1381,Z1381⟩,⟨Z2326,(R (R Z6948 u24 24) u88 88),Z2326,Z2326⟩,⟨Z3106,(R (R Z7808 u44 44) u108 108),Z3106,Z3106⟩⟩,⟨⟨Z691,Z4422,Z691,Z691⟩,⟨(R u90 Z1532 90),(R (R Z5406 u22 22) u86 86),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2527 113),(R (R Z7166 u44 44) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u63 Z3238 63)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3536,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z952,Z5066,Z952,Z952⟩,⟨Z1873,(R (R Z5815 u102 102) u120 120),Z1873,Z1873⟩,⟨(R u113 Z2732 113),Z7486,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3762,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1257 u26 26),(R (R (R Z5199 u22 22) u86 86) u102 102),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2135,(R (R Z6804 u24 24) u88 88),Z2135,Z2135⟩,⟨Z2976,Z7620,Z2976,Z2976⟩⟩,⟨⟨(R u90 Z504 90),(R (R Z4189 u22 22) u86 86),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 Z1422 90),(R (R Z5350 u22 22) u86 86),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2352,(R (R Z6987 u44 44) u108 108),Z2352,Z2352⟩,⟨(R u127 Z3151 127),Z7850,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z716,Z4562,Z716,Z716⟩,⟨(R (R Z1654 u88 88) u95 95),(R Z5473 u102 102),(R (R Z1654 u88 88) u95 95),(R (R Z1654 u88 88) u95 95)⟩,⟨(R u49 Z2543 49),(R (R Z7211 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3327,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R Z4726 u120 120),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1753,(R Z5650 u120 120),Z1753,Z1753⟩,⟨Z2594,(R (R Z7286 u44 44) u108 108),Z2594,Z2594⟩⟩,⟨⟨(R u76 Z176 76),Z3617,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z998,Z5092,Z998,Z998⟩,⟨Z1944,Z6723,Z1944,Z1944⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z7519 u24 24) u88 88),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z380,Z3831,Z380,Z380⟩,⟨(R u90 Z1326 90),(R Z5259 u102 102),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2180,(R (R Z6851 u44 44) u108 108),Z2180,Z2180⟩,⟨(R u90 Z3011 90),Z7693,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u76 Z608 76),(R (R Z4270 u22 22) u86 86),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1457,(R (R Z5371 u22 22) u86 86),Z1457,Z1457⟩,⟨Z2380,(R (R Z7048 u44 44) u108 108),Z2380,Z2380⟩,Z3201⟩⟩,⟨⟨⟨Z35,Z3413,Z35,Z35⟩,⟨(R u79 Z793 79),(R (R Z4791 u22 22) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1798,(R Z5747 u120 120),Z1798,Z1798⟩,⟨Z2653,(R (R Z7318 u24 24) u88 88),Z2653,Z2653⟩⟩,⟨⟨(R u65 Z225 65),Z3668,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1037,Z5147,Z1037,Z1037⟩,⟨(R u104 Z2063 104),Z6746,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u127 Z2850 127),(R (R Z7543 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3872,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1343,(R (R Z5282 u102 102) u120 120),Z1343,Z1343⟩,⟨(R (R Z2238 u108 108) u111 111),Z6892,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R u127 Z3063 127),(R (R Z7761 u44 44) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4301 u22 22) u86 86) u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1496 u95 95),(R (R (R Z5388 u22 22) u86 86) u102 102),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R (R Z2477 u44 44) u47 47),Z7115,(R (R Z2477 u44 44) u47 47),(R (R Z2477 u44 44) u47 47)⟩,Z3222⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3495,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u90 Z904 90),Z4857,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5794 u102 102),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R Z2695 u120 120),(R (R Z7401 u24 24) u88 88),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R Z268 u22 22),Z3719,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R Z1153 u24 24) u31 31),Z5183,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2108,Z6789,Z2108,Z2108⟩,⟨(R u113 Z2946 113),(R (R Z7566 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4125 u22 22) u86 86),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R Z1389 u95 95),(R (R (R Z5318 u22 22) u86 86) u102 102),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2330,(R (R Z6955 u24 24) u88 88),Z2330,Z2330⟩,⟨(R Z3118 u108 108),Z7815,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z702,(R Z4458 u120 120),Z702,Z702⟩,⟨(R u90 Z1539 90),(R (R Z5411 u22 22) u86 86),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2531 113),Z7176,(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3249 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3553,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z965,Z5071,Z965,Z965⟩,⟨Z1912,Z5846,Z1912,Z1912⟩,⟨(R u113 Z2743 113),(R (R Z7495 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3769,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1264 90),(R (R Z5203 u22 22) u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2143,(R (R Z6824 u44 44) u108 108),Z2143,Z2143⟩,⟨(R Z2989 u26 26),(R (R Z7626 u44 44) u108 108),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z531 15),Z4202,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u76 Z1426 76),(R (R (R Z5354 u22 22) u86 86) u102 102),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2356,Z6997,Z2356,Z2356⟩,(R u127 Z3162 127)⟩,⟨⟨Z720,(R Z4604 u102 102),Z720,Z720⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5479 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2547 49),Z7218,(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3357,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z762 15),Z4764,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1760 u102 102),(R Z5714 u120 120),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2621 113),(R (R Z7293 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u76 Z184 76),Z3632,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1006,Z5101,Z1006,Z1006⟩,⟨(R Z1950 u40 40),Z6728,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R (R (R Z7526 u24 24) u44 44) u88 88) u108 108),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u104 Z392 104),Z3847,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u90 Z1330 90),(R Z5265 u120 120),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R Z2185 u108 108),(R (R Z6869 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u63 Z3025 63),Z7708,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R (R Z4278 u22 22) u86 86) u102 102),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R Z1468 u31 31),(R (R Z5376 u22 22) u86 86),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨Z2387,(R (R Z7083 u24 24) u88 88),Z2387,Z2387⟩,Z3209⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3452,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4795 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1813,(R Z5754 u102 102),Z1813,Z1813⟩,⟨Z2666,Z7340,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z233 65),Z3680,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1063,(R Z5160 u102 102),Z1063,Z1063⟩,⟨(R (R u104 (R Z2079 u102 102) 104) u120 120),Z6752,(R (R u104 (R Z2079 u102 102) 104) u120 120),(R (R u104 (R Z2079 u102 102) 104) u120 120)⟩,⟨(R Z2880 u40 40),(R (R Z7554 u24 24) u88 88),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z447 65),Z3879,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1361,Z5296,Z1361,Z1361⟩,⟨Z2300,Z6914,Z2300,Z2300⟩,⟨Z3086,Z7767,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4306 u22 22) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1503,(R (R Z5395 u22 22) u86 86),Z1503,Z1503⟩,⟨(R u104 Z2495 104),(R (R Z7140 u44 44) u108 108),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3226⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3503,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z922,(R Z4874 u102 102),Z922,Z922⟩,⟨(R u104 Z1851 104),(R Z5800 u102 102),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2699 u120 120),(R (R Z7408 u24 24) u88 88),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z284,Z3738,Z284,Z284⟩,⟨Z1174,(R Z5190 u120 120),Z1174,Z1174⟩,⟨Z2113,(R (R Z6795 u24 24) u88 88),Z2113,Z2113⟩,⟨(R u113 Z2955 113),(R (R Z7592 u44 44) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u90 Z495 90),Z4147,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1394,(R (R Z5325 u22 22) u86 86),Z1394,Z1394⟩,⟨(R Z2343 u111 111),(R (R Z6966 u44 44) u108 108),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R Z3122 u108 108),(R (R Z7836 u44 44) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z707,(R Z4478 u102 102),Z707,Z707⟩,⟨Z1606,(R (R (R Z5415 u22 22) u86 86) u120 120),Z1606,Z1606⟩,⟨(R u113 Z2535 113),Z7187,(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u127 Z3257 127)⟩⟩,⟨⟨⟨Z141,Z3561,Z141,Z141⟩,⟨Z970,(R (R Z5076 u22 22) u86 86),Z970,Z970⟩,⟨(R Z1920 u102 102),Z5865,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2753,(R (R Z7499 u24 24) u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u79 Z335 79),Z3794,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1287,(R (R Z5207 u22 22) u86 86),Z1287,Z1287⟩,⟨Z2153,Z6831,Z2153,Z2153⟩,⟨Z2994,(R (R Z7647 u44 44) u108 108),Z2994,Z2994⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4226,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R (R Z5359 u22 22) u86 86),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2360,(R (R Z7011 u44 44) u108 108),Z2360,Z2360⟩,(R u127 Z3166 127)⟩,⟨⟨(R u15 Z727 15),(R Z4618 u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5504,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2551 49),Z7235,(R u49 Z2551 49),(R u49 Z2551 49)⟩,(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3378,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u79 (R u76 Z785 76) 79),Z4777,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1765,(R Z5721 u102 102),Z1765,Z1765⟩,⟨(R u113 Z2632 113),(R (R Z7308 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z190,Z3641,Z190,Z190⟩,⟨Z1016,(R Z5139 u102 102),Z1016,Z1016⟩,⟨(R (R Z2002 u40 40) u47 47),Z6735,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u63 Z2811 63),(R (R Z7530 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z406,Z3858,Z406,Z406⟩,⟨(R u90 Z1334 90),Z5269,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R (R Z2212 u44 44) u47 47),(R (R Z6875 u44 44) u108 108),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u127 Z3045 127),(R (R Z7725 u44 44) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4284 u22 22) u86 86),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1478,(R (R Z5380 u22 22) u86 86),Z1478,Z1478⟩,⟨(R Z2396 u102 102),(R (R Z7091 u24 24) u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3213⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3462,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4809,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1818,(R Z5760 u102 102),Z1818,Z1818⟩,⟨Z2681,(R (R Z7365 u44 44) u108 108),Z2681,Z2681⟩⟩,⟨⟨Z244,Z3686,Z244,Z244⟩,⟨(R Z1070 u86 86),(R Z5164 u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2083,Z6767,Z2083,Z2083⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R (R (R Z7558 u24 24) u44 44) u88 88) u108 108),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z459,Z3883,Z459,Z459⟩,⟨Z1369,Z5308,Z1369,Z1369⟩,⟨(R Z2316 u47 47),(R (R Z6932 u24 24) u88 88),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R Z3095 u44 44),(R (R Z7788 u44 44) u108 108),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z683,(R (R Z4311 u22 22) u86 86),Z683,Z683⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5401 u22 22) u86 86),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2522 49),(R (R Z7158 u44 44) u108 108),(R u49 Z2522 49),(R u49 Z2522 49)⟩,(R u63 Z3232 63)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3521,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z948,Z5060,Z948,Z948⟩,⟨Z1860,(R (R Z5811 u102 102) u120 120),Z1860,Z1860⟩,⟨(R u49 Z2707 49),(R (R Z7448 u44 44) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3758,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R Z5195 u22 22) u86 86),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2130,(R (R Z6800 u24 24) u88 88),Z2130,Z2130⟩,⟨Z2965,(R (R Z7607 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z4164,(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,⟨Z1412,(R (R (R Z5343 u22 22) u86 86) u102 102),Z1412,Z1412⟩,⟨Z2348,Z6979,Z2348,Z2348⟩,⟨(R u63 Z3128 63),(R (R Z7846 u44 44) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z712,Z4494,Z712,Z712⟩,⟨(R (R Z1630 u24 24) u31 31),(R Z5461 u120 120),(R (R Z1630 u24 24) u31 31),(R (R Z1630 u24 24) u31 31)⟩,⟨(R u113 Z2539 113),(R (R Z7204 u24 24) u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,(R u63 Z3266 63)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3589,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z978,(R (R Z5080 u22 22) u86 86),Z978,Z978⟩,⟨Z1930,(R Z5872 u120 120),Z1930,Z1930⟩,⟨Z2764,(R (R (R (R Z7507 u24 24) u44 44) u88 88) u108 108),Z2764,Z2764⟩⟩,⟨⟨(R u79 Z344 79),Z3816,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1318 90),(R Z5238 u102 102),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R Z2162 u44 44),Z6837,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3002,(R (R Z7662 u44 44) u108 108),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z556 79),Z4246,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R (R Z5363 u22 22) u86 86),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2364,(R (R Z7027 u44 44) u108 108),Z2364,Z2364⟩,Z3185⟩,⟨⟨(R u15 Z735 15),Z4656,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1712,(R Z5599 u102 102),Z1712,Z1712⟩,⟨(R u113 Z2571 113),Z7255,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3317⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30226 ok30226)
