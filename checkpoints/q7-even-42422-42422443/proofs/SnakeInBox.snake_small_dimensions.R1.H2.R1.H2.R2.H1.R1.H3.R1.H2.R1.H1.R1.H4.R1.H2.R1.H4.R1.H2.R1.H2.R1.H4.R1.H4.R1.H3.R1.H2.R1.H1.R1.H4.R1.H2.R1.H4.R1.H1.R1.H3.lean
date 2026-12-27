import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def s25286 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359055) (lf 909834884116725828) (lf 57349)) (node (lf 125906229502117) (lf 9298113855443775946768) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466157489704943750) (lf 891789698409218060) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943787) (lf 7305739396888977145876) (lf 16040943787) (lf 16040943787))) (node (node (lf 10268844169) (lf 837759150552727568) (lf 10268844169) (lf 10268844169)) (node (lf 33538124898317) (lf 954857684640038940) (lf 33538124898317) (lf 33538124898317)) (node (lf 8191291231262545068174) (lf 6051198663690790535176) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727597867061) (lf 828752495416639524) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1812111379) (lf 981891932828155950) (lf 1812111379) (lf 1812111379)) (node (lf 8929061901273685835922) (lf 9150422824656682041388) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14430134471) (lf 7453367386077380771848) (lf 14430134471) (lf 14430134471)) (node (lf 16846250203) (lf 9002947947960004640806) (lf 16846250203) (lf 16846250203))) (node (node (lf 10268876937) (lf 6715299469142098378768) (lf 10268876937) (lf 10268876937)) (node (lf 16711622839) (lf 9298239977124063477814) (lf 16711622839) (lf 16711622839)) (node (lf 1925349) (lf 936825693676208140) (lf 1925349) (lf 1925349)) (node (lf 3490065) (lf 1099005860212703280) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1204363) (lf 3539297) (lf 9003056057440805912656) (lf 1204363)) (node (lf 1035923583015338118) (lf 819738698689249304) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1712265) (lf 90167202013220) (lf 1712265) (lf 1712265)) (node (lf 7449960495) (lf 8560172037099036901396) (lf 7449960495) (lf 7449960495))) (node (node (lf 1946296333) (lf 878304192119652376) (lf 1946296333) (lf 1946296333)) (node (lf 95119165653132) (lf 1080962874132037660) (lf 95119165653132) (lf 95119165653132)) (node (lf 16174948559) (lf 738665109706276872) (lf 16174948559) (lf 16174948559)) (node (lf 139104664461525) (lf 882795694166409252) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 15944596496389) (lf 963877534855512118) (lf 15944596496389) (lf 15944596496389)) (node (lf 33538661720085) (lf 7822230230848925761582) (lf 33538661720085) (lf 33538661720085)) (node (lf 2040033) (lf 666609713886167052) (lf 2040033) (lf 2040033)) (node (lf 16980590836) (lf 93465736609834) (lf 16980590836) (lf 16980590836))) (node (node (lf 1946378253) (lf 1080943082922541072) (lf 1946378253) (lf 1946378253)) (node (lf 137451504222362) (lf 8265123242996786741326) (lf 137451504222362) (lf 137451504222362)) (node (lf 7852597349) (lf 1044912086612508684) (lf 7852597349) (lf 7852597349)) (node (lf 3522847) (lf 8560226096787239862322) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000343173) (lf 3178869) (lf 10000343173) (lf 10000343173)) (node (lf 3825508361) (lf 7600842268271616311320) (lf 3825508361) (lf 3825508361)) (node (lf 7315529803) (lf 945863680263340100) (lf 7315529803) (lf 7315529803)) (node (lf 62129722695729) (lf 1098959680724369428) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5301723147) (lf 107214597963804) (lf 5301723147) (lf 5301723147)) (node (lf 130853629149326) (lf 1008922871206674460) (lf 130853629149326) (lf 130853629149326)) (node (lf 133605092925651) (lf 7231889363602151653384) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880279) (lf 801731996492890150) (lf 16577880279) (lf 16577880279))) (node (node (lf 954862087250813074) (lf 963883583041880142) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1098979476296319140) (lf 8265105211006091182126) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8389402715) (lf 8560027917512914272268) (lf 8389402715) (lf 8389402715)) (node (lf 2023663) (lf 1098976173398310960) (lf 2023663) (lf 2023663))) (node (node (lf 1319063) (lf 6715398548333900709904) (lf 1319063) (lf 1319063)) (node (lf 516151) (lf 9298239993616737894484) (lf 516151) (lf 516151)) (node (lf 7449944167) (lf 7674593213570546450452) (lf 7449944167) (lf 7449944167)) (node (lf 3227955) (lf 9002893914660080746552) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11208302727) (lf 3383707) (lf 11208302727) (lf 11208302727)) (node (lf 102815948431499) (lf 8265096191712208519192) (lf 102815948431499) (lf 102815948431499)) (node (lf 7315431437) (lf 134148204101727) (lf 7315431437) (lf 7315431437)) (node (lf 8255332435) (lf 828752495148138532) (lf 8255332435) (lf 8255332435))) (node (node (lf 44533509398537) (lf 819749701120606252) (lf 44533509398537) (lf 44533509398537)) (node (lf 63225878470707) (lf 7600842279266732589100) (lf 63225878470707) (lf 63225878470707)) (node (lf 7852433429) (lf 7748434226463977652232) (lf 7852433429) (lf 7852433429)) (node (lf 17249018101) (lf 882796790993616934) (lf 17249018101) (lf 17249018101))) (node (node (lf 14429642887) (lf 1080981571400237142) (lf 14429642887) (lf 14429642887)) (node (lf 1107986675685277846) (lf 8265123228703135580212) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1024029) (lf 909804095509233676) (lf 1024029) (lf 1024029)) (node (lf 2105593) (lf 1044942872669356080) (lf 2105593) (lf 2105593))) (node (node (lf 15100813457) (lf 8855256889685120040976) (lf 15100813457) (lf 15100813457)) (node (lf 6778691653) (lf 666607518017028104) (lf 6778691653) (lf 6778691653)) (node (lf 13282196226605860044900) (lf 936830091722620948) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3277117) (lf 936859778536783932) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 155659) (lf 3277139) (lf 9002947964452679057476) (lf 155659)) (node (lf 1026915284114751620) (lf 8265123208911926280208) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1712327) (lf 828743701672427540) (lf 1712327) (lf 1712327)) (node (lf 1126030764498567338) (lf 8560117993903508357140) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 2885804043) (lf 981891930814890000) (lf 2885804043) (lf 2885804043)) (node (lf 26941055082509) (lf 1080958476085461020) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 6567707497755597504520) (lf 1712209) (lf 1712209)) (node (lf 112434528969722038816768052) (lf 828752498637864996) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10134659219) (lf 1116988376039227438) (lf 10134659219) (lf 10134659219)) (node (lf 33538661834789) (lf 8265096202707324796972) (lf 33538661834789) (lf 33538661834789)) (node (lf 135804116164807) (lf 882780301003620360) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727732084845) (lf 828755793683021866) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6789122479188201341064) (lf 8264825971336519286800) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1116994424628740248) (lf 8855446063959214129210) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1925351) (lf 7453367388276404027404) (lf 1925351) (lf 1925351)) (node (lf 3277077) (lf 882803388063383602) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597587) (lf 3211625) (lf 1098993765584830546) (lf 1597587)) (node (lf 3825524773) (lf 1008889885857382424) (lf 3825524773) (lf 3825524773)) (node (lf 6107553867) (lf 127550328922160) (lf 6107553867) (lf 6107553867)) (node (lf 16175194347) (lf 9002902902068126203924) (lf 16175194347) (lf 16175194347))) (node (node (lf 95117487743109) (lf 1008895936929988632) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941189349415) (lf 1008906378532012060) (lf 26941189349415) (lf 26941189349415)) (node (lf 16174948497) (lf 738665112927502344) (lf 16174948497) (lf 16174948497)) (node (lf 9298276040563618513108) (lf 8560199067492894195748) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 46732801187861) (lf 1080963977066709046) (lf 46732801187861) (lf 46732801187861)) (node (lf 93089501971846011145191444) (lf 8855256906177794457646) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1794139) (lf 7305577262904345001996) (lf 1794139) (lf 1794139)) (node (lf 1056879) (lf 909820590465564714) (lf 1056879) (lf 1056879))) (node (node (lf 4093878285) (lf 6641602564839673528336) (lf 4093878285) (lf 4093878285)) (node (lf 68723570860085) (lf 9150666037728258162766) (lf 68723570860085) (lf 68723570860085)) (node (lf 7315693605) (lf 738671705970737172) (lf 7315693605) (lf 7315693605)) (node (lf 3326245) (lf 945853785531105330) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (node (lf 7046897713) (lf 8855220865286147522584) (lf 7046897713) (lf 7046897713)) (node (lf 5033730061) (lf 1044943972181205062) (lf 5033730061) (lf 5033730061)) (node (lf 111225344864161882050265136) (lf 747687702123823140) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 9731956871) (lf 116561319460892) (lf 9731956871) (lf 9731956871)) (node (lf 62125695688749) (lf 1008923970718318620) (lf 62125695688749) (lf 62125695688749)) (node (lf 120410953375891) (lf 801715503818473480) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577650871) (lf 936839987327270950) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237015) (lf 963886879429279828) (lf 1237015) (lf 1237015)) (node (lf 1098979476296204436) (lf 9298167915131978907694) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1024091) (lf 747674507984289804) (lf 1024091) (lf 1024091)) (node (lf 8658067577) (lf 1044936275599491120) (lf 8658067577) (lf 8658067577))) (node (node (lf 1269903) (lf 8043564121643404345360) (lf 1269903) (lf 1269903)) (node (lf 17181376672) (lf 9150593984532266614870) (lf 17181376672) (lf 17181376672)) (node (lf 16577798375) (lf 7231889370199221420052) (lf 16577798375) (lf 16577798375)) (node (lf 3359031) (lf 1044936275868319800) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13356032135) (lf 3539327) (lf 13356032135) (lf 13356032135)) (node (lf 8633913991695816810658) (lf 8855401009271242670104) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 61028331806791) (lf 630578717843881992) (lf 61028331806791) (lf 61028331806791)) (node (lf 16443662547) (lf 936838887815643172) (lf 16443662547) (lf 16443662547))) (node (node (lf 82209907429036952849072140) (lf 1080958479508570156) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 100617462112403) (lf 9297942734051098345516) (lf 100617462112403) (lf 100617462112403)) (node (lf 14295916693) (lf 828737102253850632) (lf 14295916693) (lf 14295916693)) (node (lf 17249018089) (lf 91266713354278) (lf 17249018089) (lf 17249018089))) (node (node (lf 18143619751945) (lf 1117012567442522202) (lf 18143619751945) (lf 18143619751945)) (node (lf 3825655861) (lf 9298239976024551850036) (lf 3825655861) (lf 3825655861)) (node (lf 778327) (lf 1098955282677366796) (lf 778327) (lf 778327)) (node (lf 3162371) (lf 1098987168514752560) (lf 3162371) (lf 3162371))) (node (node (lf 352291) (lf 8855274904083629555728) (lf 352291) (lf 352291)) (node (lf 1026937276495052932) (lf 74773166522376) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136905372803301) (lf 1098959680723877908) (lf 136905372803301) (lf 136905372803301)) (node (lf 3547567) (lf 1044949469739221052) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3424599) (lf 9003056050843736145988) (lf 1138821)) (node (lf 3691372583) (lf 8855446040869469945872) (lf 3691372583) (lf 3691372583)) (node (lf 15637995657) (lf 81371108990996) (lf 15637995657) (lf 15637995657)) (node (lf 7584194605) (lf 936830091722719252) (lf 7584194605) (lf 7584194605))) (node (node (lf 11476770955) (lf 1080943082922860560) (lf 11476770955) (lf 11476770955)) (node (lf 59926672416781) (lf 1008901980485435420) (lf 59926672416781) (lf 59926672416781)) (node (lf 62128917192783) (lf 7305577260705321746440) (lf 62128917192783) (lf 62128917192783)) (node (lf 136905641320661) (lf 936838887815741476) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12013723795) (lf 954870335466537012) (lf 12013723795) (lf 12013723795)) (node (lf 64324987412517) (lf 8265123224305089069100) (lf 64324987412517) (lf 64324987412517)) (node (lf 1843415) (lf 9002920909869565952008) (lf 1843415) (lf 1843415)) (node (lf 68727329366077) (lf 936842186350526506) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6107389979) (lf 774698303697944592) (lf 6107389979) (lf 6107389979)) (node (lf 94902964506261946789871642) (lf 9298239979323086733370) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1990891) (lf 9002893890470824935436) (lf 1990891) (lf 1990891)) (node (lf 3408153) (lf 1098976173398392882) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483101701) (lf 3309933) (lf 2483101701) (lf 2483101701)) (node (lf 3288653833) (lf 6420241640352802766872) (lf 3288653833) (lf 3288653833)) (node (lf 129207314800843) (lf 936849883938816056) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943823) (lf 7748569341049868779540) (lf 16040943823) (lf 16040943823))) (node (node (lf 94567664820362) (lf 1080971123154092056) (lf 94567664820362) (lf 94567664820362)) (node (lf 91277957943850287122169894) (lf 1008908577555300380) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 63227757764691) (lf 747672308961034248) (lf 63227757764691) (lf 63227757764691)) (node (lf 9298262528114529304756) (lf 9002947946860493013028) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 83418980840616371656237060) (lf 954870335869190202) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 99517816152213) (lf 7822347324439237607470) (lf 99517816152213) (lf 99517816152213)) (node (lf 120410684874907) (lf 666609717912698892) (lf 120410684874907) (lf 120410684874907)) (node (lf 974943) (lf 1098971775352274986) (lf 974943) (lf 974943))) (node (node (lf 778273) (lf 7822194185559232315408) (lf 778273) (lf 778273)) (node (lf 33538661785629) (lf 8265105231896812109908) (lf 33538661785629) (lf 33538661785629)) (node (lf 16443580645) (lf 7231862348601457147924) (lf 16443580645) (lf 16443580645)) (node (lf 3309867) (lf 1098976173398786098) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221798021) (lf 3473785) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 8264961083723387158552) (lf 1400875) (lf 1400875)) (node (lf 663621) (lf 945870277333106768) (lf 663621) (lf 663621)) (node (lf 1153054011731804368) (lf 8560036937906308562980) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 13892706443) (lf 123158389325852) (lf 13892706443) (lf 13892706443)) (node (lf 3288702993) (lf 1080987063388209180) (lf 3288702993) (lf 3288702993)) (node (lf 5704933445) (lf 936823494652854280) (lf 5704933445) (lf 5704933445)) (node (lf 13872528070710259515496) (lf 1098969576328527910) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5838659603) (lf 1008922877850550356) (lf 5838659603) (lf 5838659603)) (node (lf 93696104730989123407855638) (lf 7822257255745224917044) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389402709) (lf 765688905688498188) (lf 8389402709) (lf 8389402709)) (node (lf 8658034785) (lf 111055640952880) (lf 8658034785) (lf 8658034785))) (node (node (lf 2214830097) (lf 9297942718657935556624) (lf 2214830097) (lf 2214830097)) (node (lf 565315) (lf 8855446081551400173658) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 7748398204264028389396) (lf 16577781927) (lf 16577781927)) (node (lf 3506487) (lf 909834881834975292) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1677795335) (lf 89619861569552) (lf 1677795335) (lf 1677795335)) (node (lf 1417261) (lf 8855446045267516456984) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929432590) (lf 7231754255613330292744) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846315731) (lf 6789203550022498926628) (lf 16846315731) (lf 16846315731))) (node (node (lf 114908697059469) (lf 810743601377476654) (lf 114908697059469) (lf 114908697059469)) (node (lf 102816619585683) (lf 8855247897879028072492) (lf 102816619585683) (lf 102816619585683)) (node (lf 14295802005) (lf 8560117987306438590472) (lf 14295802005) (lf 14295802005)) (node (lf 2056315) (lf 882796793678037030) (lf 2056315) (lf 2056315))) (node (node (lf 10330428900450345598996) (lf 1117015865977405536) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 66524279136281) (lf 8265096208204882935862) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827031) (lf 828739301277106188) (lf 1827031) (lf 1827031)) (node (lf 3285391) (lf 945870276460675120) (lf 3285391) (lf 3285391))) (node (node (lf 1400995) (lf 8855364976076177129488) (lf 1400995) (lf 1400995)) (node (lf 12027664488512300269574) (lf 945830694914506760) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1117024664621465828) (lf 7305712375291212873748) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3260741) (lf 1098993765584617532) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138823) (lf 3440993) (lf 1044946171472969802) (lf 1138823)) (node (lf 127005875364007) (lf 9298239956233342550032) (lf 127005875364007) (lf 127005875364007)) (node (lf 1908933) (lf 882795693293994020) (lf 1908933) (lf 1908933)) (node (lf 7584211051) (lf 7305793440084505690132) (lf 7584211051) (lf 7584211051))) (node (node (lf 13624369291) (lf 878296495538143256) (lf 13624369291) (lf 13624369291)) (node (lf 59927477723149) (lf 819754091852234780) (lf 59927477723149) (lf 59927477723149)) (node (lf 6510223377) (lf 9002677715489687502856) (lf 6510223377) (lf 6510223377)) (node (lf 139104933028069) (lf 7453367401470543560740) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14161436819) (lf 1135014320561684532) (lf 14161436819) (lf 14161436819)) (node (lf 64325524332597) (lf 9298167914032467279916) (lf 64325524332597) (lf 64325524332597)) (node (lf 1761433) (lf 1044909887589253128) (lf 1761433) (lf 1761433)) (node (lf 140754468946164) (lf 828755793951522858) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 14698111115) (lf 954842291477118992) (lf 14698111115) (lf 14698111115)) (node (lf 138001260109995) (lf 8043744299713359953998) (lf 138001260109995) (lf 138001260109995)) (node (lf 1597603) (lf 8560226075896518934540) (lf 1597603) (lf 1597603)) (node (lf 3391773) (lf 882803390747803698) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483200005) (lf 3457393) (lf 2483200005) (lf 2483200005)) (node (lf 7046750217) (lf 8855211858086892765208) (lf 7046750217) (lf 7046750217)) (node (lf 1053962173196812426) (lf 7248535612) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040714415) (lf 8560235087493820203028) (lf 16040714415) (lf 16040714415))) (node (node (lf 1140973575) (lf 107214061027356) (lf 1140973575) (lf 1140973575)) (node (lf 131403384971431) (lf 1008919572671741980) (lf 131403384971431) (lf 131403384971431)) (node (lf 102158438002440724053245970) (lf 8560036922513145774088) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986667575) (lf 1098968476817391652) (lf 7986667575) (lf 7986667575))) (node (node (lf 117110136316053) (lf 1116999922454822970) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702591025317) (lf 8265096203806836424750) (lf 134702591025317) (lf 134702591025317)) (node (lf 1126021967331803290) (lf 6789140486433576091660) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2105583) (lf 909824986230177840) (lf 2105583) (lf 2105583))) (node (node (lf 516111) (lf 8855211853688846254096) (lf 516111) (lf 516111)) (node (lf 11658900734477227950124) (lf 8855446078252865290324) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 16443547813) (lf 8560027921910960783380) (lf 16443547813) (lf 16443547813)) (node (lf 3457327) (lf 7674728341350577111096) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4764803079) (lf 3219847) (lf 4764803079) (lf 4764803079)) (node (lf 90068884532266470469812234) (lf 8264979098121896673304) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 663565) (lf 1044950569250971730) (lf 663565) (lf 663565)) (node (lf 1153054011731804368) (lf 765702100633337892) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1187857) (lf 136352529055772) (lf 1187857) (lf 1187857)) (node (lf 32439284441139) (lf 1135039055815114780) (lf 32439284441139) (lf 32439284441139)) (node (lf 46734814781461) (lf 801715504489578504) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872528070710259417144) (lf 9002812839971183280166) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12282175639) (lf 1135023667417153620) (lf 12282175639) (lf 12282175639)) (node (lf 101717107859607) (lf 7896161325630509187124) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389402653) (lf 801717702841729036) (lf 8389402653) (lf 8389402653)) (node (lf 17249050849) (lf 134148203708464) (lf 17249050849) (lf 17249050849))) (node (node (lf 6509830161) (lf 8855247882485865283600) (lf 6509830161) (lf 6509830161)) (node (lf 1630403) (lf 9150666047623862812768) (lf 1630403) (lf 1630403)) (node (lf 66528037642343) (lf 81367887380500) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440955) (lf 107759387836476) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9739988966106397196292) (lf 783715955024183312) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 59926672416811) (lf 9298239960631389061144) (lf 59926672416811) (lf 59926672416811)) (node (lf 113813078204559) (lf 7748263089678137262088) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007157) (lf 7674647265562168016932) (lf 2007157) (lf 2007157))) (node (node (lf 720655664502898824) (lf 878304193596047406) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 6863008549520194945170) (lf 8855256905078282829868) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1761367) (lf 936823494652952584) (lf 1761367) (lf 1761367)) (node (lf 16980599003) (lf 8560199068592405823526) (lf 16980599003) (lf 16980599003))) (node (node (lf 101715094462613) (lf 684626310076760080) (lf 101715094462613) (lf 101715094462613)) (node (lf 8120639513) (lf 8855446061760190873654) (lf 8120639513) (lf 8120639513)) (node (lf 1153045214564843680) (lf 828739304498331660) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3293449) (lf 1044950569250865200) (lf 3293449) (lf 3293449))) (node (node (lf 3020201989) (lf 8043735258429244735504) (lf 3020201989) (lf 3020201989)) (node (lf 15503843527) (lf 1098953083654496264) (lf 15503843527) (lf 15503843527)) (node (lf 7315742763) (lf 8560090972305744085012) (lf 7315742763) (lf 7315742763)) (node (lf 3211591) (lf 7674737355146901635140) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 90117) (lf 3178833) (lf 9002920942854914785348) (lf 90117)) (node (lf 125906229436549) (lf 8043744265628499492880) (lf 125906229436549) (lf 125906229436549)) (node (lf 14027382981) (lf 936825694683004940) (lf 14027382981) (lf 14027382981)) (node (lf 16846250187) (lf 7453313349478921994260) (lf 16846250187) (lf 16846250187))) (node (node (lf 684626317392527492) (lf 954870333050617872) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 59927477723179) (lf 963864884028997660) (lf 59927477723179) (lf 59927477723179)) (node (lf 8781650092566125297806) (lf 6124985639985762959368) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 66528305913909) (lf 7231952429390097743908) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3422724115) (lf 1008913530592428078) (lf 3422724115) (lf 3422724115)) (node (lf 1482805) (lf 7822347323339725979692) (lf 1482805) (lf 1482805)) (node (lf 16577650899) (lf 7674728314962298044424) (lf 16577650899) (lf 16577650899)) (node (lf 16846250171) (lf 1044926380263669798) (lf 16846250171) (lf 16846250171))) (node (node (lf 12416393365) (lf 7600743184681767469072) (lf 12416393365) (lf 12416393365)) (node (lf 12416622745) (lf 9298276005921082507318) (lf 12416622745) (lf 12416622745)) (node (lf 1990885) (lf 1044912086343712780) (lf 1990885) (lf 1990885)) (node (lf 3522833) (lf 134148204101680) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1335435) (lf 3162467) (lf 1098992666073202768) (lf 1335435)) (node (lf 1035927981061849222) (lf 927825091356753944) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15638077577) (lf 1044926379995160614) (lf 15638077577) (lf 15638077577)) (node (lf 7449927727) (lf 882786898073387028) (lf 7449927727) (lf 7449927727))) (node (node (lf 3020038157) (lf 927848735823216664) (lf 3020038157) (lf 3020038157)) (node (lf 11611226252) (lf 1116991671687872540) (lf 11611226252) (lf 11611226252)) (node (lf 14027448465) (lf 7231862342004387381256) (lf 14027448465) (lf 14027448465)) (node (lf 139104664461493) (lf 9002893903664964468772) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 29139004497941) (lf 981884785264377910) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325524299813) (lf 8855247898978539700270) (lf 64325524299813) (lf 64325524299813)) (node (lf 1843353) (lf 6567707499954620760076) (lf 1843353) (lf 1843353)) (node (lf 17181942004) (lf 7674728333653995716650) (lf 17181942004) (lf 17181942004))) (node (node (lf 33537050976269) (lf 1116971880478375952) (lf 33537050976269) (lf 33537050976269)) (node (lf 1126002723126591642) (lf 8855446074954330406990) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7047258181) (lf 1098955282677858316) (lf 7047258181) (lf 7047258181)) (node (lf 3178789) (lf 936846586276347954) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074084997) (lf 3277173) (lf 11074084997) (lf 11074084997)) (node (lf 7046897701) (lf 7822203197156533583896) (lf 7046897701) (lf 7046897701)) (node (lf 5436432397) (lf 1044942872669577284) (lf 5436432397) (lf 5436432397)) (node (lf 62129722499121) (lf 747687701318516772) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5301723143) (lf 102265520603164) (lf 5301723143) (lf 5301723143)) (node (lf 130853629116558) (lf 1080980466318344220) (lf 130853629116558) (lf 130853629116558)) (node (lf 133605361361107) (lf 7674611221371986198536) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880247) (lf 828753594659766310) (lf 16577880247) (lf 16577880247))) (node (node (lf 7822230218758660702340) (lf 981897981551394894) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1098979476296319124) (lf 8265123225404600696878) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6510305309) (lf 738667311950757900) (lf 6510305309) (lf 6510305309)) (node (lf 1958111) (lf 101159096746032) (lf 1958111) (lf 1958111))) (node (node (lf 1319055) (lf 7600842263873569800208) (lf 1319055) (lf 1319055)) (node (lf 516143) (lf 8265123247394833252438) (lf 516143) (lf 516143)) (node (lf 7047274567) (lf 747678909252026388) (lf 7047274567) (lf 7047274567)) (node (lf 3309875) (lf 8560226100085774745656) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11208351879) (lf 3408255) (lf 11208351879) (lf 11208351879)) (node (lf 129205167038635) (lf 8855392002071987912728) (lf 129205167038635) (lf 129205167038635)) (node (lf 892941) (lf 5460866824533992112136) (lf 892941) (lf 892941)) (node (lf 7718199347) (lf 90163980402724) (lf 7718199347) (lf 7718199347))) (node (node (lf 82208726765350394861289480) (lf 837764099630121004) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 92487031301390908245950482) (lf 8264925065921484406828) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327135043605) (lf 8560090965708674318344) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114409) (lf 891803990382575654) (lf 16712114409) (lf 16712114409))) (node (node (lf 14429905047) (lf 1135024766928781398) (lf 14429905047) (lf 14429905047)) (node (lf 1107986675685179542) (lf 8855446060660679245876) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1826911) (lf 936825693676109836) (lf 1826911) (lf 1826911)) (node (lf 17248952545) (lf 107759387836464) (lf 17248952545) (lf 17248952545))) (node (node (lf 1843361) (lf 9150404794865009737744) (lf 1843361) (lf 1843361)) (node (lf 11953940565910645915652) (lf 738665112055087112) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136905372803303) (lf 945837291111579668) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309885) (lf 1044946171204288572) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 548875) (lf 3293523) (lf 8560235113882099269700) (lf 548875)) (node (lf 1026919682161262724) (lf 8855419019271705673744) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14027382921) (lf 882786897200971796) (lf 14027382921) (lf 14027382921)) (node (lf 68726792478765) (lf 828743702544842772) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5033517067) (lf 1008895936393117712) (lf 5033517067) (lf 5033517067)) (node (lf 59926672416805) (lf 1116987273641295900) (lf 59926672416805) (lf 59926672416805)) (node (lf 6510223439) (lf 6789068426640514777096) (lf 6510223439) (lf 6510223439)) (node (lf 112434676543674628493180980) (lf 9002839860469435924516) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10403094675) (lf 1135014320159031342) (lf 10403094675) (lf 10403094675)) (node (lf 33538661834773) (lf 8855392013067104190508) (lf 33538661834773) (lf 33538661834773)) (node (lf 9076798001593970114710) (lf 9002893888271801679880) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727732019261) (lf 93462515286058) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1269787) (lf 8855121781696298680336) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 9150593969139103825978) (lf 1531963) (lf 1531963)) (node (lf 1990887) (lf 7674728317161321299980) (lf 1990887) (lf 1990887)) (node (lf 3293461) (lf 936846584397135922) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7158066364012550996100) (lf 3178861) (lf 1099005860212736104) (lf 7158066364012550996100)) (node (lf 2617548809) (lf 1080947480969052184) (lf 2617548809) (lf 2617548809)) (node (lf 7181295691) (lf 134148203995184) (lf 7181295691) (lf 7181295691)) (node (lf 16175194343) (lf 7748542319452104507412) (lf 16175194343) (lf 16175194343))) (node (node (lf 774698310208405636) (lf 1008913529116033048) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 61026049810447) (lf 1080963973643681820) (lf 61026049810447) (lf 61026049810447)) (node (lf 1080987069898670224) (lf 9002749773083725561864) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 9298276040563618513076) (lf 909817291930681380) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 83418980840616371656237074) (lf 1080971125167358006) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 101716973740197) (lf 9297978763947629002798) (lf 101716973740197) (lf 101716973740197)) (node (lf 6107586635) (lf 7453151215494289850380) (lf 6107586635) (lf 6107586635)) (node (lf 1056863) (lf 936842188229836842) (lf 1056863) (lf 1056863))) (node (node (lf 85835946946058649289785356) (lf 6715389541134645952528) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 33539064438813) (lf 9298239990318203011150) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852564549) (lf 6567779561946705330196) (lf 7852564549) (lf 7852564549)) (node (lf 3522857) (lf 9002956961756329164850) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13221601413) (lf 3375481) (lf 13221601413) (lf 13221601413)) (node (lf 7046832137) (lf 7822230218754297856024) (lf 7046832137) (lf 7046832137)) (node (lf 893003) (lf 108858899685446) (lf 893003) (lf 893003)) (node (lf 111225898279995991998988336) (lf 7231871364596804927524) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 11745239183) (lf 117660831105052) (lf 11745239183) (lf 11745239183)) (node (lf 3288719377) (lf 1080981565829988380) (lf 3288719377) (lf 3288719377)) (node (lf 8929188018558074372242) (lf 828737101985349640) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2039929) (lf 945847186716229670) (lf 2039929) (lf 2039929))) (node (node (lf 3691192343) (lf 963886881576763476) (lf 3691192343) (lf 3691192343)) (node (lf 1499191) (lf 9150666020136072118318) (lf 1499191) (lf 1499191)) (node (lf 745501) (lf 8560036924712169029644) (lf 745501) (lf 745501)) (node (lf 8658067569) (lf 101162317971504) (lf 8658067569) (lf 8658067569))) (node (node (lf 1237135) (lf 8264925050528321617936) (lf 1237135) (lf 1237135)) (node (lf 2097312) (lf 9298167937122211463254) (lf 2097312) (lf 2097312)) (node (lf 15638257863) (lf 7305676346494193844244) (lf 15638257863) (lf 15638257863)) (node (lf 3408183) (lf 9003056044246666379320) (lf 3408183) (lf 3408183)))) (node (node (node (lf 7305658333200028598407) (lf 95668450910254) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8633859947400709554314) (lf 9150548914451132366872) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535523106831) (lf 6567671468958578475016) (lf 44535523106831) (lf 44535523106831)) (node (lf 16443662515) (lf 1044925280483147812) (lf 16443662515) (lf 16443662515))) (node (node (lf 82209907429036952849072136) (lf 1080958476085649452) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 102816485367955) (lf 6715425585324827770924) (lf 102816485367955) (lf 102816485367955)) (node (lf 117112149942421) (lf 7231952413996934955016) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303956185273) (lf 1098969576328626214) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 31337759285257) (lf 1135026965952036954) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279136309) (lf 8264979114614571089974) (lf 66524279136309) (lf 66524279136309)) (node (lf 778319) (lf 801717703512834060) (lf 778319) (lf 778319)) (node (lf 3187075) (lf 936859778536783920) (lf 3187075) (lf 3187075))) (node (node (lf 417827) (lf 9297996761853464100880) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 882780300131205128) (lf 1630279) (lf 1630279)) (node (lf 16175145189) (lf 6789203541226405904404) (lf 16175145189) (lf 16175145189)) (node (lf 3178821) (lf 114356457701436) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1098986069003436100) (lf 1204357)) (node (lf 3691307015) (lf 9150593946049359642640) (lf 3691307015) (lf 3691307015)) (node (lf 1712325) (lf 1098959680724262932) (lf 1712325) (lf 1712325)) (node (lf 8389500973) (lf 1044916484390223892) (lf 8389500973) (lf 8389500973))) (node (node (lf 13624254603) (lf 89620398440472) (lf 13624254603) (lf 13624254603)) (node (lf 33538124849165) (lf 1080959575597105180) (lf 33538124849165) (lf 33538124849165)) (node (lf 53331750412305) (lf 7748299118475156291592) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104664576213) (lf 1044925280483246116) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14161207443) (lf 981891933230809140) (lf 14161207443) (lf 14161207443)) (node (lf 64324987412501) (lf 9298140892434703007788) (lf 64324987412501) (lf 64324987412501)) (node (lf 16711950551) (lf 8560226073697495678984) (lf 16711950551) (lf 16711950551)) (node (lf 8389566525) (lf 1044928579018031146) (lf 8389566525) (lf 8389566525))) (node (node (lf 12550627475) (lf 783705503086903312) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550665754) (lf 9298276008120105762874) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925283) (lf 7674755338759085572108) (lf 1925283) (lf 1925283)) (node (lf 3424537) (lf 7305793456577180106802) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630585349) (lf 3211631) (lf 4630585349) (lf 4630585349)) (node (lf 7046832167) (lf 6641602569237720039448) (lf 7046832167) (lf 7046832167)) (node (lf 1053962173398212802) (lf 1044936275599810616) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943791) (lf 8560226080294565445652) (lf 16040943791) (lf 16040943791))) (node (node (lf 94567463469188) (lf 1135014318682636312) (lf 94567463469188) (lf 94567463469188)) (node (lf 91277957943850287122137102) (lf 1080966172666970140) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 47834460741651) (lf 7231871349203642138632) (lf 47834460741651) (lf 47834460741651)) (node (lf 9298276040562678857908) (lf 9002956954059747770404) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 99516071190675) (lf 963877535123947578) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322573477) (lf 8265069182209072152622) (lf 134702322573477) (lf 134702322573477)) (node (lf 1126021967331868874) (lf 6125057699778824273932) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 115457138689183988937637950) (lf 828760191729549360) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 221207) (lf 7895981161854204739600) (lf 221207) (lf 221207)) (node (lf 68723570810925) (lf 8855401042256591503444) (lf 68723570810925) (lf 68723570810925)) (node (lf 15638241477) (lf 7305649324896429572116) (lf 15638241477) (lf 15638241477)) (node (lf 3326251) (lf 1044936275599523896) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1105927) (lf 3506553) (lf 1105927) (lf 1105927)) (node (lf 32438613270539) (lf 8855256894083166552088) (lf 32438613270539) (lf 32438613270539)) (node (lf 7315529797) (lf 1044949469739343952) (lf 7315529797) (lf 7315529797)) (node (lf 140753663541480) (lf 747687705345048612) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 11745222791) (lf 131952334995484) (lf 11745222791) (lf 11745222791)) (node (lf 7583703085) (lf 1117015860944044060) (lf 7583703085) (lf 7583703085)) (node (lf 7852433491) (lf 1044909887320358920) (lf 7852433491) (lf 7852433491)) (node (lf 113643749955258445950943288) (lf 801731997163995174) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5838921751) (lf 1080980466318344227) (lf 5838921751) (lf 5838921751)) (node (lf 93696104730989123407757334) (lf 7822347327737772490804) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510256157) (lf 765688906493804556) (lf 6510256157) (lf 6510256157)) (node (lf 8657969249) (lf 114354578489392) (lf 8657969249) (lf 8657969249))) (node (node (lf 6509830173) (lf 7822230214356251344912) (lf 6509830173) (lf 6509830173)) (node (lf 581699) (lf 9150593986731289870426) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 8560054943508725055508) (lf 15503777959) (lf 15503777959)) (node (lf 3522871) (lf 936856480001851452) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1140924421) (lf 107212047613968) (lf 1140924421) (lf 1140924421)) (node (lf 26941055131685) (lf 9150593950447406153752) (lf 26941055131685) (lf 26941055131685)) (node (lf 131405666967755) (lf 7305541231908302716936) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846315699) (lf 801730897652367396) (lf 16846315699) (lf 16846315699))) (node (node (lf 88520417976457) (lf 819750800632234030) (lf 88520417976457) (lf 88520417976457)) (node (lf 133603213631667) (lf 9297969755648862617644) (lf 133603213631667) (lf 133603213631667)) (node (lf 16443416725) (lf 828737105475076104) (lf 16443416725) (lf 16443416725)) (node (lf 8389615675) (lf 9002893904764476096550) (lf 8389615675) (lf 8389615675))) (node (node (lf 10330428896601853558792) (lf 1135030262339436640) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3825639449) (lf 8855392018564662329398) (lf 3825639449) (lf 3825639449)) (node (lf 1827023) (lf 7231952416195958210572) (lf 1827023) (lf 1827023)) (node (lf 3293443) (lf 1044949469739221040) (lf 3293443) (lf 3293443))) (node (node (lf 1466531) (lf 9150512881256066826256) (lf 1466531) (lf 1466531)) (node (lf 12027736546106338197510) (lf 1044909887320743944) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925227) (lf 7453286327881157722132) (lf 1925227) (lf 1925227)) (node (lf 3293509) (lf 127550597431356) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 1098989367538319434) (lf 1204359)) (node (lf 127005338427527) (lf 9298275985030361579536) (lf 127005338427527) (lf 127005338427527)) (node (lf 1613961) (lf 891802892548751396) (lf 1613961) (lf 1613961)) (node (lf 7584211047) (lf 7453367392674450538516) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624500363) (lf 783709901133471768) (lf 13624500363) (lf 13624500363)) (node (lf 95119232770189) (lf 954862082686615580) (lf 95119232770189) (lf 95119232770189)) (node (lf 7583965201) (lf 6125057697579801018376) (lf 7583965201) (lf 7583965201)) (node (lf 139104933028053) (lf 7674728330355460833316) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7748434236364146507923) (lf 878304194132918326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 9150666019036560490540) (lf 31339638464533) (lf 31339638464533)) (node (lf 1843413) (lf 9003056017858387312648) (lf 1843413) (lf 1843413)) (node (lf 140754468946164) (lf 882798990016872490) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 14698373275) (lf 963849490866077712) (lf 14698373275) (lf 14698373275)) (node (lf 102816283967642) (lf 8265105228598277226574) (lf 102816283967642) (lf 102816283967642)) (node (lf 8929278100447367282850) (lf 936825695555420172) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359007) (lf 9002893911361545863218) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (node (lf 3825606693) (lf 9150359763266782461976) (lf 3825606693) (lf 3825606693)) (node (lf 8634058124478159274122) (lf 891820484734795844) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974385) (lf 9002956945263654748180) (lf 1974385) (lf 1974385))) (node (node (lf 3154255887) (lf 98966985670684) (lf 3154255887) (lf 3154255887)) (node (lf 131403384971407) (lf 1080977167783411740) (lf 131403384971407) (lf 131403384971407)) (node (lf 102158438020455122562727954) (lf 747672312182259720) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130791) (lf 765703199339659302) (lf 16712130791) (lf 16712130791))) (node (node (lf 117110136283269) (lf 1135009371618508858) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702591025301) (lf 8855392014166615818286) (lf 134702591025301) (lf 134702591025301)) (node (lf 9224371956382669815962) (lf 738667308729532428) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105567) (lf 936846584397054000) (lf 2105567) (lf 2105567))) (node (node (lf 778255) (lf 9150359758868735950864) (lf 778255) (lf 778255)) (node (lf 95509714816837451367415836) (lf 9150593983432754987092) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15369543845) (lf 9002749779680795328532) (lf 15369543845) (lf 15369543845)) (node (lf 3506479) (lf 7748515317645549535288) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4764852231) (lf 3391869) (lf 4764852231) (lf 4764852231)) (node (lf 102816082665643) (lf 9297996766251510611992) (lf 102816082665643) (lf 102816082665643)) (node (lf 7315529741) (lf 115455969452114) (lf 7315529741) (lf 7315529741)) (node (lf 140753663492304) (lf 7674611236765148987428) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 26939175837705) (lf 138551552344092) (lf 26939175837705) (lf 26939175837705)) (node (lf 32439150206995) (lf 1135043453861691420) (lf 32439150206995) (lf 32439150206995)) (node (lf 64327135158293) (lf 7231925392399170682888) (lf 64327135158293) (lf 64327135158293)) (node (lf 13872528070710125199416) (lf 828753594928267302) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12282159251) (lf 981902379597906006) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669479) (lf 8265096207105371308084) (lf 135802102669479) (lf 135802102669479)) (node (lf 1024085) (lf 828739301008605196) (lf 1024085) (lf 1024085)) (node (lf 2105597) (lf 909834881834975280) (lf 2105597) (lf 2105597))) (node (node (lf 10805780625) (lf 7822239221555506102288) (lf 10805780625) (lf 10805780625)) (node (lf 1663171) (lf 9298240000213807661152) (lf 1663171) (lf 1663171)) (node (lf 8121032807) (lf 882786895388868628) (lf 8121032807) (lf 8121032807)) (node (lf 3506491) (lf 1098986069003108412) (lf 3506491) (lf 3506491)))) (node (node (node (lf 84122371432583) (lf 878297594512916496) (lf 84122371432583) (lf 84122371432583)) (node (lf 33538124898341) (lf 9298275989428408090648) (lf 33538124898341) (lf 33538124898341)) (node (lf 131405532717199) (lf 8559919828922833928200) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727597867123) (lf 8560090981101837107236) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 936836693155233932) (lf 927848737299611694) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 8929061901273753084066) (lf 9150404810258172526636) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 12618104422856248672326) (lf 1044909887320457224) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16980598971) (lf 909818391442309158) (lf 16980598971) (lf 16980598971))) (node (node (lf 12416393367) (lf 6346364587667236257808) (lf 12416393367) (lf 12416393367)) (node (lf 12416639157) (lf 9150593966940080570422) (lf 12416639157) (lf 12416639157)) (node (lf 942181) (lf 882782497342455820) (lf 942181) (lf 942181)) (node (lf 3375377) (lf 115455969345584) (lf 3375377) (lf 3375377))) (node (node (lf 6778363941) (lf 8265096187314162008080) (lf 6778363941) (lf 6778363941)) (node (lf 13893165191) (lf 666609717040283660) (lf 13893165191) (lf 13893165191)) (node (lf 7449960491) (lf 9002812830075578630164) (lf 7449960491) (lf 7449960491)) (node (lf 3260743) (lf 891820485607211076) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 155653) (lf 3162451) (lf 8560226106682844512324) (lf 155653)) (node (lf 810742502000967812) (lf 8265105194513416765456) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1630405) (lf 1044912086343999500) (lf 1630405) (lf 1630405)) (node (lf 16846250155) (lf 7674674278363839266836) (lf 16846250155) (lf 16846250155))) (node (node (lf 1138699) (lf 963877532305375248) (lf 1138699) (lf 1138699)) (node (lf 59926403964941) (lf 981879282806915100) (lf 59926403964941) (lf 59926403964941)) (node (lf 8781650092566125265038) (lf 6272559592575707807752) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727329169461) (lf 7674674287159932289060) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5570207763) (lf 1080959579020197934) (lf 5570207763) (lf 5570207763)) (node (lf 31339638579221) (lf 8265069181109560524844) (lf 31339638579221) (lf 31339638579221)) (node (lf 14430134423) (lf 7748515291257270468616) (lf 14430134423) (lf 14430134423)) (node (lf 16846119099) (lf 9003056034351061729318) (lf 16846119099) (lf 16846119099))) (node (node (lf 101715631349897) (lf 7822104113566684741648) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711622837) (lf 8265069188806141919290) (lf 16711622837) (lf 16711622837)) (node (lf 1876163) (lf 76973062193164) (lf 1876163) (lf 1876163)) (node (lf 3178773) (lf 828760191998033970) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597579) (lf 3309923) (lf 1044950569519480914) (lf 1597579)) (node (lf 8486322024707295297670) (lf 954846689523630104) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1908873) (lf 107758515421232) (lf 1908873) (lf 1908873)) (node (lf 7449731119) (lf 9002893894868871446548) (lf 7449731119) (lf 7449731119))) (node (node (lf 3020136461) (lf 954870333587488792) (lf 3020136461) (lf 3020136461)) (node (lf 11611177100) (lf 1135006070465789980) (lf 11611177100) (lf 11611177100)) (node (lf 16175079633) (lf 7674584199774221926408) (lf 16175079633) (lf 16175079633)) (node (lf 139104664330421) (lf 891802893421166628) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 46731190542357) (lf 981891933365026870) (lf 46731190542357) (lf 46731190542357)) (node (lf 64325524299797) (lf 7822239238048180518958) (lf 64325524299797) (lf 64325524299797)) (node (lf 2039961) (lf 666609714691473420) (lf 2039961) (lf 2039961)) (node (lf 1056891) (lf 8560172049193664806954) (lf 1056891) (lf 1056891))) (node (node (lf 1946329101) (lf 1134986279256293392) (lf 1946329101) (lf 1946329101)) (node (lf 33539064504365) (lf 9150593980134220103758) (lf 33539064504365) (lf 33539064504365)) (node (lf 7852630117) (lf 6125057704176870785044) (lf 7852630117) (lf 7852630117)) (node (lf 3260709) (lf 9002947954557074407474) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221568645) (lf 3309941) (lf 13221568645) (lf 13221568645)) (node (lf 7046733833) (lf 7895990173451506008088) (lf 7046733833) (lf 7046733833)) (node (lf 614469) (lf 107759388057668) (lf 614469) (lf 614469)) (node (lf 62129454063665) (lf 6567788577942053109796) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5301985295) (lf 107214866432028) (lf 5301985295) (lf 5301985295)) (node (lf 3288719405) (lf 1117009263874179100) (lf 3288719405) (lf 3288719405)) (node (lf 120410819158163) (lf 765686710691774472) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577781975) (lf 91263492030502) (lf 16577781975) (lf 16577781975))) (node (node (lf 954862087049461892) (lf 1008919579315667022) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9002839869819446395028) (lf 8855446057362144362542) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 745557) (lf 9002749775282748817420) (lf 745557) (lf 745557)) (node (lf 1153058960071049438) (lf 882806686598234160) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 1826977) (lf 7822203192758487072784) (lf 1826977) (lf 1826977)) (node (lf 1507488) (lf 9150566962934502342742) (lf 1507488) (lf 1507488)) (node (lf 7047274535) (lf 765693303735009300) (lf 7047274535) (lf 7047274535)) (node (lf 3326259) (lf 936849884811231288) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13355835527) (lf 3441023) (lf 13355835527) (lf 13355835527)) (node (lf 102816082649227) (lf 9150539907251877609496) (lf 102816082649227) (lf 102816082649227)) (node (lf 1695823) (lf 6051162634893771505672) (lf 1695823) (lf 1695823)) (node (lf 16577896691) (lf 882795691481890852) (lf 16577896691) (lf 16577896691))) (node (node (lf 82209907356971112272592904) (lf 963864889196724268) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 92487031319405306755432466) (lf 8855220876281263800364) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14295916741) (lf 801715507710803976) (lf 14295916741) (lf 14295916741)) (node (lf 136905641238713) (lf 909818389160493094) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7896026202252887867526) (lf 1008926174237950042) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1107986125593821334) (lf 9150593965840568942644) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 794719) (lf 1044912086343614476) (lf 794719) (lf 794719)) (node (lf 2105585) (lf 1098986069003108400) (lf 2105585) (lf 2105585))) (node (node (lf 303139) (lf 7822257235954015617040) (lf 303139) (lf 303139)) (node (lf 15369674949) (lf 74773166424072) (lf 15369674949) (lf 15369674949)) (node (lf 16175145191) (lf 1044916484390125588) (lf 16175145191) (lf 16175145191)) (node (lf 3326269) (lf 111057922768956) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342675) (lf 9002956971651933814852) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 9150566924451595370512) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1908935) (lf 891794096455729172) (lf 1908935) (lf 1908935)) (node (lf 8389533805) (lf 9002839851673342902292) (lf 8389533805) (lf 8389533805))) (node (node (lf 9597722763) (lf 1008913528579162128) (lf 9597722763) (lf 9597722763)) (node (lf 33538393350157) (lf 1135001672419213340) (lf 33538393350157) (lf 33538393350157)) (node (lf 7583965263) (lf 666607515668217864) (lf 7583965263) (lf 7583965263)) (node (lf 112434676557187076642734132) (lf 882795691481989156) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12013707411) (lf 837768497676632116) (lf 12013707411) (lf 12013707411)) (node (lf 64325524299827) (lf 9150539918246993887276) (lf 64325524299827) (lf 64325524299827)) (node (lf 15101255893) (lf 7674755336560062316552) (lf 15101255893) (lf 15101255893)) (node (lf 70926889558125) (lf 882798990016774186) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 3959660571) (lf 9150269686876188377104) (lf 3959660571) (lf 3959660571)) (node (lf 33539064487979) (lf 9298167921729048674362) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892547) (lf 8560172032700990390284) (lf 1892547) (lf 1892547)) (node (lf 3326229) (lf 1044932977064640562) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1089541) (lf 3244397) (lf 1089541) (lf 1089541)) (node (lf 7046750245) (lf 1116976278524887064) (lf 7046750245) (lf 7046750245)) (node (lf 5302214667) (lf 882803389875388466) (lf 5302214667) (lf 5302214667)) (node (lf 16175194319) (lf 909808495837659156) (lf 16175194319) (lf 16175194319))) (node (node (lf 79174300680324) (lf 1080947480969109528) (lf 79174300680324) (lf 79174300680324)) (node (lf 61026049777679) (lf 1116992771199516700) (lf 61026049777679) (lf 61026049777679)) (node (lf 1728595) (lf 747672308155727880) (lf 1728595) (lf 1728595)) (node (lf 9298276040563618382004) (lf 8560226089090658467876) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 83418980840614172431630340) (lf 1135007172595253302) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716973740181) (lf 8264979110216524578862) (lf 101716973740181) (lf 101716973740181)) (node (lf 6107586587) (lf 7674512144379207122956) (lf 6107586587) (lf 6107586587)) (node (lf 1007727) (lf 945849387484594218) (lf 1007727) (lf 1007727))) (node (node (lf 270359) (lf 6862963493724590800912) (lf 270359) (lf 270359)) (node (lf 68723570860077) (lf 9298276019115222040654) (lf 68723570860077) (lf 68723570860077)) (node (lf 7852564517) (lf 6789140490831622602772) (lf 7852564517) (lf 7852564517)) (node (lf 3162411) (lf 1044932977333436466) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074183301) (lf 3424633) (lf 11074183301) (lf 11074183301)) (node (lf 7046897673) (lf 8855247886883911794712) (lf 7046897673) (lf 7046897673)) (node (lf 614413) (lf 1044946171204460618) (lf 614413) (lf 614413)) (node (lf 111225898279995991730552880) (lf 7453232293481722200100) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 13892722831) (lf 119859854393372) (lf 13892722831) (lf 13892722831)) (node (lf 7583703087) (lf 1008926169741606940) (lf 7583703087) (lf 7583703087)) (node (lf 8929206032956583854226) (lf 74770817613832) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 66528440393833) (lf 1044926379994775590) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5838675991) (lf 981901280086278228) (lf 5838675991) (lf 5838675991)) (node (lf 93694038668630720082395158) (lf 9298239972726016966702) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8389353501) (lf 747674511205515276) (lf 8389353501) (lf 8389353501)) (node (lf 8658067553) (lf 1098979471933243440) (lf 8658067553) (lf 8658067553))) (node (node (lf 999887088542466190) (lf 8855220860888101011472) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 17181376672) (lf 9150666042126304673878) (lf 17181376672) (lf 17181376672)) (node (lf 15638257831) (lf 7453250299084138692628) (lf 15638257831) (lf 15638257831)) (node (lf 3424567) (lf 1098979471933669432) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122313) (lf 119859854393379) (lf 1122313) (lf 1122313)) (node (lf 8633913990596238000266) (lf 8265123213309972791320) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 43435743043599) (lf 6789032397843495747592) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880275) (lf 90167201628196) (lf 16577880275) (lf 16577880275))) (node (node (lf 82209907429036952849055752) (lf 1116987276527599660) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 133603213615283) (lf 7822230229749414133804) (lf 133603213615283) (lf 133603213615283)) (node (lf 134704470319253) (lf 7674674271766769500168) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712016057) (lf 7674728331454972461094) (lf 16712016057) (lf 16712016057))) (node (node (lf 84626873552489231146975240) (lf 1080987066810892384) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3825655833) (lf 9150422830154240180278) (lf 3825655833) (lf 3825655833)) (node (lf 1843423) (lf 7231925394598193938444) (lf 1843423) (lf 1843423)) (node (lf 3195139) (lf 111057922768944) (lf 3195139) (lf 3195139))) (node (node (lf 1351843) (lf 7822347307946563190800) (lf 1351843) (lf 1351843)) (node (lf 56630687948871) (lf 891787499385962504) (lf 56630687948871) (lf 56630687948871)) (node (lf 16712016101) (lf 801722101559345172) (lf 16712016101) (lf 16712016101)) (node (lf 3195205) (lf 1098992666072973372) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 8560226109981379395658) (lf 1335429)) (node (lf 6912663591) (lf 9298167898639304491024) (lf 6912663591) (lf 6912663591)) (node (lf 15638077637) (lf 90166329212964) (lf 15638077637) (lf 15638077637)) (node (lf 110016824881924623630630956) (lf 81371108704276) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11476787339) (lf 107212584484888) (lf 11476787339) (lf 11476787339)) (node (lf 59927477723173) (lf 1116988373152940060) (lf 59927477723173) (lf 59927477723173)) (node (lf 62127843434513) (lf 8559955857719852957704) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104664576181) (lf 90167201726500) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12013756563) (lf 1008913530995081268) (lf 12013756563) (lf 12013756563)) (node (lf 33538930286629) (lf 8855446056262632734764) (lf 33538930286629) (lf 33538930286629)) (node (lf 15101255833) (lf 936823496532164616) (lf 15101255833) (lf 15101255833)) (node (lf 8389500989) (lf 93465736511530) (lf 8389500989) (lf 8389500989))) (node (node (lf 14698111123) (lf 810727101253779472) (lf 14698111123) (lf 14698111123)) (node (lf 94905178124558541550600218) (lf 7896161339924160348238) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990851) (lf 909804097791148044) (lf 1990851) (lf 1990851)) (node (lf 3473689) (lf 7674728338052042227762) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 1409392645) (lf 1409392645)) (node (lf 3825524745) (lf 7822194189957278826520) (lf 3825524745) (lf 3825524745)) (node (lf 981897982089117834) (lf 108858027065404) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911055) (lf 936830093601931284) (lf 16040911055) (lf 16040911055))) (node (node (lf 94567664820356) (lf 94568939094044) (lf 94567664820356) (lf 94567664820356)) (node (lf 91277957943849737030778894) (lf 1116994970222805020) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 102158438020456222141603906) (lf 7453232278088559411208) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147479) (lf 1044925280752042020) (lf 8121147479) (lf 8121147479))) (node (node (lf 117110136283283) (lf 981891933633462330) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702322573461) (lf 8855364992568851546158) (lf 134702322573461) (lf 134702322573461)) (node (lf 999919527894007962) (lf 6272631652368769122316) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2105595) (lf 97860561813552) (lf 2105595) (lf 2105595))) (node (node (lf 188431) (lf 8043555114444149587984) (lf 188431) (lf 188431)) (node (lf 68723570810909) (lf 8265123246295321624660) (lf 68723570810909) (lf 68723570810909)) (node (lf 15638241445) (lf 7674584206371291693076) (lf 15638241445) (lf 15638241445)) (node (lf 3359023) (lf 101162318004280) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1006706695) (lf 3539321) (lf 1006706695) (lf 1006706695)) (node (lf 58827831877675) (lf 9150404799263056248856) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436383245) (lf 114356457824336) (lf 5436383245) (lf 5436383245)) (node (lf 132507124957392) (lf 9002758795676143108132) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 13892706439) (lf 131954482479132) (lf 13892706439) (lf 13892706439)) (node (lf 7583703057) (lf 1135030259721961500) (lf 7583703057) (lf 7583703057)) (node (lf 5704933397) (lf 74774038839304) (lf 5704933397) (lf 5704933397)) (node (lf 13872528070710259515448) (lf 7231925408891845099558) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10268893331) (lf 1080980471888609364) (lf 10268893331) (lf 10268893331)) (node (lf 101717107957927) (lf 8265069185507607035956) (lf 101717107957927) (lf 101717107957927)) (node (lf 1024097) (lf 7231889365801174908940) (lf 1024097) (lf 1024097)) (node (lf 17249050873) (lf 127550328635440) (lf 17249050873) (lf 17249050873))) (node (node (lf 2214797329) (lf 8043591143241168617488) (lf 2214797329) (lf 2214797329)) (node (lf 680003) (lf 9298167939321234718810) (lf 680003) (lf 680003)) (node (lf 9076870068535266164902) (lf 801722100888240148) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359035) (lf 945863679390810172) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1677795333) (lf 774708755769425936) (lf 1677795333) (lf 1677795333)) (node (lf 33538393350187) (lf 9298167903037351002136) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912858300559) (lf 7453115184498247565320) (lf 114912858300559) (lf 114912858300559)) (node (lf 16309182643) (lf 7231925407792333471780) (lf 16309182643) (lf 16309182643))) (node (node (lf 114908697043081) (lf 878301994572759086) (lf 114908697043081) (lf 114908697043081)) (node (lf 133602945163411) (lf 7822239236948668891180) (lf 133602945163411) (lf 133602945163411)) (node (lf 134704470204565) (lf 882780298319200264) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980599027) (lf 7674737338654227218470) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330428900450345598984) (lf 1135030264486920288) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8120639541) (lf 8855401025763917086774) (lf 8120639541) (lf 8120639541)) (node (lf 1843297) (lf 7674674273965792755724) (lf 1843297) (lf 1843297)) (node (lf 3326211) (lf 114356457701424) (lf 3326211) (lf 3326211))) (node (node (lf 1351717) (lf 9298086833846011674640) (lf 1351717) (lf 1351717)) (node (lf 12027736550504384708614) (lf 74774039224328) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449976939) (lf 7674647256766074994708) (lf 7449976939) (lf 7449976939)) (node (lf 3342661) (lf 1099005860212703292) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335431) (lf 3490145) (lf 9002956978249003581520) (lf 1335431)) (node (lf 819750800901554310) (lf 774702701744455704) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15637979273) (lf 936838888822538276) (lf 15637979273) (lf 15637979273)) (node (lf 7584211023) (lf 7674728321559367811092) (lf 7584211023) (lf 7584211023))) (node (node (lf 1155085) (lf 783715955561054232) (lf 1155085) (lf 1155085)) (node (lf 95119165653132) (lf 981883680853491740) (lf 95119165653132) (lf 95119165653132)) (node (lf 62128917192721) (lf 738665108900970504) (lf 62128917192721) (lf 62128917192721)) (node (lf 136905641205973) (lf 7748515306650433257508) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1220629) (lf 927848737836482614) (lf 1220629) (lf 1220629)) (node (lf 64325255864357) (lf 9298239971626505338924) (lf 64325255864357) (lf 64325255864357)) (node (lf 2040021) (lf 1098953083654602760) (lf 2040021) (lf 2040021)) (node (lf 140754468946164) (lf 936842186350624810) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 981886983751221386) (lf 981863889643995152) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 137451504287914) (lf 9150548944137946316878) (lf 137451504287914) (lf 137451504287914)) (node (lf 1876069) (lf 9002947933666353479692) (lf 1876069) (lf 1876069)) (node (lf 3440927) (lf 9002902918560800620594) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630814725) (lf 3506545) (lf 4630814725) (lf 4630814725)) (node (lf 3288637449) (lf 9297933715856727310360) (lf 3288637449) (lf 3288637449)) (node (lf 5436432453) (lf 909834883244310596) (lf 5436432453) (lf 5436432453)) (node (lf 62129856946281) (lf 1044916484659019796) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5301739535) (lf 107214463729692) (lf 5301739535) (lf 5301739535)) (node (lf 96218677297294) (lf 963886874261880860) (lf 96218677297294) (lf 96218677297294)) (node (lf 102158438020456222074355730) (lf 765686706665242632) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130775) (lf 765703200144965670) (lf 16712130775) (lf 16712130775))) (node (node (lf 810731505810817156) (lf 1135014320964337722) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702322458773) (lf 9150539919346505515054) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510305365) (lf 7231862344203410636812) (lf 6510305365) (lf 6510305365)) (node (lf 2056439) (lf 1044932977064558640) (lf 2056439) (lf 2056439))) (node (node (lf 86441664369572614215221262) (lf 9297933711458680799248) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11658900734476825231388) (lf 9298167936022699835476) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1099005867796758692) (lf 747678905225494548) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3522863) (lf 8560172056890246201400) (lf 3522863) (lf 3522863)))) (node (node (node (lf 9597689991) (lf 3416479) (lf 9597689991) (lf 9597689991)) (node (lf 96218878664843) (lf 8265069170114444247064) (lf 96218878664843) (lf 96218878664843)) (node (lf 892997) (lf 127550597431391) (lf 892997) (lf 892997)) (node (lf 7852679251) (lf 765702103854563364) (lf 7852679251) (lf 7852679251))) (node (node (lf 44531361882121) (lf 783720904101576748) (lf 44531361882121) (lf 44531361882121)) (node (lf 63225878454323) (lf 6641611587432091074604) (lf 63225878454323) (lf 63225878454323)) (node (lf 7852433477) (lf 7453286321284087955464) (lf 7852433477) (lf 7852433477)) (node (lf 16712130793) (lf 8560118003799113007142) (lf 16712130793) (lf 16712130793))) (node (node (lf 14429642899) (lf 1008923975214694486) (lf 14429642899) (lf 14429642899)) (node (lf 828762948696850582) (lf 8855392017465150701620) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 696349) (lf 76969840869388) (lf 696349) (lf 696349)) (node (lf 17249018097) (lf 936856480001851440) (lf 17249018097) (lf 17249018097))) (node (node (lf 1319065) (lf 8043600150440423374864) (lf 1319065) (lf 1319065)) (node (lf 1728707) (lf 9298276029010826690656) (lf 1728707) (lf 1728707)) (node (lf 8121032805) (lf 891794094777827348) (lf 8121032805) (lf 8121032805)) (node (lf 3178813) (lf 936857579513495612) (lf 3178813) (lf 3178813)))) (node (node (node (lf 9731907719) (lf 810727101253836816) (lf 9731907719) (lf 9731907719)) (node (lf 24741897609229) (lf 783720896249823260) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405532684431) (lf 630578721870413832) (lf 131405532684431) (lf 131405532684431)) (node (lf 66528306159701) (lf 801730900873592868) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 936836693155233928) (lf 954870335063883822) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 8929043885775664726162) (lf 9297978762848117375020) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12618104422856248672278) (lf 74774038937608) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846315739) (lf 8560226090190170095654) (lf 16846315739) (lf 16846315739))) (node (node (lf 101715631349909) (lf 6420151563962208682000) (lf 101715631349909) (lf 101715631349909)) (node (lf 101717107974297) (lf 9298167919530025418806) (lf 101717107974297) (lf 101717107974297)) (node (lf 106994141370981130044981282) (lf 891789696731414540) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440913) (lf 1098993765584617520) (lf 3440913) (lf 3440913))) (node (node (lf 88255274414894044026257412) (lf 8855391997673941401616) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15503909063) (lf 76972189777932) (lf 15503909063) (lf 15503909063)) (node (lf 7181262891) (lf 828743699323617300) (lf 7181262891) (lf 7181262891)) (node (lf 3293511) (lf 7674755369545411149892) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155655) (lf 3195219) (lf 936856481880997956) (lf 155655)) (node (lf 1026919682631049378) (lf 8855401004873196158992) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15637995717) (lf 76973062479884) (lf 15637995717) (lf 15637995717)) (node (lf 15772246187) (lf 7748461254658811691028) (lf 15772246187) (lf 15772246187))) (node (node (lf 2885787659) (lf 981874338628845584) (lf 2885787659) (lf 2885787659)) (node (lf 33538393350181) (lf 1008900880973791260) (lf 33538393350181) (lf 33538393350181)) (node (lf 8781650092016033906830) (lf 666607514862911496) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 112434676557187077582389300) (lf 8560118002699601379364) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 5570453523) (lf 1080971124630487086) (lf 5570453523) (lf 5570453523)) (node (lf 64325255864371) (lf 8855364991469339918380) (lf 64325255864371) (lf 64325255864371)) (node (lf 16577650887) (lf 8560172030501967134728) (lf 16577650887) (lf 16577650887)) (node (lf 2072701) (lf 1098969576329019430) (lf 2072701) (lf 2072701))) (node (node (lf 12416393353) (lf 8043465042451602014224) (lf 12416393353) (lf 12416393353)) (node (lf 16711622809) (lf 8855392020763685584954) (lf 16711622809) (lf 16711622809)) (node (lf 1876131) (lf 1098955282677465100) (lf 1876131) (lf 1876131)) (node (lf 3195157) (lf 9002839868166017318962) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335443) (lf 3342691) (lf 9003056058540317540434) (lf 1335443)) (node (lf 3288653861) (lf 981868287690506264) (lf 3288653861) (lf 3288653861)) (node (lf 1044949476048404616) (lf 115455096930352) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 110620845065368920025317422) (lf 7748524305053594992660) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 95117487743115) (lf 981891931351760920) (lf 95117487743115) (lf 95117487743115)) (node (lf 1433647) (lf 954863182198259740) (lf 1433647) (lf 1433647)) (node (lf 15101206673) (lf 8560027915313891016712) (lf 15101206673) (lf 15101206673)) (node (lf 134705544077493) (lf 9002902910864219226148) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 46732801155093) (lf 1008913531129298998) (lf 46732801155093) (lf 46732801155093)) (node (lf 64324987297813) (lf 8264961095818015064110) (lf 64324987297813) (lf 64324987297813)) (node (lf 1117015867253227672) (lf 7231790286609372577804) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 1056887) (lf 882798992701292586) (lf 1056887) (lf 1056887))) (node (node (lf 4093878293) (lf 6420241635954756255760) (lf 4093878293) (lf 4093878293)) (node (lf 33539064504349) (lf 9298167932724164952142) (lf 33539064504349) (lf 33539064504349)) (node (lf 7315693637) (lf 6272631656766815633428) (lf 7315693637) (lf 7315693637)) (node (lf 3309861) (lf 8560235103986494619698) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000375941) (lf 3342709) (lf 10000375941) (lf 10000375941)) (node (lf 3825606665) (lf 8264925054926368129048) (lf 3825606665) (lf 3825606665)) (node (lf 7315480645) (lf 936857580520210502) (lf 7315480645) (lf 7315480645)) (node (lf 111225898279995991999184976) (lf 6789149506826970382372) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 9731956875) (lf 113262784528412) (lf 9731956875) (lf 9731956875)) (node (lf 26941189365777) (lf 1135023662652096540) (lf 26941189365777) (lf 26941189365777)) (node (lf 133605361377491) (lf 9002776794681489833992) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781943) (lf 882796790993518630) (lf 16577781943) (lf 16577781943))) (node (node (lf 954862087250813060) (lf 1135020368882270286) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1098977826827436180) (lf 9150593962542034059310) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6107602973) (lf 747674507178983436) (lf 6107602973) (lf 6107602973)) (node (lf 2105473) (lf 936849882931986480) (lf 2105473) (lf 2105473))) (node (node (lf 1269911) (lf 7895990169053459496976) (lf 1269911) (lf 1269911)) (node (lf 2097336) (lf 8855446079352376918102) (lf 2097336) (lf 2097336)) (node (lf 16040927463) (lf 6567806583544469602324) (lf 16040927463) (lf 16040927463)) (node (lf 3391797) (lf 9002956965054864048184) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208417415) (lf 3506559) (lf 11208417415) (lf 11208417415)) (node (lf 6862972516324592599178) (lf 8265105198911463276568) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535523139655) (lf 6272523563778688778248) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846332147) (lf 891802890870849572) (lf 16846332147) (lf 16846332147))) (node (node (lf 82209907429028706310520840) (lf 1008900885470511148) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 102816619602099) (lf 9150368781461153497132) (lf 102816619602099) (lf 102816619602099)) (node (lf 16443416787) (lf 9002812823478508863496) (lf 16443416787) (lf 16443416787)) (node (lf 16712114361) (lf 936839987327369254) (lf 16712114361) (lf 16712114361))) (node (node (lf 1253401) (lf 1008926176385433690) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 9298167918430513791028) (lf 1515577) (lf 1515577)) (node (lf 778331) (lf 76973062094860) (lf 778331) (lf 778331)) (node (lf 2105569) (lf 936857579513495600) (lf 2105569) (lf 2105569))) (node (node (lf 319523) (lf 8043618164838932889616) (lf 319523) (lf 319523)) (node (lf 14295801989) (lf 828737104602660872) (lf 14295801989) (lf 14295801989)) (node (lf 16712016103) (lf 81371108605972) (lf 16712016103) (lf 16712016103)) (node (lf 3350935) (lf 1098989367538040892) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 1044942872938086468) (lf 1106053)) (node (lf 1368103) (lf 9298140877041540218896) (lf 1368103) (lf 1368103)) (node (lf 1630345) (lf 936830092729516052) (lf 1630345) (lf 1630345)) (node (lf 68727060930605) (lf 882786895388966932) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10403029131) (lf 1080943082922598416) (lf 10403029131) (lf 10403029131)) (node (lf 59927477755949) (lf 954858784151683100) (lf 59927477755949) (lf 59927477755949)) (node (lf 5436465169) (lf 7231790284410349322248) (lf 5436465169) (lf 5436465169)) (node (lf 139104933028083) (lf 909817289648865316) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161191059) (lf 878304193998700596) (lf 14161191059) (lf 14161191059)) (node (lf 29140480991253) (lf 8855401020266358947884) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761493) (lf 909801898767892488) (lf 1761493) (lf 1761493)) (node (lf 8389566573) (lf 909820588183650346) (lf 8389566573) (lf 8389566573))) (node (node (lf 6107144219) (lf 9297843639466133225488) (lf 6107144219) (lf 6107144219)) (node (lf 67624059232299) (lf 9150666026733141884986) (lf 67624059232299) (lf 67624059232299)) (node (lf 1892515) (lf 882782500026875916) (lf 1892515) (lf 1892515)) (node (lf 3375385) (lf 97863783120946) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1409359877) (lf 3260781) (lf 1409359877) (lf 1409359877)) (node (lf 3825606695) (lf 1134990677302804504) (lf 3825606695) (lf 3825606695)) (node (lf 58829174300683) (lf 891813887665029176) (lf 58829174300683) (lf 58829174300683)) (node (lf 16175194287) (lf 9002920916466635718676) (lf 16175194287) (lf 16175194287))) (node (node (lf 774698310208405636) (lf 1080947480969371672) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 91276186993368266130636814) (lf 1135007169977434140) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 50033618231379) (lf 6789149491433807593480) (lf 50033618231379) (lf 50033618231379)) (node (lf 9150688575524852891828) (lf 936838889694953508) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 83418980840616371454885892) (lf 1135014320695902262) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 134702591025331) (lf 8855274920576303972398) (lf 134702591025331) (lf 134702591025331)) (node (lf 138003407855819) (lf 8559955859918876213260) (lf 138003407855819) (lf 138003407855819)) (node (lf 974959) (lf 1044928579286925354) (lf 974959) (lf 974959))) (node (node (lf 270351) (lf 7600833256674315042832) (lf 270351) (lf 270351)) (node (lf 68723570860061) (lf 8043744303011894837332) (lf 68723570860061) (lf 68723570860061)) (node (lf 6778560549) (lf 738671706776043540) (lf 6778560549) (lf 6778560549)) (node (lf 3244331) (lf 9003056040948131495986) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221666949) (lf 3449251) (lf 13221666949) (lf 13221666949)) (node (lf 10920940896786848202788) (lf 7896026202248525037592) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 7315480589) (lf 111057922941002) (lf 7315480589) (lf 7315480589)) (node (lf 111225898279994892218925104) (lf 7674593222366639472676) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 11745222795) (lf 123156241842204) (lf 11745222795) (lf 11745222795)) (node (lf 62125695688721) (lf 1135026961187029020) (lf 62125695688721) (lf 62125695688721)) (node (lf 1744981) (lf 882780298319101960) (lf 1744981) (lf 1744981)) (node (lf 66528306077753) (lf 91266713255974) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3691175955) (lf 1008922875703066708) (lf 3691175955) (lf 3691175955)) (node (lf 93696104730989123407855654) (lf 7822239241346715402292) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 794709) (lf 9002758782482003574796) (lf 794709) (lf 794709)) (node (lf 8658034801) (lf 107756703416368) (lf 8658034801) (lf 8658034801))) (node (node (lf 2214830105) (lf 9150368766067990708240) (lf 2214830105) (lf 2214830105)) (node (lf 1597507) (lf 9298239994716249522262) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 7674611227969055965204) (lf 16040911015) (lf 16040911015)) (node (lf 3473719) (lf 891820483057057852) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1140924423) (lf 123158389325859) (lf 1140924423) (lf 1140924423)) (node (lf 8633913991695749628042) (lf 9298140881439586730008) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 61028197523471) (lf 630578718649188360) (lf 61028197523471) (lf 61028197523471)) (node (lf 16577880243) (lf 1098968476816900132) (lf 16577880243) (lf 16577880243))) (node (node (lf 79724190736521) (lf 1135001675037114412) (lf 79724190736521) (lf 79724190736521)) (node (lf 133602810945683) (lf 8264952087519248678956) (lf 133602810945683) (lf 133602810945683)) (node (lf 16443416773) (lf 7748461248061741924360) (lf 16443416773) (lf 16443416773)) (node (lf 9445854497302812360888) (lf 8560172046994641551398) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10330320810210796666888) (lf 1080987068958376032) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 8120639543) (lf 9297996782744185028662) (lf 8120639543) (lf 8120639543)) (node (lf 1827035) (lf 801717706734059532) (lf 1827035) (lf 1827035)) (node (lf 3219847) (lf 1098989367538040880) (lf 3219847) (lf 3219847))) (node (node (lf 1368227) (lf 8265069165716397735952) (lf 1368227) (lf 1368227)) (node (lf 12027736550504854511682) (lf 936823495659749384) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16712081641) (lf 7231925398996240449556) (lf 16712081641) (lf 16712081641)) (node (lf 3227973) (lf 115455969345596) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597573) (lf 3408225) (lf 936859780415881290) (lf 1597573)) (node (lf 100617059360903) (lf 9150666003643397701648) (lf 100617059360903) (lf 100617059360903)) (node (lf 14027366537) (lf 828752497765449764) (lf 14027366537) (lf 14027366537)) (node (lf 1957999) (lf 1098959680723976212) (lf 1957999) (lf 1957999))) (node (node (lf 11476885643) (lf 774708756306296856) (lf 11476885643) (lf 11476885643)) (node (lf 59926403915789) (lf 1135002771930857500) (lf 59926403915789) (lf 59926403915789)) (node (lf 7584096337) (lf 666607518889443336) (lf 7584096337) (lf 7584096337)) (node (lf 134706483601589) (lf 1098968476816998436) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14161240211) (lf 1135006073083625524) (lf 14161240211) (lf 14161240211)) (node (lf 33538930286613) (lf 9150593961442522431532) (lf 33538930286613) (lf 33538930286613)) (node (lf 2040023) (lf 9002956938666584981512) (lf 2040023) (lf 2040023)) (node (lf 114852675792889672658419772) (lf 7231925411090868355114) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12550627467) (lf 927820693310242832) (lf 12550627467) (lf 12550627467)) (node (lf 102816351084699) (lf 8265096221399022469198) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990819) (lf 9002920912068589207564) (lf 1990819) (lf 1990819)) (node (lf 3490073) (lf 8560172053591711318066) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630618117) (lf 3375473) (lf 4630618117) (lf 4630618117)) (node (lf 7046897703) (lf 8264916047727113371672) (lf 7046897703) (lf 7046897703)) (node (lf 1053955576127045770) (lf 114355585286204) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040911023) (lf 9002947938064399990804) (lf 16040911023) (lf 16040911023))) (node (node (lf 1171471) (lf 95668450738204) (lf 1171471) (lf 1171471)) (node (lf 96218744414351) (lf 1135009369000722460) (lf 96218744414351) (lf 96218744414351)) (node (lf 102157552558725185994768402) (lf 7674593206973476683784) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147447) (lf 9003056033251550101540) (lf 8121147447) (lf 8121147447))) (node (node (lf 99516071190661) (lf 1008913531397734458) (lf 99516071190661) (lf 99516071190661)) (node (lf 101716973625493) (lf 7896161322331974303790) (lf 101716973625493) (lf 101716973625493)) (node (lf 1126021967331868826) (lf 738667307924226060) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2105591) (lf 882803388063301680) (lf 2105591) (lf 2105591))) (node (node (lf 778263) (lf 8264916043329066860560) (lf 778263) (lf 778263)) (node (lf 68723570745373) (lf 8855419056655101018196) (lf 68723570745373) (lf 68723570745373)) (node (lf 16443547845) (lf 7748371182666264117268) (lf 16443547845) (lf 16443547845)) (node (lf 3440943) (lf 1098979471933276216) (lf 3440943) (lf 3440943)))) (node (node (node (lf 2617319431) (lf 3187075) (lf 2617319431) (lf 2617319431)) (node (lf 90068884478223274941366282) (lf 9297978751853001097240) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 893009) (lf 1098992666073096272) (lf 893009) (lf 893009)) (node (lf 140753663541456) (lf 765702099828031524) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 13892968591) (lf 136350381572124) (lf 13892968591) (lf 13892968591)) (node (lf 1466419) (lf 1117024657037197340) (lf 1466419) (lf 1466419)) (node (lf 64327135158341) (lf 1098953083654111240) (lf 64327135158341) (lf 64327135158341)) (node (lf 13872496543863466164280) (lf 801732000385220646) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10268893319) (lf 1117009268907638868) (lf 10268893319) (lf 10268893319)) (node (lf 101717107957911) (lf 8855364995867386429492) (lf 101717107957911) (lf 101717107957911)) (node (lf 794653) (lf 765688909715030028) (lf 794653) (lf 794653)) (node (lf 17249050865) (lf 7248248880) (lf 17249050865) (lf 17249050865))) (node (node (lf 6509830169) (lf 8264952072126085890064) (lf 6509830169) (lf 6509830169)) (node (lf 1614019) (lf 9150666044325327929434) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 828743699055116308) (lf 1908841) (lf 1908841)) (node (lf 3391803) (lf 1044942872669356092) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1677860873) (lf 878296495001272336) (lf 1677860873) (lf 1677860873)) (node (lf 26941055131661) (lf 9150666008041444212760) (lf 26941055131661) (lf 26941055131661)) (node (lf 131405532717255) (lf 7674476113383164837896) (lf 131405532717255) (lf 131405532717255)) (node (lf 9224480056519836713138) (lf 7305712384087305895972) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114909770817677) (lf 837765199141748782) (lf 114909770817677) (lf 114909770817677)) (node (lf 133603213598867) (lf 8264961094718503436332) (lf 133603213598867) (lf 133603213598867)) (node (lf 1098995421161226388) (lf 909801896486076424) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16980599019) (lf 7674755353052736733222) (lf 16980599019) (lf 16980599019))) (node (node (lf 10330428900450345582600) (lf 1135043458626453624) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 66524279119897) (lf 8265123229802647207990) (lf 66524279119897) (lf 66524279119897)) (node (lf 12987084341976450596896) (lf 8560117989505461846028) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3211529) (lf 1098992666072973360) (lf 3211529) (lf 3211529))) (node (node (lf 3557138469) (lf 7896161305839299887120) (lf 3557138469) (lf 3557138469)) (node (lf 14430101703) (lf 1098953083654234120) (lf 14430101703) (lf 14430101703)) (node (lf 7315742795) (lf 7748434233061047418900) (lf 7315742795) (lf 7315742795)) (node (lf 3162439) (lf 134148204101692) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 1044949470007853136) (lf 1597575)) (node (lf 1035927981531652258) (lf 783709901133414424) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1908945) (lf 1044925280483532836) (lf 1908945) (lf 1908945)) (node (lf 7584210991) (lf 7748515297854340235284) (lf 7584210991) (lf 7584210991))) (node (node (lf 24740957921293) (lf 878301993096364056) (lf 24740957921293) (lf 24740957921293)) (node (lf 11611226276) (lf 1008905279020367900) (lf 11611226276) (lf 11611226276)) (node (lf 12396716473473078771728) (lf 6789140484234552836104) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 136905641074869) (lf 8560172045895129923620) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 15944596496403) (lf 954870335600754742) (lf 15944596496403) (lf 15944596496403)) (node (lf 64325255864341) (lf 9298276000423524368428) (lf 64325255864341) (lf 64325255864341)) (node (lf 1745049) (lf 6272559594774731063308) (lf 1745049) (lf 1745049)) (node (lf 17181942010) (lf 1044928579018129450) (lf 17181942010) (lf 17181942010))) (node (node (lf 33537051025429) (lf 1008885487810871312) (lf 33537051025429) (lf 33537051025429)) (node (lf 137451504287898) (lf 9298122896727891165262) (lf 137451504287898) (lf 137451504287898)) (node (lf 7315726437) (lf 8560235083095773691916) (lf 7315726437) (lf 7315726437)) (node (lf 3490079) (lf 7748569357542543196210) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9463472261) (lf 3539313) (lf 9463472261) (lf 9463472261)) (node (lf 7046832165) (lf 6715398552731947221016) (lf 7046832165) (lf 7046832165)) (node (lf 663627) (lf 936856481008582724) (lf 663627) (lf 663627)) (node (lf 62129722695761) (lf 9003056024455457079316) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3154239499) (lf 100066497314844) (lf 3154239499) (lf 3154239499)) (node (lf 130853629149350) (lf 981901273039798300) (lf 130853629149350) (lf 130853629149350)) (node (lf 120410953392339) (lf 765686707470549000) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712130743) (lf 765703203366191142) (lf 16712130743) (lf 16712130743))) (node (node (lf 954846693886673028) (lf 954876383787122766) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 828761849185206420) (lf 9298113871936450363438) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 794715) (lf 7674584201973245181964) (lf 794715) (lf 794715)) (node (lf 2056431) (lf 97863783039024) (lf 2056431) (lf 2056431))) (node (node (lf 1319067) (lf 6641611572038928285712) (lf 1319067) (lf 1319067)) (node (lf 516155) (lf 9150666041026793046100) (lf 516155) (lf 516155)) (node (lf 1892455) (lf 747678906030800916) (lf 1892455) (lf 1892455)) (node (lf 3162419) (lf 882806689282687032) (lf 3162419) (lf 3162419)))) (node (node (node (lf 10134560903) (lf 3359103) (lf 10134560903) (lf 10134560903)) (node (lf 129204361732267) (lf 8855364980474223640600) (lf 129204361732267) (lf 129204361732267)) (node (lf 565261) (lf 1099005860212703327) (lf 565261) (lf 565261)) (node (lf 7852679219) (lf 801730896981262372) (lf 7852679219) (lf 7852679219))) (node (node (lf 44533509398541) (lf 810742501865848876) (lf 44533509398541) (lf 44533509398541)) (node (lf 32439284424723) (lf 6715398563727063498796) (lf 32439284424723) (lf 32439284424723)) (node (lf 5704818709) (lf 7674647250169005228040) (lf 5704818709) (lf 5704818709)) (node (lf 136905775456441) (lf 828753598149492774) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12282159239) (lf 1008923977362178134) (lf 12282159239) (lf 12282159239)) (node (lf 1107986675685277862) (lf 9298113875234985246772) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 8389304349) (lf 882782497342357516) (lf 8389304349) (lf 8389304349)) (node (lf 17249018081) (lf 945863679390810160) (lf 17249018081) (lf 17249018081))) (node (node (lf 1319057) (lf 8264961079325340647440) (lf 1319057) (lf 1319057)) (node (lf 1613893) (lf 9298276037806919712880) (lf 1613893) (lf 1613893)) (node (lf 8121098345) (lf 909808493555744788) (lf 8121098345) (lf 8121098345)) (node (lf 3244349) (lf 108858899480636) (lf 3244349) (lf 3244349)))) (node (node (node (lf 84122371432581) (lf 878301992559493136) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926403964965) (lf 810742494416699420) (lf 59926403964965) (lf 59926403964965)) (node (lf 8781650092566125297862) (lf 9002641686692668473352) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727597867093) (lf 9002812838871671652388) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 936836693155217544) (lf 963865988708352046) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 8929061900174174208146) (lf 8855274919476792344620) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12618104422856248573974) (lf 1098953083654209544) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846315707) (lf 936839989206581286) (lf 16846315707) (lf 16846315707))) (node (node (lf 101715094446217) (lf 6641512492847125954576) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416639129) (lf 9150666024534118629430) (lf 12416639129) (lf 12416639129)) (node (lf 1892581) (lf 909804095509331980) (lf 1892581) (lf 1892581)) (node (lf 3457297) (lf 127550597431344) (lf 3457297) (lf 3457297))) (node (node (lf 99517413499013) (lf 9150539902853831098384) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023109831) (lf 882782499154460684) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943819) (lf 7231952420594004721684) (lf 16040943819) (lf 16040943819)) (node (lf 3342663) (lf 8560199085085080240196) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p25286 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x420a830c1f320c1051e0f68146a1030f6c847504b8ade42022b9c04d2095082e0f6820a840b07b4102420783da081a243c573090d099e0f8826684d707c4135426983e209a2889c3db206114ce2b7853287d30f5c1f4443b87b610ea21ac3db086910ce1ed8432890315cc240447f8ae611fa242c5730909088e0f78222843f07bc10f422583de0892136c1f104d90be60f982f885fb07cc17e421d83de0872285c5710a150c060f9830085f707cc17d42ff83e60bfa137c1f104dd10061ec8400886f0f6c21b443987b610e2266c3dd099914ee2b7853a8a6f15bc29b45358ade14d229cc56f0a7115e62b68578a1e30f6488950d983e243622ccc59921e116b62dc85aca18707b4861465b83de196a27ac04f09e944ee08182e3215604ba89cc0fd00c6088289bc171226b20643c9c84f0f253a0e74184e31d1544ce10e82230b9e0b02898c03b07c544be097912da17a0f8a895c5b10be244a62c586aa8f9b213c3e651278c5e194a892c1db01f9448e03b8ccca243087410f800f0afe082a88fc689223b0f8c88dc7f31089446608190f8a22f07741e551158f162112889c0690ba61002888c0d3019e00aa1f1c3d107c5443e2c6801f0441132e1ee84caa21b07b402190e50afe02d2885c1ed0b9a427c0078222a017138c26d900aa213076c0c451078df60e722bbc5650aed441631586290b35440e0ac835ca2032064426c84f109943f687e81a70352318a87fc5cd0be143f664681a518dd365e22384611b2d42ee2dd90baa1f71efc3f550f987a200ec09690bd07c5132e33a84caa1ef1d5c38d4ff19c2e3fc426c8fda9efb3d946f484d91ef9132e08c84caa1eb299403b89fea1e70f6c303859aa1e3163400f8222a1df06fc0e381888f67010c030808284af17e4043857d04ae209c3f387b2a1db01441f450eb802e007c04150e98ba24392873c01b0105439603082228ba317442e7874485c707ac17150e3851e0a6469b50e18df60e7a1e4c75b0791437e1ee84ca8ef3204c3bc50dd83de173410f47f783ba0f223dac7f70f69436e05d82b2a1b3181c04d826ca1ab435486b8d5304f2361286bd02f04ea355a86acd511aba0a0c6b3503f851a40fa869c2bf21a318dc319859aa19b07a40438258a197432c86684451b1d433e2d183e2a19b112c865cd9508ba3622864d0c9199603746ad50c981be038463650c7809a04f2862ccbb19aa08cc68c4ec79d8e08e47b0408b83d2022c12c47f390261fca861c5bb00a2082a860c5b90d551e2e409878aa17f0124102420d8092083285ec7f50f1b1f9c3c650bb80a202d285cc45d08be31f2359c5d30d6541ce3b39072a16f1d6c38f50b58ece42ce0f183caa163032c07d50af8eb60f2a856c1df079516b60f6833d0b5942ae3df87848dbf1b7c3758744a153097412f84388f7f215c3df50a78c22183458c50a583da0cdc2d6c04d041516a685285ad0b52404a852cea10b4a3a8a851c23d0462392a850ce6504563b1a1a8c3c106a1427e2da80b480cb0f6403280d708010bd6015815b05ea0d8284ec5b521370a6c84cc0490169425e43087b4a12b36a41158dbc8f3321743cc46f78dee1bd42cd509383be424606580fc841339a4764822b19a102d60f68208816302c400880b4844307bc110508f812610da359c1ef0d653dae7ba84471ed542263b083810799364e6c9900721123ff26c9cd930892111c6cd4d93a02e11846c9508d84563aba686cd031a2a111c686508b87b2077c07e8065019a100207fc1df01fd422622784471b15421e30f82cd0c99421630f82110565120e2b980d70905420e0498438a1031bf42618536a0ff41fc803845f1b3541fe22e84631b15207640f881ca0fb077c07e507b8ec21bd4347871aa0f30f04108861f056606d41a95077808e413401547038e0618a43a250758ade1c143a2507383c60f32838c0cb03be03e2837c31309c6040c097477790b21dda836c62f0cad41ae191829503f941a640788610f1d419e3b587eaa0cb1c3c270868a815f03d4057482d909220b23b8c77110861a2a831c6c902c60d82830c6730e0a0bfa82fc4db020a04ba82ec5ad064e07f23c4c8350f11416e0a686b520b305d436c90578f2e207c42950558c5a195a829c62f058541461e0814b0d6e0d4c36c87c910c2212a0a3c5b5040d05060a3801302811ba604880aa8dbb1b743748744a09f0f6c827465b8b9a0d6403382228cab195439c865aa09f181c04d8436a09b042c08481cca09707b419b8204890718e424147238ae618e424347218e421cd4391503d83e60cd481e50498ae6120a3fec8130ff91fde43088368ed71dac3fb44f587ae13d23d6c8570f5920263b888089053170c1f9476f8ede20a23fcc76f0ff113d62db84f507d1411e3e087af90921eba822c1ed04191dfe40d816190761dfa0aec15d02c200aa0adc15f02b600aa0abc56f019a032401584c50a6e14d4301843682ab055c0aa802a8d6701a411146ad8d66160c3565043a082354414b8f14a0830a2c14482731aad395e69b8e6d050a395a81fc29104ee3c8281ec10d0cd60bf281dc4611fa140de81b8319062a39ba81cce6306223cd281bce6106463d3281ad0350c8618fc7aa50359eae19147f95033a0663cfc3228faca067190c31f8f3ca063012c1f4502f85320a3c1418d50a05b0a0c14782951cad) (q (ReplayFast.packedGroup 6 0x456c8278113032a14ea8f8c5cd23e148367bf8d19047a3ad2905c1df078948261208e6aa40f16bc1f15205870a1d841e652038ab22b5a900d201049208ec75a52019cda090c7bf51ffa3fe4804743823d1e91480612582451cc147fe6658cf1047e327a410c55510412abe40c881b109a20e455786d8a3fb156455551fb849633f2557c72f0c8d20868fd8aae8fa715dc8f587d3104147ee0ef874707952abe0ef80cb23ea083c55791f986f60f128fbc15b00560ba41b051f5858647ce39c83ca975b0bac1cf4aaf8196077c1e58739058647cc849806d0d66473c1e283670ec245f48c38bad155e122c24b8baa975b2e0c5ef8bad029612348b551f383be0f2c3b0918709122abc2ab8ada955f075c2bb88190f9a47ac2ab8aaea3e3088c00780b2a0ef02440f89076a3df024405951e790ae2df2853d1e7214e2c528f6c37123b947ae1b8814b0d6e0d4a8f4d1e9052e0a4473551e99aca0a2c6a051e7a14e184c5ed4b138bbe215a542ca851626150c5464a858a821564542513f8bbe44fa8f2c1630a15478e2a08a2ea3c3075c0ba51df8d6a1b528eec14b23a5045e2c4826c8227045c08981cca3b705348e951d98c22183458f4acf8aaa155c29f8acea3af15542ab8a2e958f15542ab854f158d47568388421211d474e3a8916b83ae45aa8e0d1c117b9474658b81df076e45f45ec860f1ead2ea60078019016527ce4f98bd9142e124c5d449f393e6127424a8ba493e7284c24889f2a39f18e406b8484a39b398c6ae827d1e1546c60a991b0a397472c5098497142d472e24c849b17b11dfe0ec877f01d5472601f80aaa36b18e48da51c7859e192a8e2c7970fa1470e2aa91c18ac22b4a830c2ff20c219d429b51bf85b20e4a8dec7d30e6546ee1618217071146e61ee83db0a6946de16c8f34a36b035c16151b3836a03aa8d8c6b906a1120e24190d9226546be00d813c8f2346940ba41ab8f2206aa8d6c195039946ae39a8739235314e48d3c1c9209146963c9879aa347060c0a051a1839214e23d8c78b0f6144ce06b9132a33f1d9c2bc405f80be020a8cec1c901f9466e06380fa9ed73dac7ae51998b72081a8cbc0b70ee946564088818a32701dc07551918b721aba8b2d16507c545d67ba82951cd145568aa825b079606fc0e19174a31f070c1e5518d901e20542bb518b8eca42b28c4c11d02e145be0c683af22dd461e0ef90aea30b05d48b3d16701d544d62bb913502ed460e39b873d0e3d46062248f628d831b043a2517f8dfe0e7c337c66f0e8945f63b283caa2f701348224b658e720b0a551d0b51546155c5b251798eb6445a8aac25b0e6a1ce41d081c922a945de40d883902c2205484b82d50176187c843883b047203aa8bad15522e71cfc1d05171831a45be3798394a2db1d9432c516b8aee44d40ba5169857a0b0c319826ca2cf1e4c3be51658f521fd23bfc77f0aed458e84b877aa2c3072c0c4515f82b60d8a8aec7050a75456e05480a70055456602380aca2af032407e515584b60b028a9c0cd01f945461fc859aa29f01841104411882203f28a6c5cd04411ca60a681748c9f0fdc24046498c9e1ca4324514b81960b028a4c0430415451e00c826ca28b024c059514388a6357a3ccc04321451e463cc8790a28344f42bb513f8c3a193289ec81d107944ce31c82c0a23f189415950f389c6321a874c0eb0f061932871c8090fe1436e30e8646a1af08e473550cf8fe61e7a854c04d214716d410550a180ee027c076405f80ba017c0e650858ee61e7a41fc1bd104d1e0e3c1883ea0f302ac837c019010541962d5911ea0bb02f4075505380860812828c2c320a618dc2f8486989ae376a433c1190cea0bfa0abc0c702ad095e0f4825690cb07bc899486383de43a2430c2cd20f1217e14690d690bb428c850485b8b4a419242cc2cd2109215e1b89050909f00cc8674849852a438a41dc3c321b520a63b28656903f0f6c854481387a620a23f4c03920b91f9e01d906e84b307a412c43ef87a60fba1fac3d307e90d4e1e0835285670f0c15942af87860aba1a7c3c1069d0d361e0834c856b0f0c15a42b187860ac20fec1e503f90b960f582e489730f5425c43f187a60fc21f9c3d307e512d61ea84b4897b0f5425e44b787aa12da3cec7e90f391f4e3f487d28f7b1fa43de47ab8fd21eaa3c1c7e90f0506f640f81bc8f03207c3c04797903e1e5a006c7e700191f963f387e48f531f9c3d447c58fce1f123b9c8130ee5202e409880a907320ec41c47b990761ee2408c84f1021210e42e885a8faf21743eb47c790ba1f1a411c86110451dd64308774901f2184407480190c220023eac8610fa91f2643087c8906b20d442147e1906a1f823efc8490fbd189e42c86268afb215c2be476990ae1da2402c85710091cce43487329067218c399482790ce1cca412c8650e65208e42f87328c4f20cc313457d904615f23d0c8270af91e7e412857c837b1e7c0de479d8f4206f23cdc79d03791dd63cd81bc801b1dd400647738ee600323b6c76d00191da63b4800ca0d707942d2906a87230efc1c84393877e0e4a1cac3bf072913ee2b484fa89fb15a427e44ff8ad213fa238c56b08e112ee1ea84baa1cb07bc872503187ae40c2876c3d721d942fe0f890f2a1630e0c3fb420d83da08322fec1ed217d022e2fe808aa11f077c858508387b6) (ReplayFast.packedGroup 6 0x4ac639f9253073a0e7c135819b0c724ac296ac2b90442006413552d38e7e0e741cf82b9012e09aa968c35510c54b3e15c8268a59b0f2c96282d503be4b2e4c889ad075e26f2964c3cb258f06fc1cf52c59512208458e4185830a020a948c5830afe0d5492d801b060146ee8dd828f04ea3caa8ddcfeb04f23c720abc1c902ad0f561ea9290a26b075c89a40d381a646ea850c1d12141095e142825685eb165417a505f89aa417a3dac61f0f694afe16592bea587168c898526d806a49b2912c3c32449433614190cca24307b4890485987862162939c75110ad213e31692728fd30f4442741e583ca1fa2960c36f0d6e2182858c75b21613bd62e185c51de94afe1628874a57b39546d284e31c9545160259144a57747fc11d8249194d4ae6335832f0d5d0d4635b8350a56f024404682c0a56b008400980f701594ace3a0873f0cee4412958c5ff08754826123824d24113e767ce830f064e3e927cece37062237d26f8cdf106220c3c7144df19be20c9c7ce52afa55e3ebc1938df8a55f0c441878e3ea55b19bc17f52ab88ba112c7e84ac5945a049c56252a9968e02ec50952a78c62166a325c60f0e96192a238c0bd092a187423851ad812209b22b7c56f235949d63b09274a54b1d448ef52a38cbe0b8a8c6c75103ae463440f52a1865e0bf294fc2d501d54a762dc8339040d4a6e2dc83390415490e2dc83392485417e192905ea53304340a252978b6e40c2910c03b2441417e0d3871320bd4a5601d83e30fd61efc08182e323d643e2949c5b906664522914c09104d507a60f4859f24514a4608386630f414a3e3418bc0a51b008409e528b86aa0872876c5bb21d917862f087eca5131e3c0ba5287892602f43bf5285821a0bfa3b7c52b248d17863b785e0a50719ac086833505fd49462d79250a50319ac921505f8cba445482f527fa2021b6293ec37920b51dc63b887f0a4f716ac87c52798cd60bfa061c49714bd030606080c30ed1478e42686d8a22b44543454a6fa3c649e4536855914dd49e62a1854d14e91cee89e864c838b1cec0e283caa18f0434863524d8cbe040c1f187eb0fea1fc43df878d249949de382819b074149d60ee8387079949ce2508484a4e3440436a51e3944e478c51450aba1560b92937c5cd24b5202e40587c29013202425a526d864a068c82f526b8df214ca934c58b0445499e13592658b120882931c607087149861258e6ea4bf036c6f0525d8b8601641f9525b86aa088a92cc6fb0e35495e1aa82fca4ab1a8c38d52538132026c1d051e58d924792928c03d03f9493e01080b2a49b20d4925c2e50fce0ebc34548239046212c36c524983ce084c10a9084a48f041c33184baa48b4894413400980120b92921c6e70d5d20be41a882e8f430b943e287a0a4831efc3ee523f8b021644354523d8ed21e1291dc013004202b290cc38d24311ff63fe879e8ff71dc43fd52398f9a1e6a91bc14d23be48d682b81708f6b0b3c8cf87b5107544662719118a4671644355523180360892917c09104dd16fe2c485bf210211941f9522d88ca204a915c607013609ba914c5f90af9489e86f801307d1202640487faa44b15ac06281bc8edb1fe43b65223803202b21f7c5c307dd488627183e2a43f19a4354521d823219d4180521b8b6640c290cc003000a096482382e48d1304b488a8688a42f19ac17d50cd871a17e486652158b621aba907c5c300b20fd225cc663020e12e28fac10f02850ace2db84ef008902fe05f82b2a3e7004c1054045808a0fa28f3c65f0d11474602191c78b72082a8e0c0610439467e30f91c6a2e30efc37988228ce707c40f782be8cdf19cc337434f8d6e0b641b5834ea2a3070c82450db8862454280cc7370e82194a5c5c6b5029a13fa5c4c1dd07892e1635a814d0ea2075c0b8878f0f261e5c407881910a613fc2bb86d907d612242eb842696d7066c38285369627031c064802a80ff01fc03d802a95a7078c8cf4aa98d8e0d9252cc6b902a60d4a410c3b7075e2bfa2ccc1df019616648f982c0903f053435a84fc8b33077c9029187019609448fa820f231620842cc881f22aa42d41e583c50e8e0e0c1bd8a5917b22f6c5688b8914e22aa45bc4a5994b218345ee4a598c1a2962554c3af22e247ac3e687d894b3479c53a481f8b3220848c59187216a429a2ccd187231620842cc90b515a215845ed45999042077c90280cb23aa47d40f8918723a242d41e583c50e6a1cec1bd85990d66296403090e5241e456c83b85cd103e470408985df204a3fcc71e90190a56069c5664a59a30e475441091d122aa42d40ef83cb0e8e0f141c180cb23ea0dec14d9205041e424c8f88a5915520ebc53a91e717b929662448a5916d62e2c8f585df09461f3c5c2883921b52aa65548a2916262b4a8f8ce9519fa08f47ab51d183be47441c183c4a3a342d490b882103be48148f88b1705a6474456951f1a3aa077c04880cb23ea485490b874b24160dec8f88821041e177c7bf82d310ae2bda90bc1df078a485441081df240a032c8fa820f230e0dec85a83cb17ba1d1c8f3c5df23cd48564109187242a42d453a521583be47e490a8821216a28a290ac82103be481406591d5012247d48f890b514e628dc2ef82d3076e3d52909c2d70cf20d1a908c55914f1208690583831042461c8eb520f83e2032c07a8061239e))) (q (q (ReplayFast.packedGroup 6 0x44de3a486810da920fe35b814b107d43163a881d70aed144e2898b0e9fcf0b544db4fe385aa26c24d3c2cd05aa269a518c2cd14613f860a5916a9f9f0d641114f299f9e190c7944fcf9d6a19147574f298c823ab278dc0c11081108e3a884229daf1cfc39c8ed69e0f0b544bd4f0581220af2779d1370aed3b9e2bb8127226d3b9616a89ba9daf1a0438c8b1c9d1b413409e4dc3839603e26bfc1df07992c0606d8d7890430b542ef89ba830b092c86240af8e7202bc5808185078d108e93f8576830b1cfc39c81850b6216e4749828f08460f2c0ee81bf1512208458e86a10d462c2c0a08af1025236e2410c821076a0e7c1978af09a9f049c5404d3d88e6413a211c185084616c42dc8e93051e1ce469e86a10d46461c1e581dd016205046a08db903461a6616a8990884716e42d88e930e0e190c756828f0e720f2c0df81df016235042118421194d108e749873f01b64b2c11883a11cfa39420c2c73f0e721c6c0c284230d31352635b86d89a8b11742258e9888470a3c39c8423163a1c4475b83cb03ba077c51c89b900ee10946554423851e1cfc39c86431a7a1c4475b8eb1079606fc0ef80b10846351465580db259608c41d08e7d1ca91a660c286991d2534f68568bfc8d3316cc34c486389262c1a34cc5810d31061639f87390e360612101d1010aed06162da85bb0b020614148828f04f2360c7eb8f1f0bfa46b419592b1088e3f8a0c2c5b50e7e1ce41e581bf03be061496692e5073e0cac102804304061c445fe8b1c84073c141188d1a830b1ce41e581df038606fc0ee85730b6a160439f87431c2634f45448a391372048c03b82cb15e233ec572820306560dec4318185073e451c15e4d3d8e720f2c0ef860d17fb0b544de4b01815e2ff458088ea97fb16c42dc8eb496031cfc39c871b015e2c042c08bfd04ea34f496a8e5d012239f41358e5305a64b8c13a8e5d25aa02442cc91c9046232a269ec275051a16042da8da11e5e4b748d64bfd8e7e1ce438d80af16022ff475a8b011a7a35247294647903620e43234d49846210946544d3d8e7e1ce473e83cb037e0e849664bfd8e7e1ce438d85b50e7e1ce45fe8f0304623464021820506560f2c96392cc97fb1ce49704b019fe616d474a48eb8e720f1a057c739015e0f1a366cd7f088e35ea34cce8d08c2111c2298d3b1d1e4bbc7484617889236122ced23d025d102e0df81c901f1095e809901b0892368a057c0af0b3a1904119824b04ae0a3c13c8e491cfa396212bc5810afe185c34c85b704ae114c220845b1c96328c74c92e91a79095e2db85810d9a1a8c57888eb15fe102c2c185810e7e39f412b48eb874e2a22366d2d7258a102e7258e4f088e102c72646998e7e1d0c39c871b163a4b143888e5519564b4496946178b0215fc7248ca1229e18e430b85b71d1a11842238d3b21023a3a30bc5d7083616f22cec0af1d2a1cfc39c82330496394c73e8e5d04ea1a62205c73f08e6494c21b425787424b4c0c99256815f1cfc39c85bb0b721c6c057864504ae08cc125845308160a3c58e92c50e224b94779440b8b0215fc229845b088233d47708d7b25d23f4212bc0af0c8a1cfc39c85b90e3616ec2c08b010466092c12b828d04ea4b8c19592c925da09d42c0857f1cfa217c6628f27229e10f431c90811e51095e39f87390b721c6c2b985bb0b024b149728ef11e0e370c21e83251df62bc419592b0815f1cfc39c85b90e3616ec76b8641015e0a3c58e92c504661c449728ef308c24b746a740af9dae1cfc39c85b90e36095c14882790466092c2058ee71962352475e8043012202ba205ce7d2376435465f92d90bf9095e32085bb0b022c74119824b04ae3b84773844708c23b949778d4884af23ac2b985b91cfa4b949488aff077e1bcc12b820515e2010c67f8c8d0626336212bc5b90b7616742bf86171fa63f6c78d8f8919ea197c205914f25b23f3c1538d7b0b86095a30bc5b90b02167430b844708c23f847f3870d25e234945fe86cd1ad54bc696c92ef19ed4b6639f87430e724b627f3cd871fce4bbe23990809fc316042bf8cf91b023f84974d14f0c72420276bc73f0e7216e438d85811dae2c04146827505a608cc12592e306564b2497492ed9a9a46b475f52e984ea1cfc3a187391cfa46ec42f92d919893b5e39f87390b721c6c2b985bb0b022c041198ed7258a4b947788f071b864b741928d4d15e2112419592b11df53b5e2dc8b01049608cc2b985bb0bae177c9748f071b8643141928043040a0cac76b8ef125d700ec271865f20c94ba639f87390b721c6c970d2e525994b7e0a6916a960315cc2dc85bb0b3a15fc7ec8ff71c2a00ec27183e30fd61efc96f46cd8626197c271803b20ca1b348de92948d334b8458086990e354b2639f873925914b9e32f810305c94b962c185810e7e39f496983a106aa0cac08a82fca5bf15cc70a873f0e861ce4119824b25be3ba2971d2e307660edc55052e396d20ec456c52d7a58a2c7496b92d2a5ab4b54147828d1a854b5669d82911d2939f62c0857f25a92c062c0857f195201848a7925b05724b4c73e8e5d071a2bfc2ef8b00a5c316042bf87391952018492d92d325994b7e67e80610086218c92d820506963e3c18192a382064a8a96ec73f0e7217f419592c8a5b706fc1e552d990c603d41be87b2a5af0cbc57883b51511) (ReplayFast.packedGroup 6 0x4be25a7cb4f25ed4a3e169930c9c9f0b4c9474a598422296265bccb7047a393a099c1330311145685a8514a5ff052c35b931ea48349041dd52fba13202d402180fe82bf0d841af815f04412a0e2878a828a2b05b428a52bb839603f253ec14d2349145628a93130a2a29f2957c4090a154a9e023813ca4a707bc0f9835ea3c7180491451dba20218da7f3c1670aea149a2e3c5c70be13c1e31a92a69dcf0bb41cf46179fca185c7ec4d4f802e00940594bfd824e1a0c98f4b0f808e04fa51ac73f0e721c6a44cc1f307ba19d42cd4877912e22642cd47278d6a05340eb857722d6206412591e28db7075c98e9309103105de09381768daf049c2ef874f02ef1a0c0bb468f9a9e28cc51a81291439145639c90ad0c5e145434785231fcd1a3e39c81dd079a0e0c1bf83670c5e49d431c92af0d1e147c795468f9dca1d4436b89b915e21a3c57c46d78aa61a62347c1d924a5145685a85148c6f1b6c39386d68a2b145428e85150c5e1a3c7f345158c5e18dc05785150be21ce4410c6ed078d1a3e3178f070c72075c9578ee5263a2064426875106f2143c8ed82d5104226cc319c6b50db1145628a862f1e0e3f9c7958b0f0a2e2ff431c862f255e18cc31b80af05aa21dc4d988750b3605343478ee6961f18bc79586391fce4abc7838ee517fa0de40eb931d103221343a8873f0e72208436d86790e3514563178f071fce3cac31c92af0e72145428b92bb13722c3c58e8077029a4c0c98b52bb8c7218bc957873905aa26cc0a692bb1dcf1d4c0eb87390e824c1437792ff06ce3b9a95dc6e7078d14563178f071fce3cac0eb8639255e3b943a8931d103221341bc851517fb154c544451597fa208428a51db93722c3c03b91daa55f4bec16a92ae9e0f3c1c51c4fe79fce2c52772cee516353f8e95d824723fd3cae7f18b0a9cb73cac72d5329812a09aa993c53b038e142a795c28b1e554c963428aa29e573cac1398eaea1e3143c8785323847e089c65c53178e9a45aa77ed3231d5a089c77e5139a29e44e2057c0af23164c5a991c23f0466393a990c24b046208f472850418b7616e480947cba0821f2a4d7c9af091626da98fd2350da94c763a88576a63742d451b531982c60d9242bc21110ad4c5e05785eb0caa129498b862f05a20b144e5855713254c5e057862f0bd61954252931314fb155c53e5315847a36e2989c9b705962b8a53ec991059629f2966c08125994c46168898a94630b4c5184f0785a63c1a987cf0522d14c361688a18a6174c349858aa0a61b048c0928b5ca617049c5614d4fa616353c53f530b82460494576530982961e4c426817504963522983c07723d94c1639c8741070a1bba981c367078d4c0624e92aea5ff0b544d452fd87021bba97dc86313714be654482d113414bd650882d116294abe24889ae969f0b4c77241ab831a06aa54cca99024a2d3a6f8d2af1be24bd475b4f9d9f3a3ac46da83131cf14bde1688a16a5eb0c4c1938e7aa5e7052c3a791ed23c219143cb88531a914bc6653831119c54bbe0b38123158941a683481748c8f12440eb8646a5db052c1b88ed71a914ba608e84f6a5cb0b9c87052e39d3e08f468352d9a5b2092c11f8ca4a5c3071c1b252dd82960d4296ccead047a344a3e9c75103ae1f4a96bc7530aed37c69578db89b6737c46d941ab839e06ac0b841ad835a1e3a969d04d02c94b4635b83710db1191e3a986470aed4b3606684a3224946968d28170a59304540e652558d6e052c82c4ed7a0ae05d273ec19b032613326a6c17520ae1b524d6c16306c5145633f86da8a270b644d644238e7e1ce438f41ad8f920d4a057c739215a02ba0d0c1ad192905b639c90ac81cb1cfc39c9254815f02bc058822701ca0a2c82082891cfa3532072c739078e4b244dc89a70c722c1c11e8227047e08ec54492cd258a039458a816d24ea0dfc58d8af903421adc36b884b0f92296428a8b0e82db26e44d38639160e039458a8a39024605b458d81a108461c9c0b990570dad108e0bb81a18cf23b5a0b6c12303a20e0457c814b02da1e3c3e48a590a2503960e880bd0ad6124c0728a3924ea0dfc58d842315f1039609180e515f20e0458d8751226903960e883c1029605b43c787950eea05840d080e4a59b0e0c1c2837b14722c6c57c9273259742d458a52c9934e18e439c83c705a60b54113823f0e724b2c9669117047a08ec85a82d30d320b544db92c90aa61a744d852cd8d320b4c16a873f0e7242d438d89b70ab22ff2965c383070a0dec7838ee5135649cc85a89b6835b0c3c67141778db6214c3cb817382ee06b40b952c98d320b4c16a8f071dca26a44db89af02461d3c2489134a58b2bc416889d895cb1a040918e168d330b4c34c49a79d42269c4dc82cb15c9019687880650579451e5ab89d909262d8a753c249045e394269acd351cef33c41198cae9a6b092c1188edc8f9734d43e54db39d4e36cc1898e769d430b4c8a34d3f9d5e0a4469f44238d6e108a6a2cd451d56111475052b180d208827e7cc9b0466329a6a1c0671f9d1f2e72e82771a851f1e3e387ca9e0b033c782528f85a227f269ac29104f234d2938c9f10916284272dceaf04f2396a5bac14d02962dd2929c6b70d0649c42bb523d8d024a3a8a3c2d1058a2732719d1471c6546ee71084dd1c7d451e32286431c7938ce71a86411c65)) (q (ReplayFast.packedGroup 6 0x213441c86d10e5e19324c3c1d9093a15da443c21106a5215e339802b222201841614823844e08ec76e418982b206223fbcf5d09be378237aceb3202117a64d482d515e106ee37c888711121cfc39a81bb141a17a437c81bb141a272450582cd0de91f3e20684848deb1be437d89e70dea1cd44ce83c7070a0e044ea89dd05f60e9c8db47b98e7e1cd432941bb8df2222444381bb0e7e1cd4329850d8bca17ac37b41bb8fee1be44e486fb13ce0efc378873d1416187c0dd89870a1a27543e78a090aca208c2ef87b90d6a1adc50189dd06f6058c4d6906322ca4cf2411c6a50e411f3e3a7907306f627742ef88568a1b1be43fb8a0b0e9e06ec4c3850d1392187c37d89e7077e1bc42ef87b90d6a280c3e7851114111f3e37c87f7141606ec4c381d70df61bc44e4861f0e9e279c1df850d0bbe1ee435a8a030f9e18dc429881d092e4b5a3e7c6830a1e27e23dcc74f104514362b28569036e06c43988a0914062ff428689f883771d3c37c89c90c3e1bec4f383bf0de242c44ea936306fe277410886b7069e1f3c3e687b9104a06ec42c536383ba0f223fbc6f90e6a0d9c1bc87f7130d4d4e917829ea64740d47a945e98bd2194a990c73f0e6a195a2f4c5e90bc61bda098c75d0cb104ae098800502554b760d281a91bb12eb604d922b175a00aa967cbd117b6153456847cb89c6327a13ec7cb04f9023e199808ea18f0cc486352b186e24b72928c601259d26b636489aca2cb174c95847a183d61e826cad35325ad364e7a58f4508c2356a6c4cd931b2a114c22d84411b11410e821911da23a114c22d8d72a23b35d42308fb8a0873f147df84551af107860f085789caf109432a427f88a210fc7ad427d9cae09fc821827d1acd10ce2ff84329b2b36542218455200136566c7843d1b2908b677e822ca11b39a464f8f5ca04f177c5dd4f7d8e7e1d0428581c70a6d3d7e2a5855717693ace81384d91c7d36de6db8eb31b7536de26b84e31b6d1a362d5803b09c6447434648699ebe21a47be4fcf88b2117c7ae44af895e37a426e8dda895f138426f8f64845b39a47b9822d1d9110a621484af1c55390e2e7821e994f329c7214ec389ca0fa2665cccb1e9208e47614fc78b6a171a13fce5704fe410a77fd20d1ca333541228e6c9c0f3bfc8468d1499e3077c1e44b0396162c242488b02994f4c849918fce993f49442d7803d22c917166ff8e0d09ae381a1eac10509b243e20f3c1e70b8a0f5264dc34906aa0d1a114ce510452329c64d8237193d08a66788243045232e2678cfc719e139469b1824d046a09047285363a6c6391c11c8e86a6c709141158edca6bf343421e84531a1d3bee21e8efaa1af173c1104fc7845a32ba7e0c4e926553eee7dd84e309b23f1a7ddcfc109b63eea670c65d0cbe3382682cd05191e324c26b8c989a0b341427184d91a2d341668584db1a093ace26c8eb29c87390c669935f1939390e9b190d71c854d8e122822b1d994d86669824319393d7e7be84db09c63d7a927c013249d4d7e122822d19594d7632e868a9d3b3a746d884db1d454d6e7ba827f1e214d66318908315894d5e15c8154a59307cc96450658076138c832533d8a1619d633a933c807300e46474d9b8b4e16a21eac38d07a934fe69f828b1b360a2469f53559cd20a5c6b1502da6aa40b478a827b1cd90a1678582851ead40be140902f1e294d567858f5704fe398a9a9c7530e75378e00a8023016521a64348de2a6a30d4c9a582b089f71ad427d474384b60a7a239c1950a71080e3a8820325490e4e2ff8473086502563a1860104de4ccc04a81cc83670d440d98392a197432c226846308be40029a7cd7501b633b214ec1f103da0a728efc1bf07993b5e0a68ed723bd4d361fb850aa6971ee43e7534981220a7a9a3c3b517194d162478ba2a6871914321902aa6830c8471b5137909644da98ec1d926394c2620491e4a5934b2401540e58e7e4c240729104a4ff1d4493f533fa4764a9a99ec11909994c0e1739303073d4cee14f83cb012206fc9894a99802a008c05649f193e22a6299cc64524e5488e0079222a66f06a44d253278e7e1d0499342b5818a0ad299ac3a105fd4b263a1811125913ef67e48d7708c23ef2999c09726214cc67d283091d614cbe7488f8b06223fb2996c4e70a6d4cae087813e869b052c1a653179fd619047f444498892388a562c0cd090129965328ac4a6271cfc1cf93118c0209ba6e1c1c11b854c361858f86a5df3edc6fe83131f092996977812914c94c2634a90f6a577070495d530585460e7c13750c18bfe10da047c66b21810236047808d03991c9e39c91170e4d0556300826a82670554099802a87c30f84842519d837e4672981c1c706c14bfe2ff9080a5f3004413552f7804204fa91ac123039e1d2434092fe8e4f42d428a82c50e4d40fe352871c8e4f1c9c81f92350a2a0b448c389caa07f48d439385570a2a461c81f52358e7242b43938515207e145491a92f58ac22d2291ac55905a2274281fc2d11325393e35a814d154f48d436c47278e7242b497b87270c5e42d497a49f18246049c55348eba07e4352393c739215a23ac317851525ee4c4428a86390c5e0d9c97b89f1169e4be4727850f0e4d27c616889f08e4f1d441688a0709161c9a97cc55325f14bde1698514a4ff4c7435a927ea58b0b4c96246998d32) (ReplayFast.packedGroup 6 0x1212284c1e108860f242b385690aca12245e1895f12ba2ec42848bcb0d261be43508f07235210c42cd8b9f0aca15a40f0844317620f242848bcb0ace2f0c37c81c9265914260f085650ad2158456444798dfa166c218853883c314442218baf0912078422184790ad2146c4fb4479891215e40df91b90886070c1e485630ad2126c28d8949176618b43b184790cca436c82444439732110c2b485650c6a2b242b485650a1118d622185670aca15a45e186f90e3d14ee0cd8705073d14262af8bca8887110c28485110ace159428b8bd28a1315942b3853b088614441fb80cd1412146426783c90cf21cc42b381b1036e1cac2b28a6d0c6a2ddc1b885088c6b19e48f2867520c60d9c284c0771a9911f633c85b70b62109c28c806d0eb229b223cc5b10ca1110e288847d091214ec263847908fe10c41ed86c50d7a1b242b183c90cca033426785650a3214242cd888b1152233c9b98a99088514261e486790e6206c40db872b0aca12242db85b10ca2109c8e5806d0a12126c4ef8635131114265bc863514e111e639e850908f1131e0e5856309121d141fb850b0a5e11fa23ec7410a76072c23e850b079219a41ee847b019a14443168565098e2f1a3acc3791a9914ee3ac85110a7612242b283f70902213c242884b12da126c8c3888a90970f6c1e4884b08ee19a478388618b6e4daa425c6f9038e141429b47598a76133c1e484890a2e0fdc242936b0b6e1aa43348f7c8c9f161c2cb86a88c6b0dc46a6453b8912193c3ac84cf079219e43988567036206dc395856509120f6c28885190a2e0fdc29d896517a629b424286751e0e16dc2d8842700da4dd46a643ff8c6a0ffc2424759879219e439885670e56159424486690a77144428c851707ee29b45e991cf109e47945a18bd116ee0dc436a884b212e1f2443044c7879216dc6264195832a00aa23cc1c908f214ea221c12501422fea1e4c56b0ace15a42b284890eb2110c1e48bc31742131c280847f09021c0639c918e898f12243ac84430ad6159c2b283c9174215a45e18be508fe12043a0849f8396142a1e4c75926da317c24483c9093e4de423f84810e7e072429d449f87921d64244870108fe12243ac83c90e022b141ee8443093e15943168a05098e2f1e783896d0936222a502c5690aca28145e347018e024db462f840d080a13746214a058ad215942448ac5093628125e4c6f90a752e7623f84810e7e4682553c5330a6a1cfc8d343c98e02110c62f856b0ad215945cd83c9174e19fc28b8ba494cf066c8ae43c988861c043ac936d0aca15ac55c86f90ad22e6c29c81bf0a3215a42b2856b173629740928517174a2a9c1b383c88e03110c3ac849f0912299c2b585670aca143c5cb894f176a25441fb8701264e131c7834a6788861d649b6849f18be15ac2b385690aca12244af8bc3173625745d88a670e7e3c1c26193790a7607242404a678ad215942218bb10a3a2f2428f8a670ad62e6c3ac936d091241240e18b9c8887146c3ac8443189b10fc2288c3c88871d649b6849f20621064602844318991c0623f90490a020ffc0e4853b0dfb1bf4380859a8eb34db482c904b20b21d649b6849f08b230142879112a0b3114422b841918891d665cc87590aca15a45d8855d1591412e2288c428eb31d642b385650ad22e645e1843112ba0f6c9b6849f0912147c28e8a6717922e740df81c320963c1c2cd8b9f87f212125cec3790ad21594244905900da454c03b8a0497331224569475998be15ac2b385690aca2e645cd937d173a4d9c5ca867f173e1d6437c871ca6fb15a42b2856b0a422e6a553c731036206dc3958aa6a6f703342425379880a103c2068bf318863164871c0330b56438a9bbc0990871416639881b1036e1cac82c44778e8211dc285537586ce0dc48318b76a6e70054013813ea5ef004497b536d88ae4db29b7c04b26d3024c0564baf8ace15a42b29369175d306e1228c1aa6db4db424f8c5f26ea4dcc40387f907de4dba9bac4cf09c20fa40278c10a6e7127c62f936518b613941f4804b26e31164603536d88a2311260acbeb049630925f2c56b0ace15a42b28bc307ee2e82401c5110801127e9b585bb26da4dc424f8803048a3052401d36b26da16ec9b8849f08362f9224fc63f0ad6159420d823f17c60384401849ea6e316ec610841b048a2fd29b7c4051895200e401876b07de101460d536da6d616cc22b8c5ca6d7114422b8c44a6d3146c5e153678ad615a42b2851b1735438e26b83e321c64d962b385690cba12d299ec09300550fbe2b5856907dd31862b38569020a12da1f8c05907e1317e22b8c609857317c1258c2a85c7198c17153258eb60f1a983c0510b7641128cad2d7232a13fa93ec7110b4a1852931d1490afe453a5aac49d092a2d528dbd22b2091447e1088d49049e1eac42a50a1893a4c1a76ec1d500ee49f273ac09b24c51d8e3b1862d0af2070c2424db19b620c9c1888dee9b6336c41898e7492af19bc17d4911922225644bb8683123124465fe89570d022442759ce23088a38b25fec67f264928368278a0b086d19b6338866d0e89282e06782c08ccf173411146658cce19943a240c5818a447a501c625042220ea4fcc7611afd279e026820493bb08446de49878ea6261a168c2d121411d563aa871893ab0fdc8e749c98e9e12744c388191036)))) (q (q (ReplayFast.packedGroup 6 0x12440b6868103ae479410188ca88db077c1e585990b2a16143b086ab216a4554487846d12ea25c457288aa921f0ed41d3893c88db16642ca85850d560f5c1ee855912ee13dc23648a1917a24642ac891488db24442ca85850d5645541ec83dd08da24f449888a10e9204a41bb81cf246e243c8f2893288db1654014915505fe11b448f904b1165247e0918dfb05b2247c2af892e88db06341df85950052455417f80d70b0a005c1ec83db07ba47941058db322260ddc0e781231c5e304c4a5894712c611b453e494b8246073c1bb87490abe48dc4a551139166157c4a7416d918a236c0d988c082b316542cc80291a9e455417f80cb003e16340ac822302da0b0a49cd01f1272236a6a7cd4f23a9440e8c38fba95472a8c53650e98ec20f1a86dc1d500ee4a7a773c74f017a125430e82d50bbe43a20acc1dd06fe05647738360a11342d44554fa18ec23e82842c3672649412e0d9889e9f77009400b80ad1f7524e68258974921f246c4508939121e48d449e50699182479446550598e6a0f2a825c54312d541261c290728a5731e42958c74a06b1d3c2ef8edca0670f6c1ee926aa05f1d6c96d90e0a03f407c2a6855912cd407e46885411199096e12d82a2a03b076407581611036261a06bc63907b20f6c06b8486895312a42f7842695a718b423f44a5894a2b4a7ddc3d707b6432a7d5c3d907ba052c0a68faa8e47035c3914fab923e47944a54fa187020f1a7bec3810d7e0d840e090888bc715fc2c585e30a0d3cce1bd89489d4f1acc8da452f8a5e0c8c536452f8a5e36ec1868daa8a5f0c2c1928e7e899b1d1429784cc9b633a4c1198e48899b19b42664d4b86fe440a699ce3709b240725e2cbc71b112afe29f85570a9e2afa411c8231d4e2f125e8cd33044e2f42699cd4b047e34ca328cdb10ca13be60a5837123c12f2e5e583ca9dcb0b544e94b4f969e3b92773c737079929369858a2b02522932754c7350ced3a8e8198fa090c726e44318b149d33114c2208e989a9b35348074e53a36a43047294e9f8b0248ca743c1c30e720b02729d04f057d393681a93169c971d6c92c4e4784d6099c302839e9b730ce48e8469d8d3a368434e8db91b3135362298d4c9b731a742298d8c9b3b3674119823f1ca5367675a82271e0535362208ffe98bf0e0c5c44c4d9b720c2c73d480b90160b925f2cbe51c9608cc74f4be5847e089c7774bd397a608fc1138ef897a73aa41198e4c97a308cc6a04bcb83860b0a5e3c0cd018e10da5e2c8231c8e08cc7434823847e208a5dad34905492ec614d9228833f0a9c8b24101833e04040974009871a002412c4a5f8926297a5d7c14d20d22e2a5d2c49b233d2e86896812a90bf435442f902e9093212414392d49093212473682931acd2e7e364931897373d041878de88ca319447514b9989464dea0c4c1dd03112026404920e96ef16e405a4b4388724994564ce75226610d2553c08721092a8e1888323064e37b2536ca6d061e0c847c84a6d9c2e0c246fd46c1829648e495845718ae21b02530ca730ab228b2502c66f06011a2634490b514e51a262ab8a2c872306341c845b78cba041434441af8b6e0fa2076cf091e660e347a140e781ce06bc076479d8782052c3ce40c3818629c42468a5c8187122c06149f78ec226b61c283c692db02c46344965858e02ec074495d846a08e436c494f944a42d42ab8a6092931d941e348a98dfe3b9a445c6fb216d21861898e6e909f1d84856484ba12e1f2496047678ec20f2a3b1c57f0b161ac20d9c3a903651d7e16a82110176187c41d916301d51d661bd89ac8e770b3c30f87318ea6261c24e873a8b8b3eec2e246a98d52368c6c884531b391cae1b9837915451b8633a91e48d7b116422b8d8e85c7041c17146a98d52115423090228d53404c22d90088d3b1a7422a8461203d1a76807845b20091a4696981cc8c9f193c1a0465183ea36c47cd830f1c4918d62d385a30b5640aa309d1d91636184c5ef45638b1216042f845098b1e161c2f84507a20a194a263c3df08a241fa25fd2dd1a42069c6ae44bb809a427a24fc497160911f608284db08f7197425d447788ee37ec26b8df688ef138c26c8faa83670dac16c86b70de606cc89b44438eca194a0d9c7c90faa06ca218c1c107990f2609381d702e1078634e86910b3506c66358c7f062231920ccc48915a615942b581e1157206c41e44195833206520dbc03f267906c62b485650ad62e6c33c8731036206dc395850f0a2e14645cb8ba514ba04941bc931e83c30f240f084ef26d50ffe1ff852683c34dac0f08431091246ac1e485b72226115c9b8443188ee1b2c22181e107921cc42b381b1036e1cac2b48565091210c45e183f70a1e11f43ad86a888ef078423b85670ad215945e1875f178911de28881e10792159c2b286e117a5110e0f087670aca110c2b3848903c21cdc39c83c90cd215a41ff8bc28887078424487350e720f24334853703921214202936a88631d9c0f043ff87ee127c24241e18ace07842b283ff0a12110c2878bb487ff142424483ff154e14045ce43ff8a120ffc0e4847b098e1cf4281853687ff142424483ff0e7e0fdc24243ff8ac60f24284847709120ffc21883db097e21842cd44bf83c2110c2b284bf129d11de3348537038e11dc33244bf8a12158c24484bf0a6e071c23b87450a0e) (q (ReplayFast.packedGroup 6 0x229468286e719d633bc26c8c8a82a7007c3a9835122d644d40938faa803f078c1a8802508da13e400f81531255007e8c580250bde007c2c6822310fe0d440128585002e056443d9275042243ac23d8cae82a711ac237852102a513e606c84f908de43aa27cc46d003e078c2c6822306a2009429686610bde15b427c8e768cc314b401285250a4211ac236835102a725844b788b10d72054c8f081590f1e241c3e488868adb009429285210a3a11ac1a883d707b217bc2138489094215b446c895f1156054c0ea91848adb0d440ec81590ada23ec48888a30176459c8f0456d82b2076482e877b212e280c2a788fc8a5b0094292852108d611b40f1835107ae0f64495852d1242249c44f85ef029a07648f084270f2a1224250816120ba2472296c2cb11e913e601286ed0b0a005c23dcca7070a082a236c0250a4a01b4012851d0a4211ec23689550a9e25ba23dc0250a42147423d44a9913e01dc43f447b88f601dc446854f110511ee452854f1155078e012838103c508a601286bf0b0a163400b910f02be08a4199820a88df1494012446d804a0f5c1ec84a888d7145c0124469a2c620ea1a8c36703c5095e35f836283c743a401241b98e9e177c36c41918a9e15144b34121a41602b2012c025032223242ad8120833b095c6cb9003089e3642090c1910242236a0c8c121004a15842ae8958831f4aac7f284451fb1048681990b50241062e24c81d9263a028c40d816112c904860128121129a153c4b341218a7e00942a28950823f0f5c1ec8e2909ae3862012c02511f2009448c40d783ae3bca012c50f004902de2d192c30b86433a012c51b016e009423490330a7e256a05bc0251235016e0ee917c804b147c23480250a3622ac81988a70a862252012c46920660f5c1ee814d12261a9401288cd039e016c3c784f7023a242a02dc4692066009446681cf122605343cb85690f92203c02d80b71286035c48083c30eea062c0c6893525ca438449282d706e20d4205bc81f206602dc28d8966816f1c1c267848b06f21d440e7814d1de6080c93f811f08f61684402884126b9016e5c5881f08d240cc012886d119a05343cb86b50ad21c1c1eb81b90a36259c3a880b7218a206440e87930242250c23780bd104e222433089410a5a2e1408e811f00b5048606b816d1166240205bc0b707b20f6c244846b0902250a012c469122604840ce846d125e0534012878f210a05d2012c75b02b224bc352814d0ad213e48198029003e00941eb83dd0f9206444688903111a063c46c8774833b0484489846910261e3c236892f0f921a940a6856909f240cc014801f004a0f5c1ee81590eb61e6c0c8c56d03c641cc27b871d06f61bec487819d11961a440c891969027048423489130d4a05341eb83dd08da24bc3cd907309ee0d9c8c4479b80ee2232236d18708d1048623489130d4a05341eb83dd03ae11b40b68121128224e2296c06d12824782090c1d7029a15a43c78793101e206440f8b8b218a150c2968121118e11ac3cd446d922611a40eb814d0ad211b48628543102511b62a1846d10e5204e40c87cd102a21cc09088130eea02f405d88c701ae22e2409c18b0322231487092e505ae4ac44604121878624f202dc05b03ae053435a84cf079e2354101927f024216843fd8f1b0d151fee2d087fb1025244e3cb8469206622f4489851b0a8624524a0c36719e11e5e3cb8469112a42248198543114d24ce20f865691ab0f5c1ee875103ae250498f479788d21d6c8c38797024621cc4a5893288db122424e849308da23524a5c751029a0ddc24c88a180ee45aa3cbd187125e0c0c00b8029027a05341bb856907ae0f740b8879710a642d445092a5128319e427b48a1a30e24bc4a08903111a23648d2818b031e22824a0c75b126742cc468492f839e075443948f98a3625c2236c46d118d11a628f846911f2146c468491b8a1e257a488c8a3029a250247cc4690ac2146c4ba48d9817a02ec49748cb82b223e41bd891b042247aa459c0bb111111a64888559112a2364488874d0aea15941ec83db07ba22cc3c78793101e206486284891296407c53391b90a662e7446281c70e7a231c8b8850b08d22e2c46548b391660f641ee893323ca0de40eb83d707ba232c0a68939a5d205c2499c93306e22302499c1d707ae0f7427b811d02e2052c46049118aae236a485c37902e122ce4998977116619e446d8159121624e44298379122124e60eb83d907b60f7440e8543218a25ac24491b90a662e740c581c70e7a251c912850b029a258a488c75107b20f7436a92a50d6e2442499c1590aea0f6c1ee89330a6624e2499c575126646e449c494b87b20f7435a86b720d124ce39f86f10e7a1d342b283d907b60f740c581c70392142c2438559112a236445c88cb118e075c1e1814d0d6a24ca49ec159117124ce312924492630da452c490387860564481492f928a035c481413982720e0c19f475f80ee1d7a47ac15911e9247e35f835e81170e341729047011512f62b48567097924662aa853f12ee40cc4b448a19142259a488c92f23ca258a487c3c1078623d20b6c3d907b605b2450c3db07ba2f22236c3d907b62b4a0b6c4a3158905667dd910301ae00a400b83d907ba077c2cc8d4f22aa056409e918b216a0f2c1e2876106ce228423688c711b2225446d88d511a2) (ReplayFast.packedGroup 6 0x5409e80ab1102027c1638d50814707c40f680a307563964138818b1bc607e20c5c1f101460eac785413da30e009a051c0a304e207cc0f88027220e06ac8c588d30c3e0b2409e8255216209dc678837b1126235c1b388bf0422052c35b9350827b06ac8c588d3059207c478540a384e207cc0f88027220e06ac0118015015604f446788710146095413b818b11ad028e0f880a31aa504f61d581f6827306ac0f681ef03e2398c72c82a91c9100a60cc8c36804f06ac0f9802703de07c400a82df23160f6c162802907ae23bc108874b04a60e7445a86f10e6a04e417088df02ce0ed4091813d1b7d094e16282df07b60f5c477874b035600a4108918b03e607bc47186f30272094c46f82d91da504e60d582110c3e0f0c0f782770272142447688970bbe1adc8f58c23237900a61af802907ba248c45f854d12590d7e16f918b07b60f640d582c50c3e0f6c1e181f303de2e7c1af83d711de225c47188e50e961bcc2b483a311da1ad4412884d0bbe0de431943a383e607bc1d143d787ae0b1616f918b07b606ac0f681f111d20b1481643dd83e607bc0f8839d07361cf497043d7835607b40f883d687b306ac0f681f1125223841ebc2c920590eb63408f58874b076424e875322ee261a16fc025216a0b7c0d581ed03e24afc81688ef0ab222d21d1c381123d0d7e0f981ef1a950b860d5859703e607b42c3859303de163c477887703ba49d409c83cd11da1aac46f837f0d0223841088ed91dd60c2472a409f9186027c44042df92e60b7c17083b7119d0b7e16f82e1804a239a00ec01d03da07bc00a91171cc63b14041822b19990b7e1388023002a02ac0fb42d38bbe193209cc1f303da0e0c85881390c9d09de0f981ed070a49d419f83410d3e4dca12ac25504ee238c1d888c284ef0e941d388b484ab237c48683ab1175094e12988df121a0eb448b425384a60ea41d988e284a723bc1d2893a83f73cec1c68f10835706ac0f781f10ce61c0415e41f783da07c40fb81f91a7609dc72c41f984e60a246a941f783da07c48e64173824601dc0b941ab87da10a444e81ab11e60f741d188f710d60db40fb81f9070a0b4c47841f9885222741ee801d03da00540fc83d723160f6443c41f987ba07bc0f881f91d7a089c78541f983f207ec43583a311ee0f740d588f304aa094c139835f08560b8416f9248885707cc79a435f87ba07bc76241f783e607b40f781f11d023e1478c842b1db506ae1f68429113a07cc0f78b9f11fe0d7c1bd88f106ce05341ee83a311ee009c0f681f1002a07dc45b813d0246369c6d4827703550d7e0f981ef06be0d7439b8430885307cc0f784291a9623ca216c74b0c1e1c5a214d27507ba0e8c47b81f3121210a462f88f105b20dac7c2442b84aa094c17082df03f607e4924442983ba0e0c478842922fa2412214c3a311ee242416c83dd03e618ec2ef85091f190fb61ed88dc87c31a94858937287bb0e8c47b83db11ba0eac45b43db83da07c414f42d383ee0e8c47b81f303da07bc1c088f305b2391472f823305a639ec2f7890487b3020c03b8ca087af24240f689050a12177c74943cf862639ca1d1c1f303e20e1e1cd81bf20b20e721a8ceeb1d2e08ac67f4029833600a203fc38707061ab203dc01703b60d4403d807f22b6466a1a8c01701fe4494064915a85bb1cf439b91df073d0b6e3a88d48853b1adc0a587930f9a21340b892b10daa0474909427f8b9a439212bc39f073618149144229812645620f1cb5b093a274a0c8c27f1ed5056681c8f5882a7338467386631a2d05166c081a51c21047e2508658805307cc0f887050745009654c829c803f35847ad84611ed9005e012851d0a4a148408f83510052005c00f88ab122a25441c2884f11a204fc875888d024a01dc645401f82b2009428e85250a42007c0a9894f1f5623f442782cd110601dc24e814482a7009429281530aa622520a9c0250a3a14941a8802907ae005c1ee8191070a04fc2e289f9004a1b8c0ac910f03ae1494235801f06a20f5c1ec90eb084e08a424492d702a6206403b84a90f9a221452c887a8323047c2a988bc82db16ac1f14153803e0d4401287531fc245ac0a4814d12420e0412b4145803e0d440ea81750f2a1e4c0b0881901d64b5c46c411f82a6047c012851d07ba0f6c2998735237206fc2bc903307b22e74533801f028a05b4248893f118e157c4a3416d92a225d42af88d0828b165418185850d62005c014814505fe082c7ce415382a614740124153804a14840c889510a7e253208fc0250a42054c244801f06a20094235851d0a4a257c4a888ab029a049c08f888d11b207540b8879502c2436a08fc0250a3a254400b852500520c0c0a188ab024e10a4235895f083e10844378595079e0f5c1ec83db07ba05b44a281e312ce299c17f8937085610b408f8df71c72324c7138e1f05ba0b6c2e1805907c1047e214842d085621bc1a88025079e0f5c1ec84b30962047c3738c8b1c0237fc02c83ed07c1047e25884b307ba0f6c0f1896714ce1654181802905fe21bc2c283cf07ae005c682811f00b20fb41f0820b0ca10f8601983e088530d4401283d707b60f747158e1b1c06135c3738e2e83c70f6c1ee842882a7054c036841f002e0c0c2c281590416443c653415389120c0c1a8802500520f5c00b83dd0a3a1494210814302a6))) (q (q (ReplayFast.packedGroup 6 0x9cc79082891b0a0244138827f1fb2012c059427fa3e216bc15c80cb012200fc03080f3096610ac0898e151fde136411d827f1f69209e145828704e63c841448d8504e2209a430c2271dd1209e04891c923e11c767db83271bf91bae38e8fec8dbf08fc11e8cfa844b21848c58861044a1b7c413827103be0f2c37592d510e209d4147886f1cb921c636f92d5104e089443081df07961bac1388e9504f23964437c5632451218636f886b25a90bc61388e9504f20bc472c4225844a1b7c430828f195221b61258eb490c3089436f88579d26092c65042258dbe4b54138822504ea0a3c4308e5c844b1b7c96a82711d2a09e472c82251b6120fe017905e8dbf209c41f8857051609cc14382711e42478c91485890b02181436f85f1231621aa42bc28905160a1c6c2483f85160a1c41f885723e121ae13880b090af0a2c138885710c308946ce485784e60a1c11f8f1e907f0a24143823f1b0503ee0ef80fa85e300fc3744225807e01841124257863e3a5a112d229012216241338015005608940c982f104ad209e905880f92923a821d1c80f074504a6413883f12fe04a44bc483f824a049c4ca4827930a274c0918998904b0c6c734481f9a7e4d547ba44f989f214ca409c7370e82195a407c32717351ff65b5922a8147396c051471d864e3842337c66f05f90fd619083231bd10f3e19582a485cf070c8b042dd95460f3c6d7426585ce0b720cbc265032e45cc160421583ea1c7411e823f1a35019e03380630399084e10a832b04263e3a10ac06d0ffa1e647f942139b723fdc32f804301060d9c0368303066e385420d8fd90b56419401d84e30f3619441f181cf0fd61fc43b587bf106a4a8c345834b0e92166410e8f571dd2103c1198213042a3f7c82d83f48ffb33f47ab8233047e1ff47748e9521ca15fc8a447fd846608fc774817f1d290b8e248898884ff3a54171830f1f1e0d5413f42e380760f8c3f587bf04fe0d2c1aa82e31f1d1f2e0218b76893f123424f427f84fe3fcc3e58e95047e3d5a3e5c18721ca15fc030821d229216643d9417f80c2010c3fe92630f9638540bf80830196077c36b47cb8ffa1e647f983551f1e0d2c6dc8ff706264a8c3e187f30f951ff61aa8f8f069636e47fb8303066e385495187c30fe61f2c2128ff28fcf16ac89847cb8b42106c9108fd88f430c4c951479b89c61f9c85e816c8083010436b44d389a638ec26e8e1e89a713442698e248f2f1d4496890571df11e4635f92fc8e8b0c9c3e5471d9cde3e041228cd68e2f10dc21a86030a6d071607b842a80bf071402f4705838a255a266c1c509991b760e286dc8e0707145024701838a4ab2046c1c5011919b60e2866c8ccb0714332466f838a19ba215c1c50855044e0e281128dfb07148bf46df838a1b7a37bc1c50e051bce0e2904c8de307143a241cd838a073236dc36724123f8c9b046d7838a3a32360c5830be11aae14d85fc8ca316ac328469f8b161aba348c659041519ce010826c8cc3003c8d74659801e0882328c3132231193e00782228c8f0cb41aa83888c6700ec5d04431934a26742a0899e81af053406b4411819a128c208848485bb0dec16e930306c21cd421840e58eae039432b46258b6a4292307c65f0b4a1c442fc868b10821eb43df80088bc7118c7b145d1864e37aa2e2c74b0c1a2e922cdcf3b1eee0c4473440e983b203a22cbc7530c9916566f48dd5062236a22c9c75b207d163604d860704d5161e0e285d0879f0f3c74b45858f9a0d322bcc0d5005515b61c293248abf2ea407c44ed8b6213b433486e506761aba003c001000e04b2296c7fd07e50ad631282b48a1b420453345098b720ccc8f99278802f005c5d64507802e178a0f0c01703c106de00b81b688f3005c23c44f9802e1bf2263c0170a0d065600b81948967005c42b44b1802e457a254c0170a1911ee00b92c881cb005c0724133802e04ca237c0171e0d11b600b92b288d7005c5894433802e47da215c01720ed10a600b90d087db005c8ad43e1802e44121eec01721a50f6e00b86f682b7005c0ad4157802e055a0aec01702b900ae00b802a87b3005c2cd43d7a09e2b242198a0a87574a8c87d92c28747218472f438f8206197c3d0435f86e24bca0fcc75103f10d0624484c6867f024498940e38b2e038a17ac76520d906261bf81888333066460742e1833230fa16fc19917dd0b260cc8c52858f066461842c583323072155c19918050aa60cc8c54853b0664628427b8332315a13bc199188d095600b82a703564442129c3c1107d05de1bb817683f30dc436d41f787be4d7a0f9d35926f5062e13892c4827b0de436b41398c3a191a071c6c305e902ae2ae8f5e80cb44cc03240a3a6b639a204fc4631ad9009e0a68790804b01dc0714023830e020a00ec1c106c9005685a83db004a009c04f801511ce008c3ad91870039008e2b288b503a607cc0f88027220e238c0c681ab078607b412a838d071e42c413b889711da1d44011836706f6238435b829d0d820aac4124023804e07cc0f6834107c20cfa00ac09f004a009c0f68023002a028c13d8281230e02ac69b40a39bc607da04fc025013e09d41398138813f009c04f918710e9027e0d580d9257d009601381ab0046005404f9187004a21d405592bf116a07c40508d50813f028c13881f303e2009c88381ab0046) (ReplayFast.packedGroup 6 0x22160ad802b039a04541b246db832a4dda362c6db23fd0ff636283fc91072174667488199fe33d464692eb19b104ce0f691090266279a32cc57f0b124be405a4205840e08142bf865890ff3bec778487b83ee342243cceed088e3bda14ace691ea60a547ba48778506355202bc05900ae3b8a43ac01500551b36366844f207521ce10382050b02004421b48719eaa333411c8ec490df017c7848f4b05063d0a42fcd5b1e960a647a1428590be017c14290d490db398c7aa8245199904ce0ed8133221121ae6ec83271eb1212602f88491cc6357414b8f5690c3168c2cf8f62904f07544cf465b873e0d82161c1cb0cb60b0a407c39f06c9182630483d8901701f48ab46f78b6a426236cc74f0db116be3a8874917b504de2d585af1b363ae2099c1370265140637886f70a011dbe720902920361dbc7d84135826a00aa3b7c1030ede198c40547cb811a02ca13fc01904fd1e462d190f88cdb19b486f47278ec21e42374cacf259d1b1e033821c8d8748c417e469989ca43b2305c0f701e20732301c58921c915c67458e71062636b205bc205040e003c05b450d89be134a280c6ff07b113062b886c507b109b62c8826c87fb0ff42ea447b9402274c4ff89db036627920b2c677022613040b2406580ca109a233c0490dd1112627392428877044c86f4429889238b21d5cd271a62111c695439f8d8e1b0c1ec42f1832a14e215fc6b7149d0a3e24b828e856f180c378428f893249c2144c581235909fe010816484eb125c4eb4269822613da133ca1b142615644d14225a6721f4a109d30b149a253a0bfc0490bfa02441bd8432814b4454097405f844a09c402f85fd20a6051c144405f844a09c4109805f014a427c00888eb04d6099c302817f129245f419592c682ff269c2b180af870a482a052c05f0426089413888eb0512010c05a8581015e09a41358443012e269c90581df065605fc1e5405f84260294112827100be23ac13c838504ea1c9c3b28bca84f30f141e381c316c909d684f801106560e14393856305862f2c13681c902fd017e1388225014a084c13a8289008602d405782c30392070c1e2838300bd09d600a80cb058602bc21480b50022010c8b4840b1151084e13880b1044a09c4024909f2132160405282b717620bc4040807d241609d413f82250466084c13c8f1e84eb09d41478ebf04663cba15bc0af05860afc06586e88523109c28085268517164417e428985120adc145829104963fca178c39f05e2092c78f82791fe50e7e13a828f1e5e092c66242f199fa09e465f42b799fa0a44637428da09e3622145c24b1b0505560aa8d8085130a3c1468c7d0496368213fcebd04f23ba2052c22504e202942da910b028e0dec7d08273929243fa0c9c0150eae12a438d417f8e6a0e7a0aac0df01b633e2052c27302fe089413880a51d42203c475844304fe00640aa40a584e605fc052818b8c5e110a052c22504e21a64052932517124a3c3d983b70326062c1db8291048e33f20c5c2491b050296112827111d60294947875b079606fc0c58205040e003c008857f0b02496c817826c83171d6c19c832b06f6438438d860504da004400c80b5016f15fc11140a58512089413880a5040a081c0c5800f0afe16e41118fa1169e1a046c382911fed0296144822504e215cc85d833906560e141bd8b4f0d6602946c18d851af634946c38d6b1afa182c1e884e30cf607ac05b4289844a0a3c14683b71b424a3c8bc87b3049631f20c9c193051e0a346bc427390d605fe1128271051605fa0c9cd7105223ed20bfc28904e2064c139920b03be05fc07c80c70192499c475417f844a09c4886834b20a60c0c85d87cb0ae60cac0bf82911b06361c6bd8d251ad6138c1d54289844a09c4144828b8b6a107c97d4289851a0a3c13a822504e2064c1398d572416077c13f807d0816019a13fc22124ce08742bf801106f64112139c193044a09c484c85fd241615fc1bd821e8327064c2108271044a41c40249099015e09ca0c9c22504e2064c13f9263221a0a1e1bd920a84ff089413890bb032645942134193819603ec0658225002a09c4024827f221a03cc97d8581015e4adc259914b02b646b40c981cc84ff089413890bb04e2109c2e9827f2296019428b872684ff09c4112804923dd09ce95b80b2844b09fc139828719420894125841f1d250a1e13f8273051e32a4112841f051e21b2112c27f044a424c13880b1050d078e0f18b5c84ff0a1c112827104fe0a2407a8e5684ff0a1c13882b7050e00fc112801504e209fc782828b019601f4987802b03260bc2145c287044a09fc782828a85e3005498782c30e7e02bc1cf82f7085109fe13f828f050e00fc1398225002a09c4030847b019603cc20791cf05e202440158eaf1d4a044c21d8eab08ce14342128f288a1b16648c38b5707662eaa23dc287007e09c437482f184fe0a3c13a82731cb909fe13f828704e20ade07a80b084ff0a1c1398e9504f23964048803f044a005413882b705e2032c079807d261e0b0c01581930e7e09fa15bc287007e00541398e9504f2396404880610056089415b8e9104e20bc40798113081e473c21d84411d1d10ee048860721b2143421d42f1850e09cc178428b84e24722144c62f256e4722143d2d504e70a1c145827310c109fe23d839e84e70894413828b050e)) (q (ReplayFast.packedGroup 6 0x9fe50c8bdb09262eaa134cdd91eb20c4c79a41b79ea60c8473441ab921636a20b2c1652416134a0b2c6b100be134c8c5816503560b3447441658d62005c0ae84d3249e005c03e85fd01e603d401f802b036e02341ac843c82bb020c905815d002e020c07780f300fa00fc19b832d067600541bd8599079610ac37991c10e6e1cd439c802b036e04fc046827f02ca0ff42de860882bb05740f3d20b0105057600b808301ea079c07780f300fa00fc1af80a706f642b42cc90b50e6e1ce400a91c10baa0fb4089815d0a4e09a46dc86970d4e0a7c85f843c84d3005413483ec896700ec897435f802e020c07a81e701e600fc036837b0b3242d48e084b31b72462c36d805f01661f2c13f85050a1e10a41af46db80be28c451c467789162c1a259cefd17ca114c6ce435f95ea2c2c584835f1619079e041920b0106166400b80ef01e601f407a837b23821ac4053801507da04440f38db9053e180c0c841e7802e020c03e859906f61ac485687350e7203cc077801507da044c088873704e20c0c1a3867704020a6c43486db10c200548e080f5081e17541ec85f3096621b40f384531eca241479b41e79e7e3b3c78a81e71ef521b67a784531ead1b6e7bf88ff1e7905760ae840f0a151ac6041807d002e493c00a801701ea06dc0c846a98c7e3d2a34ec40f23c914361b68b828107005c01f92230105134e36d80168853134c270850c87570eac214844f08c2386a2f4c05f0bd104566ee890d1ed1044608a81110399005e21080168c8b0adc21c45ff864217fa2f1c6450bc6357a322c45d08be359a2ffc30f1e69007e47e801e802f106c00b907e858304a416a8212802f106c21280171192410c124869c81f746ec16088dc80bb19ac35840178836109407d890111ae109407d8017081e473c4648823134e1a7432282a5008636e404186a900ba121451a90b511ce1a0434288e30a3a27f424c8bb885431d6c44f40fb921e005c150908f01f62f1c2c485811192453c8a489088543243c827801711ae21b421b858111921a748a4805f0c8a0a844dc848f160d0ade2ff82b69203033407d489992022262488cee516b9243e20d8d88921b0c9c733490b864a39ba13ad14716aa09d2480c24904763ab246cc30d064639e2412c8251bc122f67ae8e691eee1d146f0486b90d6398a44cc8bd1d09208e41182cb05aa2c8a411c9d9059a26fa171c98b05c6260a04ac48108fe473c0e181cb01291ece6f083271eed16561b9894e87470e8c2ca40178836005a259c8991ee50b0626f91ba802f1084480840f002e235c6c484b3058227e403e85990f6616242c0856304424bec41142c1881e362416084b3878e0f1415187390386121482742c1934e145411682c1051b070c1e2422da39e0a3200bc901045a07b402184b300fa16640ef83cb0e6a236415180170842362246cc043016a160421087b3978a03ea259c32b0086235c43688d90f6612cc15190cb0c07394c479422d92020dec46b842508420a946c4822d0a2a21b44d389031ca6180c506422d8b3247045f28bd108aa08b2484cd9d17ca11845e849078a7639d247ec8fd2302359a47ec44711f924163078f0c92073a9c8e749018842232247fcf811eaa183c78948fd889e357a46dc25f11b523ee89990d90e45237e01e88de8967145425989a691f329cc1b68b7a91ef473c82748f5899e43b2479ce750a7648aa478c5df161923be3a0873f0cee11ba476cf591bb2138c7a746c18b161b02475cf4d1bae138c7a2426183e2046490e8261005522667888f671eee3cec6f08ef51ea60f4c44c48e791ce0b3416a89d091cf28641658b4c91cb2aec4d0849315a1238e47182cd05aa273a471cb4b0596285a470c46f0909237e01b8d3691bb138480848db84320f6246cc01321cd235e2108e5691ab235419083091bf123567c6830f1c25234e6f28e6b061e3cf2468c805248d17862d185e107c5071607881c48c1f0c34307479b80761e6a467c05f2059192e02f864a87bb00541ee45af8e9e16ba233c29b08cd065e33592a0819f033c0cb48cd807a481a465c01507b123061b7911e8b6f1d3c55744db89b616da459c74f227d10ce92984329153139c90f451580be145244cc5a1071a0e3a43fcac711662b0243dc3210646383200ec01d22f921b6008906e90af39947b182971abd1b6e01f9078802f181c36d801684c7487413188988dbf0a7c0df88a9245d10d633584348cb721b436f885686bb196c0f7835c905f20bc30a450d89aa1434806487990f2230443f823110f521e66868e07046221e2464cfcf1ace450c6b148c788c23dd2462c263053d230e676823d1d0922ee45d845108ae3efa460ce99088208f41138cb4917f006411048bd847e3f0a258d253096122ee7e2845d1f71156e4598ad50ab62b0245cce811e8608f467448b79f663d0c1258ce8916b34d4665443d845a2f4c21e8be4916715742b08bbc916309a4015475d812e09ba260c4c10de1141e3ae8506874704741d148ab8eae1c7a21ac6690235026604c84348a03140418048a780ce0882452c5eb07b1228e2208d00913f1be4378489d9fd636042308fd2912f225c44e8e93048233ea44ec243049a328244bcfb31d020914674489589c6136c7ea489388a6116c6bd488d8b064cd41b245d5a382103c2ea48898b0e087a443c4191e9d) (ReplayFast.packedGroup 6 0x146c07249758eca4152072c32b002a039441483e108da130c2a449718a3625d44b88ca692eb005419582010f7243dc221897508d9249e49392e292eb110c2a484c307c125ce22e8ce492e31ee4221876506f618bc444496f962a2c6c51c91dd15f10c261848dd492d734846b483131ab117fe6ec85ff1cc525a602d838892cf2bcc577855914fd259611c8eca918731a411c8d4687f7003c00d83fa8dd31ba4442c885118524ee2928016913322647b98e6904863d1a2a4c93b159e2b542a48acc86830d0425f448b891627ec2478b968917122c24c89ec856b4d2c15a4963a3862b6c2ab8bdc91c315542b08a9e90af08fc1258c808c1f4bdc8ac43f987f22382300d1d7145116be02f88568b1f0a0c30745078aea16ba15dc58f0a0d07c630082ba82ff07c40bf452d87a614b24a3c1bf0dad0e3e189838e926b2c64588854d150d0fee1fd894692370f1c74383c490c70f1c1e2873922a112564319301136e12545824341a1fa092c49a83411b052436350857691cb2394486849d11ca246c48643b795da2a6c1db8b5e92c3004494641098212142a33ac6750a7623ea1ccc3990de1257e367868c92b323ec20484828b6f1d442db46a183ae1a8215dc2bb265121ee43d8497093226e243dc9b709362c52269c30d1cbd07ee0fd8f5284af134c4ac887b04ae36ba43dc319062e36ea269c4d310f63a2c1928dac89831cdc260493b959e24ea4add0ff0d820f724abc0170d8906060c0801692ab255c4aa495986360c5418e8e1682ab0554977495792ae37a418b8f5892af0c6418f8dd892ab3d0c7a683251bad044608882f89277158449d491f8a7e155c54e4723847236f221cc0210236131421c41a98d661c8c48f4145835205124a8c013129b495c2c5925a9297004c180491d923a125c24c8a18928f15e4242494589b23d72496c25d1259250e0c380168dff020400b42fd870e0e8437f82fc9283342c1888cda927f39bc768822b19ad24ee2a58bd4927324ec1da89389213262c166897c81bf037c484493d8462089c6524095a45602520d4c1a7035234b210ac2151d6e4984655493b94521274515493994ea127453c493789c63d7249ac1a50352384a497c24b1c7d24b612a82bc87fb3b247b9823919a10a3e1478e111fda0c4c7c543a987fa2b6c1d48ab4921f243c1d3934692570b54495439d873a21fa495c2cb15251b563a886d492530b541658b44924f092c11f8ca28ceb44cc73a87228b6f16dc2bb415982b219d472f830d1cdd24967328f61048a333a2a2c30b0bfe397a085d2a7267e0424085860a81572afc2a280aa924701dc523428f851e37d41928fa4851f0c2c1868e3683cf0a3c0f34921a5b223fa48fd165043a390c031848685c70b8c52e849514e1079e0f389ef091a49c20adc15b0d0227ca48eca1509362f6a2d7c5af0e9a1d4c5ef457981a215e246cc27f250a236248dc491132d1d7e0ea875e91b3236499749199d363bb41158d02922f2ab45c183af16d9202632e88088ceb0c241918ce7048a3eba338c01b24b502ae55f80aa873749dc33a839a873b153c2ae8a9e87370e741cd86711cf924562ef86489227177c84345458a8a157456645b78bbe16da050c0a101cd243e56a83a91561236646c9330921b23944cf84951571130639e874109810df61be801685bb2dec5a392a910b109fe13f82dd1d620c946da490b98ca09346a046f5a17234242318c708ce71bd48058e3909ae38821ccc605073219cc381415582aa0c7c1838dec82ab385c1828f9081bf055406f80e118dd24266ae8f5301ba3332480c901048e08bc6584503883e2322266c5030999241638a87131f992406762823519990ade15b908291ff334473482451ee5180e04d8602916322c422f845d1af123f618683251bd523a60e889888d4307640e989788d271a4c35083d891bb023405648b19f7e118c6b9489f840216f2442c23b048e3292436c0492145217e2318d748ecf16cc1f4471d888a3db2379c11105f91bae02f885e88ab1bac636442ba06e10ac22a8f588dd735dc1228d3886d30dd41b48afa81ab121406a914c8dd339a466882411e8d1b6e864934f1e8d1af62d990fe873f0e7c1b146b182be437214bccd5193a0a5c6344007800e01e2354c5b921311a9e2d885f08d3b01dc0ea8ee68c970dbc528413b8de62c3a09ac13b02691826033914c8bab1534504442d8766192c396842c8adf1cac51d8375146514be065932889a71c747404455863a398a21ec11105fd10ae81b8f4287fb0e9c1da8b9287db11bc23f435f88aa3f621a0c1a71a5d0b76191934084ff1bac74841f3a0fe0d0435e41e789364d120b2cdb71d390576246849b13d9056e13f815b142a12545d3415b892212744fa40ab81562b02089c52f05b903ce46a8e92813306a40d38d2681071aa47a44017884a005a01fc2e3093a297a00bc083007e005c079876680fb3d4c7bb8f3b1e22183c7ba403f8836057401f838903cd01062bf9128807f057400b803f02ca09c41af840f0106462c07a807d01e603bc0538041002a0fb40ad8113022215bc0e6869d03e602648c390b50a4e133c45891d107fa1ba47198f29061e08fc75143fd87fa351411f8c9f20090ff66a2823f193e35321afc165002e00fc04180f500fa03cc07780a7002a42b41f6815b0e6e15bc4428b430321))))) (q (q (q (ReplayFast.packedGroup 6 0x24242868a7a92130de41b78a5681db3d0c7a68f4b01da1c4452d8b9113d62dbc5c690a117252416473890511c60de4484836f05aa294a4afc94d267d057e1e3891b218e1cdc0af494d83062e224a3cf3d1efe3c4c2c78f80927b25240c18337267d24164828fb70e1e3ed249ac0cb1015249679b8ddb06263d92247c9af091e1264582491f88fe07c424048e989963dc2470c65d0a5922762d5868a85e30bc4711435f86be227239ec2a704410d6e39e87370b0e0d6a3f3c4e30fcd236e19b814090d71c444af47998f3239fc7a0886b047e3eba435cf41084a23823ccc8e911b6339c3cc8faf10d63e1c1248f4091fb2e2400b48e9923e23a246dc86b11f9038e0f6820103fe097407188da923f21ac0c0834291fb3e1c1238f4091d33d04470c86b1f0e091c673486b90d63ebc470841f1f4923867d884531f3621ac20c8fae90d73d044a1824b19cd0df610e837d24c50fd68108641204506ae43583f50355019e03386668ccb19948c848d791fa4c3470648d5a3b6431245ec61f1b291c7e68483db84623bc2136c7210e3e09b42dc83da911b3acc1cec45d0896386a0e6c39d039921e637392b88ce3160c2bf867124ad06462878190803b462c00e4209883e04ce0998208902721e454388130a46287243cc813111a28723bfc1b50efd204e45e88d515162a0c1bc90b5150e1d440eb887924fe4b7c2ef80771025235628e88bc814b197c08180a4917b42d4543854f150121e685a887891671d4c2489141116521e643c8a86911b15548bc8a8c90f3125c24c88139512462c4c8480b80f6005c07e472380f6005c07f44e989d247d2305c07b01e2251c30542598bf20962370c37323c11b0e803844b1ff919d60ef86ff22a5185e18992e68c0b3cf466482451cbd16466d48de5048a321a1adc35b043d157e69b8c69048a3592243c4870cea23ca292d2af0a4d1416064855e8993111c7b78f390b1e3c3a0c2c185102511ce39b8ea88877181413543578afe160c361409786ae025c0e6439d8a0a10ea178c1a31b1d076e11c8ef0833b31ac2318ce482f7067430b8325075504ce49e8cb68223072499991b681033934991407b9712146429180810266147c0888413002a41f485692cd233a01ec39a817b08e602aa0bdc0c7178e1c5c2c08591244d04462928523010204cc28f81db2316044400a817b0ac603fc83e90ad0152202c5e3873505e202aa0bdc51902220204213838306fe03fc84586b30afe0e4c6534111870604cc370829f02f60a9430580f10306076c1bf91870992044408985230a3e0e72370c4c90706060c28c85230a3e076c37080f10726160c21d9187085221fa370c4a302660a8c82790ca8ce719cc1258d048d3f249c4924657a2021b622a3cde50e46321a264c51f230e01fa1dbc4c90a69081e6cf8463204904ce040813283231b8483141338a4a482c09981db02f6064402487ca8323076c10380fd019a467484881830266147c8c5819107060dfc36383b72436158c2918547210221e22a3c6c1242a151c58188bc876f081c8ce81db21220eda2a3c6c1242a12ba0c8c1db040e4674848817b02661f2c0258191076f0dfc3638ca68323017c0ed80fd019a031c8c58563086e0642103c133040e0e0c2fe4207826605ec0ed837f0706107c07881830a3e2ea492787cb009614646538223129a162c13691790cb610ec0898429076d04ce07f841f03b603e406480c71b86081c09986c4840f0e0c07f841f03b603e42a39307040e16042d4cbc72195151e0ed837f0cae329a1cbc54717ad04de09b85a880d307bc034802a84db15fc34f4097812e0e5c136843c8983130428546df86263fd231ac6df19a9167e31a859f20221694807459f8b3e16848094111872e0442409cf7f1a3208c478146f191c21bc2366d2011e963f2411f8e8881e7235462680f28c2f1b3430b47718b561dc23aec75d1b1a11746d0475d88c6117c80747579fe638f4192902a8e33339465483111a391bc6552855716cd152e48f854a8cef4bc468d4657881641c4363449f893e19dc58a45bd950a24d22a5ca9f0a962d8229ccf651e1a3cdc2c78f6289ef3b047678ed10b1e3aea072c1cf11d101f67ba8f531e220a0c03e401d802a00743ab871909521ee200ec4f709d2146c28e851f01ca007400a87650caa195c2f5846d071200543b286570caa17ac1f082f3021a45f40df90610a9113de00e84f7146a20a227bc4f70a36152227bc015003a19542f587652642204c37883e1098613da00ec01d0162107c00e88d6898f3f6c7c483131c1d0e4e024820a833708e47c0401d883e110c3148765224e406428e851f01ca00541c4819b0b7a131c152922321ae4d4c179801c8337039428f851d0712107c3b29127088640643dc819b053648ec911804922fa435c10581bf038222320cdc41f0886066c1c990ca8337107c22187b90eba49dc0cd8d3d0a711d7620f84430c521d9489387b9054634f43ae85389233381c22e8918912711447b140e58eca039215fc6b5057d0396072897112ed0d7e449835e92ef02c432b8515119121de43b8d8e92e30394058841f01ca235e22185150bc5228e4518d089107220c42e8ca3044e32ca1afc35f1b091b7e65e8ccd19ae163c66440e591ae25c420f85eb002a039417a82a5105245f431486df07c103964b8841f0bd6) (q (ReplayFast.packedGroup 6 0x54c04f802b0606163c3458841108a1efc40287f30c2e1f9c1c581e918e231e46338413248e01a429541e9928602cc660841308ae330a0bac03503460292059c0b32135027e4a1832b02ea027c20c82ac813f05d420c809e800f00bc3c58779000d027e1ca832b1e6e027c1ca832b02ea16d41188ed50dda43fa04fc32b04a60e5404f8395065600ac19c87991f12094c8c5863b03d200740ba81930e220a6484e8f170bf249f44188779083e3cdc7c98059005e3e540708079140204944d2439588ba094a14cc40d02e9094e0ba832b08323e64129804908be35ba129c32b060600ac19c879902ea3e3c4a18ce5005e10647cc909f04e2138c2d583e30fea1f9438981a7077907a614182991e2e119c6b6417583d20cac0ba8f8f082611747c4417583d20cac015894306721e64129841302ea0ab64b98cda82eb05d4209845d105d094e7d68ce30b4a00bc82f8fa70d3211747cb41e986720cac01589430f3207a412984571f15094e19c832b0056250c3cc81e908ba094c34c832b06721e64015894303d2169422b8cdf107e3e7a129c4571f2907a67d68f8f19ca3e8c2d0802f20be3ea434c84511f3105d61258f3e8183138c32f889d0e12479c3a487bf0f421adc328814b0f36073c30b818d07560f440de8cfb018205d41ca878f0ba607a20dec79b0ca2073c3df8617031a1e8432f810303d6138c01d83d101820e542fc857d00aa11e42e0825280ab0154044876881831adc1e0814b020607ac01d83d10fb21f6c3eb87cd109a06f4419929525a203042e0863d0bea0ab4313482f84963cda3fdd2410c2d1ec613890ba8f3b122432a8ad90c7e4d0c7c043ab89c60eaa2fbc70f0bed06960d381a51b091dc666c8ccd0e1e197c2fbc05f105d17ce1258f4e8ba717048b845bf84963d6229cc65f2275131644a8ff08987130c26282cd139607e44e044c593c207e450844c392520b2c16a893c88f31e7442a92d0889f16942d58fd88873068c01a81030cbe0e34855812e882f040c01a81a3219a1ec409743fb811640021d5c5ab0206197c92542898a723d3a0cac65f01b9051667f8cf50f36336206ec77102d901162d080dc80570cdc01580451c7a250c64b824b1bcd037638984dd12ed02ce14d8288808b00ac19b84191c46107c2288e348057117422783ab00560ce419b838713221c441958303008a349c69184c31a3e02cc2018417209e43b46948c6308ca105426780590ff634ba059c045066e00ac6938339070e26441958d230986065468f40458872104c227802b06720cdc1c389910e2202cc2d28303008a133c34588470fca116c38881450779011621c85bb066e01141fd847901ba497a23cc3390e4200ac19b838713221c4407f933688730cdc21c8e211286323c1258dda88730cdc22d841f1c390fee19b8339070e26441958c89098632140cac3ab00d3181c876805106560cdc0f6809b209e39d447986030ba618e41fd91cf032a01a46a18438889f00ac19c8337070e0cac32f8478875700ac19b83ab00560cdc2628441089e104c69644c5866e00ac2318d2a898723d42c7447988c6348a1cec29b23dd00263d687bf0cbe0022015c33900560cdc1c3899101660cac181839d0b7643b4267909b08f2130c2258df289871c4432f858f105e17dc6e64479898a190432184790b1e37d420a8df888f3373c20a8dd28737462c056402b86720cdc23c832b120e00ac4c890ed070e1c4439084c308520e6c26e8dc9071a157455b44c38b1e11746e44479805643b419b832b08ba37ba015c4cf132202cc19c8337070e0cac181890708f21314261858f0056374c321841f1b9d130e19b832b08f237e420f8df50832130a23cc32b120e133c4c88339066e0e1c23c84c5922e3752261c4531bdd11e61958907099e0ce419b838713221c4405983030c8200ac6e385f924fa20bc418865d0fe637dc4a184e519121fa46f7402b899e024c02487110b4a07b432f858f0d1620bc42085f30ed6201484190810a52491c6e8853109861314015845d08ae014c6e48dcf0b76100c23c85bf1b95264619b894313222654709482f8b4a20bc34549078536181c48391ac932b25fc6464991866e1064707898588a6107c70849838496384a4bfc24b1bb102ce19b805f016637624bbc68b22361fa2059c337053225dc02f8d210092024413880b292ef017c19b8dd9050637124b8ccf5050633024a6cc9719ca34743cd8d088d8f0d64363493d96521f4e8628819109a1d443e986b712ba47b2425c84b106d0b4e3a782d2925f08d46de49178b1e37120cbc355032d127e20984571b31123e24f918b091d24260568bb501611bce18186f2920b488c111466d889619b2045c3250206197c04548d98606430a336c66d08ba3ffa336c457082640521bec9352271074e030837c81cb074c07244cd899a19b23aac30311b105fe14d817e82e70dcc0b9471d863e49ea34dc69b0ea9175607587830b2d174e8da85d3239d0e1e1c38e371c8217542298e24870f108464c841f070d175620c8387083632621c3c92f1bd10d762ac85d481db03b4058415f88ba1c72076c29b129a257c19b8201066203b40af83c50b1207041ae40ed92be0cc419b894d002e16b449e829b216a27dc992838712362414076850d12120de41b78a210ab22942484ca6106da278c48b91228a1b) (ReplayFast.packedGroup 6 0x1764005838e804f009c02b802b000e0c0c000809f0cbe000c02a871100f201a41258f0c804f0404013407980fa01e201ac7110b4a138401a407d8006001c02a8711013e197c015830300d101e602b8003000e015404f802b060601e47b086170f821f7c388805f077101e602b80270006027c1c5838d01663c9202bc003000e015438885a5013e00ac000802f060643b4267803480ab009c0248007000600ac000802f013e01542dd909b00ae0e3479785a11d86417c796405780aa43b4267809f000e000c0158001005e040c18186170f861e2c0d3812e80ab001c04f802b00aa015c30b87c30fe61f9a02bc09f000e197c001802b060601a41d7879a80ab403c000805184963d8a022c003013e0e2c1c680b31e4d009e04f80070cbe000c0158001005e040c0f583390606009c2cf8051008a068c02a900f00ae10e40978f270f0a1dac03c8ffb07a601642e1925d0b3a15f4232842f209e400203cc02b0006068c000802f0606027c003853906961acc0ed4057805613840034055808a068c08184e30965011632f8da1008a363a028c003000e1c4419c80270b3e027c01583370606014402a80fb02e90156388865f00d23632028c003000e0ce4013859f013e00ac000833706061384388865f005e02944bb8098804f001c001802b000200bc04f830321da133c01385a50e2200d60d380a4804f43b426785bb00a2001c001802b000200bc04f810306720c0c761851b0e4206940978785100a1c4c2a480a50a52168423e8206800f000c0158001005e027c08183390606001c0138da3034600d402885bb21da3b0c267851b0e4240a409785490f0a14a446840359b46117c8094027800e000419c80351f06107c0134035806a0ce400390230092000c04f832b066e0c0c22890412026426c8768ec31e62133c1c6876e806b024c0248035081a1bb4056918b0ac63f1c9bd8436806b0ce400380011f06009e125902a800f009c003833908ba3d92013c0070672104c22b8f76800f001c20f800708320ce422b845d2011001e001800100560ce400384130e42092c81081a70e2a1e72003c3390002092c22e90108007000c19c80071fea16fc00040078672000c7fb80071fb6114c20f8fec800f000419c8003083216fc7fa40038002000c003802708c202440018007013a107c1af4027800e000c22f8fd8800f000c003841308b23faa003c4630007000400180071eae092c20c8ff2800f000c04f865f005600041818fd9089e138c0038ff312ee15843cd400780063f646c28c390002027c01583030bae427479084e307a2197c017810303d61e6c32887e720ca03740b487eb0e921efc02a87a10c2e063423c40038006107c001803500560004017809f020607ac18180271b02012402b807921da101c00384cf1fba036409683d300b202b43c280850ed101e604f802b0ca23f4a02bc0290002027c0158303024a10640448fd2804f00a400180350056000404f8303004e038402b8651110d015e07081250112221a013c3030056027c0008035000600a402b81250112106400185b5004d015e181802b013e000400180070ca235ec02484411e9e3f4411880931dc202b42e6805383be0df2003c02f020643b420384cf025a001c3c387c30eee1e8403c834b00a6199c02b40038006030403e84571b0101f619c90ed099e027c32f832b0606040404084571e3a01f42fc85f68183104c001c45d000502462f98fd68113169432f802f01ba1f9c832870d0e121fac0de87ec806b169404f802b000200bc181870f09c20292013c0011af601243768fd31e9e08c42208ee11fa243fc049839a80073f5c2f980019286000467e83391a3a027c015832b066e0c0c27081a70e2625342dd8003213631f40ba85a108b2346420a8d148007250c67e83391a3a027c0158303198a0e343d887fa8003027c4a1802b06560ce419b8303000233fc32f85a5000643b4267870f10b621043df86170716009c0598cbf199a17e43b886430c8233e420a8cfa804f31bc87e80350149000e19c8943000233fc2d2809f0cbe2fa4015832b066e0c0c1b38cf5028a22043f3865100d21fac3fa87f10fda073c38687bf0f1a20d43d080c10bae4952000c09f128600ac19b83030006197c2d2871100d2009c0008c7109c205d2000c7110b4a197c87684cf21fa163c3458175014a2104633800108ae112c3b58c7718ea1054201904f18f648b463940278056069c01340698076138c06e402780061c4404f894300560c0c3cd802700d233044b8838d0ff501a684d829b0122119c2c0859904d5009e34c8026800700ac04f810312860ce4181806904a602242dd90ed2136133c66b8cc700be069c38a83bb0fba1f8c3d6878b04b2000c0974089834e0222080c0490739022668585a702060c0c26f84b280d3118c63f40278056027c081894306560ce419b830302a607a40348d17004e31fc01a81a3082e04bc6638785100a491c2948e75089a3442013c94306722fdc5fc802b013e040c195830306ce094c17287c5101a12e40138cc72136241c2dd8d11088e342a013c10305ca1f043d787c30f160a0c2fc921904b204b409781010112073c0134253813e250c19c838b071a02cc6634069866e0ce44a181e9013e00ac18185a50e2205d403441e9899e43b468240698e22169419c89430656))) (q (q (ReplayFast.packedGroup 6 0x9ea0e7c56b0ad20fc20d9c04911b9069624b8d9482e716c437185f0829333cc676845b18d9046609c80610ec204644cc82d5224e2b0a08cc30324ea050400b894f027201848aa8119264a41cc091814900ee0dcc6454149940215644fd4119a4ea253c09183030282005c36583670702046403b89e513b608f411883a705b20ca43e3834c8233048c1818c95001608fc6408c950132323c08c8641192d04663598c910b86178401680370416318c2bf890480c3018459c8557151d018629081a500c2016c5214061834a01842528b3880c33f9c09c89c5023220643c9807700c1046659e8511167204e44e28499218901862888b3900c2069459e8139138a47b45928f33151e05cc590406182ce06943b281b3167a04e44e284890a222ce48f08ef9092605245928b310d9218b41fb83ff15a6133408c836500c245b20d9c3671292069659d8b3d0366290c1bc90b5167204e44e28987103620e440c884d093a069459e85df05a606f639786d88367148c59c8b3d1676177c09c89c5093a07640d98b2106ea49fc28c8b36836742c42aa8b3e834b04e416a89c481fb175c005407980f203f209cc13900f605040d281bd001601ec42781390366255c1c48355167a462c59d85df164237c48c386ac837b01ec00b81a50366462c59d81df083e03f48ce80cd0c122cc42468132836704e40de81b310da107c39141bd834a213c59e918b0bbe2cea0d9c139034a2c8403d894f109e2cf41bb918b1676461c3568b3f0d023e049a183f511aa129c59c41a583be1bfc84884a7230e21fa0cdcb5d247a2efa09cc139015e066a09cc07b129e16640ef81a5027242d459c41a58b32461c59f918b0c1a2cea09cc1d706f2462c59d85df02722cc4066880b091216da0cdc5991679064e5df839715ad061610c8aa882eb15c453683110ba105a68c1842308fe0a843224153874e008a0a2ccf304623b7a097c12f125e321a097c247045e320a092c30b061a0e1a010c011004224b207dc6ed13f103be33c8e4a81c3087c00540dd909212fc40940d9a62a3252064c9ff177e12745dd40c7802e317c8e840ab8a32132a005c00b002e02ac5c440c183662b5a055c943001702ac0058ca70182091c1258231116a026477740c18016329c0608249046622d404c8cb28183002c6538d071972430c1178001116902ae005845d0309002e65380c701b222d400090c31d8e032400580ab1aca1aac02483931efe21c494d85810b06251c33684532102420c1fe847524ee10f495a82fe8157002c7bf80c7194e036445a800121861184763400b818e329c06c88b50002430c76382391d9e030465380ab0a8e16b406380d9116a000411c90c31d8e0324355800b09ee21c2055c0c7194e036445a800121863b1c06487e90fde20b411c80dd015603846a386ab0bfa3b3c4388ebb04e21c4419285f90d1a177c93e40e1818e329c06c88b50002430c763823908c23b3a06ec0c7194e036445a800121863b1c2dc839308be230a06ac6690891032626780c701b222d465380dd0a8e138c26c80ab0192035206ecca7018e036445a8001009a16b405584d70166035206cc24d046a3b3206ac9651ef103263349242818f329c6568cd3046e22d400090c3199e117466a40c188c2230a059c18309d102ae66b819b1da1029600086710415027e22e8445202d01f603e83468123473c2c6891e80c318b48e780d48047008c70780a51bb202cc011841b1c1d008e04f8e13004636bc11f8dd8804702ac64680c100c202440118dfd013e384c1248dd8818337646df809f0466384a055cdd91306027e4c28e148123376403d8091002e3232048c0910156027c70940b384963232055c84f0dfe32342da918b21fe36fc1188dd8814b1064709409f92fe1bfc64640998002430a048c23d1b5d02260008049214607b423580c901de033407881c90416430c2bf8581178e109c40184010a1e0edc0554081800217f203cc27100f217f4000828c80fb00041a1407984e2032c063918b119e07c4297843b00f209c446780cb019203bc0639267194d01e636e856280d316ec81840518d6e1b52022c5cd0d61010e0b5871c806b00040a3402b8af21202011c0430045009e000929b002649e2005c95f00f6431a004c9431a12001c028900e800f000443690c3083e07ca001c41f05e900060048419000e0004015809f0006002c0348027001216d419b807923161bb47b190ff07b5002e03480270012002c01a80808017002c20f8008801700041f58069004e00244a1807d0832401c07086ed0e3e002c00485b5000e00ac000802f013e040c18190ff231601143e1878b025e19fc4d14045801217340348027000e000c04f802b0f42185c1a5838d008a087c1168f2680fb10647b1400b806a01a40138f63001600242da89431ec61c7c1c290fe801701a40138009000e000c000809f00560ce419b8303231601e403e909d1b1e036c0054085883e3622040c40d1ff501f6793838d0ff609c414086f710ed01e61788049213a1bdc0568f2704e2024c1fd4069800e000c0158001005e027c181805789c616ac926405588b6357a01ac4190011009e181802b013e00040178003006a001a005c1931349002604f8007000600ac181805500f2009c38885a50cbe0a0c1c685f90c2e00243e0882b10821ebc30a868704b2) (ReplayFast.packedGroup 6 0x46607d8045001603840d48223043e18e4153927513ee1d84330801b215a488c15290c3053214742668429023103ee070862d0ec2047c022c0fb002a038493a80170bda179c2f7841f02721d04318846f0c7227dc11786e503c219ac1608141008a0a340a2812f218621b488e422f8dda17bc07081390c7203ec00a85ed08de41ec47389f71046107c93a851d08320b040a088bb070e1a142ca41398dda038420f8761079a070c3e740e18ec242b43b0822f070203841c2813924ea14743768280852f017c7954281802e468c14040e18bde0aec89380e0845f04e493a80170ec235fc8398fe30bde08bc2558884845f17bc0f341398ec226b409c4145828a08bc1238cba827304e4110c761104104e68619275002e002c1108297054e0a6439380b70a3a145c0a0829d0afe160c111801b21be19cc09c8118853b002c39380b724ea050415390c3002e0e4c1059071001e004c111858b21be19cc08cc11912210a662dc91990416455400785091efa088c28e86e7264a1d8a14bcfa1224108863b082bb0ca6449c1108e43001e471c393428d83ca32041138c8285030b0406cc85701b109ee2508974835b0de435b8ef9029608440d642779ec6112c7ad40f785aa03dc89e898684b33dcc129c24d19a108e628f801684330bb403e408d802a0f842804039808e023499f4031806200e2103c43106ba283c2a18a1483e3027c36141eb80be0a5a0cccf711bc206644a2908c83d30b5424e875100ee0de43bf91d283cb08f41188da483b7161c11041cf802a0f82002c00522e107360028774835f0014399419980be45d20c7c6950d4611ba0bec5ff0a8a0c246d441799a8a2234190818e82e305c44498f7482e3117422b8f5c8287376c6ef84471bcd04ee5778add13521cec5784107a2660f5a07bc49d122903d63a8897b03ae052c1b886b701e226f440985530a8626c44da86f90b2626a40918171263e1e3c33c87c91c96144c95840f18ab2204a01bc05f091e19d443d402986aa2222002c029081a00a4002841f04ed00a60028037189204ec0148c1a806f04ec014840902f100a60028029020e09ec1704029827600dc07b80f501e20b1c0148143033100de2d680368287168c0a140f1827603dc2d180f5000a03c42048c0d186a30bc0a1c16b062e137c0d3863281ef001407b413b800a07345f6840905bd03d601b80f500924a6a07bcc4908120b22078c0f5008e00dc076833d00f603dc07886d6800b001409d8c27028610845f8824b083e316209dc107027607c40a1413b828610840a1841f027600dc5f9817d1866035460f823d185105f65f98247185104ee0be803709ce19a42eb81cd02761abc0d786e703d2305c1228be68277073c01b81db02762f8c19d824317cd076e12281e5039f0fbc3b587eb0b4600dc06a833d039a096409d83e309be0934604413b82762f820e6c421028506be1c980f482fb05f401b85b108ba31720bec0370b7216042738669028603d41f7876b0fd6117461088cd088a313c0499083210214c423a84df039a304407b91588287041c170845d0551042e27781ae800b0014083c037082605f2002c005006e042c60584f3020d042e0858c61100e1fe4002814282170014267810709aa042a0a1c1cf05c1041e00282e1095a0fac0a18107100e1fe40e7c1cf040d050e08e80370ace15a42b28c2d207a043494191e502862dac2918bc2828703d401b810b008e050c19a84f51859042e07a8037252e302a002c4d1000a1fac3b5810a800b159c2b481db096e12d4002857b07c5076e40387f902170fbc0ed81cf0216107c16f41db8842109416440f583b6117c07a41db81ea076c2318c4483b7104c170803702fb0acc16f84ef21da10640bcc2390589042e1f781cf17e503d601b80f517f60a6427a8bfe820f198c08384bc81eb0aac129810b180203d45ff813b89be07ac961410b88120aaa07ac413055500de10c8413006d0236056817902fa023201bc0f5006e0a74085845d04521114627410b806e042c0ed82810275079622e8c20806f03d401b81db17fe31142258c3d01260a343d18229015a02c4605804904e20792146c76b0432042c0e7827b881230ea085c10b17d6108410c413b88ba3042085c21908ba10845fa40f581ea09ec03d8037051a2ffc6228c0b008e04ec08582ad1881042e0ed870f0b4a08649b2880510824d74181810a855b01ec7e0413b84f60a3410c803717fe302c07880f700f6133c09d428d88ba304401b8c07008e01ec1468fc118b50a3687181da84f703d410c828d184a092c13d428d83b60a06146845d05020862146c1cf20ce1f9a140c409189503d610c8281053a03d4146429d806e0a6622e8c06851b11745fa4281843200dc5ff80f517d509ee20f8c4283cb079460c4259806600ec5f04253883e301210cc2a904321174170421984a6076c01b82ab0096096487683e9058a16cc164841b0431096620c841b0592159c2b482df09ca101414e880904ed094e0ed84cf09ba0b8487682c504a6106c16f4253883208e612282c88433091416f4037806e118c1544037806e104c0f8c41f084230546214037843210240ed803708c2312c26e81f08433107c2308c5c840f10845f541f182da07ae83383ee83d307a45f1824d183d07a6121824117e5076e13d81db08422fe20edcc2b083e)) (q (ReplayFast.packedGroup 6 0x966117803b04b21ba437681830c8d096601d813280871064021422fa1da05c2111c03b0dd1066601d825905023784111892108320662111c2811bc200042dc8393044608ba12cc03b19a23d1c3748259046a1b8c76485b904e50a060c18280852704747348825061e3d1c43c8f3a851b10647b9403b9286106c7a381811bc200ec79d83050206109400b81670fee3d743c88f728077109444c803b25263dda01dcf5d030237842128f730b4600ec7a3831f0d9e005c0b384db0a3e1464474428189e60cec0a04255834e3d4a059c0010165094e12c8f468467094c7a3422f81aa3dc426a85b900023d4c11784ef119108be43c8a9b06163cea111cd6303463d4a0ccc11d036e0662021cf71084a04747bb8043044639a4193819983323d4a111cf5d0b6a00041c98d630fce1fd43c6926d1ea5010e7ae8f7109b2041466880431e8d087e32487830141028e40f91ef014508263568bfd070d038e10b80e2840f0c6418b83868263072412a8435026100fe01f82e283c72d6c0f18a4b16ba274c3a988a0840b0a9401b41f98a462ee20f7c66d1c79076e1818388838b3d447a784471ead06be98581a98282008a06ec2a5006e0372090c45b093d025604a84190ca904460ed800a812b139427784050a36042c00a81e707ce0f948e78121012a044473a847f00560fb417b88ee8243048402982a282431014085851b03ce014c048828510f5042e029841b01fd014e20d8052814f115c21f8f6c80a7014c83980a726de06a4090804b02161a6429987210a91048639a8053078d029e029804b08264aec0d780a7024106be02581df0f9506a602984190d89014e20981af009606a420c8405233a0714761857f00a6002a0e2c5370a6a1cfc049937b0e2d06be85a81a9230e15220d4c099028d05fe1908323070d04465b5922b022214d20acc5070aed051e0258908812b473c04a41458002428a098c2ef00f9047e00082a481eb0afc52a86b914d503c60ec85d481a703c407a80d3191503c6078841f1c0903d607880f4822f1ef40d740f1891203c207ac4211c0900860108e5281e3382c22b8e0481a738241258dd6819705041c34037808a00da04bc685070d00de01b863b012e2d3c85a805f05aa26dc06582d500be03c44d580f52162034a078c05f025e034e07889bc8197017c01b82d5012e26a4065897b0c7642d44db88130aa6147c14b40cb806e18ec04b8b4f06ea42d402f82d5136e177c3a7851502ce075c07a89ab019626f440981231c9e26cc36482a10a8626d2065c097216a017c01b82d5136e18ec5a783750bbe1a0424b88d4812f077c1e2807b002e077c85a80370c76145402f83670796461c39b81170b32452c065893520e20e24069817f012e12240e28813023e2c5c57785df022644ac079411f80be047c2ac8a3c823f047c2ac8b1e823f177c46a8679022615645794117822e083c03d80371462461c1b390b500be0b345718ae715d2177c1128adf06f6081456e811f0d02122446a411f806e0b348b2807b002e077c28a805f233a4dec3048ae109224b6208bc07b006e005c0ef90b50a2a017c166800b15c600d42088ae10922082201bc05f026242d401b9325022d00de02f8131216a00dc08bcb1d1026017c2ac8b14806f045c01b8045205e45e41c4832f1c9500de85a8117026209940a2814702b20dfc08f8017083e00dc0994159822e09940a28147008a017c0988b1b15e20dd45c49325002e2c7440983b511710516022805f022e04c458d826515e20dd485a800b023e2e249928017163a204c1da88b6823f017c58a8355205e03c458e411780be204c08f80b1022e04c63b285151266194a08bc11f00be269c57f81171472077485a8b1512b204c402f8367028904c60ee805f137207440228b4f162a12543a8857710321f344268131028b0f343ad8559163904c60228b4f00be0e0c1bf85e915f20b6c119834e822f017c08f89b9008a2d3c4d3816706f201dc00b813109061b6c85a8b15092a1d4408b913506f6048c2f44139839a4a22098cb4f091242d40b3805f162a25bc3a88559226a2c740918af1025f0dec992411f80be462c965805f231615648c38b1c822f017c57c81f9163503ee108883b0e5e0d4a067d275008a1d841e590e903860e140678221001602dc07d81190cc22584111811710c904660d5921702f903ee87486e721d20e14110800b016e1acc06787610796077c0e190b524ea005c02281190e0a194c07d84ab091202dc35988fb016221244d48aeb14662b743af8af08233002c05b9251146a233c4b340fb890a03ea070c32309a5033e87486ed21d20e143b083cb037e002c067821f043a162400c801b04d60bf2067d0e9070a002c05b87610796077c0df90b524ea011406781190446006c17e93570cde14ec87080e0823343a41c2800b016e1d841e581df216a49d402286bb0b9e161c83a86fb01c103ee09888ff04ea1b9c0ac40e1802e29bc2de820700ee333464e829312d901163b09275002e0384022800b03de03ec08c85151f4206a4359811f0d8a0e141e581bf0386077c4d3913311f6181c37e812f07b219c4243412f80161acc28a86bb0732121a08fc761135a02da08ccfa1023215fc02289f70ec203ec93a8017215a43a428b811f054a00e406c851d0581047e022800b01f6448428e82990539) (ReplayFast.packedGroup 6 0x54e2d886e301a222a485a80150832107c2f281f3105209ec97f84f90a91034600a80d1095222aa068d0b5013e106420f86e30b621d6c0b985c701a207cc2e481f105420ada0a0c1e7210207c2073c45d1a29027e8c58425081a106420f86e30b6243fc2e385631732482c0f99081013e039c0ef880b01122172068c75b002a103420f817303ce00f40688168804b075401241398c3e1d3c326412989560b62073cd0d03ee228a072c9f70252148493a894f000a145c09c80e515362af40a6898710321e4c03b86e081cb49d4290894f01ca04a428b8139000a05040918b59130e206c0b088150faa053424e87531222078c03b836d22ee0b4494380e713e2018434781af03463df48aa913305ae2d4412883908283001424e894f130e206440d879302c2436c0da807702dd04e60a0894f15822d6c0918138825349d40a98a0113ee04a40cd81a882a715b40a986fb133249d43b081410252274c01183b11362455403080450b2a0aac1c089db111227720a9d2750ada27944cc81410252054c4e941af972a0c1c5a9419b93320ed44e94139808a04e2002c0bd24ea02f4022800505e607444fe40bd817a00140fc82e5033502f605e9179000a2d7405e8ac314c606bc1d3888b170d07465318213028204e603b893b190d02f65db80bd177215045e040bd800a1484291819a800b02f417a8bb3061a2efc1b782f717820bcc4fe8ac303a2254c09c8a6300ee00143948b870f1e1f248d882d70a7615345db41398a4604e217ac51102730bdc5e082f5158502f617b8bc115862dcc1bd855920e62ee2002c18d077e0de403b874903a21ad40a687291dba2ebc76b81390f1e176c2ee867b017202f43ea80050a5a17ec8b742f7a1620c34531812f16e60bf45df87d305ed0c3656190490aae2ee20fcc1f91585066e0cd86ad0282084c1c343098176464a183c59525bd0bf617989fd09320bde85a8bb885eb15645dc41f98aae07e2179cac3216a2ee48c3855917810bc68e2893085df050410980d285cb1be485b402581760092171c7250e5a1932170c48f00750b7e20980a284131c1c10440e581ca1a8441342c5854a0b12155c1410252034a095c3f70555018e10e80630255065600a819485b3079c0f8405d8b720ccc02e42d3817a1874078427782be09da164c037190e3324189830f19ae466464e4217801e006410b84b0855b0a7c162405b854a05b4414400380b6107c16382c5053e2ed41528003002a0e243b283cb105206fc98882ad067d0b1e0018001028a16d44368011083e0b142f7805b26420a8c1c48765079620a40df86292622073c1799304858b106401b918b0162140a160c41f0c5220a2055c51f01550afe64084e31955090e4858243048231ea052c001014a003c4a842bb90261574585851b162a09662ab8812846746cc8e9422f8702033a0bac175045e0c74119415584b20552159cac70ab50ab617988c503290aae029842685533944125823f19510a763fe8e7485330c946ea4295824a09a2149c293070e008c1868df885270a4c7c683250f310a4e18586de81c3038481c416b874e05aa146c74f1225027e228809e838f071c3634259840e235a01ec57f04b100c601e803084db16d487f41ed83da09b2071c00101c507960f2909484b3162c1fc4255808e182a129c94311f908ce183831f1b5508be1c38799060a05d2111c11f264901e603c80fe83f7104c01d4095882600ec04a841b21da1b12085c413021506de4cf8ad10b8a2a420d3c04d006e011c15241958bca2292015c015005505c6317862b0c5a22fc860416d8e724cea0b5c18d237d04b61878c86825745947218484821b122404a40b388fe00ac08688ee814700dc01d404390be3f1201dc03b0146010c20c8f5d016613747bb85ad05021ba2059c04308321fdc051404381663dcc021803b19a2096409680d5025504b66f080a31eee05b449b40b380762484021804d01663dcc01d8232825709347a340a38076028c0b8812b0132094a095c259014704ac01d8cd10146378420c8f5d0066088c2d690a91eee0c0c1988f531e763dd438881948257028c6f084191eba010c27686251eee39a446687f50f5200ec6688f5d00663dd48358f52814700ec66880a302d63d1c095812d000202642da83931eba231c6b1412d825610647ae81b71cd20a5464f412b80763344051816b1e8e3dcc09582451cd104ae04c81708147028c3c481a71cd2047409687b304aa04aa096c1a7007604b42d888fe825b010c27381a701461e2401d8cd1005e0a4c09681031e7621e437441a782e205b601d80990832094a051c03b19a200bc02187f1034e028c3f1878b03f60c0c09681031e760ccc7bb869902d907ee8618170834f1fc401d8cd11cd2069c122828c834f23347ae40a38fe200ec668802f01463ddc0b68099034e3d1a0b6c16d1eb9069e20c824d1ee5028e05188c90086139c87640a38b7242641c9909b1ea63dd4138830306661c540d381fb0775010e02180a31eee13bc117429788322482139c67121fd028e051822f9eba11747ba41998b6a0c0c10540a3883200ec668804309e237840178f711ee6168482f8f528087028c6f0822f033200ec0218920814708bc051825980762482051cf7103323ddc117841904b23d7426b859b04e6011c7348c9f04e2028a139c4191191)))) (q (q (q (ReplayFast.packedGroup 6 0x646019842681832aac56c8aa101822aca00ac01503210026004860e807f002401f42f78012242204fc009013d039600480e48167005405941478012051a01cc0090071063e00a818e8193002406442f5802a203a179c009098503b600480ec85bb005426042d98012122a168c0091219099e0048266857f002448e42b780120b720adc00902b504d600a8134856b002435042ab802a1a4a0aec00902b9079e00481e685530024411429d8012239a14bc00911c50a2e004847a845300241144289801245620f0c01503c106ee00481ba850f00249114285802a11b213ac009239509ae00490f4815b002405640b1801202c212ac0091315092600489bc848f00244db4243801226ea11dc00913d108ce0048992845b00244e0422b8012272a113c0091385088e004898e843b0024503420d80122842105c00913bd07f600489c683f300244be41f7801226220f8c009130107be004898c83cb00244d041e3801225e20efc00913c5074e0048a1682af00244f0412980122862090c0091399033600488908153002444740798012266a019c009095500be0948009a30e002437f81df00f200cc01790b5056500ce85a8548805f033400a802f216a00cc37f8009091e02a40ab907c81cf18fc09040cd819a039a0e8c0af049a050a0e4c5b50be10646100826d073d050e0c88cf50826050a0c8c19118de118467e41c5809a0cc494c4191838a02bc0c88cfd039233dc0a18447082633d20e4c049028600249b441c5883e050a0d9c03d00f9068e052800a8287050c67a8cf908a633f20a1ccfd19f2014c0a14191994208fc666415383ea21220a1c45b18dd044636482a10321042e8c5922301ff1ee408840f9a18a206c0b0823281cf1bfc004907c815f02bc7f9845d1fad02be7f980530242104c7f440a3864a3f2a045cd3309ae138c718408986061ab203dc07b024a11dc0a9407b898a008a02bc05700f60224113822b1286333a044c057044e23aa03dc057044e08ac10788eb128643cc49f405780f6250c02b820f10ba250c02b82311cde250c02b820f09c6079203dce8301a5015e15f8ca2806700bc01986ff0012014c073802c8067482c004810b005a00bc01d823d00661bfc004808880671174757402f8dfe03fc004c84f083e02bc20984a70dfe01ec8c5800b0346133c251920b07120d541ac80f904aa06cc1389187015206dc355820b2536160484080a3001200bc01991fb1fe500ce0198c97198a3474687808b19c900ce1258033205607bc7d6875700ad00be0e2863502863e0c79f802f0616015a051c66d0146071426482888147092c32080a302a6111c67b812519b906de34f845d027d06ce07c841f015e104c37f80370bfa3bfc0d7c45d0d3d068e2539187056503e620f800b03be104c37f840b01f241c445385890b5102be8c38599015e068c0d784a7091201ec1438963036620f440e90c523ad06ce14691d70fa6155459541af815e0a1c0d1807b231606bc9088a2a835f068c8c581af23fa2e020d7c1a30912462c3e9920317bd068e0d184a700f6462c0ef92050b32482c000837b053e128c12881af14e22f645a28b791746084415a91ea835f482c00081df06f6166490284a70dfe12240d7860d083e04fa0d7cbdd16922df4425828c8347077c37f8505034616640ef91f9043906a62ef88bc8347107c005413f85524832084c13f26560424293419b813205ce02982a4820700b4081841b013200ec20c816f82de091c1248d1282df33b41258fc2820700b414b802d083a250c44c402d805a1034802802d0076103c1258d0281472a845b4855916c500b601d802d014640141258249047e03f46818fb903a63a6a051d007005a05bc051803b020600f480481730ac6066c4118fd30e22239c99282231c9600049a9419b820605cc360816f005a00ec471803d20121a0447393251c9606a43aa4173808a00ea081c949005a00ec4a18d03020643741188eec8207252437680db86f6000a02cc38b077100b60d1802d1286340a016c03b005a092c802402d9ff201640cd81a300020f4c0b7803b214621b4312803d001e00b46c58e1d2012036c0d4887d04623bb405286671f2a05cc08187c30ee6021c1168f22835300f480486251c3a0c947e941a380763ee412982471a05066e74d803b033608ec7dc419b9286340c01d823d1d3505ce1a583550f423e520b7c16f1d3601ec01d8017047a340a0b7c6ff01fe482c044c08920f905a601e83488277116422b8d78816b11641218454812f049c04b40358442175c2da826d006a41cc05a9045041a45ec1e383c5241609e400880130e6e1cd40df81c106c604ec723828b04d504ee1d0828505f2055409d40b5897600d41e281bf078e1cd4110826d04f2005403e80b507420bb42b185b50cb20f6205ac22104da00d41e38737078a07041b1807d0b6a1b044a580b482a7131c0928799064a37ba018c03103f902462068090828305040a98387064632020a9c321064a32aa0a0c02306a20c9c65040f191ee0a72068c61f01761274078403f93e609d4472803f02460ddc069409f807e0de44f9403d8832107c06885b102a607cc04f86e3115242d400a8425081a19e42eb90ff02e6158c3608141239e0fb401e90830392070c0e5853703661cd41e683671232472c48e863710a220e42aa8561036d) (ReplayFast.packedGroup 6 0x2cc01b801f00660aec3068009003e08bc30990a7057609240f4851f147900ce0048721016600dc00f822f0c2600cc15f83b3075900ce0598037007600cc2b9806c806700240198465016600dc063801f099e04dc01c85af04fa237c048842108120f8c8f481eb0fd61dac92e81150126399a01cc303007206aa063c10d05bd02ce01b83030856279c4aa406d809a01b400581ab014a2552036c06d035502b6004827280db001c4aa404b86aa072a023c06d0026011c992804b0d4a1d6c51a807d0e361bec0b740a7805e0a7a025c0a700da0044017804705ca460c3ad8645009605e2053d0b501170b942a5406d805e0bda034c6a5238d019601e8954805f014c034802f053601b41c9886d0afe000c89980650a36022a032c50f04720192036c0090536000c8998045005e0124076806c81170024019406d840204c44ad823921e2146c0c8406980a601240958276809b09a414a82990f3100be026829b009204ac00490ed216a048c017404d809204ac0348276805700b4148808a80430024053806d01da008401d85b5009a0514206803d05460884136802b20e609e48638fc103ce23cc059402b8012013428f8523038a079c301802a81572e2408440a7801201b401e8034805700ac08780b2804301b4026909f0012106403680ed1b1216d4001804521fe0082036c06d011e0812036c03b083201b400f84531cc901b6036822904ed024e047806d82a601b2042c1f5022101b6036841903ea007c042803b01ce002415282ba810b104c036c08f0bc5007e00f8cd50302021200fc06d003e01b404980991e95024e049824d1efd01b6049806d027d024e04280ad0126023c2814093810a013c20a8767080e00ec2758459014e359c8a280f1053d02160558093010a3352055c0ab0132024c20c813e8157024c66a8f4b015609347bf80ad8832007a055cf4b1cda024c1208cd48127005c20d8f631bce061c2128f7f0d9a218404980c71f05024e00b8167030e19447a58f3f063e0f540558f7a810b379c00f8f63010a09c4058801f10910216736806d0e8a3bfc01e8f82803f3d8c0af85e301260124056401d90d2341411e8164801305c4004801f003a021200fc655082605c40048149003d05c613d818b033605c40ca800a833700241628442832b0024162418f8b121604348418b92920004827818b10e5007620c801c83170024151404186060102085c0b901d50026085841f12920024085416f8e060dec380416d9cda398c3888e6e8217062c3b2810a82af1a0c09287988293062c001408f808e03b417b405d80ba023a095c0930159042687483c70e6e042208cc12b19da04642098cea82570464675848900a60522091d1330005046667983df08ba33aa088c03d0d8902d6799811106f604642878017016a109c1fb81e702de00ea05ac3df21da040c09580b48233143c3ac851704da1734353837b20c6044435e8c9b05d22c3c0f941118a1e3ccc01982b306f60fdc390818f022103fe39892d70e5e195a07ec7210dce43a207dc9230455036e0e888b681a30b3c06840bd899e0822012c2cb004902360e081c680c70b2c07d405b8606046200ec4130ca9006624e901c800700740148003088618a401b917d037e1d94022805b12d21ee400580ff06aa006202dc0030052007406d803700020a945da829f20321d942218f330c5605b4988832f05d60bb444f808c803b000c014801d008a0a5c85a805b059a0b2c005820d04aa083c031837b02ae49cc12581ac80c7016c022801d059a42d4165820d0006005c142800b00520aa41c4835503ca15641d3829d205e08ea02dcc5f055245e414e802906fe000c00e82cd0596002c0f291c122420ed432d400380520074022803d00060a5c02d82a900c645e41bf829d21ba1a0416682cb03ca055c1da82111dd5018e022805b0052000c15490b5052e175c1b3801d059a0b2c10681e504aa0ad42a98751024602f4727806280b7000c85a80450ac600a401e801d006e000414f8bb504de392c14e82cd0596016a001c029008a00dc0018001176a0a941448029007a01140018001006e0a9414f82c101f904be64d90dc81fb48bc10c819481b700dc0cd8029803a0b2c01440638a1e0872014c029003a0b3485a894900b708342ac81e480532524992829c803b018c02280370052002c4a480db12d200f4163829f0bca17ac20f805b1052098c00e402980c6011401490dd01b7036c4a4402980c600dc3dc876522fa252422180ff037e00a4314801980320a1c9824063a16a018c494822a80c742d40228297055a075c16a8a4900ee04bc1798b290912124c3cb8b3500c603f2097c2ad002e075c16a8a4900ee050c0f0829d025e24ac15483a711162cba0f0c1e103af011414b8121055a07e4112822d03ae0de42ef875104660af414e932506f60aa409185531c9e018428781fc844b177c3cb823104490ab68bc829d055a0af62ac8232855b45e414e81e18ab224aa0e5c2f905f6006c9344131857a0f740e5813080bb078402e42858286092c05741cf9e02138c6e040098dda0024001401d800218a431781cf050a0bb4162922f0559002600085eb001200f400e807d105218a40e782ad05da18bc917401d80020b12004c03d08320bf44a48625003a002416242fd83062522048c41f012104ae244812b03cd)) (q (ReplayFast.packedGroup 6 0x2d22030c0030032081429080608033006407c90b5168d03e600c8557152903be1c2808a81430ad424b90c51032069442681bc8033006405090b501f6155c09a40a1814215548bc80b98aae2a5a050c0a10a462a42050c52322f24bd200cd0b50032018609585570245006600c90b50bbe1d3c001806104562a4424d81f701422d243be877b0f0242c49b1884d0faa20f4045836706fe19341718b270e5e05ac36980ef1659018603085570465018624b800303b2155c2aa8a9726c60d9c07f401981f21d3c2ef90b50032291c1158379206a08645a080b906f6143c045813d00c102e60b88a46803303e40bb81e91136127415a818308ca177c85a8003130e2724398801901fe206440d872f0c32186c0da80b906ea04844088839011619242d280b5148a465447084fc82ef0ad407c874f0bbe030c1bc87970432416c116817703f9060e07c85df216a000c0c182b5031607a445982268317125c06182d31481060e523822b0d3a2cca090c1a306f20dbc0f740f9a16a000c090818b025607641bc849901f105de1bd850f011605dc030417184562c9c0ea92ec827300840854135846601dc50f40d18176216452a82b700ee0342083c0bb0c3e1eec84b8781106e436c09c859714e503b60b8837906de0592049c0611776041c4608b708043008401b80930157023c15240938156024c0008b888157024c01080ab00020892055c0ed01260cc400085ad0042069c0c182010412000c12e825f01c61acc1e380ab1f8211cc09a821b1195060e01b802081db024c00090728127024c28d8021012613c407681450b5a147428f81831162022c1ba93250e5629ea0c1d0a9011603b4129818304461cac344422386ea022a0c1c7070232088c340870f1602099a0a2c09309e203b401081a7028a094c37a824b0eb9024e0c190730125089613c80028127024c0c1c18311b5024e0498021034e02aa111c24b1f95024e0768409080a07ca010c02101da049a010c2530126008436240938042024c00f825300aa104c22e8e64837706ec85b421f809e364a07bca3d01ee092210ec001011507de24d860d043d078e0d188f8830b122428789d505b105560aa816280470c6c011415d82ba0de40614175868a05d4045416380fa022a08ec03705c1042e12b8349011503de0fc8b1f03d22c62065c0b1006a4c6c065861104b1032e29f85570aea289c300854f0df2289434d8a2d01ee030e0f190b50aae07da05ec9f7011500ae3658575099e149c2a986830056078c0af898710322054426880102162884364816323ca0fac238934d144500ae01585530d060c0c0f1815f130e2064426810b1442222c433906306ce177c31b402b8aa61a0c181802b0186061440b881b108620e405e8867145e057c24e842d102645541d28a1e817b1a0c06181851032213426786cb06061ab40658799060a154431b85df0179030e2a981e28057133c36583030d5a032c08e85750d0600ac061836b00a2214c40e81850aa2088a0c2c9870aa2039a061c55114ad00ae26791e52612094c1fb8405081a030c01540cb8d06061426783030d961ab406541858aa614f41728a2682170dac028408ba16a022c37840278556009c0c2406f80de042a0dcc6b706de06e210cc2530231083600b81188103133c04040a7814e0a8a0f8c04520a2000a0f7c16503e2034451f41a386f2192a0b8c10d06da061a0aec1ef06da077a0a4c15d000904062ef8292816300d40fc405f83f228ec51b85df03b203fa024c07702e100d6058803501da068a01ac1a30292017c01a80010091017e01a80010dd50126080886e806b09c4024803d006901260d1804900be007c138820d0506086485d81490d520c0c10e822519a6333c4358cd6844b017c138824d23de3c4a10ecc87049a379210cc36711f9083602f801f03a2106c21082191e9d008620f80208347017c09340b184e202c44244149805e17f2093c04f0bc502f60738127000902be26f869e810307ac1c380bd0292068c0574055803e00ec109820d0002430c02a802f01010866229803a842700ec229801e841b013c00f803b08a61a7a104c02f05450816306801e820f409c00240c19cea041a004c0090181072600481c8802b002400a4035801200d201fc009007d027e004809e81cb00240724005801200120fdc00905dd07e600482ba83d700241094159801205620f3c009057d064e00481928193002406441e5801209b20f0c0091271030e00480c282b700240ad41d7801244aa0e9c00903cd072e00486c0838f00242b141c580123f1a0d6c00916e9068e004923c8337002413a4195801243fa0c8c009171d062e0048a48830f002453b4181801229c20bcc009043905c6004820c82df00240f24167801229a20b2c00914a5057e0048a2a82a700240e94129801204a2090c009024105260048b68826300245e6412b80122d12091c0091525045600488ac82230024457410f80122f62086c00916fd033600480cc81530024054410980122b2a078c00915ad039e0048a7881c300245e740c780122e02059c009172102be0048bde809f007c057841900a6013c20d855e815f116c0fd40919f021c44057404fa1da04340fd403983460132019c2a5006e007c0d580330072024c737403986060c8c0708d372532013c2308e6480670a9428d80090e42) (ReplayFast.packedGroup 6 0x4d4017825306ce049c0f98489050a0d041d4890f056a080c08482d500f1049e09a802f024d04de28e851f026a00bc129813103b6002c1aa804d05260a1412581250339026604c81358a3e05cc00b81b6826300b410e8017027e06bc10e8172803b104c00e412f80ae00bc10f412186064a02012c2a700490346153812081270a9c0684051854e014200dc2a70036024a00cc1850031048e1538122801b0a9c00640c181820062013c02700310206181808080970c0c02540b586060a9c0c7408b816a022a056c303015904b600d816c80130c0c004412b8606471a001c2a7000500a6153802882530a9c097808a802b0054045403f860600fa08ec3030591045618181ea8223096c00c408d854e0232087c2a706b50436181866481c7022c0718018820b0c0c0f6410386060a9c1ab40ff9236006205bc303016d03c6181856e81d70c0c0eb40e992060062073c30323310386161801881bb0c0c14540d784f20062066c3030e55031e1818e9e818b317c04540bfa36a006205dd1cf003102c61538303224102ae34b808a81530ccc045409d8402022a04dc01b1cd5025e00d8e54811f086c00c408784be0062042c25d003101f615c801880eb07fc045407380363a12038c01b049d018e00d8da880b3006c64e40578036398202ac01b1cdd014e18182fe809f0a9c137404980920602021c8f103f100ae0ea802a8063006c0184033800a177c135403180ae4af2011c1810bbe29ca00dc02103ea018c01980310036094c0fa823d047e008c140808f0cee1c640d8841908c22502019c031006e006c0fa808b015606cc0fa8031006e094c09f82a5028e11744934031806200840114031803e006c12981f50116008403e803d00aa104c0d7402d8706022a011c023007a00c411e823f005900c6011803d0036094c0fa80310c0a09140964031803607d41d1803d11a500b600d82530341006e12981f500361064362801b00a600b400d83cf006e013a016c01b00a6006c0fa802d09ea0372016c08b0036106412981f50066196a00ec13b0085006e12981f50036022c00e802d050200f432d832101b21642016c01b01160084011c25303ea05fc0d5823d028500760fa807300360084011401b80e200d40fa8059216a107c20691cf00361d0c08e401b805a016404386ed0396094c1968303006a0cbc0fa813700621e9c3f9921d0602007400d88cd24de220a016c05900e2021c206841f239e42d4197832d060600d41aa802c80b3094c043832d060600d419781f5026e00c43d287e10cb604fc04282150e2201d402c921c80eb07d41298087065e0cb400e8074810f094c0fa86c5004205a203ac30300e900b61b3808703a600b2043c1f5193e015c0e981ce80e3000c043808b00e200f40fa8021035501c60108003010e022c03881f50356002c945801b032d021e001825300e20cb40fa832f010e04bc20f82131105021e0388003003e094c19681f5065e04dc181803500621e943f0807511da21a4042921d07160ee43888214810b0d540054075806a094c0fa8c9f0d3d01ce01e813880e300840fa806380c6042a011c2530116008c069832103ea225a037c2210395018e129808480470c540114061a47e487c16e405183be0034105402b88d20c22000c03d00021894036808a804b00ac00c802506ce014407e83850dce0e04045802100c606b428e8005012e0f2407082f1018d014601283670056003400180190aea0ad40a98187026201dc0288728804b00ac058800d000600640308153030e04c403b814d004a0832030c0610a3a27dc0fd4061802e08840e8806101fa039c0af83b50179018e07e80e702ce0e040b289310fa220743a680c3056a12642bb406186e602f2012c72b01da09940c880f101760f0c15a8575031a07343bd8309004a027404d40518f2a05840cd83088057145c028802b001a000c00c82b502a60c243be877b02c21f3484b881b00c21b240ac84230542143c0c9406182a603b4086814b00c5014600685750a2e066a015c00d0a2e061a006c00300320ad42ba86cb0ea203fc08785771032205440d87cd109a425c0b0800d0186044408a80bb00de03a4075807300c2143c002802b011602d407681650422018c16d805110760abc0a785dd0bb619f43108aa680c3030c15a87510aee206c0b080bb01d601cc074806f022a044440a90971032213440881670d6a2574062883b055e1884311808700e20934368867900ea197403085ab0206104c20f859e80eb1ad427d84fd07e605443b640718d6a045408882b50ea215dc40c8811040649fc33c85a100c219ec39080e680c31e7c296877302a213fa006c00301fe0ad408787510aee206c0b08815212e2064426881100320de418480cd015201840bc86b5231a080c96f927f01ae2e2c082865d0b4201d4038895d0bb603141f9852d0ffe188405f800c80c3043c07f801900060ad43a8857710360584184850f000a154403081288247000c00b8054823f047c045406180c205ba087c00308ae007a07fc49700060ad40d4801881f7455400c40df86f6022a04fca290aa228ba04dc25309121b6c1298489013e02e4992809b01161cac0f080de81370a9413281ff078e029c4318737013648ac10b843281f3043c1bc8180817303b424e81e280c3150c0dd40198032148407e80610172))) (q (q (ReplayFast.packedGroup 5 0x42d4010841f002204cc01880230a4e03240028019001a1d3c001801a8047002410e8021007a004420f8133023e42d406f804703a6079c07480030259004601e8163043a04a40ca80fb2521003e2da81f080130084129800b00124c940078011171243a41e283c70082031c0e0873712ae01741b0864f02550046007800912aa036c008821901a6092c0514011840e0742007c25300120f140e080c5001602f4992800f20e6255c04e80250a4e008c359801100c2058a011c0c5017a0024839800f0116149a008c2d7018a02f483980a70016255c293802f041e0f1c39b83c50382094499286b3084e142c244921d0222000c00880230c3e00ac15880510f6e0db42c24025801203144ab800f21d9008e30f80c3129e20ec083809f0aa6008a007c25300120f1c3a380a704a22e24005820f264a003c28e90730006067c04a812f084e007c244861f05621eec84b881d106e0b44843828d004600ac133401d8e96007411b823501a2041c049401f804a03e200ec61f07861ed4015883b0e1603d408b401181da00940248218801f002428e932501ae03fc1e28085010e06fc0e0800f013a01d400880a90156232c04788751152046a008c00901fe003c06280d701c600bc28e8011003a03b416a815c803b086400e824b1f790046004800f04a6031406d80d701fe038c992851d003e04bc28687110122093466b400f801203144ab40098012000c0088009001e42d401381230016043c0468033016202941c0804d01aa1492019c1ab02fa04841aa8102804f0044004800f22f201fc0d5837f0162002a008c00900060042004c00f006604c401380a7008a094c07d800903b6002c142835500fa00e43ad810d024a0a4c3cc824b064a322201cc0890752040401c4009808a094c1bf917900fe0024129800b050a0b5405283a902ae0372004c009050a0e9c1da80b2807302040024027826200cc07d800f008a009c00b81db001603641aa8a65022a177c0794027a2f201fc0138112806703ec00780110066236401c80e50dce12ba01cc00f01f6004401980390eb6041201cc00f01f600440198089007100ce019838100b500ce04d8063006645e453285df022900ce04483a3004f012c0054011801e03bc016821d054a005c031809b00b2051c0578032801f009c0018027001e029c07e9179026a04c40ed800b06aa02d4817804d009e00440344027801e42bc0e080a705ca03f48bc8099026a00bc09880fb010e076c01380c102f5003e04c8135005e04c428f851d00f2076c001800b06aa007c08480412536003c39e4109924a11844b540798a3a04c409b867901f6143c28d851f0132) (ReplayFast.packedGroup 4 0x42019c0770065004e0dc8012800315440004037806e1564012403986f20462000c001008500de00080f68067000402f40318002032a017c001023900b600081f88057000401b40298002033a013c0012539009600088128047000405b401f80020da200ec00101e1006e00080e68033000412440158002091a009c00115f900460008b1e801f0004121400d80022bda004c001162d00160008a3680070084032400180121094004803d0042000c0048221000a00041ba80cd030e030c16a806c80030004004822120e601b4014800d03ca035a006c221083e103403980bb007d0016000800900de000c0ee818921de0b9c379806702ea003c0364003801200041109073021605540e381c9013a01d40f285cb018a001499283c5014e035c48081c10386000c00f801500d609840ae850d05ba02e400e400580120004110810b03ca00bc06b8003043d0006004842500121bb4004803d0832001400686250b6a06640e281e50002071c0e580030026038407d80bf00a60bd40ed85190a3e107c86f828f00f60522006c021000a002401e800d216a06ac089841f04fe00f41b38419000602b405f803105b100360028009007a146c15281ab083e103401e827f0226011c00180ad028202ec118815b012d0016004803d06ce106406f802d043a)) (q (ReplayFast.packedGroup 3 0x244c38819109a00048bc8010800300140038003004200ac000802700d900060098035000e00ac004849d0076107c93a809b0a3e0002004c013006a001c002800306fe0d9c01092750056002400685df037221543d58071041e002c01e806c800700d40109275005623f40018189003e015c011800a800f001400b801d005a00ac02c8145005600bc02c80a5000e002a00ec013006a001400d801d0056000c10680830065006e015876100520e0435f80030dde006c4ab4005818a00d40188253043a4c9401f80370012001403b8038807f00c410e90e8806300ac00b8059005b01dc0184013806a00b2008c02d0026) (ReplayFast.packedGroup 2 0x216a000401a8013000e00ac93a800f0bbe0024001800522f20062001c007000600260628007802600d400080150186001c007802b0bbe0de40504007806a000400a801b01de4c940128559003100163408005028a0a0402a40058e0e01b401380eb013500060098035000e49d4002800306fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25286 : (runProg 6 (evenMask 217) (s25286,get4 s25286 0) p25286).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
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
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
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
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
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
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h46 h78 h88 h94 h96 h100 h102 h108 h118
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s25286 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3680,(R Z7746 u118 118),(R u1 Z3 1)⟩,⟨Z908,Z4888,Z908,Z908⟩,⟨Z1817,Z6067,Z1817,Z1817⟩,⟨(R u113 Z2739 113),Z7109,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u100 Z185 100),Z4002,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1084,(R Z5081 u78 78),Z1084,Z1084⟩,⟨Z2025,Z6731,Z2025,Z2025⟩,⟨Z2978,(R Z7227 u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u1 Z411 1),Z4352,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1287,Z5361,Z1287,Z1287⟩,⟨(R u108 Z2217 108),Z6840,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3164 127),Z7382,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u108 Z606 108),Z4738,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u96 Z1427 96),Z5651,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u113 Z2526 113),(R Z6985 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3397,(R Z7565 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3764,Z7831,(R u65 Z28 65)⟩,⟨(R Z966 u84 84),(R Z4908 u78 78),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z6227 u118 118),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u63 Z2821 63),Z7134,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u38 Z262 38),Z4076,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z5112 u78 78),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u100 Z2062 100),(R Z6753 u94 94),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z3008,(R Z7255 u118 118),Z3008,Z3008⟩⟩,⟨⟨Z470,Z4448,Z470,Z470⟩,⟨Z1305,Z5424,Z1305,Z1305⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z6887 u88 88),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R (R (R Z3228 u94 94) u110 110) u118 118),(R (R Z7442 u94 94) u118 118),(R (R (R Z3228 u94 94) u110 110) u118 118),(R (R (R Z3228 u94 94) u110 110) u118 118)⟩⟩,⟨⟨(R u46 Z680 46),(R Z4765 u78 78),(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R (R Z1497 u94 94) u95 95),Z5828,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u49 Z2543 49),(R Z7034 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3467,Z7615,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3842,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z984 20),Z4958,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u38 Z1927 38),Z6547,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2872,(R Z7172 u118 118),Z2872,Z2872⟩⟩,⟨⟨(R u15 Z315 15),(R Z4140 u78 78),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5174 u78 78),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2112,Z6783,Z2112,Z2112⟩,⟨(R u127 Z3056 127),(R Z7307 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z508 u78 78),Z4628,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1336 u94 94),Z5495,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u46 Z2351 46),Z6914,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u127 Z3257 127),(R Z7500 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4800,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5851,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2595 49),Z7061,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3557,Z7651,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1057,Z5038,Z1057,Z1057⟩,⟨(R u38 Z1943 38),(R Z6711 u118 118),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u49 Z2929 49),(R Z7203 u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z372,Z4262,Z372,Z372⟩,⟨Z1248,Z5319,Z1248,Z1248⟩,⟨(R u46 Z2155 46),Z6812,(R u46 Z2155 46),(R u46 Z2155 46)⟩,⟨(R u108 Z3109 108),(R Z7343 u94 94),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z556 79),Z4684,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1390 u95 95),Z5577,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u46 (R u38 Z2368 38) 46),(R Z6951 u88 88),(R u46 (R u38 Z2368 38) 46),(R u46 (R u38 Z2368 38) 46)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7528 u88 88),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4835,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1729 38),Z5959,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R Z2668 u36 36),(R Z7088 u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3602,(R Z7705 u94 94),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3703,Z7753,(R u1 Z12 1)⟩,⟨(R Z913 u84 84),Z4894,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z6123,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R Z2750 u118 118),Z7115,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u1 Z206 1),Z4032,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1088,(R Z5085 u78 78),Z1088,Z1088⟩,⟨Z2030,Z6735,Z2030,Z2030⟩,⟨Z2989,(R Z7236 u118 118),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z434 65),Z4362,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1293,Z5399,Z1293,Z1293⟩,⟨Z2229,(R Z6846 u118 118),Z2229,Z2229⟩,⟨Z3182,(R Z7399 u88 88),Z3182,Z3182⟩⟩,⟨⟨Z612,Z4747,Z612,Z612⟩,⟨(R Z1444 u84 84),Z5702,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u113 Z2530 113),Z6993,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3417,(R Z7578 u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3794,(R Z7842 u118 118),(R u65 Z32 65)⟩,⟨(R u20 Z972 20),(R Z4917 u78 78),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u38 Z1873 38),(R Z6391 u88 88),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2834 127),Z7144,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z285,Z4106,Z285,Z285⟩,⟨Z1130,(R Z5123 u78 78),Z1130,Z1130⟩,⟨(R u100 Z2075 100),(R Z6762 u118 118),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z3012,Z7269,Z3012,Z3012⟩⟩,⟨⟨Z478,Z4458,Z478,Z478⟩,⟨Z1309,Z5440,Z1309,Z1309⟩,⟨Z2295,Z6892,Z2295,Z2295⟩,⟨(R u63 Z3234 63),(R Z7466 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u46 Z691 46),Z4785,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨Z1507,Z5835,Z1507,Z1507⟩,⟨(R u49 Z2548 49),(R Z7039 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3496,(R Z7621 u118 118),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z988 20),Z4963,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨(R u38 Z1931 38),Z6591,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2882,(R Z7177 u94 94),Z2882,Z2882⟩⟩,⟨⟨(R u79 Z331 79),(R Z4164 u78 78),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1186,(R Z5179 u78 78),Z1186,Z1186⟩,⟨Z2122,(R Z6793 u88 88),Z2122,Z2122⟩,⟨(R u127 Z3063 127),(R Z7313 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z512,Z4650,Z512,Z512⟩,⟨(R Z1340 u94 94),Z5505,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u46 (R u38 Z2356 38) 46),(R Z6921 u94 94),(R u46 (R u38 Z2356 38) 46),(R u46 (R u38 Z2356 38) 46)⟩,⟨(R u63 Z3265 63),(R Z7509 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4808,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),Z5858,(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u113 Z2622 113),Z7072,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3572,(R Z7685 u118 118),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3886,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1071,Z5044,Z1071,Z1071⟩,⟨Z1983,(R Z6717 u88 88),Z1983,Z1983⟩,⟨(R u113 Z2946 113),(R Z7208 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z377,Z4302,Z377,Z377⟩,⟨Z1264,Z5326,Z1264,Z1264⟩,⟨(R u108 Z2166 108),(R Z6818 u94 94),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u108 Z3114 108),(R (R Z7351 u94 94) u118 118),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z576,Z4704,Z576,Z576⟩,⟨(R u20 Z1396 20),Z5585,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6958 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3317,(R Z7538 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4846,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1763 u102 102),(R Z5987 u94 94),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2684,(R Z7094 u88 88),Z2684,Z2684⟩,⟨Z3620,(R Z7715 u94 94),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3719,Z7767,(R u65 Z20 65)⟩,⟨(R u20 Z922 20),Z4898,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u100 Z1854 100),(R Z6163 u118 118),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u38 Z2769 38),(R Z7121 u94 94),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u65 Z226 65),Z4039,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1092,(R Z5098 u78 78),Z1092,Z1092⟩,⟨Z2038,Z6739,Z2038,Z2038⟩,⟨Z2994,(R Z7241 u94 94),Z2994,Z2994⟩⟩,⟨⟨(R u65 Z446 65),Z4396,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1297,Z5408,Z1297,Z1297⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6862,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3195,(R Z7404 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z634 15),(R Z4752 u78 78),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1468,Z5706,Z1468,Z1468⟩,⟨(R u113 Z2534 113),Z7000,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3433,(R Z7587 u94 94),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3816,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z976 20),Z4937,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1911,Z6467,Z1911,Z1911⟩,⟨(R u127 Z2846 127),Z7152,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4112,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1151,(R Z5134 u78 78),Z1151,Z1151⟩,⟨Z2086,(R Z6768 u94 94),Z2086,Z2086⟩,⟨Z3016,Z7277,Z3016,Z3016⟩⟩,⟨⟨Z485,Z4488,Z485,Z485⟩,⟨Z1322,Z5481,Z1322,Z1322⟩,⟨Z2339,(R Z6899 u118 118),Z2339,Z2339⟩,⟨(R u63 Z3242 63),(R Z7488 u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4792,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1517,Z5839,Z1517,Z1517⟩,⟨(R u113 Z2569 113),Z7043,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3524,(R Z7632 u118 118),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3862,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,Z4987,Z1023,Z1023⟩,⟨(R u46 (R u38 Z1935 38) 46),Z6631,(R u46 (R u38 Z1935 38) 46),(R u46 (R u38 Z1935 38) 46)⟩,⟨(R Z2906 u118 118),Z7185,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4176 u78 78),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u20 Z1194 20),(R Z5187 u78 78),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u46 Z2141 46),(R Z6799 u88 88),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R Z3092 u44 44),(R Z7319 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z525 15),Z4660,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1364,Z5525,Z1364,Z1364⟩,⟨(R u46 Z2360 46),(R Z6932 u88 88),(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R u63 Z3270 63),(R (R Z7514 u88 88) u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4812,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5863,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2635 113),Z7076,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3578,(R Z7689 u94 94),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),(R Z3978 u78 78),(R u20 Z149 20),(R u20 Z149 20)⟩,⟨Z1076,Z5051,Z1076,Z1076⟩,⟨Z2002,Z6721,Z2002,Z2002⟩,⟨(R u113 Z2955 113),Z7215,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z383,Z4314,Z383,Z383⟩,⟨Z1273,Z5337,Z1273,Z1273⟩,⟨(R u108 Z2177 108),Z6826,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3124,(R Z7360 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R Z588 u44 44),Z4716,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1404,Z5634,Z1404,Z1404⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6971 u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3324,(R Z7546 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4880,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1787 u36 36),Z6007,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2695 u84 84),Z7098,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3637,(R Z7722 u94 94),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3760,(R Z7815 u118 118),(R u65 Z24 65)⟩,⟨Z961,Z4902,Z961,Z961⟩,⟨(R u108 (R u100 Z1858 100) 108),Z6195,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u63 Z2808 63),Z7128,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4060,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1096,(R Z5102 u78 78),Z1096,Z1096⟩,⟨(R u38 Z2045 38),Z6747,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z3002,Z7249,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z452 65),Z4420,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1301,Z5414,Z1301,Z1301⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z6881 u118 118),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R (R Z3224 u110 110) u118 118),(R Z7423 u94 94),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4761 u78 78),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1491,Z5823,Z1491,Z1491⟩,⟨(R u113 Z2539 113),Z7019,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3452,(R Z7595 u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3829,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z980 20),Z4949,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1922 u102 102),(R (R Z6527 u94 94) u118 118),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2852 127),Z7160,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4132 u78 78),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1168,(R Z5168 u78 78),Z1168,Z1168⟩,⟨Z2107,Z6776,Z2107,Z2107⟩,⟨(R u63 Z3037 63),(R Z7292 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z501,Z4508,Z501,Z501⟩,⟨Z1329,Z5490,Z1329,Z1329⟩,⟨(R Z2345 u110 110),Z6905,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3250 127),(R Z7493 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z738 15),Z4796,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1522 u32 32),Z5847,(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u113 Z2576 113),Z7050,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3540,Z7645,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3868,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1048,Z4998,Z1048,Z1048⟩,⟨(R u46 (R u38 Z1939 38) 46),Z6663,(R u46 (R u38 Z1939 38) 46),(R u46 (R u38 Z1939 38) 46)⟩,⟨(R Z2910 u88 88),(R Z7191 u94 94),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z353,(R Z4184 u78 78),Z353,Z353⟩,⟨Z1236,(R Z5191 u78 78),Z1236,Z1236⟩,⟨Z2145,(R Z6807 u94 94),Z2145,Z2145⟩,⟨(R Z3096 u44 44),Z7331,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z544 79),Z4672,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1375,Z5566,Z1375,Z1375⟩,⟨(R u46 Z2364 46),(R Z6946 u88 88),(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨(R u127 Z3293 127),(R (R Z7521 u88 88) u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4823,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5869,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2652,(R (R Z7084 u88 88) u94 94),Z2652,Z2652⟩,⟨Z3593,(R (R Z7695 u94 94) u118 118),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3990,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1080,Z5055,Z1080,Z1080⟩,⟨Z2016,Z6725,Z2016,Z2016⟩,⟨Z2965,Z7220,Z2965,Z2965⟩⟩,⟨⟨(R Z400 u88 88),Z4324,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1282,Z5349,Z1282,Z1282⟩,⟨Z2189,(R Z6832 u94 94),Z2189,Z2189⟩,⟨(R u127 Z3153 127),Z7374,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z594,(R Z4733 u78 78),Z594,Z594⟩,⟨(R u20 Z1414 20),Z5647,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R Z2504 u110 110),(R Z6980 u118 118),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3357,(R Z7554 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u20 Z876 20),Z4884,(R u20 Z876 20),(R u20 Z876 20)⟩,⟨(R u100 Z1797 100),Z6027,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2707 49),Z7104,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3644,Z7734,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3689,Z7747,(R u1 Z4 1)⟩,⟨Z910,Z4889,Z910,Z910⟩,⟨(R u100 Z1845 100),Z6075,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2743 113),Z7110,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z188 u84 84),Z4024,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1085,(R Z5082 u78 78),Z1085,Z1085⟩,⟨Z2027,Z6732,Z2027,Z2027⟩,⟨Z2981,Z7228,Z2981,Z2981⟩⟩,⟨⟨(R u1 Z414 1),Z4356,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1288,Z5390,Z1288,Z1288⟩,⟨(R u108 Z2218 108),Z6841,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3165 127),(R Z7395 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u108 Z607 108),Z4743,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u96 Z1432 96),Z5652,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u113 Z2527 113),(R Z6989 u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3399,(R (R Z7566 u88 88) u118 118),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3765,(R Z7832 u118 118),(R u65 Z29 65)⟩,⟨(R Z967 u84 84),(R Z4913 u78 78),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u100 Z1863 100),Z6283,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u63 Z2824 63),(R Z7135 u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u38 Z263 38),Z4092,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R Z5113 u78 78),(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨(R u100 Z2063 100),Z6754,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨Z3009,Z7256,Z3009,Z3009⟩⟩,⟨⟨Z471,Z4450,Z471,Z471⟩,⟨Z1306,Z5428,Z1306,Z1306⟩,⟨(R u108 (R u100 Z2286 100) 108),Z6888,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R (R (R Z3229 u94 94) u110 110) u118 118),Z7446,(R (R (R Z3229 u94 94) u110 110) u118 118),(R (R (R Z3229 u94 94) u110 110) u118 118)⟩⟩,⟨⟨Z688,(R Z4766 u78 78),Z688,Z688⟩,⟨(R Z1499 u95 95),Z5832,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2544 49),(R Z7036 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3488,(R Z7616 u118 118),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3847,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z985 20),Z4959,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u38 Z1928 38),Z6559,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2875,(R Z7174 u88 88),Z2875,Z2875⟩⟩,⟨⟨(R u15 Z318 15),(R Z4142 u78 78),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5175 u78 78),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2115,Z6786,Z2115,Z2115⟩,⟨(R u127 Z3057 127),(R Z7308 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z509,Z4632,Z509,Z509⟩,⟨(R Z1337 u94 94),Z5499,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u46 Z2352 46),(R Z6915 u118 118),(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨(R u127 Z3260 127),(R (R Z7501 u88 88) u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4805,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5853,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2597 49),(R Z7066 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3560,Z7670,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3882,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1058,Z5039,Z1058,Z1058⟩,⟨(R u46 (R u38 Z1944 38) 46),Z6713,(R u46 (R u38 Z1944 38) 46),(R u46 (R u38 Z1944 38) 46)⟩,⟨(R u49 Z2932 49),(R (R Z7204 u88 88) u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z374,Z4266,Z374,Z374⟩,⟨Z1259,Z5323,Z1259,Z1259⟩,⟨Z2156,Z6815,Z2156,Z2156⟩,⟨(R u108 Z3111 108),(R Z7344 u94 94),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z557 79),Z4692,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1392 u95 95),Z5581,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2401,(R Z6952 u88 88),Z2401,Z2401⟩,⟨(R u127 Z3298 127),(R (R Z7529 u88 88) u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4836,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R Z1736 u36 36),Z5963,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2678,(R Z7089 u88 88),Z2678,Z2678⟩,⟨Z3603,(R Z7709 u94 94),Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3704,Z7756,(R u1 Z14 1)⟩,⟨(R Z914 u84 84),Z4895,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u100 Z1851 100),Z6131,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2762,(R Z7116 u118 118),Z2762,Z2762⟩⟩,⟨⟨(R u1 Z213 1),Z4034,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1089,(R Z5086 u78 78),Z1089,Z1089⟩,⟨(R u38 Z2032 38),Z6736,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2990,Z7237,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z437 65),Z4368,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1294,Z5400,Z1294,Z1294⟩,⟨Z2241,Z6847,Z2241,Z2241⟩,⟨Z3186,(R (R Z7400 u88 88) u94 94),Z3186,Z3186⟩⟩,⟨⟨Z618,Z4748,Z618,Z618⟩,⟨Z1447,Z5703,Z1447,Z1447⟩,⟨(R u113 Z2531 113),Z6994,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3418,(R Z7581 u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3810,(R Z7852 u118 118),(R u65 Z34 65)⟩,⟨(R u20 Z973 20),(R Z4918 u78 78),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u38 Z1874 38),(R Z6399 u88 88),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u127 Z2837 127),Z7146,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z294 u78 78),Z4108,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1145,(R Z5124 u78 78),Z1145,Z1145⟩,⟨(R Z2080 u102 102),Z6763,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3013,(R Z7270 u118 118),Z3013,Z3013⟩⟩,⟨⟨Z482,Z4460,Z482,Z482⟩,⟨Z1316,Z5442,Z1316,Z1316⟩,⟨(R u46 Z2300 46),Z6893,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨(R u63 Z3235 63),(R Z7472 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z692,Z4786,Z692,Z692⟩,⟨Z1508,Z5836,Z1508,Z1508⟩,⟨(R u49 Z2549 49),Z7040,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3515,Z7622,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3858,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z989 20),Z4972,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u46 (R u38 Z1932 38) 46),(R Z6595 u118 118),(R u46 (R u38 Z1932 38) 46),(R u46 (R u38 Z1932 38) 46)⟩,⟨Z2883,Z7178,Z2883,Z2883⟩⟩,⟨⟨(R u79 Z334 79),(R Z4168 u78 78),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u20 Z1188 20),(R Z5180 u78 78),(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨Z2133,(R Z6794 u88 88),Z2133,Z2133⟩,⟨Z3071,(R Z7314 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z518 15),Z4652,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1341,Z5506,Z1341,Z1341⟩,⟨(R u46 (R u38 Z2357 38) 46),Z6929,(R u46 (R u38 Z2357 38) 46),(R u46 (R u38 Z2357 38) 46)⟩,⟨(R u63 Z3266 63),(R (R Z7510 u88 88) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4809,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),Z5859,(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96)⟩,⟨(R u113 Z2623 113),Z7073,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3574,Z7686,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z139,Z3915,Z139,Z139⟩,⟨Z1072,Z5045,Z1072,Z1072⟩,⟨Z1984,Z6718,Z1984,Z1984⟩,⟨(R u113 Z2947 113),(R Z7212 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z378,Z4303,Z378,Z378⟩,⟨Z1267,Z5327,Z1267,Z1267⟩,⟨Z2171,Z6819,Z2171,Z2171⟩,⟨Z3115,(R Z7352 u94 94),Z3115,Z3115⟩⟩,⟨⟨Z579,Z4708,Z579,Z579⟩,⟨Z1398,Z5594,Z1398,Z1398⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6960 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3318,(R Z7539 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4848,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1765,Z5991,Z1765,Z1765⟩,⟨(R u100 Z2685 100),Z7095,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3632,(R (R Z7716 u94 94) u118 118),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R Z7768 u118 118),(R u65 Z21 65)⟩,⟨(R u20 Z925 20),Z4899,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z6167,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u38 Z2773 38),(R Z7125 u94 94),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4050 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1093,(R Z5099 u78 78),Z1093,Z1093⟩,⟨Z2039,Z6742,Z2039,Z2039⟩,⟨Z2997,(R Z7245 u94 94),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z447 65),Z4404,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1298,Z5411,Z1298,Z1298⟩,⟨(R u108 Z2274 108),Z6866,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u46 Z3196 46),(R Z7408 u88 88),(R u46 Z3196 46),(R u46 Z3196 46)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4753 u78 78),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1470,Z5707,Z1470,Z1470⟩,⟨(R u113 Z2536 113),Z7009,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3434,Z7588,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3820,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z977 20),Z4938,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1918 u102 102),Z6483,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2847 127),Z7155,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4120,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1154,(R Z5135 u78 78),Z1154,Z1154⟩,⟨Z2087,Z6769,Z2087,Z2087⟩,⟨Z3017,Z7282,Z3017,Z3017⟩⟩,⟨⟨Z488,Z4492,Z488,Z488⟩,⟨Z1323,Z5484,Z1323,Z1323⟩,⟨(R Z2342 u110 110),Z6901,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3247 63),(R Z7489 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4793,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1518,Z5840,Z1518,Z1518⟩,⟨(R u113 Z2570 113),Z7044,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3525,(R Z7640 u94 94),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z88,Z3863,Z88,Z88⟩,⟨Z1031,Z4988,Z1031,Z1031⟩,⟨(R u38 Z1936 38),Z6643,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z7186 u118 118),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4178 u78 78),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u20 Z1195 20),(R Z5188 u78 78),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u46 Z2142 46),(R Z6803 u88 88),(R u46 Z2142 46),(R u46 Z2142 46)⟩,⟨Z3093,(R Z7321 u94 94),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z531 15),Z4661,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1366,Z5559,Z1366,Z1366⟩,⟨(R u46 Z2361 46),(R Z6935 u94 94),(R u46 Z2361 46),(R u46 Z2361 46)⟩,⟨(R u63 Z3272 63),(R (R Z7515 u88 88) u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4819,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5864,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2636 113),Z7079,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3579,(R Z7690 u94 94),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),(R Z3980 u78 78),(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z1077,Z5052,Z1077,Z1077⟩,⟨Z2006,Z6722,Z2006,Z2006⟩,⟨(R u113 Z2956 113),(R Z7216 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z390,Z4318,Z390,Z390⟩,⟨Z1274,Z5339,Z1274,Z1274⟩,⟨(R u108 Z2178 108),(R Z6827 u118 118),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u63 Z3128 63),Z7361,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z589 u44 44),Z4718,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u20 Z1408 20),Z5635,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6972,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3325,(R Z7549 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4881,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1788 u36 36),Z6019,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2700,Z7099,Z2700,Z2700⟩,⟨Z3639,(R (R Z7730 u94 94) u118 118),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,(R Z7817 u118 118),(R u65 Z25 65)⟩,⟨Z962,Z4903,Z962,Z962⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6199,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u63 Z2811 63),Z7129,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z239 65),Z4061,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1108,(R Z5108 u78 78),Z1108,Z1108⟩,⟨(R u38 Z2046 38),Z6748,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z3003,Z7250,Z3003,Z3003⟩⟩,⟨⟨Z455,Z4424,Z455,Z455⟩,⟨Z1302,Z5415,Z1302,Z1302⟩,⟨(R u108 (R u100 Z2279 100) 108),Z6882,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z7434 u94 94),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4762 u78 78),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1494 u94 94) u95 95),Z5824,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u113 Z2540 113),(R Z7020 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3460,Z7596,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z981 20),Z4950,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1923,Z6535,Z1923,Z1923⟩,⟨Z2859,Z7162,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z308 15),(R Z4134 u78 78),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1171,(R Z5169 u78 78),Z1171,Z1171⟩,⟨Z2108,(R Z6777 u118 118),Z2108,Z2108⟩,⟨(R u127 Z3049 127),(R Z7293 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z505,Z4510,Z505,Z505⟩,⟨Z1330,Z5491,Z1330,Z1330⟩,⟨Z2347,(R Z6906 u94 94),Z2347,Z2347⟩,⟨(R u127 Z3251 127),(R Z7494 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4797,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1525,Z5848,Z1525,Z1525⟩,⟨(R u113 Z2577 113),Z7052,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3542,Z7646,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3874,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1051,Z5001,Z1051,Z1051⟩,⟨(R u38 Z1940 38),(R Z6667 u118 118),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R (R Z2911 u88 88) u118 118),Z7195,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨Z365,(R Z4188 u78 78),Z365,Z365⟩,⟨Z1241,(R Z5192 u78 78),Z1241,Z1241⟩,⟨Z2146,Z6808,Z2146,Z2146⟩,⟨(R Z3097 u44 44),(R Z7332 u94 94),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z550 79),Z4676,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1376,Z5568,Z1376,Z1376⟩,⟨(R u46 (R u38 Z2365 38) 46),(R Z6947 u88 88),(R u46 (R u38 Z2365 38) 46),(R u46 (R u38 Z2365 38) 46)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z7523 u88 88),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u79 Z789 79),Z4831,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5870,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u20 Z2656 20),(R Z7085 u88 88),(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3595,(R Z7696 u94 94),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z172,Z3992,Z172,Z172⟩,⟨Z1081,Z5056,Z1081,Z1081⟩,⟨Z2019,Z6728,Z2019,Z2019⟩,⟨Z2966,Z7224,Z2966,Z2966⟩⟩,⟨⟨(R Z403 u88 88),Z4340,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1283,Z5350,Z1283,Z1283⟩,⟨(R Z2210 u44 44),(R Z6836 u94 94),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3154 127),(R Z7375 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u108 Z601 108),Z4735,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u96 Z1421 96),Z5648,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u49 Z2511 49),(R Z6982 u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3392,(R (R Z7555 u88 88) u118 118),Z3392,Z3392⟩⟩,⟨⟨(R u20 Z877 20),Z4885,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u100 Z1798 100),Z6031,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2713 49),Z7106,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3647,(R Z7739 u118 118),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3697,Z7751,(R u1 Z5 1)⟩,⟨(R Z911 u84 84),Z4890,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6091,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u113 Z2744 113),Z7111,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z194,Z4028,Z194,Z194⟩,⟨Z1086,(R Z5083 u78 78),Z1086,Z1086⟩,⟨Z2028,Z6733,Z2028,Z2028⟩,⟨Z2984,Z7231,Z2984,Z2984⟩⟩,⟨⟨(R u1 Z415 1),Z4358,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1291,Z5393,Z1291,Z1291⟩,⟨(R u108 Z2219 108),Z6842,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3166 127),Z7396,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z608,Z4744,Z608,Z608⟩,⟨(R u96 Z1433 96),Z5683,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u113 Z2528 113),(R (R Z6990 u94 94) u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3412,(R Z7567 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3773,(R Z7840 u118 118),(R u65 Z30 65)⟩,⟨Z969,(R Z4914 u78 78),Z969,Z969⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z6363 u88 88),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u63 Z2826 63),Z7136,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u38 Z267 38),Z4096,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),(R Z5114 u78 78),(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨(R u100 Z2073 100),Z6757,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z3010,(R Z7263 u118 118),Z3010,Z3010⟩⟩,⟨⟨Z472,Z4452,Z472,Z472⟩,⟨Z1307,Z5436,Z1307,Z1307⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z6890 u94 94),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u63 Z3232 63),Z7450,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u46 Z689 46),(R Z4767 u78 78),(R u46 Z689 46),(R u46 Z689 46)⟩,⟨Z1505,Z5833,Z1505,Z1505⟩,⟨(R u49 Z2546 49),Z7037,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3493,Z7617,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3848,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z986 20),Z4960,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u46 (R u38 Z1929 38) 46),(R Z6563 u118 118),(R u46 (R u38 Z1929 38) 46),(R u46 (R u38 Z1929 38) 46)⟩,⟨Z2878,Z7175,Z2878,Z2878⟩⟩,⟨⟨(R u15 Z320 15),(R Z4144 u78 78),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u20 Z1183 20),(R Z5176 u78 78),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2116,(R Z6791 u118 118),Z2116,Z2116⟩,⟨(R u127 Z3061 127),(R (R Z7309 u88 88) u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z510 u78 78),Z4636,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1338,Z5503,Z1338,Z1338⟩,⟨(R u46 (R u38 Z2353 38) 46),Z6916,(R u46 (R u38 Z2353 38) 46),(R u46 (R u38 Z2353 38) 46)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7502 u88 88),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4806,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),Z5855,(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96)⟩,⟨(R u49 Z2598 49),(R Z7068 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3561,(R Z7671 u118 118),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3883,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1063,Z5040,Z1063,Z1063⟩,⟨Z1977,Z6714,Z1977,Z1977⟩,⟨(R u113 Z2940 113),(R Z7205 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z375,Z4290,Z375,Z375⟩,⟨Z1260,Z5324,Z1260,Z1260⟩,⟨(R u108 Z2164 108),(R Z6816 u118 118),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3112,(R Z7345 u94 94),Z3112,Z3112⟩⟩,⟨⟨Z562,Z4694,Z562,Z562⟩,⟨(R Z1393 u95 95),Z5582,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6956 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z7530 u88 88),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4842,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1752 100),(R Z5975 u88 88),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u100 Z2679 100),(R Z7092 u88 88),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3604,(R (R Z7710 u94 94) u118 118),Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3706,Z7758,(R u1 Z18 1)⟩,⟨Z915,Z4896,Z915,Z915⟩,⟨(R u108 (R u100 Z1852 100) 108),Z6135,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u38 Z2767 38),Z7117,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u65 Z221 65),Z4036,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1090,(R Z5087 u78 78),Z1090,Z1090⟩,⟨(R u38 Z2033 38),(R Z6737 u94 94),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2991,(R Z7238 u94 94),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z440 65),Z4374,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1295,Z5401,Z1295,Z1295⟩,⟨(R u108 Z2269 108),Z6856,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3188,(R Z7401 u88 88),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z621 15),Z4749,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1452,Z5704,Z1452,Z1452⟩,⟨(R u113 Z2532 113),Z6998,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3420,(R Z7585 u94 94),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z35,Z3813,Z35,Z35⟩,⟨(R u20 Z974 20),(R Z4919 u78 78),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u38 Z1875 38),Z6411,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u127 Z2840 127),(R Z7150 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4109,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1148,(R Z5125 u78 78),Z1148,Z1148⟩,⟨Z2083,(R Z6765 u88 88),Z2083,Z2083⟩,⟨Z3014,Z7275,Z3014,Z3014⟩⟩,⟨⟨Z483,Z4466,Z483,Z483⟩,⟨Z1317,Z5450,Z1317,Z1317⟩,⟨(R u46 Z2302 46),Z6894,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R u63 Z3238 63),(R Z7477 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4787,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1509,Z5837,Z1509,Z1509⟩,⟨(R u49 Z2550 49),Z7041,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3517,(R Z7630 u118 118),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3860,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z990 20),Z4976,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u46 (R u38 Z1933 38) 46),Z6619,(R u46 (R u38 Z1933 38) 46),(R u46 (R u38 Z1933 38) 46)⟩,⟨Z2884,Z7180,Z2884,Z2884⟩⟩,⟨⟨(R u79 Z335 79),(R Z4172 u78 78),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u20 Z1189 20),(R Z5183 u78 78),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2134,(R (R Z6795 u88 88) u94 94),Z2134,Z2134⟩,⟨Z3073,(R Z7317 u88 88),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z519 15),Z4656,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1362,Z5507,Z1362,Z1362⟩,⟨(R u46 Z2358 46),(R Z6930 u118 118),(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨(R u63 Z3267 63),(R Z7511 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4810,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),Z5860,(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u113 Z2624 113),Z7074,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3575,(R Z7687 u118 118),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z141,Z3954,Z141,Z141⟩,⟨Z1074,Z5047,Z1074,Z1074⟩,⟨Z1990,Z6719,Z1990,Z1990⟩,⟨(R u113 Z2952 113),(R (R Z7213 u88 88) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z379,Z4306,Z379,Z379⟩,⟨Z1268,Z5333,Z1268,Z1268⟩,⟨Z2172,Z6822,Z2172,Z2172⟩,⟨(R u108 Z3117 108),Z7355,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z586,Z4710,Z586,Z586⟩,⟨(R u20 Z1402 20),Z5596,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6961,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3319,(R (R Z7544 u88 88) u118 118),Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4876,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1782,Z5995,Z1782,Z1782⟩,⟨(R u100 Z2687 100),(R Z7096 u94 94),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3633,(R Z7717 u94 94),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,Z7800,(R u65 Z22 65)⟩,⟨(R u20 Z926 20),Z4900,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u100 Z1856 100),(R Z6179 u88 88),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2775,(R (R Z7126 u94 94) u118 118),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z232 65),(R Z4052 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1094,(R Z5100 u78 78),Z1094,Z1094⟩,⟨Z2040,Z6745,Z2040,Z2040⟩,⟨Z2998,(R (R Z7246 u94 94) u118 118),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z449 65),Z4408,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1299,Z5412,Z1299,Z1299⟩,⟨(R u108 Z2275 108),(R Z6867 u118 118),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u46 Z3197 46),(R (R Z7409 u88 88) u118 118),(R u46 Z3197 46),(R u46 Z3197 46)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4754 u78 78),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1471,Z5817,Z1471,Z1471⟩,⟨(R u113 Z2537 113),(R Z7014 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3436,Z7590,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z978 20),Z4945,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R Z1919 u102 102),(R Z6499 u94 94),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2849 127),(R Z7156 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R Z4126 u78 78),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1155,(R Z5136 u78 78),Z1155,Z1155⟩,⟨Z2104,Z6771,Z2104,Z2104⟩,⟨(R u63 Z3024 63),(R Z7290 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z495,Z4496,Z495,Z495⟩,⟨Z1324,Z5485,Z1324,Z1324⟩,⟨(R Z2343 u110 110),Z6902,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3248 127),(R (R Z7490 u88 88) u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4794,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1519,Z5843,Z1519,Z1519⟩,⟨(R u113 Z2571 113),Z7046,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3536,(R (R Z7641 u94 94) u118 118),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3864,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1032,Z4989,Z1032,Z1032⟩,⟨(R u38 Z1937 38),(R Z6647 u118 118),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R (R Z2908 u88 88) u118 118),Z7187,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4180 u78 78),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u20 Z1201 20),(R Z5189 u78 78),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u46 Z2143 46),(R (R Z6804 u88 88) u118 118),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R Z3094 u44 44),Z7322,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z539 79),Z4664,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1369,Z5562,Z1369,Z1369⟩,⟨(R u46 (R u38 Z2362 38) 46),Z6936,(R u46 (R u38 Z2362 38) 46),(R u46 (R u38 Z2362 38) 46)⟩,⟨(R u127 Z3291 127),(R (R Z7519 u88 88) u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4821,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5865,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2645,(R Z7082 u88 88),Z2645,Z2645⟩,⟨Z3589,(R Z7691 u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3986,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1078,Z5053,Z1078,Z1078⟩,⟨Z2007,Z6723,Z2007,Z2007⟩,⟨(R u113 Z2958 113),Z7217,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z392,Z4320,Z392,Z392⟩,⟨Z1277,Z5345,Z1277,Z1277⟩,⟨Z2182,(R Z6829 u94 94),Z2182,Z2182⟩,⟨(R u127 Z3151 127),Z7363,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4720,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u20 Z1409 20),Z5640,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2454,Z6975,Z2454,Z2454⟩,⟨Z3327,(R (R Z7550 u88 88) u118 118),Z3327,Z3327⟩⟩,⟨⟨Z864,Z4882,Z864,Z864⟩,⟨(R Z1789 u36 36),(R Z6023 u118 118),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2701 49),Z7100,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3641,(R Z7731 u94 94),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3762,Z7822,(R u65 Z26 65)⟩,⟨(R Z964 u84 84),(R Z4905 u78 78),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u100 Z1860 100),Z6207,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u63 Z2814 63),Z7130,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z247,Z4062,Z247,Z247⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z5110 u78 78),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2050,(R Z6750 u88 88),Z2050,Z2050⟩,⟨Z3005,Z7251,Z3005,Z3005⟩⟩,⟨⟨Z459,Z4440,Z459,Z459⟩,⟨Z1303,Z5416,Z1303,Z1303⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z6883 u118 118),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R (R Z3226 u94 94) u110 110),(R Z7437 u94 94),(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩,⟨⟨(R Z669 u78 78),(R Z4763 u78 78),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R (R Z1495 u94 94) u95 95),Z5826,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨Z2541,Z7021,Z2541,Z2541⟩,⟨Z3463,Z7604,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3831,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z982 20),Z4951,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u38 Z1925 38),Z6539,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2860,(R Z7170 u118 118),Z2860,Z2860⟩⟩,⟨⟨(R u15 Z309 15),(R Z4136 u78 78),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5172 u78 78),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2109,(R Z6779 u88 88),Z2109,Z2109⟩,⟨(R u127 Z3050 127),(R Z7296 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z506 u78 78),Z4512,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1334,Z5492,Z1334,Z1334⟩,⟨(R u46 Z2349 46),Z6907,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u127 Z3253 127),(R Z7498 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4798,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1526 u32 32),Z5849,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R Z2593 u118 118),(R Z7054 u88 88),(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3543,Z7649,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3875,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1052,Z5032,Z1052,Z1052⟩,⟨(R u46 (R u38 Z1941 38) 46),(R Z6703 u118 118),(R u46 (R u38 Z1941 38) 46),(R u46 (R u38 Z1941 38) 46)⟩,⟨(R u49 Z2920 49),(R Z7200 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z366,Z4254,Z366,Z366⟩,⟨Z1242,Z5313,Z1242,Z1242⟩,⟨(R u46 Z2153 46),Z6810,(R u46 Z2153 46),(R u46 Z2153 46)⟩,⟨(R u108 Z3105 108),Z7340,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z551 79),Z4678,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1388 u95 95),Z5569,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u46 (R u38 Z2366 38) 46),(R (R Z6948 u88 88) u94 94),(R u46 (R u38 Z2366 38) 46),(R u46 (R u38 Z2366 38) 46)⟩,⟨(R u127 Z3295 127),(R Z7524 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4833,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5871,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u20 Z2662 20),(R Z7086 u88 88),(R u20 Z2662 20),(R u20 Z2662 20)⟩,⟨Z3598,(R Z7698 u94 94),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3993,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1082,(R Z5073 u78 78),Z1082,Z1082⟩,⟨Z2022,(R Z6729 u118 118),Z2022,Z2022⟩,⟨Z2968,(R Z7225 u118 118),Z2968,Z2968⟩⟩,⟨⟨(R Z404 u88 88),Z4344,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1285,Z5351,Z1285,Z1285⟩,⟨(R Z2212 u44 44),(R (R Z6837 u94 94) u118 118),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3162 127),Z7380,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z603,Z4736,Z603,Z603⟩,⟨Z1423,Z5649,Z1423,Z1423⟩,⟨(R u49 Z2524 49),(R Z6983 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3394,(R Z7556 u88 88),Z3394,Z3394⟩⟩,⟨⟨Z889,Z4886,Z889,Z889⟩,⟨(R u100 Z1799 100),(R Z6059 u94 94),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2719 49),(R Z7107 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3649,Z7741,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3699,(R Z7752 u118 118),(R u1 Z9 1)⟩,⟨(R Z912 u84 84),Z4891,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u100 Z1847 100),(R Z6095 u118 118),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2745 113),Z7112,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4030,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1087,(R Z5084 u78 78),Z1087,Z1087⟩,⟨Z2029,(R Z6734 u88 88),Z2029,Z2029⟩,⟨Z2987,Z7235,Z2987,Z2987⟩⟩,⟨⟨(R u1 Z426 1),Z4360,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1292,Z5394,Z1292,Z1292⟩,⟨(R u108 Z2223 108),Z6845,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3177,(R Z7397 u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u108 Z611 108),Z4746,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u96 Z1439 96),Z5690,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u113 Z2529 113),(R Z6991 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3413,Z7577,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3774,Z7841,(R u65 Z31 65)⟩,⟨(R u20 Z971 20),(R Z4916 u78 78),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u100 Z1867 100),(R Z6379 u88 88),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2829,Z7139,Z2829,Z2829⟩⟩,⟨⟨Z276,Z4104,Z276,Z276⟩,⟨Z1129,(R Z5120 u78 78),Z1129,Z1129⟩,⟨(R u100 Z2074 100),Z6761,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3011,Z7264,Z3011,Z3011⟩⟩,⟨⟨Z475,Z4456,Z475,Z475⟩,⟨Z1308,Z5439,Z1308,Z1308⟩,⟨(R u108 Z2291 108),Z6891,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u63 Z3233 63),(R Z7451 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u46 Z690 46),Z4784,(R u46 Z690 46),(R u46 Z690 46)⟩,⟨Z1506,Z5834,Z1506,Z1506⟩,⟨(R u49 Z2547 49),Z7038,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3495,Z7620,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3849,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z987 20),Z4962,(R u20 Z987 20),(R u20 Z987 20)⟩,⟨(R u38 Z1930 38),Z6575,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2880,Z7176,Z2880,Z2880⟩⟩,⟨⟨(R u79 Z328 79),(R Z4160 u78 78),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1185,(R Z5177 u78 78),Z1185,Z1185⟩,⟨Z2121,Z6792,Z2121,Z2121⟩,⟨(R u127 Z3062 127),(R Z7310 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z511 u78 78),Z4648,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1339 u94 94),Z5504,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u46 Z2355 46),(R Z6918 u88 88),(R u46 Z2355 46),(R u46 Z2355 46)⟩,⟨Z3264,(R Z7505 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z747 79),Z4807,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),Z5857,(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96)⟩,⟨(R u113 Z2621 113),Z7069,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3564,Z7677,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3885,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1070,Z5043,Z1070,Z1070⟩,⟨Z1978,Z6716,Z1978,Z1978⟩,⟨(R u113 Z2943 113),(R Z7206 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z376,Z4298,Z376,Z376⟩,⟨Z1262,Z5325,Z1262,Z1262⟩,⟨(R u108 Z2165 108),Z6817,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u108 Z3113 108),(R Z7346 u94 94),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z565,Z4696,Z565,Z565⟩,⟨Z1394,Z5583,Z1394,Z1394⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6957 u88 88) u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7532 u88 88),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4844,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1753 100),Z5983,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u100 Z2681 100),(R (R Z7093 u88 88) u118 118),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3613,(R Z7711 u94 94),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,(R Z7766 u118 118),(R u65 Z19 65)⟩,⟨Z917,Z4897,Z917,Z917⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6143,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2768,(R Z7118 u94 94),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z225 65),Z4037,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1091,(R Z5095 u78 78),Z1091,Z1091⟩,⟨(R u38 Z2034 38),Z6738,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2992,(R Z7240 u94 94),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z441 65),Z4376,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1296,Z5405,Z1296,Z1296⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z6861 u118 118),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u46 Z3194 46),(R Z7403 u88 88),(R u46 Z3194 46),(R u46 Z3194 46)⟩⟩,⟨⟨(R u15 Z622 15),Z4750,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1456,Z5705,Z1456,Z1456⟩,⟨(R u113 Z2533 113),(R Z6999 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3432,(R (R Z7586 u94 94) u118 118),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3814,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z975 20),(R Z4920 u78 78),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1887,Z6459,Z1887,Z1887⟩,⟨(R u127 Z2841 127),Z7151,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z296 u102 102),Z4111,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1150,(R Z5126 u78 78),Z1150,Z1150⟩,⟨Z2084,Z6767,Z2084,Z2084⟩,⟨Z3015,(R Z7276 u118 118),Z3015,Z3015⟩⟩,⟨⟨Z484,Z4468,Z484,Z484⟩,⟨Z1318,Z5451,Z1318,Z1318⟩,⟨Z2338,Z6898,Z2338,Z2338⟩,⟨(R u63 Z3241 63),(R Z7486 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4791,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1510,Z5838,Z1510,Z1510⟩,⟨(R u49 Z2551 49),(R Z7042 u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3521,Z7631,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z992 20),Z4985,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u38 Z1934 38),(R Z6623 u118 118),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2885,Z7181,Z2885,Z2885⟩⟩,⟨⟨(R u79 Z340 79),(R Z4174 u78 78),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1192,(R Z5186 u78 78),Z1192,Z1192⟩,⟨Z2136,(R Z6796 u88 88),Z2136,Z2136⟩,⟨Z3086,(R (R Z7318 u88 88) u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z524 15),Z4658,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1363,Z5514,Z1363,Z1363⟩,⟨(R u46 (R u38 Z2359 38) 46),Z6931,(R u46 (R u38 Z2359 38) 46),(R u46 (R u38 Z2359 38) 46)⟩,⟨(R u63 Z3269 63),(R (R Z7512 u88 88) u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4811,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1659,Z5861,Z1659,Z1659⟩,⟨(R u113 Z2633 113),Z7075,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3577,(R Z7688 u94 94),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3958,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1075,Z5050,Z1075,Z1075⟩,⟨Z1996,(R Z6720 u94 94),Z1996,Z1996⟩,⟨(R u113 Z2953 113),(R Z7214 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z380,Z4310,Z380,Z380⟩,⟨Z1271,Z5336,Z1271,Z1271⟩,⟨(R u108 Z2176 108),Z6823,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3119,Z7359,Z3119,Z3119⟩⟩,⟨⟨(R Z587 u44 44),Z4712,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u20 Z1403 20),Z5597,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6969 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3320,(R Z7545 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4879,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1786 u36 36),Z6003,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u100 Z2690 100),Z7097,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3635,(R (R Z7721 u94 94) u118 118),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3759,(R Z7801 u118 118),(R u65 Z23 65)⟩,⟨Z960,Z4901,Z960,Z960⟩,⟨(R u100 Z1857 100),Z6187,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2806,(R Z7127 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z237 65),Z4058,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1095,(R Z5101 u78 78),Z1095,Z1095⟩,⟨(R u38 Z2044 38),(R Z6746 u118 118),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z3001,(R Z7247 u94 94),Z3001,Z3001⟩⟩,⟨⟨(R u65 Z450 65),Z4418,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1300,Z5413,Z1300,Z1300⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6873,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3199,Z7413,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z658 79),(R Z4760 u78 78),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1490,Z5819,Z1490,Z1490⟩,⟨(R u113 Z2538 113),Z7015,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3437,Z7594,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3826,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z979 20),Z4948,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R Z1920 u102 102),(R Z6507 u94 94),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2850 127),Z7157,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z300,(R Z4130 u78 78),Z300,Z300⟩,⟨Z1167,(R Z5137 u78 78),Z1167,Z1167⟩,⟨Z2105,Z6772,Z2105,Z2105⟩,⟨(R u63 Z3025 63),Z7291,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z499,Z4500,Z499,Z499⟩,⟨Z1328,Z5488,Z1328,Z1328⟩,⟨(R Z2344 u110 110),(R Z6903 u88 88),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3249 127),(R Z7491 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4795,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1520,Z5844,Z1520,Z1520⟩,⟨(R u113 Z2575 113),Z7047,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3539,(R Z7642 u94 94),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3866,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1046,Z4990,Z1046,Z1046⟩,⟨(R u46 (R u38 Z1938 38) 46),Z6651,(R u46 (R u38 Z1938 38) 46),(R u46 (R u38 Z1938 38) 46)⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z7188 u88 88),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4182 u78 78),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1235,(R Z5190 u78 78),Z1235,Z1235⟩,⟨Z2144,(R Z6805 u88 88),Z2144,Z2144⟩,⟨(R Z3095 u44 44),(R Z7330 u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z543 79),Z4668,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1370,Z5563,Z1370,Z1370⟩,⟨(R u46 (R u38 Z2363 38) 46),(R Z6944 u118 118),(R u46 (R u38 Z2363 38) 46),(R u46 (R u38 Z2363 38) 46)⟩,⟨(R u127 Z3292 127),(R (R (R Z7520 u88 88) u94 94) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z765 15),Z4822,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5866,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2647,(R Z7083 u88 88),Z2647,Z2647⟩,⟨Z3591,(R Z7694 u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3988,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1079,Z5054,Z1079,Z1079⟩,⟨Z2015,Z6724,Z2015,Z2015⟩,⟨Z2961,Z7218,Z2961,Z2961⟩⟩,⟨⟨Z394,Z4322,Z394,Z394⟩,⟨Z1280,Z5348,Z1280,Z1280⟩,⟨(R Z2187 u110 110),(R Z6831 u94 94),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u127 Z3152 127),Z7370,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4732,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1410,Z5643,Z1410,Z1410⟩,⟨(R Z2479 u44 44),Z6979,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3352,(R Z7551 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u20 Z875 20),Z4883,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u100 Z1796 100),Z6025,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2706 49),Z7101,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3642,(R (R Z7732 u94 94) u118 118),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,(R Z7830 u118 118),(R u65 Z27 65)⟩,⟨(R Z965 u84 84),(R Z4906 u78 78),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z6223,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u63 Z2815 63),Z7131,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z261,Z4072,Z261,Z261⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),(R Z5111 u78 78),(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨(R Z2055 u36 36),Z6752,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3007,Z7254,Z3007,Z3007⟩⟩,⟨⟨Z460,Z4444,Z460,Z460⟩,⟨Z1304,Z5417,Z1304,Z1304⟩,⟨(R u108 (R u100 Z2283 100) 108),Z6886,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R (R (R Z3227 u94 94) u110 110) u118 118),(R Z7441 u94 94),(R (R (R Z3227 u94 94) u110 110) u118 118),(R (R (R Z3227 u94 94) u110 110) u118 118)⟩⟩,⟨⟨Z677,(R Z4764 u78 78),Z677,Z677⟩,⟨(R (R Z1496 u94 94) u95 95),Z5827,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u49 Z2542 49),Z7024,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3465,Z7612,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3832,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z983 20),Z4953,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u46 (R u38 Z1926 38) 46),Z6543,(R u46 (R u38 Z1926 38) 46),(R u46 (R u38 Z1926 38) 46)⟩,⟨Z2871,Z7171,Z2871,Z2871⟩⟩,⟨⟨(R u15 Z314 15),(R Z4138 u78 78),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z5173 u78 78),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2110,(R Z6782 u94 94),Z2110,Z2110⟩,⟨(R u127 Z3051 127),(R Z7305 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z507 u78 78),Z4624,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1335 u94 94),Z5493,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u46 (R u38 Z2350 38) 46),Z6910,(R u46 (R u38 Z2350 38) 46),(R u46 (R u38 Z2350 38) 46)⟩,⟨(R u127 Z3254 127),(R (R Z7499 u88 88) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4799,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5850,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2594,(R Z7057 u94 94),Z2594,Z2594⟩,⟨Z3553,(R Z7650 u118 118),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3880,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1053,Z5033,Z1053,Z1053⟩,⟨(R u46 (R u38 Z1942 38) 46),Z6707,(R u46 (R u38 Z1942 38) 46),(R u46 (R u38 Z1942 38) 46)⟩,⟨(R u49 Z2921 49),(R Z7202 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z369,Z4258,Z369,Z369⟩,⟨Z1247,Z5314,Z1247,Z1247⟩,⟨(R u46 Z2154 46),Z6811,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3106,(R Z7341 u118 118),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z555 79),Z4680,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1389 u95 95),Z5571,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u46 Z2367 46),(R Z6949 u88 88),(R u46 Z2367 46),(R u46 Z2367 46)⟩,⟨(R u127 Z3296 127),(R Z7525 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4834,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1712,Z5872,Z1712,Z1712⟩,⟨(R u20 Z2665 20),(R Z7087 u88 88),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3601,(R (R Z7703 u94 94) u118 118),Z3601,Z3601⟩⟩⟩,⟨⟨⟨Z178,Z4000,Z178,Z178⟩,⟨Z1083,(R Z5074 u78 78),Z1083,Z1083⟩,⟨Z2024,Z6730,Z2024,Z2024⟩,⟨Z2977,Z7226,Z2977,Z2977⟩⟩,⟨⟨(R Z405 u88 88),Z4346,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1286,Z5360,Z1286,Z1286⟩,⟨(R Z2214 u44 44),(R Z6838 u94 94),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3163 127),(R Z7381 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z605,Z4737,Z605,Z605⟩,⟨(R u96 Z1426 96),Z5650,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u113 Z2525 113),(R Z6984 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3395,(R (R Z7564 u88 88) u118 118),Z3395,Z3395⟩⟩,⟨⟨Z907,Z4887,Z907,Z907⟩,⟨Z1808,Z6063,Z1808,Z1808⟩,⟨(R u113 Z2738 113),Z7108,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3651,Z7745,Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25286 ok25286)
