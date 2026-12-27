import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s27399 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227975) (lf 57349) (lf 57349)) (node (lf 1319063) (lf 15033172014) (lf 1319063) (lf 1319063)) (node (lf 58829979639883) (lf 81373255860236) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449927727) (lf 134153975529546) (lf 7449927727) (lf 7449927727))) (node (node (lf 13745036271623) (lf 3277173) (lf 13745036271623) (lf 13745036271623)) (node (lf 102266058326154) (lf 8265060178308352278580) (lf 102266058326154) (lf 102266058326154)) (node (lf 50033618214931) (lf 9002749779680795328532) (lf 50033618214931) (lf 50033618214931)) (lf 16577880279)) (node (node (lf 1224996691971784716) (lf 13423108168) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 31339772796967) (lf 14966620196) (lf 31339772796967) (lf 31339772796967)) (node (lf 778331) (lf 7305793448880598712356) (lf 778331) (lf 778331)) (lf 974943)) (node (node (lf 31338296188949) (lf 14362001424) (lf 31338296188949) (lf 31338296188949)) (node (lf 516151) (lf 76974940848136) (lf 516151) (lf 516151)) (node (lf 7047274535) (lf 8560181060790966075442) (lf 7047274535) (lf 7047274535)) (lf 3375389))) (node (node (node (lf 1597575) (lf 3490127) (lf 1597575) (lf 1597575)) (node (lf 6509830161) (lf 112162400469046) (lf 6509830161) (lf 6509830161)) (node (lf 8634058124478159274122) (lf 91268860657676) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 7986896947)) (node (node (lf 1812045835) (lf 3539325) (lf 1812045835) (lf 1812045835)) (node (lf 92487031319405306755432466) (lf 9298086866831360507980) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1613973) (lf 846758097833099284) (lf 1613973) (lf 1613973)) (lf 13872528070710125199416)) (node (node (lf 12013756563) (lf 1335408) (lf 12013756563) (lf 12013756563)) (node (lf 135252212596902) (lf 11946156082) (lf 135252212596902) (lf 135252212596902)) (node (lf 876645) (lf 9003074047650059616292) (lf 876645) (lf 876645)) (lf 8658034801)) (node (node (lf 3959660571) (lf 10200924184) (lf 3959660571) (lf 3959660571)) (node (lf 11953832472922519257092) (lf 7305649318299359805448) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66528037642341) (lf 1062957271447273528) (lf 66528037642341) (lf 66528037642341)) (lf 3162407))) (node (node (node (lf 4630683653) (lf 3318163) (lf 4630683653) (lf 4630683653)) (node (lf 1315079680977813508) (lf 136352864600136) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1679557) (lf 1062926485121597452) (lf 1679557) (lf 1679557)) (lf 68727329300533)) (node (node (lf 15944059559947) (lf 112161125400592) (lf 15944059559947) (lf 15944059559947)) (node (lf 33538661834773) (lf 1004410478170505224) (lf 33538661834773) (lf 33538661834773)) (node (lf 9076798001593970114710) (lf 8560181044298291658772) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16980599027)) (node (node (lf 12147925139) (lf 918833290969448500) (lf 12147925139) (lf 12147925139)) (node (lf 32439015923739) (lf 13154115652) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990887) (lf 9002893904764476096550) (lf 1990887) (lf 1990887)) (lf 3318163)) (node (node (lf 10478020867438799962132) (lf 7896017195049270280216) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 98531217821735768226848834) (lf 8707664918298619166728) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449960491) (lf 8560172059089269456956) (lf 7449960491) (lf 7449960491)) (lf 3506479))) (node (node (node (lf 2617319431) (lf 3178861) (lf 2617319431) (lf 2617319431)) (node (lf 1035927981061849222) (lf 123159932829786) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714443) (lf 111060070252556) (lf 16040714443) (lf 16040714443)) (lf 16980549813)) (node (node (lf 1171471) (lf 918823944650850332) (lf 1171471) (lf 1171471)) (node (lf 103915996995749) (lf 738671709124853780) (lf 103915996995749) (lf 103915996995749)) (node (lf 2072795) (lf 7231925407792333471780) (lf 2072795) (lf 2072795)) (lf 14020102025498824900668)) (node (node (lf 5838659591) (lf 138549404860528) (lf 5838659591) (lf 5838659591)) (node (lf 33539064504349) (lf 14093639762) (lf 33539064504349) (lf 33539064504349)) (node (lf 7315693605) (lf 846774590507515954) (lf 7315693605) (lf 7315693605)) (lf 3326221)) (node (node (lf 10537312397) (lf 123155772080156) (lf 10537312397) (lf 10537312397)) (node (lf 40136939708425) (lf 108860778528776) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129722662989) (lf 9002920942854914785348) (lf 62129722662989) (lf 62129722662989)) (lf 3391803)))) (node (node (node (node (lf 548869) (lf 3490121) (lf 548869) (lf 548869)) (node (lf 1269903) (lf 100067638165556) (lf 1269903) (lf 1269903)) (node (lf 99740291179273090748661770) (lf 738667308461096972) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407344877774) (lf 134156257230956) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 40133315338245) (lf 3375481) (lf 40133315338245) (lf 40133315338245)) (node (lf 25841409253391) (lf 8265105215404137693238) (lf 25841409253391) (lf 25841409253391)) (node (lf 12470512451469747699730) (lf 8560036929110215540756) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 16577650871)) (node (node (lf 1543675923) (lf 13691543628) (lf 1543675923) (lf 1543675923)) (node (lf 65424767508519) (lf 11140849702) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827035) (lf 8707745998485074772004) (lf 1827035) (lf 1827035)) (lf 2105591)) (node (node (lf 10330428900450345598984) (lf 16643981328) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 17181409440) (lf 6272559592575707807752) (lf 17181409440) (lf 17181409440)) (node (lf 6912794663) (lf 115460666966066) (lf 6912794663) (lf 6912794663)) (lf 3522845))) (node (node (node (lf 1335443) (lf 3227987) (lf 1335443) (lf 1335443)) (node (lf 15100813465) (lf 138550679928886) (lf 15100813465) (lf 15100813465)) (node (lf 59928551710733) (lf 801717703244398604) (lf 59928551710733) (lf 59928551710733)) (lf 16846332147)) (node (node (lf 5033517067) (lf 3473791) (lf 5033517067) (lf 5033517067)) (node (lf 102816619585683) (lf 9298140910026889052236) (lf 102816619585683) (lf 102816619585683)) (node (lf 1761367) (lf 1098959680723943444) (lf 1761367) (lf 1761367)) (lf 1153058410315284712)) (node (node (lf 15944596496403) (lf 16644333688) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339772813337) (lf 516152) (lf 31339772813337) (lf 31339772813337)) (node (lf 942183) (lf 7231925408891845099558) (lf 942183) (lf 942183)) (lf 2105597)) (node (node (lf 10537361555) (lf 109961363914776) (lf 10537361555) (lf 10537361555)) (node (lf 13758963909) (lf 9002749773083725561864) (lf 13758963909) (lf 13758963909)) (node (lf 136904835915977) (lf 1098987168514752568) (lf 136904835915977) (lf 136904835915977)) (lf 3309863))) (node (node (node (lf 11074084997) (lf 3473761) (lf 11074084997) (lf 11074084997)) (node (lf 10773348927598900822020) (lf 119860458373196) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1679501) (lf 103363488743436) (lf 1679501) (lf 1679501)) (lf 13724918087124272316468)) (node (node (lf 42332338626565) (lf 10939990040) (lf 42332338626565) (lf 42332338626565)) (node (lf 64324987412501) (lf 14966390792) (lf 64324987412501) (lf 64324987412501)) (node (lf 12765696389844703002650) (lf 129752305074196) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 16846315707)) (node (node (lf 10268876933) (lf 1008913530995081268) (lf 10268876933) (lf 10268876933)) (node (lf 94905178124558541550600218) (lf 1099000917779185732) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925315) (lf 801734195918815274) (lf 1925315) (lf 1925315)) (lf 3482023)) (node (node (lf 86322065875085) (lf 7527172385566955733016) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217821735768159698950) (lf 9127264264) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726091) (lf 8707773033276978577468) (lf 15906726091) (lf 15906726091)) (lf 3277107))) (node (node (node (lf 79187223900077411688054791) (lf 3309933) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1908903) (lf 136354475212896) (lf 1908903) (lf 1908903)) (node (lf 8781650092016033906830) (lf 9003056020057410568204) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8121147507)) (node (node (lf 5301739535) (lf 1335342) (lf 5301739535) (lf 5301739535)) (node (lf 134702322573477) (lf 9932890132) (lf 134702322573477) (lf 134702322573477)) (node (lf 1843405) (lf 8707664933691781955620) (lf 1843405) (lf 1843405)) (lf 16980549869)) (node (node (lf 12282175639) (lf 819738698689216528) (lf 12282175639) (lf 12282175639)) (node (lf 11658900734477227950108) (lf 15571083368) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 15906709733) (lf 1044932977064607794) (lf 15906709733) (lf 15906709733)) (lf 3457297)) (node (node (lf 270363) (lf 927827290380156956) (lf 270363) (lf 270363)) (node (lf 1477220814650114056) (lf 8707773004689676255240) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 13429788191944845590604) (lf 129755526299716) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3522875)))) (node (node (node (node (lf 1106053) (lf 3260747) (lf 1106053) (lf 1106053)) (node (lf 1826959) (lf 113261777895476) (lf 1826959) (lf 1826959)) (node (lf 129206509478091) (lf 90169349013516) (lf 129206509478091) (lf 129206509478091)) (lf 13577380161132323242088)) (node (node (lf 9740205143286557491204) (lf 3187075) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11142328850567594819598) (lf 9150503897146556252218) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14430134419) (lf 93468420816916) (lf 14430134419) (lf 14430134419)) (lf 66528440295481)) (node (node (lf 5570256915) (lf 13825065027) (lf 5570256915) (lf 5570256915)) (node (lf 65424633258007) (lf 882798991828877354) (lf 65424633258007) (lf 65424633258007)) (node (lf 193522637217886) (lf 111061680865316) (lf 193522637217886) (lf 193522637217886)) (lf 2056431)) (node (node (lf 720660063086346376) (lf 1116992771199516688) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 614467) (lf 7453151213295266594824) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 8707908135768241799218) (lf 15638257831) (lf 15638257831)) (lf 3490079))) (node (node (node (lf 872488965) (lf 3359063) (lf 872488965) (lf 872488965)) (node (lf 319523) (lf 123157785346106) (lf 319523) (lf 319523)) (node (lf 13758980293) (lf 8560090967907697573900) (lf 13758980293) (lf 13758980293)) (lf 16846315699)) (node (node (lf 13624254603) (lf 89620398407696) (lf 13624254603) (lf 13624254603)) (node (lf 8929061900174174208146) (lf 8265123242996786741326) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12618104422856248573974) (lf 7305793440084505690132) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 140754200461544)) (node (node (lf 83417800140907063963435012) (lf 16912769148) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1405154423445291032) (lf 134155384815672) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 942115) (lf 7231970444888118886438) (lf 942115) (lf 942115)) (lf 3162371)) (node (node (lf 12550627467) (lf 123155503644696) (lf 12550627467) (lf 12550627467)) (node (lf 15369543813) (lf 93467615510536) (lf 15369543813) (lf 15369543813)) (node (lf 16712016101) (lf 15570108472) (lf 16712016101) (lf 16712016101)) (lf 3244331))) (node (node (node (lf 13221601413) (lf 3162467) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 138552156323916) (lf 1368103) (lf 1368103)) (node (lf 15906480269) (lf 7305793435686459179020) (lf 15906480269) (lf 15906480269)) (lf 16712114419)) (node (node (lf 112710479093899) (lf 918841536568459288) (lf 112710479093899) (lf 112710479093899)) (node (lf 31339638464533) (lf 1099000913752653832) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698569883) (lf 6936723459416915230756) (lf 14698569883) (lf 14698569883)) (lf 2072701)) (node (node (lf 6641530511650192507012) (lf 100066497790006) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103916399583387) (lf 1062958370959122502) (lf 103916399583387) (lf 103916399583387)) (node (lf 8929278100447367282850) (lf 103365502009386) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178761)) (node (node (lf 10537361549) (lf 98966515908636) (lf 10537361549) (lf 10537361549)) (node (lf 118211393151111) (lf 7231970428395444469768) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846250187) (lf 9003074060844199149628) (lf 16846250187) (lf 16846250187)) (lf 3359031))) (node (node (node (lf 13355786375) (lf 3408241) (lf 13355786375) (lf 13355786375)) (node (lf 15637717129) (lf 138555109113976) (lf 15637717129) (lf 15637717129)) (node (lf 15101173961) (lf 738671706507608084) (lf 15101173961) (lf 15101173961)) (lf 7986896951)) (node (node (lf 5301985295) (lf 12080930868) (lf 5301985295) (lf 5301985295)) (node (lf 134702859460757) (lf 765702102982148132) (lf 134702859460757) (lf 134702859460757)) (node (lf 16980385949) (lf 891802890870915108) (lf 16980385949) (lf 16980385949)) (lf 9445872513900345131196)) (node (node (lf 12282159239) (lf 10469212176) (lf 12282159239) (lf 12282159239)) (node (lf 16980091067) (lf 16376389748) (lf 16980091067) (lf 16980091067)) (node (lf 16443613413) (lf 9002857882564526833714) (lf 16443613413) (lf 16443613413)) (lf 3195157)) (node (node (lf 221207) (lf 12080021550) (lf 221207) (lf 221207)) (node (lf 15638012103) (lf 134149546344456) (lf 15638012103) (lf 15638012103)) (node (lf 138554371817676) (lf 9003074065242245660740) (lf 138554371817676) (lf 138554371817676)) (lf 3178821)))) (node (node (node (node (lf 1597573) (lf 3359055) (lf 1597573) (lf 1597573)) (node (lf 2214830097) (lf 12080513076) (lf 2214830097) (lf 2214830097)) (node (lf 8634058124478226456770) (lf 6567788564747913576460) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 1657395039200706664)) (node (node (lf 10268778629) (lf 3416479) (lf 10268778629) (lf 10268778629)) (node (lf 63225878470707) (lf 9298077857433082495048) (lf 63225878470707) (lf 63225878470707)) (node (lf 1728661) (lf 7453286327881157722132) (lf 1728661) (lf 1728661)) (lf 113643749955258445950943288)) (node (node (lf 12013707411) (lf 15033720928) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 14966669354) (lf 100617327796375) (lf 100617327796375)) (node (lf 1585337444088922144) (lf 129753378816036) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 2105473)) (node (node (lf 87971199090824) (lf 1008926169741606928) (lf 87971199090824) (lf 87971199090824)) (node (lf 1663171) (lf 6272631650169745866760) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 891820483057057848) (lf 16577781927) (lf 16577781927)) (lf 3227941))) (node (node (node (lf 1409392645) (lf 3359067) (lf 1409392645) (lf 1409392645)) (node (lf 1368227) (lf 112163608428616) (lf 1368227) (lf 1368227)) (node (lf 13758980293) (lf 882782497342423052) (lf 13758980293) (lf 13758980293)) (lf 68727329415221)) (node (node (lf 13624369291) (lf 1597456) (lf 13624369291) (lf 13624369291)) (node (lf 31339638579237) (lf 666607515869544456) (lf 31339638579237) (lf 31339638579237)) (node (lf 1108007568553951430) (lf 8560172037099036901396) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8389615675)) (node (node (lf 10182836931263069331460) (lf 7516569635) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1531963) (lf 1004413780731969604) (lf 1531963) (lf 1531963)) (node (lf 1990885) (lf 7748515307749944885286) (lf 1990885) (lf 1990885)) (lf 3252619)) (node (node (lf 15944730714125) (lf 927825091356901400) (lf 15944730714125) (lf 15944730714125)) (node (lf 56630151028807) (lf 7305712368694143107080) (lf 56630151028807) (lf 56630151028807)) (node (lf 1925227) (lf 1099005860212703288) (lf 1925227) (lf 1925227)) (lf 3359023))) (node (node (node (lf 7231862348606289805445) (lf 3342691) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10847144907794593103878) (lf 123159664394326) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12322920488879339946054) (lf 8707745985290935238668) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 139104933028021)) (node (node (lf 112159649513604) (lf 10469269532) (lf 112159649513604) (lf 112159649513604)) (node (lf 64325524299813) (lf 945832893937762316) (lf 64325524299813) (lf 64325524299813)) (node (lf 1843419) (lf 7231889378995314442276) (lf 1843419) (lf 1843419)) (lf 114852675792889672658419772)) (node (node (lf 3691192343) (lf 1008918479804039244) (lf 3691192343) (lf 3691192343)) (node (lf 1126003273486450842) (lf 13556768842) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 7047258181) (lf 8707746001783609655338) (lf 7047258181) (lf 7047258181)) (lf 3326217)) (node (node (lf 10805813397) (lf 112160655638556) (lf 10805813397) (lf 10805813397)) (node (lf 8486466154191170060422) (lf 7453367386077380771848) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941613) (lf 8560181070686570725444) (lf 1941613) (lf 1941613)) (lf 3178809))) (node (node (node (lf 13355901063) (lf 3506545) (lf 13355901063) (lf 13355901063)) (node (lf 32438747488267) (lf 819754095744565300) (lf 32438747488267) (lf 32438747488267)) (node (lf 15034073292) (lf 7748371182666264117268) (lf 15034073292) (lf 15034073292)) (lf 16712130803)) (node (node (lf 9346855575561) (lf 12482723875) (lf 9346855575561) (lf 9346855575561)) (node (lf 1098981675319574676) (lf 909817291058266148) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16980222109) (lf 1062939679261130788) (lf 16980222109) (lf 16980222109)) (lf 1056863)) (node (node (lf 1253401) (lf 12482723856) (lf 1253401) (lf 1253401)) (node (lf 16980091037) (lf 6567671468958578475016) (lf 16980091037) (lf 16980091037)) (node (lf 16443547813) (lf 107764085456946) (lf 16443547813) (lf 16443547813)) (lf 3375385)) (node (node (lf 778263) (lf 13690830894) (lf 778263) (lf 778263)) (node (lf 15638012041) (lf 666609714423037964) (lf 15638012041) (lf 15638012041)) (node (lf 7584211051) (lf 129755660517446) (lf 7584211051) (lf 7584211051)) (lf 3293509))))) (node (node (node (node (node (lf 90117) (lf 3260743) (lf 90117) (lf 90117)) (node (lf 1319055) (lf 917550) (lf 1319055) (lf 1319055)) (node (lf 50033081278475) (lf 8559955859918876213260) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449731119) (lf 127557442535506) (lf 7449731119) (lf 7449731119))) (node (node (lf 40133315338247) (lf 3309941) (lf 40133315338247) (lf 40133315338247)) (node (lf 128655344099490) (lf 918833287546896436) (lf 128655344099490) (lf 128655344099490)) (node (lf 63227757748243) (lf 6567788569145960087572) (lf 63227757748243) (lf 63227757748243)) (lf 16577880247)) (node (node (lf 1224996691971784712) (lf 13422362691) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 31339772796951) (lf 1044925280483532836) (lf 31339772796951) (lf 31339772796951)) (node (lf 778327) (lf 7453367401470543560740) (lf 778327) (lf 778327)) (lf 909407)) (node (node (lf 31337759285257) (lf 14630469648) (lf 31337759285257) (lf 31337759285257)) (node (lf 516143) (lf 8707493781512778776584) (lf 516143) (lf 516143)) (node (lf 7449927751) (lf 9002902918560800620594) (lf 7449927751) (lf 7449927751)) (lf 3391773))) (node (node (node (lf 1204363) (lf 3539279) (lf 1204363) (lf 1204363)) (node (lf 10805813401) (lf 123157516910646) (lf 10805813401) (lf 10805813401)) (node (lf 1679437) (lf 8560036924712169029644) (lf 1679437) (lf 1679437)) (lf 8255332435)) (node (node (lf 2885787659) (lf 3359103) (lf 2885787659) (lf 2885787659)) (node (lf 102816619602099) (lf 8265105227498765598796) (lf 102816619602099) (lf 102816619602099)) (node (lf 2007189) (lf 9932570644) (lf 2007189) (lf 2007189)) (lf 136905775554793)) (node (node (lf 14161240211) (lf 917571) (lf 14161240211) (lf 14161240211)) (node (lf 135252212596886) (lf 107758515421240) (lf 135252212596886) (lf 135252212596886)) (node (lf 942181) (lf 93469628776486) (lf 942181) (lf 942181)) (lf 8658034785)) (node (node (lf 6107144219) (lf 98966247473176) (lf 6107144219) (lf 6107144219)) (node (lf 97926681079912863791333380) (lf 7453223270889304653832) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642313) (lf 1098986069003108408) (lf 66528037642313) (lf 66528037642313)) (lf 3211559))) (node (node (node (lf 4630814725) (lf 3375457) (lf 4630814725) (lf 4630814725)) (node (lf 1315106070263537698) (lf 138551887888456) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 15906480325) (lf 1098955282677432332) (lf 15906480325) (lf 15906480325)) (lf 13724936103172250681444)) (node (node (lf 42332338626571) (lf 123156241842192) (lf 42332338626571) (lf 42332338626571)) (node (lf 64325524299827) (lf 1004413776705437704) (lf 64325524299827) (lf 64325524299827)) (node (lf 1794139) (lf 8707754996888236507156) (lf 1794139) (lf 1794139)) (lf 16980599019)) (node (node (lf 86321931657349) (lf 918841538447507508) (lf 86321931657349) (lf 86321931657349)) (node (lf 67623924949035) (lf 14966882372) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892547) (lf 108862791794726) (lf 1892547) (lf 1892547)) (lf 3326211)) (node (node (lf 10478020867438799962124) (lf 810731503327019032) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 98530627489893313900199942) (lf 9002812823478508863496) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7181262891) (lf 8707746011679214305340) (lf 7181262891) (lf 7181262891)) (lf 3522863))) (node (node (node (lf 4764803079) (lf 3195245) (lf 4764803079) (lf 4764803079)) (node (lf 1368229) (lf 14630649946) (lf 1368229) (lf 1368229)) (node (lf 13893197967) (lf 127552744914956) (lf 13893197967) (lf 13893197967)) (lf 16443547829)) (node (node (lf 1140973579) (lf 1008895937198424092) (lf 1140973579) (lf 1140973579)) (node (lf 103915996995733) (lf 882786897200971796) (lf 103915996995733) (lf 103915996995733)) (node (lf 1794205) (lf 7305712384087305895972) (lf 1794205) (lf 1794205)) (lf 16980599021)) (node (node (lf 5838921751) (lf 702645106632753168) (lf 5838921751) (lf 5838921751)) (node (lf 68723570860085) (lf 14966997074) (lf 68723570860085) (lf 68723570860085)) (node (lf 7852564549) (lf 882803388063350834) (lf 7852564549) (lf 7852564549)) (lf 3375377)) (node (node (lf 12684861589) (lf 10469900316) (lf 12684861589) (lf 12684861589)) (node (lf 57729259986953) (lf 8707754990291166740488) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727060930637) (lf 115461874925636) (lf 68727060930637) (lf 68727060930637)) (lf 3440955)))) (node (node (node (node (lf 155655) (lf 3162443) (lf 155655) (lf 155655)) (node (lf 1826971) (lf 102266661453876) (lf 1826971) (lf 1826971)) (node (lf 99740291233316286277107722) (lf 7231862344203410636812) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 62129856946281) (lf 9003074085033454960744) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 40133852209157) (lf 3424633) (lf 40133852209157) (lf 40133852209157)) (node (lf 61026049810471) (lf 1116992771199991862) (lf 61026049810471) (lf 61026049810471)) (node (lf 12470512453668770955282) (lf 8707610881700160389140) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 9150697582724241866934)) (node (node (lf 1812111379) (lf 13690830915) (lf 1812111379) (lf 1812111379)) (node (lf 65424767508503) (lf 14966636582) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827031) (lf 9002893903664964468772) (lf 1827031) (lf 1827031)) (lf 2105583)) (node (node (lf 84122774184073) (lf 16912449552) (lf 84122774184073) (lf 84122774184073)) (node (lf 1597507) (lf 6567707497755597504520) (lf 1597507) (lf 1597507)) (node (lf 16040927463) (lf 8560235103986494619698) (lf 16040927463) (lf 16040927463)) (lf 3359007))) (node (node (node (lf 1597587) (lf 3277139) (lf 1597587) (lf 1597587)) (node (lf 1843361) (lf 109963645616186) (lf 1843361) (lf 1843361)) (node (lf 59928551661581) (lf 6936777489418304241676) (lf 59928551661581) (lf 59928551661581)) (lf 16443662547)) (node (node (lf 9597722763) (lf 3506559) (lf 9597722763) (lf 9597722763)) (node (lf 6863008549520194945170) (lf 1117004865827897420) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 65426781003847) (lf 7231970434992514236436) (lf 65426781003847) (lf 65426781003847)) (lf 140754200477940)) (node (node (lf 29139004465171) (lf 16643981379) (lf 29139004465171) (lf 29139004465171)) (node (lf 66524279136309) (lf 778296) (lf 66524279136309) (lf 66524279136309)) (node (lf 942187) (lf 97867675353126) (lf 942187) (lf 942187)) (lf 17249018081)) (node (node (lf 10537361547) (lf 112160387203096) (lf 10537361547) (lf 10537361547)) (node (lf 13490495621) (lf 7231871349203642138632) (lf 13490495621) (lf 13490495621)) (node (lf 16712016103) (lf 13556596792) (lf 16712016103) (lf 16712016103)) (lf 3326247))) (node (node (node (lf 13221568645) (lf 3490145) (lf 13221568645) (lf 13221568645)) (node (lf 12148056197) (lf 123158993305676) (lf 12148056197) (lf 12148056197)) (node (lf 15906480269) (lf 8560136003903971360780) (lf 15906480269) (lf 15906480269)) (lf 13724936101522781798452)) (node (node (lf 42333143965709) (lf 10201096216) (lf 42333143965709) (lf 42333143965709)) (node (lf 33538930286629) (lf 1044909887320743944) (lf 33538930286629) (lf 33538930286629)) (node (lf 12765696389844702937114) (lf 134150351650836) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 16846250171)) (node (node (lf 12147957909) (lf 107214464221236) (lf 12147957909) (lf 12147957909)) (node (lf 103916399648939) (lf 13288333382) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925283) (lf 97867943788586) (lf 1925283) (lf 1925283)) (lf 3383707)) (node (node (lf 103914386186389) (lf 1116976278525575192) (lf 103914386186389) (lf 103914386186389)) (node (lf 118211393167559) (lf 1044909887320424456) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906726059) (lf 127555966140476) (lf 15906726059) (lf 15906726059)) (lf 3309875))) (node (node (node (lf 9597689991) (lf 3342701) (lf 9597689991) (lf 9597689991)) (node (lf 15637733513) (lf 138553498501216) (lf 15637733513) (lf 15637733513)) (node (lf 13893214409) (lf 9003074034455920082956) (lf 13893214409) (lf 13893214409)) (lf 8121147495)) (node (node (lf 3154239499) (lf 548910) (lf 3154239499) (lf 3154239499)) (node (lf 134702322573461) (lf 14966489108) (lf 134702322573461) (lf 134702322573461)) (node (lf 2072801) (lf 9002812838871671652388) (lf 2072801) (lf 2072801)) (lf 139104664527037)) (node (node (lf 14429659287) (lf 918817891967762448) (lf 14429659287) (lf 14429659287)) (node (lf 1423205656064065564) (lf 15838576735) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 16443580645) (lf 1062947375842525234) (lf 16443580645) (lf 16443580645)) (lf 3490065)) (node (node (lf 270359) (lf 8264952078723155656732) (lf 270359) (lf 270359)) (node (lf 1477237857281671176) (lf 115457848393736) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 1135037413930598604) (lf 134153572876356) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3277117)))) (node (node (node (node (lf 1138821) (lf 3293515) (lf 1138821) (lf 1138821)) (node (lf 999887088542466190) (lf 117659824472116) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 113813212455051) (lf 8560027917512914272268) (lf 113813212455051) (lf 113813212455051)) (lf 1657386792662171752)) (node (node (lf 9740205143287027277830) (lf 3219847) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1466419) (lf 9150566947541339553850) (lf 1466419) (lf 1466419)) (node (lf 8929206034056095482002) (lf 801722101290909716) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 70926621122617)) (node (node (lf 5570453523) (lf 13826023502) (lf 5570453523) (lf 5570453523)) (node (lf 65424633159703) (lf 1004410480452206634) (lf 65424633159703) (lf 65424633159703)) (node (lf 193520556818464) (lf 8707773020082839044132) (lf 193520556818464) (lf 193520556818464)) (lf 2023663)) (node (node (lf 87971199107220) (lf 918844280247222288) (lf 87971199107220) (lf 87971199107220)) (node (lf 680003) (lf 81372987424776) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 882808885621522488) (lf 16040911047) (lf 16040911047)) (lf 3522847))) (node (node (node (lf 1409359877) (lf 3408215) (lf 1409359877) (lf 1409359877)) (node (lf 352291) (lf 12483166266) (lf 352291) (lf 352291)) (node (lf 1679563) (lf 8707664920497642422284) (lf 1679563) (lf 1679563)) (lf 16309182643)) (node (node (lf 11476787339) (lf 286736) (lf 11476787339) (lf 11476787339)) (node (lf 8929061901273685835922) (lf 1008926170815397978) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804116164807) (lf 7453367392674450538516) (lf 135804116164807) (lf 135804116164807)) (lf 2056315)) (node (node (lf 10182836931263069331474) (lf 16912449603) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1405189058262908980) (lf 909830485197799484) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 106994141370981130044981282) (lf 103365233573926) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3187075)) (node (node (lf 14698373275) (lf 10201464856) (lf 14698373275) (lf 14698373275)) (node (lf 8412634141899923931268) (lf 8707628889501600137224) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241481) (lf 15838576696) (lf 15638241481) (lf 15638241481)) (lf 3260715))) (node (node (node (lf 11074183301) (lf 3195235) (lf 11074183301) (lf 11074183301)) (node (lf 56628540203047) (lf 123159127523406) (lf 56628540203047) (lf 56628540203047)) (node (lf 1695823) (lf 7748515293456293724172) (lf 1695823) (lf 1695823)) (lf 16980549875)) (node (node (lf 112710479093893) (lf 1008895936929988632) (lf 112710479093893) (lf 112710479093893)) (node (lf 64325255864357) (lf 666609717040283660) (lf 64325255864357) (lf 64325255864357)) (node (lf 16846119115) (lf 7231871364596804927524) (lf 16846119115) (lf 16846119115)) (lf 68727732084845)) (node (node (lf 1237015) (lf 1008908582051905594) (lf 1237015) (lf 1237015)) (node (lf 138001394393259) (lf 1099000917913403462) (lf 138001394393259) (lf 138001394393259)) (node (lf 1876069) (lf 7453367404769078444074) (lf 1876069) (lf 1876069)) (lf 3211529)) (node (node (lf 12684861595) (lf 100066027552796) (lf 12684861595) (lf 12684861595)) (node (lf 8486466157489772093634) (lf 7453331357280361742344) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846250155) (lf 7453376426261984362564) (lf 16846250155) (lf 16846250155)) (lf 3424567))) (node (node (node (lf 11208351879) (lf 3441009) (lf 11208351879) (lf 11208351879)) (node (lf 1908873) (lf 1008905279020367918) (lf 1908873) (lf 1908873)) (node (lf 123159128408264) (lf 6936714443421567451156) (lf 123159128408264) (lf 123159128408264)) (lf 7986798679)) (node (node (lf 13892706443) (lf 12080144436) (lf 13892706443) (lf 13892706443)) (node (lf 134702322458773) (lf 90166329278500) (lf 134702322458773) (lf 134702322458773)) (node (lf 2072781) (lf 909817289648832548) (lf 2072781) (lf 2072781)) (lf 1056891)) (node (node (lf 14429642887) (lf 376848) (lf 14429642887) (lf 14429642887)) (node (lf 139100906021045) (lf 1062977062656868447) (lf 139100906021045) (lf 139100906021045)) (node (lf 15906676933) (lf 7305793456577180106802) (lf 15906676933) (lf 15906676933)) (lf 3277077)) (node (node (lf 221199) (lf 12214255662) (lf 221199) (lf 221199)) (node (lf 13490512009) (lf 6051198665889813790732) (lf 13490512009) (lf 13490512009)) (node (lf 1135037413930598604) (lf 111063962566726) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3195205)))) (node (node (node (node (lf 1138823) (lf 3408207) (lf 1138823) (lf 1138823)) (node (lf 6509830173) (lf 136351522422836) (lf 6509830173) (lf 6509830173)) (node (lf 8043708269824413548682) (lf 747674507715854348) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1990771)) (node (node (lf 13490135177) (lf 3441021) (lf 13490135177) (lf 13490135177)) (node (lf 63225878437907) (lf 7896134317226884448332) (lf 63225878437907) (lf 63225878437907)) (node (lf 16443400389) (lf 97866467393556) (lf 16443400389) (lf 16443400389)) (lf 13872528070710259515448)) (node (node (lf 14161191059) (lf 15033172035) (lf 14161191059) (lf 14161191059)) (node (lf 135801968418983) (lf 1044928579018416170) (lf 135801968418983) (lf 135801968418983)) (node (lf 2105569) (lf 134151425392676) (lf 2105569) (lf 2105569)) (lf 8658067577)) (node (node (lf 1269787) (lf 85772107743256) (lf 1269787) (lf 1269787)) (node (lf 1728707) (lf 6567779555349635563528) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 909834881834975288) (lf 15503777959) (lf 15503777959)) (lf 3260709))) (node (node (node (lf 2483134469) (lf 3391835) (lf 2483134469) (lf 2483134469)) (node (lf 1400995) (lf 117661166649416) (lf 1400995) (lf 1400995)) (node (lf 112713566560397) (lf 909804095509299212) (lf 112713566560397) (lf 112713566560397)) (lf 68727597867109)) (node (node (lf 13624500363) (lf 107214463729680) (lf 13624500363) (lf 13624500363)) (node (lf 31339638579221) (lf 666607518017028104) (lf 31339638579221) (lf 31339638579221)) (node (lf 999917328870719638) (lf 8707745989688981749780) (lf 999917328870719638) (lf 999917328870719638)) (lf 8255332443)) (node (node (lf 86321931657363) (lf 7516741678) (lf 86321931657363) (lf 86321931657363)) (node (lf 33539064487979) (lf 945863680263340100) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876163) (lf 107763280150566) (lf 1876163) (lf 1876163)) (lf 3260675)) (node (node (lf 18143888187405) (lf 1008889885857529880) (lf 18143888187405) (lf 18143888187405)) (node (lf 56630687899719) (lf 7453286321284087955464) (lf 56630687899719) (lf 56630687899719)) (node (lf 8255283307) (lf 1099008059235991608) (lf 8255283307) (lf 8255283307)) (lf 3408175))) (node (node (node (lf 1105927) (lf 3178857) (lf 1105927) (lf 1105927)) (node (lf 10847144912192639614982) (lf 14362214486) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12322920488879339945998) (lf 9002893890470824935436) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 16712114405)) (node (node (lf 112160656171146) (lf 10940022812) (lf 112160656171146) (lf 112160656171146)) (node (lf 64325524299797) (lf 9396019212) (lf 64325524299797) (lf 64325524299797)) (node (lf 15101288653) (lf 93469494558756) (lf 15101288653) (lf 15101288653)) (lf 14020102025499227619388)) (node (node (lf 5838675991) (lf 112161125695564) (lf 5838675991) (lf 5838675991)) (node (lf 1126003273486385306) (lf 14966931530) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 7047258149) (lf 9002893906963499352106) (lf 7047258149) (lf 7047258149)) (lf 3178765)) (node (node (lf 103914654638221) (lf 113260167282716) (lf 103914654638221) (lf 103914654638221)) (node (lf 8486466157489704943750) (lf 107761266884616) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930667) (lf 7748542345840383574084) (lf 68727060930667) (lf 68727060930667)) (lf 3211577))) (node (node (node (lf 13356032135) (lf 3539313) (lf 13356032135) (lf 13356032135)) (node (lf 58827831894059) (lf 7527172400960118521908) (lf 58827831894059) (lf 58827831894059)) (node (lf 15034073288) (lf 90169885884436) (lf 15034073288) (lf 15034073288)) (lf 16712130791)) (node (node (lf 18143082815497) (lf 12483584058) (lf 18143082815497) (lf 18143082815497)) (node (lf 1098977826827436180) (lf 1004413778584485924) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1135030266031079580) (lf 1098968476816965668) (lf 1135030266031079580) (lf 1135030266031079580)) (lf 1007735)) (node (node (lf 13745439023113) (lf 13422362640) (lf 13745439023113) (lf 13745439023113)) (node (lf 139100905971869) (lf 630578718380752904) (lf 139100905971869) (lf 139100905971869)) (node (lf 15369543845) (lf 8560172053591711318066) (lf 15369543845) (lf 15369543845)) (lf 3408153)) (node (node (lf 778255) (lf 13825065006) (lf 778255) (lf 778255)) (node (lf 1044945627757707400) (lf 7231790286609372577804) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584211047) (lf 134153707094086) (lf 7584211047) (lf 7584211047)) (lf 3342661))))) (node (node (node (node (node (lf 155653) (lf 3293511) (lf 155653) (lf 155653)) (node (lf 1826977) (lf 16643981358) (lf 1826977) (lf 1826977)) (node (lf 99740291233317385855918146) (lf 8707529812508821061644) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040943823) (lf 129757942218856) (lf 16040943823) (lf 16040943823))) (node (node (lf 40133852209159) (lf 3342709) (lf 40133852209159) (lf 40133852209159)) (node (lf 128654337392778) (lf 1008905280094470196) (lf 128654337392778) (lf 128654337392778)) (node (lf 12470512453668972421186) (lf 7231871355800711905300) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 16577781975)) (node (node (lf 1224996691971768328) (lf 13423370312) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 65424767508531) (lf 1062972118612672548) (lf 65424767508531) (lf 65424767508531)) (node (lf 778319) (lf 107763145932836) (lf 778319) (lf 778319)) (lf 115457138689183988937637950)) (node (node (lf 10330320810210796666888) (lf 15033171984) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1548449) (lf 9002641686692668473352) (lf 1548449) (lf 1548449)) (node (lf 7449927719) (lf 111062620389426) (lf 7449927719) (lf 7449927719)) (lf 3473693))) (node (node (node (lf 1335435) (lf 3162451) (lf 1335435) (lf 1335435)) (node (lf 1319069) (lf 12214730806) (lf 1319069) (lf 1319069)) (node (lf 59928551710789) (lf 8707610877302113878028) (lf 59928551710789) (lf 59928551710789)) (lf 7718199347)) (node (node (lf 5033271307) (lf 3383707) (lf 5033271307) (lf 5033271307)) (node (lf 100617462112403) (lf 8265123241897275113548) (lf 100617462112403) (lf 100617462112403)) (node (lf 16443285653) (lf 1044916484390191124) (lf 16443285653) (lf 16443285653)) (lf 141303956283625)) (node (node (lf 14161436819) (lf 1597552) (lf 14161436819) (lf 14161436819)) (node (lf 135252212498582) (lf 122608700391480) (lf 135252212498582) (lf 135252212498582)) (node (lf 827427) (lf 801731996895559718) (lf 827427) (lf 827427)) (lf 8657969249)) (node (node (lf 3959644179) (lf 100065759117336) (lf 3959644179) (lf 3959644179)) (node (lf 11953940559313576148996) (lf 90169080578056) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282160193960349040712) (lf 13288128568) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3227943))) (node (node (node (lf 9463472261) (lf 3408225) (lf 9463472261) (lf 9463472261)) (node (lf 1315106069256880132) (lf 113263388508236) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 13758931085) (lf 7231970430594467725324) (lf 13758931085) (lf 13758931085)) (lf 112434676557187077582389300)) (node (node (lf 42333143932939) (lf 136350381572112) (lf 42333143932939) (lf 42333143932939)) (node (lf 29140480991253) (lf 945830694914506760) (lf 29140480991253) (lf 29140480991253)) (node (lf 67626072694859) (lf 8707773011286746021908) (lf 67626072694859) (lf 67626072694859)) (lf 16980599003)) (node (node (lf 10537345173) (lf 963877534721294388) (lf 10537345173) (lf 10537345173)) (node (lf 67623924883483) (lf 1044942872669577284) (lf 67623924883483) (lf 67623924883483)) (node (lf 1892515) (lf 127554489745446) (lf 1892515) (lf 1892515)) (lf 3350935)) (node (node (lf 10478020865789331144716) (lf 819738702581776408) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 98531217785703672605851654) (lf 882780298319167496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040960235) (lf 9002893916859104002108) (lf 16040960235) (lf 16040960235)) (lf 3162419))) (node (node (node (lf 4764917767) (lf 3244397) (lf 4764917767) (lf 4764917767)) (node (lf 11208532105) (lf 136354072559706) (lf 11208532105) (lf 11208532105)) (node (lf 16040714439) (lf 129751768203276) (lf 16040714439) (lf 16040714439)) (lf 9298276040563618513076)) (node (node (lf 1140973575) (lf 89620667564060) (lf 1140973575) (lf 1140973575)) (node (lf 134702859460787) (lf 1004410478975811604) (lf 134702859460787) (lf 134702859460787)) (node (lf 14698520733) (lf 7453286336677250744356) (lf 14698520733) (lf 14698520733)) (lf 139105067180221)) (node (node (lf 10268893331) (lf 10200743952) (lf 10268893331) (lf 10268893331)) (node (lf 68723570860061) (lf 1044950569250971730) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564517) (lf 891810587452309554) (lf 7852564517) (lf 7852564517)) (lf 3408145)) (node (node (lf 12684861581) (lf 136349911810076) (lf 12684861581) (lf 12684861581)) (node (lf 57729259970569) (lf 111059801817096) (lf 57729259970569) (lf 57729259970569)) (node (lf 110016824881924623630630988) (lf 8707809066472044118084) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3473723)))) (node (node (node (node (lf 155659) (lf 3195211) (lf 155659) (lf 155659)) (node (lf 1237135) (lf 109963242962996) (lf 1237135) (lf 1237135)) (node (lf 99740291233317385788735498) (lf 7305649320498383061004) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 70926084186217)) (node (node (lf 40133852274697) (lf 3449251) (lf 40133852274697) (lf 40133852274697)) (node (lf 61026049777679) (lf 7527172404258653405242) (lf 61026049777679) (lf 61026049777679)) (node (lf 14698602707) (lf 7231889370199221420052) (lf 14698602707) (lf 14698602707)) (lf 2039929)) (node (node (lf 3422724115) (lf 13691805772) (lf 3422724115) (lf 3422724115)) (node (lf 30239992635415) (lf 1062972118746890278) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827023) (lf 108862657576996) (lf 1827023) (lf 1827023)) (lf 2105567)) (node (node (lf 88520954912905) (lf 819754091852234768) (lf 88520954912905) (lf 88520954912905)) (node (lf 565315) (lf 7231790284410349322248) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 127555295051826) (lf 16577798375) (lf 16577798375)) (lf 3440927))) (node (node (node (lf 7158066364012550996100) (lf 3293523) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1335331) (lf 112162668904506) (lf 1335331) (lf 1335331)) (node (lf 1495254455082893324) (lf 7231925394598193938444) (lf 1495254455082893324) (lf 1495254455082893324)) (lf 16443662515)) (node (node (lf 10403029131) (lf 3539327) (lf 10403029131) (lf 10403029131)) (node (lf 8929061901273753084066) (lf 1135019264605814860) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 47834326425623) (lf 103364025614356) (lf 47834326425623) (lf 47834326425623)) (lf 136905708437736)) (node (node (lf 15944596496389) (lf 16644595832) (lf 15944596496389) (lf 15944596496389)) (node (lf 66524279136281) (lf 1826872) (lf 66524279136281) (lf 66524279136281)) (node (lf 876579) (lf 882796790993584166) (lf 876579) (lf 876579)) (lf 2105593)) (node (node (lf 12550643867) (lf 117657945423896) (lf 12550643867) (lf 12550643867)) (node (lf 15369609413) (lf 91268592222216) (lf 15369609413) (lf 15369609413)) (node (lf 15638257865) (lf 1062960569982206008) (lf 15638257865) (lf 15638257865)) (lf 3162411))) (node (node (node (lf 10000375941) (lf 3514795) (lf 10000375941) (lf 10000375941)) (node (lf 15369412773) (lf 13691125836) (lf 15369412773) (lf 15369412773)) (node (lf 13758931085) (lf 8707709956493916209164) (lf 13758931085) (lf 13758931085)) (lf 13724936103172250566708)) (node (node (lf 9887797105876965343236) (lf 13087473688) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 33538930286613) (lf 1062924286098661384) (lf 33538930286613) (lf 33538930286613)) (node (lf 14698569931) (lf 8707908119275567382548) (lf 14698569931) (lf 14698569931)) (lf 16846119099)) (node (node (lf 12147990677) (lf 1135014320561684532) (lf 12147990677) (lf 12147990677)) (node (lf 103916399648923) (lf 14966898758) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990851) (lf 11408965674) (lf 1990851) (lf 1990851)) (lf 3408135)) (node (node (lf 10537361557) (lf 1134990677303492632) (lf 10537361557) (lf 10537361557)) (node (lf 113812943986823) (lf 1062924286098341896) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040943819) (lf 129754989428796) (lf 16040943819) (lf 16040943819)) (lf 3326259))) (node (node (node (lf 10134560903) (lf 3285391) (lf 10134560903) (lf 10134560903)) (node (lf 1351817) (lf 16643981424) (lf 1351817) (lf 1351817)) (node (lf 15101190349) (lf 6272631656766815633428) (lf 15101190349) (lf 15101190349)) (lf 8121147479)) (node (node (lf 3154239495) (lf 1597486) (lf 3154239495) (lf 3154239495)) (node (lf 103915996881045) (lf 1044916484390510612) (lf 103915996881045) (lf 103915996881045)) (node (lf 1843357) (lf 846766893926121508) (lf 1843357) (lf 1843357)) (lf 16980549821)) (node (node (lf 12282159251) (lf 83570400100368) (lf 12282159251) (lf 12282159251)) (node (lf 12685107381) (lf 15839518828) (lf 12685107381) (lf 12685107381)) (node (lf 15638241477) (lf 1098976173398360114) (lf 15638241477) (lf 15638241477)) (lf 3522833)) (node (node (lf 270351) (lf 7527172387765978988572) (lf 270351) (lf 270351)) (node (lf 13490512069) (lf 127552476479496) (lf 13490512069) (lf 13490512069)) (node (lf 138554371817700) (lf 8707908145663846449220) (lf 138554371817700) (lf 138554371817700)) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 1204357) (lf 1204357)) (node (lf 1318945) (lf 119858847760436) (lf 1318945) (lf 1318945)) (node (lf 129207314800843) (lf 8707601870102859120652) (lf 129207314800843) (lf 129207314800843)) (lf 1657395039200723052)) (node (node (lf 9740205143287027277828) (lf 3375485) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 32439284441139) (lf 8043699260418551283784) (lf 32439284441139) (lf 32439284441139)) (node (lf 1728709) (lf 7231925398996240449556) (lf 1728709) (lf 1728709)) (lf 66528306077753)) (node (node (lf 10134659219) (lf 14362632278) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 909820589593149482) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1585337444088922144) (lf 115459727441956) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 2023647)) (node (node (lf 84122707067016) (lf 1117004865827602448) (lf 84122707067016) (lf 84122707067016)) (node (lf 1614019) (lf 8559955857719852957704) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 12616958008) (lf 16040911015) (lf 16040911015)) (lf 3178789))) (node (node (node (lf 2483101701) (lf 3424599) (lf 2483101701) (lf 2483101701)) (node (lf 417827) (lf 136351925076026) (lf 417827) (lf 417827)) (node (lf 15906480331) (lf 9002812825677532119052) (lf 15906480331) (lf 15906480331)) (lf 2007157)) (node (node (lf 13624270987) (lf 1335312) (lf 13624270987) (lf 13624270987)) (node (lf 1482805) (lf 1135030259722092640) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 7748515297854340235284) (lf 118211661586583) (lf 118211661586583)) (lf 8389615731)) (node (node (lf 10182836929063844724740) (lf 16913031292) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11511308765289750364184) (lf 12617244732) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1892581) (lf 7305793449980110340134) (lf 1892581) (lf 1892581)) (lf 3195139)) (node (node (lf 8043618171440365453450) (lf 136349643374616) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630279) (lf 801715504221143048) (lf 1630279) (lf 1630279)) (node (lf 16712016073) (lf 16375513144) (lf 16712016073) (lf 16712016073)) (lf 3309867))) (node (node (node (lf 13221666949) (lf 3228003) (lf 13221666949) (lf 13221666949)) (node (lf 56628003266567) (lf 13825343566) (lf 56628003266567) (lf 56628003266567)) (node (lf 61028197556295) (lf 107761535320076) (lf 61028197556295) (lf 61028197556295)) (lf 16443662517)) (node (node (lf 85771370446980) (lf 83570400190488) (lf 85771370446980) (lf 85771370446980)) (node (lf 64325255864341) (lf 882782499154460684) (lf 64325255864341) (lf 64325255864341)) (node (lf 14698504347) (lf 91270471270436) (lf 14698504347) (lf 14698504347)) (lf 68727329366077)) (node (node (lf 1677910035) (lf 963882483530252364) (lf 1677910035) (lf 1677910035)) (node (lf 846779546229620890) (lf 945866978798223434) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 7315726437) (lf 107763548586026) (lf 7315726437) (lf 7315726437)) (lf 3227913)) (node (node (lf 88521223348365) (lf 102265050841116) (lf 88521223348365) (lf 88521223348365)) (node (lf 7896134315035445444742) (lf 103363220307976) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15772246187) (lf 7748524331441874059332) (lf 15772246187) (lf 15772246187)) (lf 3506487))) (node (node (node (lf 13355835527) (lf 3457393) (lf 13355835527) (lf 13355835527)) (node (lf 127554490237064) (lf 102262098051118) (lf 127554490237064) (lf 127554490237064)) (node (lf 123159128408264) (lf 7231862348601457147924) (lf 123159128408264) (lf 123159128408264)) (lf 7986798647)) (node (node (lf 13892706439) (lf 13087703092) (lf 13892706439) (lf 13892706439)) (node (lf 846776247694688404) (lf 846766896274964516) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1679517) (lf 11006312484) (lf 1679517) (lf 1679517)) (lf 1056887)) (node (node (lf 14429905047) (lf 12080021520) (lf 14429905047) (lf 14429905047)) (node (lf 12685058205) (lf 5460866824533992112136) (lf 12685058205) (lf 12685058205)) (node (lf 15906676901) (lf 7453367409167124955186) (lf 15906676901) (lf 15906676901)) (lf 3293461)) (node (node (lf 778267) (lf 12482723886) (lf 778267) (lf 778267)) (node (lf 15638012101) (lf 6124985642184786214924) (lf 15638012101) (lf 15638012101)) (node (lf 138554371768524) (lf 115462009143366) (lf 138554371768524) (lf 138554371768524)) (lf 3227973)))) (node (node (node (node (lf 1204359) (lf 3440975) (lf 1204359) (lf 1204359)) (node (lf 2214797329) (lf 138550545711156) (lf 2214797329) (lf 2214797329)) (node (lf 8634004080183119200394) (lf 6936723446222775697420) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7852679251)) (node (node (lf 900803497552822404) (lf 3473789) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 92487031319406406334308386) (lf 8043708269816829296716) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 16443400341) (lf 8560090972305744085012) (lf 16443400341) (lf 16443400341)) (lf 13872496543863466164280)) (node (node (lf 12013723795) (lf 15033983072) (lf 12013723795) (lf 12013723795)) (node (lf 135801968320663) (lf 1004410480989077554) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843361) (lf 8707908128071660404772) (lf 1843361) (lf 1843361)) (lf 8658067569)) (node (node (lf 1946378259) (lf 8264843990133075312664) (lf 1946378259) (lf 1946378259)) (node (lf 1613893) (lf 738665109437841416) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 13153894456) (lf 1908841) (lf 1908841)) (lf 3309861))) (node (node (node (lf 4630618117) (lf 3473755) (lf 4630618117) (lf 4630618117)) (node (lf 1466531) (lf 123158724870216) (lf 1466531) (lf 1466531)) (node (lf 15906480331) (lf 9395699724) (lf 15906480331) (lf 15906480331)) (lf 68727597867061)) (node (node (lf 7453250302387237781643) (lf 100066497314832) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325255864371) (lf 1004384089891045384) (lf 64325255864371) (lf 64325255864371)) (node (lf 1108007568553951382) (lf 9002893894868871446548) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8255332411)) (node (node (lf 99516071190675) (lf 878304193998700596) (lf 99516071190675) (lf 99516071190675)) (node (lf 33539064422427) (lf 1004418178778546244) (lf 33539064422427) (lf 33539064422427)) (node (lf 1876131) (lf 8560172046994641551398) (lf 1876131) (lf 1876131)) (lf 3285391)) (node (node (lf 33537050976269) (lf 7379508360984463310872) (lf 33537050976269) (lf 33537050976269)) (node (lf 47834057990151) (lf 97865662087176) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315742795) (lf 7453367414664683094076) (lf 7315742795) (lf 7315742795)) (lf 3440943))) (node (node (node (lf 1006706695) (lf 3211625) (lf 1006706695) (lf 1006706695)) (node (lf 12282290311) (lf 136353804124246) (lf 12282290311) (lf 12282290311)) (node (lf 12322920488879339913230) (lf 108861046964236) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 16712114357)) (node (node (lf 918820095354028164) (lf 10469531676) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 64324987297813) (lf 14966423564) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101288605) (lf 801730897383931940) (lf 15101288605) (lf 15101288605)) (lf 14020102025499227553852)) (node (node (lf 3691175955) (lf 1135019267223158860) (lf 3691175955) (lf 3691175955)) (node (lf 1126002723126591642) (lf 1044946171204460618) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7852630117) (lf 108863060230186) (lf 7852630117) (lf 7852630117)) (lf 3244301)) (node (node (lf 10805813389) (lf 117658213859356) (lf 10805813389) (lf 10805813389)) (node (lf 1646665) (lf 8707745983091911983112) (lf 1646665) (lf 1646665)) (node (lf 68726792478797) (lf 111063828348996) (lf 68726792478797) (lf 68726792478797)) (lf 3277113))) (node (node (node (lf 7305658333200028598407) (lf 3178869) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10994736874783047434250) (lf 900818889037381684) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 15034056904) (lf 8560027921910960783380) (lf 15034056904) (lf 15034056904)) (lf 16712130775)) (node (node (lf 10035172900632860393480) (lf 12482797626) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1098981675319459988) (lf 945846088077295652) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1826911) (lf 103365099356196) (lf 1826911) (lf 1826911)) (lf 1007727)) (node (node (lf 31337759301653) (lf 13690830864) (lf 31337759301653) (lf 31337759301653)) (node (lf 1135011022429913244) (lf 7231754255613330292744) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 9003074085041038983332) (lf 8707746006181656166450) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3424537)) (node (node (lf 86441664369572614215221262) (lf 14362001454) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1663051) (lf 7305577262904345001996) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 127556905664586) (lf 7584211023) (lf 7584211023)) (lf 3162439))))) (node (node (node (node (node (lf 286725) (lf 3424585) (lf 286725) (lf 286725)) (node (lf 1269911) (lf 16912449582) (lf 1269911) (lf 1269911)) (node (lf 99739700883462732043010058) (lf 6567779557548658819084) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911055) (lf 134155988795496) (lf 16040911055) (lf 16040911055))) (node (node (lf 13745036271621) (lf 3252619) (lf 13745036271621) (lf 13745036271621)) (node (lf 1053944578863022218) (lf 7527172402059630149686) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12470404365078690807826) (lf 91269397528596) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 16577781943)) (node (node (lf 1204243) (lf 13690830883) (lf 1204243) (lf 1204243)) (node (lf 31339772698647) (lf 1004410480183771174) (lf 31339772698647) (lf 31339772698647)) (node (lf 1843423) (lf 8560172045895129923620) (lf 1843423) (lf 1843423)) (lf 2105595)) (node (node (lf 10330428900450345598996) (lf 917520) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 2105533) (lf 6051198663690790535176) (lf 2105533) (lf 2105533)) (node (lf 7986798631) (lf 9002920932959310135346) (lf 7986798631) (lf 7986798631)) (lf 3490077))) (node (node (node (lf 1597579) (lf 3195219) (lf 1597579) (lf 1597579)) (node (lf 1319065) (lf 136351656640566) (lf 1319065) (lf 1319065)) (node (lf 42336231399437) (lf 9002758782482003574796) (lf 42336231399437) (lf 42336231399437)) (lf 16577896691)) (node (node (lf 2885902347) (lf 3408255) (lf 2885902347) (lf 2885902347)) (node (lf 133603213615283) (lf 9150566957436944203852) (lf 133603213615283) (lf 133603213615283)) (node (lf 134154513055892) (lf 1062930883168108564) (lf 134154513055892) (lf 134154513055892)) (lf 1153058410315284712)) (node (node (lf 1220629) (lf 16643981347) (lf 1220629) (lf 1220629)) (node (lf 1107986125593821334) (lf 122609103093816) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 876647) (lf 6936777503711955402790) (lf 876647) (lf 876647)) (lf 17249050873)) (node (node (lf 6107389979) (lf 102264782405656) (lf 6107389979) (lf 6107389979)) (node (lf 11953940561512599404548) (lf 8707601867903835865096) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13282196222757368004680) (lf 1044943972181000248) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3260711))) (node (node (node (lf 10000343173) (lf 3440993) (lf 10000343173) (lf 10000343173)) (node (lf 10773348927598900822020) (lf 117661435084876) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1941709) (lf 7453331359479384997900) (lf 1941709) (lf 1941709)) (lf 13724936103172250681396)) (node (node (lf 15944059559941) (lf 10200834072) (lf 15944059559941) (lf 15944059559941)) (node (lf 64324987412517) (lf 9127583752) (lf 64324987412517) (lf 64324987412517)) (node (lf 50033349713947) (lf 127553281785876) (lf 50033349713947) (lf 50033349713947)) (lf 16980598971)) (node (node (lf 99516071190661) (lf 981891933230809140) (lf 99516071190661) (lf 99516071190661)) (node (lf 94905178124558541550665754) (lf 1062972120760156228) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990891) (lf 134151559610406) (lf 1990891) (lf 1990891)) (lf 3416479)) (node (node (lf 10478020867438799912972) (lf 837753101091291160) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 98531217821732469624815622) (lf 891787497708126216) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16846266603) (lf 108864268189756) (lf 16846266603) (lf 16846266603)) (lf 3195187))) (node (node (node (lf 4765048839) (lf 3260781) (lf 4765048839) (lf 4765048839)) (node (lf 1368201) (lf 15033303136) (lf 1368201) (lf 1368201)) (node (lf 13893165199) (lf 134149814779916) (lf 13893165199) (lf 13893165199)) (lf 2023543)) (node (node (lf 3154255887) (lf 376867) (lf 3154255887) (lf 3154255887)) (node (lf 99517816152213) (lf 909808494965243924) (lf 99517816152213) (lf 99517816152213)) (node (lf 16980336797) (lf 97867541135396) (lf 16980336797) (lf 16980336797)) (lf 141304224653501)) (node (node (lf 10268893319) (lf 810731499300257808) (lf 10268893319) (lf 10268893319)) (node (lf 68723570810909) (lf 15570108511) (lf 68723570810909) (lf 68723570810909)) (node (lf 6778560549) (lf 11945836594) (lf 6778560549) (lf 6778560549)) (lf 3440913)) (node (node (lf 6936696433977169445004) (lf 138548935098396) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1477237857281687620) (lf 8560199052099731406856) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 13429734148749317144652) (lf 127556503011396) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3506491)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244363) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1826967) (lf 112162266251316) (lf 1826967) (lf 1826967)) (node (lf 120410416455883) (lf 7453223273088327909388) (lf 120410416455883) (lf 120410416455883)) (lf 13577380161132323242088)) (node (node (lf 9740205138888510980100) (lf 3506553) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11142328850567594852366) (lf 8043699252721969889338) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16309215443) (lf 7305676346494193844244) (lf 16309215443) (lf 16309215443)) (lf 66528440393785)) (node (node (lf 5570207763) (lf 13825761358) (lf 5570207763) (lf 5570207763)) (node (lf 65424633258023) (lf 1099000915765919782) (lf 65424633258023) (lf 65424633258023)) (node (lf 1843297) (lf 9002902910864219226148) (lf 1843297) (lf 1843297)) (lf 2056439)) (node (node (lf 720660063086346376) (lf 1008905279020367888) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 581699) (lf 7305577260705321746440) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 134152364916786) (lf 15638257863) (lf 15638257863)) (lf 3473695))) (node (node (node (lf 1089541) (lf 3342675) (lf 1089541) (lf 1089541)) (node (lf 303139) (lf 119859250413626) (lf 303139) (lf 303139)) (node (lf 1495254455082844172) (lf 97865930522636) (lf 1495254455082844172) (lf 1495254455082844172)) (lf 16577880243)) (node (node (lf 11476770955) (lf 1335363) (lf 11476770955) (lf 11476770955)) (node (lf 8929043885775664726162) (lf 9298276018015710412876) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12618104422856248672278) (lf 9002857866071852417044) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 140754200477928)) (node (node (lf 29139004497941) (lf 16912449571) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279119897) (lf 129757338239032) (lf 66524279119897) (lf 66524279119897)) (node (lf 942147) (lf 11140530214) (lf 942147) (lf 942147)) (lf 2105569)) (node (node (lf 12550627475) (lf 119856968712216) (lf 12550627475) (lf 12550627475)) (node (lf 13758931077) (lf 7453250292487068925960) (lf 13758931077) (lf 13758931077)) (node (lf 136904835899593) (lf 14093533240) (lf 136904835899593) (lf 136904835899593)) (lf 3195179))) (node (node (node (lf 11074117765) (lf 3539297) (lf 11074117765) (lf 11074117765)) (node (lf 1026919682161262724) (lf 136353133035596) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 130305886822541) (lf 9002857861673805905932) (lf 130305886822541) (lf 130305886822541)) (lf 139104933028083)) (node (node (lf 9887797112474035109892) (lf 918823944382414872) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 64325524332597) (lf 1062972116733624328) (lf 64325524332597) (lf 64325524332597)) (node (lf 16846119123) (lf 747687701855387684) (lf 16846119123) (lf 16846119123)) (lf 9298289549712696230074)) (node (node (lf 12147925125) (lf 1008906383028650038) (lf 12147925125) (lf 12147925125)) (node (lf 138001394393267) (lf 1044943972181205062) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990819) (lf 1098971775351849002) (lf 1990819) (lf 1990819)) (lf 3457287)) (node (node (lf 103914386186381) (lf 10469359644) (lf 103914386186381) (lf 103914386186381)) (node (lf 127008023060679) (lf 1098953083654176776) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943787) (lf 134153036005436) (lf 16040943787) (lf 16040943787)) (lf 3424565))) (node (node (node (lf 11208302727) (lf 3375473) (lf 11208302727) (lf 11208302727)) (node (lf 1908901) (lf 16912449648) (lf 1908901) (lf 1908901)) (node (lf 15101190345) (lf 6567779561946705330196) (lf 15101190345) (lf 15101190345)) (lf 8121147447)) (node (node (lf 5301723143) (lf 12080021539) (lf 5301723143) (lf 5301723143)) (node (lf 134702859460773) (lf 1099000914557960212) (lf 134702859460773) (lf 134702859460773)) (node (lf 16980385997) (lf 882795691481956388) (lf 16980385997) (lf 16980385997)) (lf 16980484285)) (node (node (lf 14429642899) (lf 1116976278524854288) (lf 14429642899) (lf 14429642899)) (node (lf 12685107357) (lf 16375513183) (lf 12685107357) (lf 12685107357)) (node (lf 15638241445) (lf 103366038880306) (lf 15638241445) (lf 15638241445)) (lf 3178773)) (node (node (lf 778273) (lf 9150503880653881835548) (lf 778273) (lf 778273)) (node (lf 110514274869385) (lf 129751499767816) (lf 110514274869385) (lf 110514274869385)) (node (lf 130307833233612) (lf 9003056050843736145988) (lf 130307833233612) (lf 130307833233612)) (lf 3547567)))) (node (node (node (node (lf 1335429) (lf 3391821) (lf 1335429) (lf 1335429)) (node (lf 2214830105) (lf 123157382692916) (lf 2214830105) (lf 2214830105)) (node (lf 129206509461643) (lf 9002749775282748817420) (lf 129206509461643) (lf 129206509461643)) (lf 1657395039200723048)) (node (node (lf 10268778631) (lf 3391869) (lf 10268778631) (lf 10268778631)) (node (lf 32439284424723) (lf 9150503904843137646664) (lf 32439284424723) (lf 32439284424723)) (node (lf 2007251) (lf 7305712375291212873748) (lf 2007251) (lf 2007251)) (lf 13872528070710259515496)) (node (node (lf 10403094675) (lf 14631067738) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407757334) (lf 11409285162) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1585337444088922144) (lf 127554355527716) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 1153058960071049438)) (node (node (lf 87971199107208) (lf 1135019264605519888) (lf 87971199107208) (lf 87971199107208)) (node (lf 1630403) (lf 8707529810309797806088) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 1098981670956531768) (lf 16577781959) (lf 16577781959)) (lf 3195173))) (node (node (node (lf 4630585349) (lf 3473751) (lf 4630585349) (lf 4630585349)) (node (lf 1351843) (lf 138550948364346) (lf 1351843) (lf 1351843)) (node (lf 13758980237) (lf 846753699786588172) (lf 13758980237) (lf 13758980237)) (lf 68727597867123)) (node (node (lf 11476885643) (lf 548880) (lf 11476885643) (lf 11476885643)) (node (lf 33538930286643) (lf 134155384815679) (lf 33538930286643) (lf 33538930286643)) (node (lf 135804116066455) (lf 107762072190996) (lf 135804116066455) (lf 135804116066455)) (lf 8389615707)) (node (node (lf 10182836931262867980292) (lf 107214463729710) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1405189058262892568) (lf 1004411581708681284) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 1925349) (lf 7453367402570055188518) (lf 1925349) (lf 1925349)) (lf 3219847)) (node (node (lf 1286173) (lf 138548666662936) (lf 1286173) (lf 1286173)) (node (lf 47834058006599) (lf 7231925392399170682888) (lf 47834058006599) (lf 47834058006599)) (node (lf 1117020816129425608) (lf 1062977062656868408) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3326251))) (node (node (node (lf 13221798021) (lf 3309923) (lf 13221798021) (lf 13221798021)) (node (lf 10846928735012479320070) (lf 136353267253326) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 43435743043599) (lf 8560172032700990390284) (lf 43435743043599) (lf 43435743043599)) (lf 16980582645)) (node (node (lf 918820095354028164) (lf 89620399128600) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 33538661720085) (lf 909804096918732812) (lf 33538661720085) (lf 33538661720085)) (node (lf 9224371956382669815962) (lf 765702100364902436) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 14020102025499227619436)) (node (node (lf 1677910023) (lf 981896879892283468) (lf 1677910023) (lf 1677910023)) (node (lf 1126003273486450858) (lf 1004418179181199434) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 7852597349) (lf 8560172049193664806954) (lf 7852597349) (lf 7852597349)) (lf 3293449)) (node (node (lf 103914654638229) (lf 109961632350236) (lf 103914654638229) (lf 103914654638229)) (node (lf 8486430125394151096454) (lf 7305793433487435923464) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9224444023324234301610) (lf 108864805060676) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3522871))) (node (node (node (lf 11208417415) (lf 3482023) (lf 11208417415) (lf 11208417415)) (node (lf 1400875) (lf 1117015860944044078) (lf 1400875) (lf 1400875)) (node (lf 13826097352) (lf 7305649324896429572116) (lf 13826097352) (lf 13826097352)) (lf 7986667575)) (node (node (lf 113259295359110) (lf 12215148598) (lf 113259295359110) (lf 113259295359110)) (node (lf 1098981675319574692) (lf 1004410480049553444) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2072733) (lf 1044925280483213348) (lf 2072733) (lf 2072733)) (lf 1056879)) (node (node (lf 7896026202252887867526) (lf 12214255632) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16980091061) (lf 6051162634893771505672) (lf 16980091061) (lf 16980091061)) (node (lf 16443547845) (lf 7748515314347014651954) (lf 16443547845) (lf 16443547845)) (lf 3326229)) (node (node (lf 188431) (lf 13422362670) (lf 188431) (lf 188431)) (node (lf 13490495625) (lf 6567707499954620760076) (lf 13490495625) (lf 13490495625)) (node (lf 1957999) (lf 127556637229126) (lf 1957999) (lf 1957999)) (lf 3260741)))) (node (node (node (node (lf 1335431) (lf 3457359) (lf 1335431) (lf 1335431)) (node (lf 6509830169) (lf 109963377180726) (lf 6509830169) (lf 6509830169)) (node (lf 8634058123378647646346) (lf 7231871351402665394188) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 7852679219)) (node (node (lf 1138699) (lf 3506557) (lf 1138699) (lf 1138699)) (node (lf 92487031301390908245950482) (lf 9150512914241415659596) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2007237) (lf 8707664924895688933396) (lf 2007237) (lf 2007237)) (lf 13872528070710259417144)) (node (node (lf 14161207443) (lf 917539) (lf 14161207443) (lf 14161207443)) (node (lf 100617260679318) (lf 909824987639660594) (lf 100617260679318) (lf 100617260679318)) (node (lf 843877) (lf 9003056033251550101540) (lf 843877) (lf 843877)) (lf 8658067553)) (node (node (lf 1946378251) (lf 702645112269930520) (lf 1946378251) (lf 1946378251)) (node (lf 11953940561512800755778) (lf 7231862342004387381256) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 66528037642343) (lf 1044942872669356088) (lf 66528037642343) (lf 66528037642343)) (lf 3326245))) (node (node (node (lf 2483200005) (lf 3490139) (lf 2483200005) (lf 2483200005)) (node (lf 1351717) (lf 13422690376) (lf 1351717) (lf 1351717)) (node (lf 13758980237) (lf 1044912086343680012) (lf 13758980237) (lf 13758980237)) (lf 66528306044981)) (node (node (lf 1155085) (lf 102265520603152) (lf 1155085) (lf 1155085)) (node (lf 33538661834789) (lf 1004400582565707784) (lf 33538661834789) (lf 33538661834789)) (node (lf 1108007568553853078) (lf 108861583835156) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8255135803)) (node (node (lf 10268876947) (lf 900827139937992756) (lf 10268876947) (lf 10268876947)) (node (lf 67624059232299) (lf 13153894463) (lf 67624059232299) (lf 67624059232299)) (node (lf 1925351) (lf 8707745999584586399782) (lf 1925351) (lf 1925351)) (lf 3293443)) (node (node (lf 10477894764999764770828) (lf 7600869289869380583448) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 56630687883271) (lf 8560090965708674318344) (lf 56630687883271) (lf 56630687883271)) (node (lf 7315742763) (lf 107764756545596) (lf 7315742763) (lf 7315742763)) (lf 3457327))) (node (node (node (lf 1543577607) (lf 3309929) (lf 1543577607) (lf 1543577607)) (node (lf 15503646887) (lf 138552827412566) (lf 15503646887) (lf 15503646887)) (node (lf 13893198023) (lf 9002902897670079692812) (lf 13893198023) (lf 13893198023)) (lf 16980549861)) (node (node (lf 112160656171140) (lf 878300893853155356) (lf 112160656171140) (lf 112160656171140)) (node (lf 93091568025198314593337364) (lf 1062926485121916940) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1794253) (lf 6936777502612443775012) (lf 1794253) (lf 1794253)) (lf 14020088513050675347516)) (node (node (lf 5838659603) (lf 1135019269370642508) (lf 5838659603) (lf 5838659603)) (node (lf 1548349) (lf 1099000918181838922) (lf 1548349) (lf 1548349)) (node (lf 7315693637) (lf 134151828045866) (lf 7315693637) (lf 7315693637)) (lf 3293453)) (node (node (lf 103914386137229) (lf 119857237147676) (lf 103914386137229) (lf 103914386137229)) (node (lf 57729259987013) (lf 7453376393276635529224) (lf 57729259987013) (lf 57729259987013)) (node (lf 68727060930661) (lf 8560199085085080240196) (lf 68727060930661) (lf 68727060930661)) (lf 3359035))) (node (node (node (lf 1122313) (lf 3195253) (lf 1122313) (lf 1122313)) (node (lf 10994736881380117200906) (lf 9298059832039456702516) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1728595) (lf 8707601874500905631764) (lf 1728595) (lf 1728595)) (lf 16712130743)) (node (node (lf 1224988445433233416) (lf 13422362659) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1499191) (lf 11006631972) (lf 1499191) (lf 1499191)) (node (lf 794719) (lf 9002857874867945439268) (lf 794719) (lf 794719)) (lf 974959)) (node (node (lf 31337759301641) (lf 13825064976) (lf 31337759301641) (lf 31337759301641)) (node (lf 516155) (lf 7453115184498247565320) (lf 516155) (lf 516155)) (node (lf 7047274567) (lf 108863597101106) (lf 7047274567) (lf 7047274567)) (lf 3490073)) (node (node (lf 1319067) (lf 14630469678) (lf 1319067) (lf 1319067)) (node (lf 50033081294923) (lf 7453151215494289850380) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584210991) (lf 129755928952906) (lf 7584210991) (lf 7584210991)) (lf 3211591))))))
set_option maxRecDepth 524288 in
private def p27399 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x191469b49bd8af200dc0048003137a397421184371bc216f4204880d0e6e1e8c6348c26937b00bc01b8e5d182638840e481df03aa03444df850d08d6098c29d82371a6234b410982cf1c2a09344de49bf84c614ec11b8b071a6234b410982cf1c2a09344df4c138846155400480030b0231a43d087a30e661cdc42d880d0b4e1a5421b8e391b35095e019802f04ae32241ca857b1826095c2508c89806e00cc72f8037005e1eae3d58e2905e609bc6f747ab8ade15e46f74257806600bc12b83950af61eac609cc1304de098c64483ed000e33023d5c4a104ad1d163a287aa800f002400380010b1209641e28c358f522016420880484af00dc019802f1cbe095c2e0ce2905ce38f40178e29056a001c002800104de098c6bd85c11a79095e01980371cbe39742118009000614e42b784371b3e38b42de8409101a1cdc3d18c35046e001c000825705fe0c046bd811905ce0aba72fc26f197139760178e5b83c2037a611ce4701ce308a72cc7050c2e228c72bc8a510dd39062de84090f46224c40646458c8a16f47204e559122202a712c58118d21e84399885b1c49307e01b8031183e300a729c2f30af238a2611c089010e308a728c7330ff931a600380010b020962161c007000a0b0c6344c239806308c250803100663002727c7fd1c47224442d4c23806e00c460fce23183d300e6018c229c9b22443d645218a4211240db8521005e037a725c7d91019148672381b71c421482724c007000616fc13e4e3f805e111406f4e2f82d6084a710c02f0892037a6a9c263190930c61318d3e984f098c6a0487f8e7a20aa290c521186221fc6a94c1b8012000460cc57f078921fe017857b1c520ad404380310066098c5fa8c1b05e60b9c6138c190aae187c34a887f0c91356639b885c9aa700dc0188c1f84c6307a321c5a70a52190a43fc87f0e6e1f6c19b4c318a42039c0748c3099b315b47104c319862391c0db8037006a00bc06f844519a609a46834c319862308a634c33b0c3e0a82618c037036e00bc61880df01aa02c42228423006e002400380031c5e170c7244c3584c634f2611c03118451f2639e87c89847098c1378c228fb31cdc3ff4521836e039c044808701d200dc01a802f0a4233640db8c690b02000400382590f461cdc40680370fb200bc06f80d5015e02c422284230012000c6a9844b081216f46ac47d98b020024000800704b21ea43a08805078a1e8c39b880d0f421ccc42d87d9005e388c2bd8e290af60e540188033005e00240018c3517fa0fb41d984230862110c5ff8c051c7316f42044c35856a160417382f31c4a310c71f8c349c4b155c2d386951879388e00080070b0209643d0873310b600dc0188033005e2fec61c8e251c520ad471c82f31c4638d2712c5530af2169c711c69518b531a601b8035005e31a466cce4701be0354057844519b131a601b802f180630c606f80d5015e09bc2228d56980700c401b8237006600bc0038005000230c471182b504de300c1798c3f18d21706180861f04ae0a7c3d188930f8d1486073808903e607b40188033000e000c00085c10b0209643d087a30e661cdc42d87af0a4209f22e0c1b701ce03a42e08e47006e00d40178009000e000c71280df0b86108c724c27d081238ec3da4e47806a00c46084e438bd2204e405889110c117062e081b701ce03a44094e3997f60b9c6164e378e3a185a409c037006200cc0178c3101be035405888130b8638da409c007000609f43da87411026390a606c8930f4517060db80e7011203a401b8035005e002400380030002170412c87a10f461ea439987370e821f643d7880d100a09f41e285bf0b8638e46068e2581be03540588e249c7300dc7228087006e00d4018802f1c7238a415a8e3e9c8b15bc2bd85751bd9170600380030002149c13e87af0e6e1e8c12b83010b8138861ca83f5182711141d945c1806e00d4018802f1c71148629085bf0b8216942d387210c2a21c43a38783037d303601b8035006200bc00480031c42302c6098c0d1c8a0e541f885bf0766108c2188409181d30c611b8c311c4539167108c0b1826303460a839507e2110c1d94c3184de30c41738c029c8700bc004800301be035421180b1081238da720c883081238ee3a088129c7338e471d80de9c7f0c041984e3b9c76111471ec26f1b3d38ee2228cee9c7330241378c3e9c433884605856d182538de2228e2e9c6b001c0008301066a38c412b4e3391221e82718c7a111221f62717c26f1bbd38b62b7857b1bbd38ae44387b09c5308dc1274e278b02169a712c4451a05388e1278e218ade15ec62b4e1f820a38764248e1b90ee1da270cc16f02e600b22fac5f50a6e17c270bc17102da00b270ac16702ca00b2709c0e7020538463ef88a511291d262ff87250a02039c1108517108621243a5874910721da443a84cb020210a430a4e0d84720a026dec3d908d60f6a6d6c1190c5a0aba6cbcd971b5a10ac6cd4d978852109c6d04d71885636f2675c3df07ca2f8215bc22f048901de15b80771c1a33fc15c8d70856f365c16782b7059633aa707c707035a0d62706c2bd05a6337a03bc0771b2f365c16182d919b9365e67d82bf1ad901de6768d61058e365a039c07300ee084a1d0c38d07412dd67068b75006200d45f94b759c1a2e1c01d8b749c1b00cc01c803f16ed) (q (ReplayFast.packedGroup 6 0x1ac02d801d00222cb40018e4119e9000e2df8003046235046da85530a7a14e416c82430f2a1ccc3d087ad0f8a096c13f82c305fe0ce41598d669c8315ec6ce803d008230f465180d5039207541094e3f8aa60e8c3f8873310a215d46d985331c7a187c36a8d670a5a365271ec3a30bd21fd471ac88710c9022671a806f1a5e09146ce808904da33d20ebc06d00d6004459681d683b7076c06a41d781aa076c0e78212811301bc697823100da01ac00e80111a8236d42a9853d0a722cb412382b505ba0b641638ca31b2a359c158834b069a35341098c31031a075c0448c3c848b08c42a9857b048a33d271cc57b19e938d600e805b00e2369471a8d9d0ae636cc3ca873310a21eb43d0806f1a5e08c42bf838f002235046da85530a7a14e412d82ff1c5a35342df85330c3e359c159833904fe028c0548c3d1b5610ee21d80d89c6b1e743a087f9071e154c1ef83a49c5b14dc29e82849c4b0b64711c6d50c9535062b88db31a8215e467a85771b3a38860218d3687730f741dc4dad8ff21d046d0c79d056d366e212842b1b5602c461e4d5388a6117c6d2857f00c60f126a0c79d0e821fe42bc8cf50aee3674021838d0aa635046d58425074d35062bc8cf50aee3674021838d0ad636c42a9853b0a6a0e941ee83df07ca36945e4845f00e20f5a415c82b183534fe39e88810c9534de2a982b69a6333d42ec803b1b6a08bc2a9853d0a720e341ce842b0afa34dc6988c250492359c65182b505b204641588d9506720d2c6a680a30b7e09fc3d687330fe20e9a69bc42b071a154c3ce87410ff20e9a698c2350aa615bc2b58cf51b6a0b1c1244cc38b3a176411a85530c6a187c2be85330b0232361318d2e98ef1a240ba83228a5b14f429c82e106960ac21dcc3b91b5632343fc87410f3a154c63b43b99a620e342a98535013e009c00d8cc30fe21fd43fc87330e721d04405885110ca1e742968db10ade15a42b58cf51b6636d411785bd0bd20924204863908a614cc1eb83b91b4914b66988cc30ff21d043ce87f10e66202c1c685530a6a027c013801b00262cb41ef83e51b4a2f241eb83d908a603cc204852d0b8616f46a68db3016e15d42b88cf51b6a02740b5824704260b740c68ca29a632cb401e8041006e30f46518bc91a5b02b43c04cc3871a323e2a983a6991b0e342a980b1187a00f41d34c8b901622443f84c898ade36c42bd8d9d0a6a009c00d8c8b07be36941eb845f0af636741c68dab19120e9a645c57b1b3a0e341d18c891b5610cc51c4c898fe21ccc405809f0b8610242298c8788ee13a423d4c77816230f401e80bb1a9a08cc29a80270036091467a856f1b620f7c6d28c6d88be0f5a635c2b11acd31a62bd8cf518d212846514c698ae636cc2de83910aee36d42a9809f045e2ca4595803f05ba31a461e80af1a9a30943ca879b0e661cf439887ad0ee6220413f8495180636bc0d0861d021e192c36a874698d315cc6d985bd013e223a618c03d0466159c12247818036004c055809d0ef706340c582128e97158c02083a68e8f04dc09a800f042e055c0e187810f061d2c3a3878b0ef607f402e8188984f043c09b4c258aca0b741244c238d1205d425e4c1f843614560fe85150f1622944214c1b898613346d78c1387261874087848a980708bc24f84951b6a36bc16e810f04922ff609b8bf58f3621b43b9488f8ac200ec11783910852127c6da82dd04921e54399880b10a210242298441092a11dc1fa83ed1b5e36c46d2861d0afe14ca351c6a30d4a1c5a3ffc05107651dfe0ad866d0312170634f85218efe21344474257815e0352127c3990baa02ec20e41158a52169a044c15100460352004c117022a084a003c0e9010e022407385210012095c1278035000e1114019802f01be1ebc0f08c7e849f095c0038037006a00cc0178c751a12112c72d400780661704222802f01be00bc2bd8237049e098c0178395029a0ecc1f680070f5f13dc2fa40079916001c66145c1806e00cc5fa85c10f5e112c65d47af846e00dc01787af049e0ad417982e704c6112c3ff47af806e1eba5fac02f006e037c11b80331cba32ec2ba824f0bea0dee1bd8729137b08941c4480d8f8a224443e47ff9be236846be8d3f0d2a38d23d7c5530af215d46f88da10d2a30c42c08c690f57169c3d1ce230f41170601b8e45006e00cc0178e5f0b821eaa12bce47183e300c12b8443005e15ec11b824f006200cc602826305e630947128c6a84af307c1ca802f0af60ecc1f680310066095c5fe8263000e2fd212bc02f183e15ec11b824f029a052c4cd400981ce022404380e901c2308c00487a304ae203471f8445006a00cc03f802f01b202bc63689bd18ee306c3d787fe937b0fb44d4822303311e8e0048035006600bc3d1880d19b231f2406c7a3005e111472d47a38012095e22482568c8b08f41758dac84af00dc01a80331cba31d2004c03304ae00242508445005e15ec1ca83b301b202bc1318c87000e26f41f68c8e801300dc0198009000619146098423086e32cc2de8409101a1cdc3d18c691aa5304e01b8033005e03640578c8d137a354a4dfc169031d26f663487a30f5f1cdc3d78e488c8b00dc01789bd1c520ad417382ed05e6098c00480031cba108c3228d41086e31a47208de08c8b108c2aa80090006304c6988d2d1a521b5434a84370c3e) (ReplayFast.packedGroup 6 0xb1c2f88ca31b2a359c37286e702320abc18d87168c87000c5e48d9d07ca0fbc08d8dab0722154c35687330c851ab63f883a48c87000c5e48da500c616741fd8d9d07ca0fbc08d8dab07221ff460c85e588a611da297c59d049a3504223857c849b000c5e4857b1b3a0f941f7811b1b560e442a985751b6610941d187f50e7221942de852f049a1792297c5531a8236d40018bc907de046c6d585751b6615ec6ce83e5072210941d187f10e6621443f9873710ba32341188581105618dc2d341158fe61cdc42e81148a5b1ac438486ac849b14bc2ba8db300062f242bd8d9d07ca0fbc08d8dab0722154c21283a30fe21ccc42887a11a8236d429e8539049a098c2968d2f0b3e018412d882b05fe187c73182af1acd14be1188c8c8a5b154c0018bc907de046c6d583910af636741f285751b6610941d187f70e7a22043f9873710ba35043218db487df00dc01a8e391b39046e08d853b0a6e0fbc1c6838f1b3a369421884b588be10721f7c11b00062f242a9853b0a6e0fbc6ce857b19ea10c420e82b70f2a1ccc3fe8d5308be0f8c6d244399c6a1e621f7c11b00062f241f282c30fe21ccc3fe853b0a6e0fbc26f8d5308390fbe08d853b0a6e10cc20f42c38aa60e9208dc0031792154c0588c3d0062046c6ce838d07ca0e940018bc9016230f401885530ff21d043ce82c31b6615d415b8cf485871fd439c88650fe21ccc42887ad023636741c680b1187a02ec6a68233013e008c6a08db51b3634c42df852d1986359a08dc003179202c461e803101763534119801b1a8236d42a9853b0a6a15ec2b98cf51b6616fc15b87950e66214424a8daf07261874299857f1b4a0fb463640039a8236d429e853b0a7214d4001801b0046027c08d85290a5614c430e861f1b5e359c1618d9d0af633d421c8dab017602c46a68c3d007634dc3ca87330f421eb413f8267067234bc15982ff04b6019c6d283ef07b212d425983248873000c1618c691b390b0e6a08db5023618746d78003004614ec29c82c31b5602c42668c3d092600f42548d411b6a18746d784cd0a5e14a42a9853b0a6e10cc20c845308be36941ef83a507820ee672887f0858735046da811b0c3e359c298852f0a56000c04f80230026154c29e8539165a10e461e80ad015e35341dc8423084a36cc2ba82c319ea306c6ca8e5b0f2a1e7439987410f5a1fe413f833905620bf41d283dd0f010ee60018439187a0e746a08db5023618746d780130aa60ee41cf87f90e821e7424c8ca30082202c2ba845119ea396c60d8d94901735042ce826d0af914b62a9853d0a7231aa21cc39d1a8236d408d861f1ace14c4297852b0a52000c04f80230b3a154c29e8539084e0ee4296839f087236cc2be87f10e661eb44058d4d18d717a413f86d50672365417082b0901700f471f411b8006046c6d985731b3a202c6358d4d015e02ec7204c6b9016108c08d8db30aea33d411782c30006027c01180131a8236d42a9853d0a7232246ca8e5b0f2a1e7439987410f5a1fe47328c3d016236ac06f85c304fe078419c833b05fa31aa732c80b0846046c6d985731b3a0e341618553084e36ac1d283dd07be11dc22f8da49913108c37785f49837079406f480b823636cc296c553000615cc6ce83b9073e1fe43a0879d0aea33d416182b68237000c2a9811b19ea15ec6ce838d1b360ee41cf87f10e6621442968dab017602c46a68c3d046616fc01e85330afe32241f98da4873f0e341cf452d8b7a000c08d8cf50af636746cd838d013e008c00d8d411b6a154c40588510812114c60d8da50afe0f7c29984390a5a3654730c6d50bd1306e29d853507e60f5a296c233046a35342968d6688730e342a988650e721fd41cf411b8bb2000c6a0859d047e15f4634811a848b21844488850823736ac08d82671a5d046e00180b1187a00ec05d8d4d0b7e16742ec8d41047e15f4117801b0aa614ec29a8581056e1e5439988510a660e3c6d283ef18d9000e6a08db50aa614f429d8537000609b467a822f1836046c6ce8573009636cc0168e61194600fc73182671a5e160412287950f361ccc39e8851087220ae1c885bd0a6510e66d584391055398e30e861f1b5e04946b3482b9056107a730cd411b6a000c1368cf51836046c2508d9c9cbf08bc01d82489c9316f42f34c1b8a7a14ec16e82c71946359c02381190059046e72484231a8236d429d85371cbe1e543998825023601140238c3d1946109c6d58c1b083d046e72f879d0e821fe43cd873d0ee609b467a8043071a000c2a9853d0a7600b4083811b19460e9409a83dd02f20272720cc3d084e36aa08dc1070f3a1d043fc87950e6620941c68d411b6a154c08c811b1ace36bc30f8489074a12a47204e5f84da33d4021822f0aa6091a72ec04501b139261368cf500860e341178d411b6a154c724804719460b743a587f90e821e741234e4984da33d4021822f000635046da85530a7a14ec0168e470ff21d043ce824705ba0b1c7248ca29cb708bc16c82489c9304646b34e47871a0e9a722c5bf0bcd390629d853507ba0f7c1ec8da483af05e409a4089844e064a001c01101120b0c6d980031b2a075c2bd8d9d007a010461e8ca31c5b077c06a41d7811233d401d8c3d058636cc00181d71b290b0e2ba857319ea010c6ce40039c5a353404480711b4a15fc0378d2f00da))) (q (q (ReplayFast.packedGroup 6 0x20c645288309033229440c47df914a1f7a3e8c8a50fa1216643688808fd721b43f547dd90da1f72407c887101d1d76443875c8fb7224c3ed479191221e42398c8910e61209644888248e0b22a43824857915a1c1242ac8a70e09214e455870490a3228c382453390aa14ca3c9c8530a651e4642885328f1f2164299478d90ae14ca0fec79103f91e2e3c781fc8f071e4c0fe474f8f1a07f23a6c78b03f901a63a680688e871d3c034400f8e86003a39fc73f001d1cee39d800e8e6b1cd400747318e62003a28bc21b09fe145c42288990f0606840e088970d721b6c42188a50fbe0b241a3c37f068d0d261bf83488993140426444af8a0612ba258c50309611166282845888bb141422e44078722101a205c391081510161c8840489170e4c245451189fe1442289c4ff0a2539e611d8e789a6f142c69b4e8b84422192644c5c319111e061cc87808ffb18cc3fe46e587321b923a5c38d0e953a262b08e5e8be30dfc2f8473987321ce21d6c38f075912d61ca84b48fff0e543ff44698a1a11a2140c23b05010a1611d82849d0f08ec14143b3872a0eca210c3990841106e1cc841a88330e6420c426184720982143c23b050d38360598e0c855708f415542af847a0aba249c39b09250f661cb83d88983142c26044bf8a1612fa25ec50b09790ace11e82b2855b08f415642b1847a0ac21edc39707b50f5e1cb83d687a70e5c1e943d5872e0f5220ec3990839107e1cc841e8973142c25c44bb8a1612ea26bc50909ad39de1cb8e769847142c61143ef847a0fba66cc05119b13a162b586649d07061c740c8470efb22343be4e7f80820e9273ec5410cc91f4e44687d29cf719241d287f9110539e6059828480df01bc03d83fa9cef01ec2cd83da874b0e341d24e758cfe05a41914e7383420702738c21b109e07043c4c7ef0f1139be36383568a3313fc28c4e6d82d20c7a735c847111722344454c31871a010409a8c31074939a61fd845f07b51ede02682568b3316fc051853304fa21643f687b68b2b16642ca8716853f08d414f4e678446063a732c7290711217e2bf80630b4e024442f875790821d5a72bc22706ee0e223dcce570f711d1607382908c43161c310830f0a66096c3a288589cc71b1c1ad44f989e213e423e4e618e3618f436d4e418ab2169a71fc233014609fa27dc46f09f538e671c8de707c6375a6decdbd07f538e61f283e11bed388661e8183180137c61f285590749366e02981509aa71c3c38386ae9a831c7436d4d3782d612f2698c03d074d330e0ff82070321323e314862d06ad322611980a904fd0e9e2af83a68ff321043fc4c6d83fe081c0cb4c6b8af21992634c10f007e0b746128bf502691dd6420877498631fec3bbc7ed0eed1b3e29f85410d9d1ec609382f88ed31cbc11583888ce3088439284ff0bfe0e0c07383391086212445288770f161ee4451876910ea306c14881010206185430b82770b02018405180310b7e155413f87b50f622104443873f10aa1e94007853304b6057433881fd0e0a066c359835a983717fc1c180e7051d300e38e86b70bc61b7430a888f912e2264438486589fe1c9428b485d8aba3982425c5610b7e08cc0518e5f04fa39343ca482b815209f23e2c8910f89202e52585e314d506660cc85650ac237c20cccd090aba342a0cac195040206623fec12509250c561c083148f5b046c3f947a1806e0e8a3c0c0b108351dce45287b88ea713fc28b81bf0e8f21143a0c8990f051cf611386c382d6065a360c6171cae206206fc6c30d82154206dc0db0026037a39cc0b108391cde0f981008e67068c26546e78bfe185a372c0b1083d1ac62b485c90bdd1ab6426884a8c8705a432145f18d7e069c1a3452f8a121b3438b44b580aa0eca1f7c633024a0aba122c533048a17a2123c55b048d0eb62c48067078d0b0e047824d8f2e046e44987528007046c0018db10ada36742b7856b0ad236cc6988c3d0f3a1d043fc83ad1b2a09340018db10f3a1d043fc82c2875b1e743a087f90f361cf444080031b6215b46ce838d0ade33d40218553074e000c6d8856b1b6a15b46ce85691b6615bc67a85530a7614dc21184251b3636ac20f8e25099a18746d7424d884610946d581e51b36000c6d8856d1b3a15bc2b585691b6634c461e824d1792011406b42c38ada36742b7838d19ea010c647424d800636c42b68d9d071a15bc67a80430aa614ec29b82c3074e0f8421184b51b49046e0018db10ada36742b78e2119e9000e2ce8003049a09d40018bc907de046c6d585f11a9a02a41268cf50aa614bc2b98db3056e1e6c39e87730f321ce443287950e66209439885bd1a8236d41d683b118d21ab42f4842901b230f2356c5bd045e0e445948b2b0daa12542508daf194618740878c03111e0b743a381a3091517c60018bc907de14bc08d8dab0a7a14dc63482848a5f000c5e4824d19ea08bc1f78d411b6a154c29e85391b3a14bc2f88247056a0b7416c82c7194636546b3811905620abc1a581751a9a30c461e804d03be0544321c227032d17c60018bc91b3a0f941f7811b1b560e442a986ac8a5f000c5e48d9d07ca16741268d410afa0fbc08d8dab0722154c29d85350a5e190c03d83db08ca17c4356c79d0e821fe41d245f180062f241268cf5045e0fbc6a08db50aa614f429c8537165a091c15a82dd05b2) (ReplayFast.packedGroup 6 0x12c1d94fbf8892035a7dec2411f6f3edc066444f889e0eca7ddc0a3019d3ee62df8e3e9f6f1d743cc4fb5826a2fd41234fb387c615fc03183c69f6300fc09a8faf97ea09227d6c58f07b13eae312811309113ea6124864910b21e6a7d3c14b03253e962ff86149f470dfc35c88509f43010c6d6839e8c5f18c43174f9f8d721b727cec03f04813e6e33686969dd303c47744f99885632da7cbc16b03213e5678586d69e631adc38f821b11460d9c7984f41844203a47a085189f2703a441b8831103e210c22e86f71ddd3e4601a856505a6024412682489f1f087c7c6c1870efa3e2e42385189f131c9c32b86aa9f0f1c7c7994f858e561aaa7c1c1a11f031ae41a34f7f89d211da7bec67702c60c5a7bdc15b0cda12ba7bcc7d30fc53dde22585f49eeb1e7c3c74f739cf61b82450c36511411f5e3eb884e9ee3385c01682a506453dbe2fe86149edb0cb40ac866f062d13060ba84c09ed7087c0c441238cda1a6a08fc123023e084a6ffcdff18ca109c6f44f698bc629c27b3c1a106913d9624684b89ec706b41094ef7811a3bda7b0c1ab0c3303cc30c4f2f82c63cba7afc2e71dc93d762db82749eb70ad479c80769eb3172c1424eb98d7e3ae27abc2091cf20d6a77dc2190e3a032c77d4ef190a23bc239bc2190ed61e1c39b4f5381963d4a7aac0e91ea708644518f519c3a04027a7c13f029200b27a6cef502013d2e02280d48a2b13fc0ad85149e93018412d4f47825e085c0e04f458436228a790cf2103813d0e023809c9e83116c79fc81f10913cf614a85f09e7721e430a4f3982320aaa79bc175097d3cd60b584be9e671464798ce7b0db53a3638f8e8c9e5f19dc18a4e259c4a065c0ca81491c29389604b80991c2a3892796c09d1e5700740a84f298f06208a793c1630cee3092792c169031e01fc0814f238d721adc5494f218f0e1f9a78fc7e10f753c762ff82510e8922860d086b91142070a78dc0610b0234c278cc04d01a93c5e0b588a89e2b35643c94f13834a0d1a788c27f00c23b0639f87b4825704ac7604f0f9ab21fca786c0471be200b2785ce7b0a313c262cb83d89e0f11fc2534f0582d2064a781c0490aea38a2780c835108d3a5e74b845a9dff20ec4224efd9d920e9277dc5e31db53be641888430a311cee0ab8155053e1f2439d4ed583423b520d4c1a9035600b276ac3651da93bde0ac81889deb386c3c54ef39076206a778c86f0c293bbe11085189987088c0a28cc303cd1d260d386bf0e9121ae3b0886a9ddb1a0438b4eeb87fe3ba6301845a8c5f18bc38b4ee78c060a3a772c0531c513b8e2d38ee19ab21e5a76fc6cb06b53b76398879504913b6e07385ff183d3a5e74b81008ceb0d9433a4ed981ce040470d88491d153b5e0d08ed58d720d22769c3ef06b13b462e58e869c5f142c717413b828604ec0164ecf811a040a766c14503293a6e74d86149d970924764c79f0ff5387e0468e1e9d8f387428c4ec58d7e0ffc2654ec381e2117226bc6cd09ad3b060ce81c09d7f0edc75ec67702c612c233ac6b903420dfc38f821b09fe210c42287df0e8221b41a483470382070c36e86db112e028c2df861f021a032c2f388611c9a1f143c8827d053e19d430088509d4b17f47524ebb8a720aba450c6dd0f131e24450478583861e140804eb9834e132a75bc16906493ad62fe845a9d67166c1ec4eb18d6e132a757c5611d5b3a24755c4390bd13a9e10d8ea68c33104c05e46138c321bdc3094ea984361462753ce8b0e8e070a752c0e908b53a8e70d81029d433a6c30b4e9f83861d1c28c4e9d81c2040a74dc5191d331ab443c4c199832040a74bc8190ec53a560818c190c2d1e1670d87849d2721fc3fb4e918892036a747c20d032d3a3628c86dd1cf721b44224e699d16396e70e81029c7b1ab428c4e25805a04fc0c94e1f9c3e14626f8c06b00da084a698c73f0f191cde39b81c298d3387c7454c2583fa214a60fc1010c2a30663b6887a915b158c73d48ab8932308a454c3cb097d229e35b8732914b03a408148a38e3e146244cc7e9109d225e36d855d0db9224e1cc8e688b3308cc2cc489189fe307a446c38d1c791886118862090bf0f8c42f475384361d4a443c5651c4922062158d3090ef00dc6f8428384720a0a3a2c3830e8921361178c68874f0e341d347a1871a1e82415c5c310551cce280873290830e3c60c483f807e30923f7c5651cb5091e117824683b701140ed4241845e0902147c383051d09fe119827e84fb08cc13e440d872210321e0c38f07810f1e1c783c6862f0e0418b425b8462096a12cc23104b10a461c1829088130e442044243845e090a124c22f04910a8611a82a0853b08d414e43a3871a0e8a244c39309110f0e1c783c2878b0e3c1e243c9871e0f22242c3930909121e1c9848689971404265445b8a0a116a3c1c7ef0f051fa63f787e88faf1fbc3eb47c38fde1f0a3b6c7ef0ed907f642681fc8f0f21343c34821909a2082404c84d107d1dae426876a8fdb2134404400f8fda003a3cfc7ed0f3d1d863f687608eb31fb43ac47cd8fda1f3239fc8410e7d1d7e420875e905b2104416474390ee1d0a43ac87710e9207e43b881e8f7f21dc3df47cf911a1f3a41ac88d1069201e446880690db226444b483b913220ea40bc899102d1f8644c87e090a32294428474d914a1d3241cc8a51071)) (q (ReplayFast.packedGroup 6 0x1a7a5c9c15b043e1c7c7c64b91884e391a5c5c3f71f812e262a082ae9573142428684218176175421045cb8c5a0ac2255c4350b95115625684ab08ae11546124a8d87da0eca098cfaf0261221e28585090e85220e021903890ab03c4773484d80a6394a416c21b1d411ff60f080da8eff1c9474587799d32185a3a1c39b0ff919ce2ba8ee48cd715d4300c2ed1dc9172e284850d0b0b172420c43bb80e20f521d5c71f0dc10a1e36681b306b5095634d81619cd61462076c07b1d65031678785a480d341d4034906f0c3a00bc1178565018a03b416e905f02c20a4c1438255107e1e543ce879b1c9a20943ba88590916309c325864903721c6c35b86dd113e225440487df1fba132a143c2dd0c3a0ebc1d5804b00263a243ca88250916130c20f82dd1d121e5472a85e517c909560b0802f018a41bc2b280ed20be01a4025801317620a1c1a58bd482c3031483780ed005e159482f82dd045e1874025883f109a1e543ce879b1c661f14412877510b2122c2448c270c961924280815b037606e435b871b0cda2ef4150829f06fe0cb40c487790fa21f7c418874d10a23df476b84b105121614077c06704b103b602580551725031602a804b018901a6025805500d203160878b9280d341bc076861d0756012c02b8055005e00440348b87172208bc2b280a520e214fc2dc8393104a1e44398848909520efc4164069a0ea41bc2b28069059208d42dc861d005e0e4c41f884d0f2a1e743cd87c5104a1e443ba8859053e1224613864b0c920cb40b081bb0e3615fc3bf406981de41d42b282dd00ae012c03480c501da16e430e83ab005e0e4c41788850f1e1224324868d02c215fc1df82490a7e1e5439880a517d2408c5f341618756004429f84a907b2012c5f040ef805e41d42b282dd1f9503161178233174e172c5cc40698096015c034822f174901a62ae85b90c3a0e4c12a879100d200bc2ae888301da14fc30e83af0756012c02b801107263954412848b091212a41ec80ef018a1cc41df85e517bd03160528ba317762f4c5d78bdf05ba2ff41a583bb018a2a32077c5011caa0dfc2f886bf034e1f9c40480ef0e62029426540ef82c20efc5d08bdf05ba2ff482481bb01de07f2034c02f0aba220c2dc861d072608cc30080690f21180611982558f2a20fc83a4069814608cc7268e3f00d209f2076c60120e901a61c988250e62122c244816101da09541df85f10fc201a2300c74305260054017805500ae012c83985d50b9216e430e8393045e15943398249021e04443ca879b15762ae45cb8b891c9a1e4442c8887109638fc32586490c021ae438d866b10aa1f841a347438096015483a86730226043c5c546738aca004400a802f00aa015c02583ab20e618742e485d504921e6c42c86490c961c6c11785b907261e543c888250a7e122c244850109521adc1ec8bb3176219cc11780a310961cc41c1860102c203b412a83bf0e861c125d9cbb317c6028c1df8730a0eb015c0258ba4a0e741cc83a82c705922e1a83acb8b05ba2e6a839c2b50a8e0ac419c9073170e0b545ce50738baa172416e8565172e2e247dc8e4d20e31e5415b506f80962fc26d0c75f1b4141b62c783d6a0d70ac42a3828697fb2ff4744482d87b22e3a3e5c82d0f9541a67f08484a0cb1bbc832506785b606f461350658b9617ca831c5cb0bdd41862ad82b6a0bf0b5c0de8bfd049141762ea841ea0b73b8415b45e58bca412282cc0a50852033282bc58100c20962824c0a50b7a412282ac57f07c6018c1e24e238b7a1022441c2db1c4606f44418775184d414e1f18df8a0a31b1c378504f8b023d22826c57f07c6169a825cc0d0e6941262148408a08f10ac1d144c18d121302822c5370a6a117c1eb904380361072721c0a50b7a10a47218408a08300ec01a8b7ca07f0d94325503d8ace010c124503b8ace010c15b50399b5a391a433c85910cd1b9621f86e4a06f1cc43b7503587e216da819c01500460362818c045013a006c06c502f802a008c06b502d8f3a40ae3fc8e46a053079406d50278dde17ca812c5030911408e2b485b6a04316fc2f483651911388e30e8e22a03f112423e501d8bc6307a80dc0610121406634a8648a02f005400e809c83af075c04e50158f3e090a809c4390bcd40461f18ff6a01f0294204500d806a0ada805c57f0b49392e7258408a0131ed43af8fbaa00f078406b5005900a1e32801cd3f1005400606287308fe700dc3fd87f30eb23564048832d1c813f4e7438fd305013ffe3e9874e906f207c41b4ffd8a6a14fc2f74ffb82320aca7fcc521030d3fde03180909feb151c33245dd8bba1e427f9c063030602427f8c0a301993fbe7f5878e9fdb010c77e82b69d2f00dc1f1879d0ff21e8421584251d2d3fae3cf82b69d2f15fc1f180630f2a1e743cb8e510eae35644208091011e169410e80e90c163a5a78acf150b4d3fa677085a49fcf16fc3c84fe580220eca7f1c5c3081138f629f841c8fab38f43ea4fe190fe200a771c55b1dc6091a7efc035048d093612682b69fbb0d1c6444fdb8a0a03c40fe4fb5821a0b147da4fd9905a1e727ebc73f0f393f562cd807b04c13f4e29f801b04c13f4600d80d69f9f0ad47e6cecb1c8d3f2e3cf8248878315fc1e046e5899a1b927e4c07107b13f1e05485c308153f1605280ce9f87049431982b29f83) (ReplayFast.packedGroup 6 0x16240774991824241fa4c6ce0518c610ac6f341e9807636847f841c797de37a41f08df8838b07140f481c692df07c40e049699e8a1d1c0e345178e3e145a4b3c96f131a259c1958968931b0cb4197898c92df264450d832912dd270e4e28a1b14f20cb44e149c593960cbc19589c493972a2c19489ca839f02b40e75083809602720d5c1ab03620df2689cd09182a109c6894ef783660d722e0c66f0b823bda12ac63d04a9420631e812299d72fb46758bdaa0ff0d34158507d843e19bc0ac87230a32211c83dc77d0fa6222c759818705921a6a83cc66f02b2309283bc72320eb087c28c506f99de41bc5ce50738eae1ed20e7c1cf01a91e8621287a0875b1ea440283ac9fbb004c7ee4d0f97520f846875071974a34141f08d0ca0df0f84678460f8e42183a833c033173d418650e85e3141d417e1db84b0a0830464157503f8012054281cc6951c112c9e5938a12a0431d743d250198cde1a7a3d6c0370f593fce21990448f5b023c3d687a08c1f19bc307869f1fd3222c4394d039092311e43a860e988b311c2128c44981f303c68184291815303e2158425181d31362138c4c9fcf02bc06c4fe5a06e04da7eec01b01393f6e08e82ae8e73118439c4fcd80e20f5a062c0c50745003609b800d019d2cbe0868b2e9f97222434d4fb5816e0a127d7c97112f20d944c54bfd80762ff228ac21f0a29387e10e8e1e911b157c4464f8d8aae406274bc55f1d2d3e0e01f8fb49def087477b451786c6145a720c58b1c813b661108ed89efb00ec15b4b07807e2c1a375c5710dd52e4601e8b90964b15645924f378072419a794c3831fb53bae0788eea9d8b069c7624ee78ace3b9a6d6c1711b593c3e02190409df30d947c14ef584521b0a440c38d110121de1c68876905708cc415483f845e20fa007c127001d395e3948e569dcf010c1d143c78ab20f1a5e9c56717a509f605185bf04f93b5e3448f369d77162c2c687169d6719bc18a4e6b8a323cfc22e4e5f8a8614ec2db4e5380f20f52720c5c50ad2154203ac075042536b612e832485830b0464d82bf18f50b0616b82c119cd31a631782b0984f18142a84bf581d217f422e4bd380863f325d9c7270d4d2d7e32e852c96af17f43bf4b3983462ce25a3c21b03812cf611088a29673086c0e14b378e46048a597c61f053d2c9e391821f1df23dea592c3df1cfd2c6624f8b0b04ce2d4c1da859d07f62f4a587c10f1f612c363168664960f0b441244b058752036257dc8050f392bde0198ff295bb00d48304ab797ea2ada567cfe904911bae37585ec9587077c78c4ab98926129a3b8c11b0ee12ade01f813494cb026c0cb4927815e0a12227c57300a2113a443c79f20c1206e575800f801e078406d8449001d1fd61ef8b42801f003c56e4761844231a2335c2330aaa3f9a255c11905ce3aec7af400f801e12ac5758b6916da003c25084990cd62d8c30e84a316e119ae5a18ab916320e342aa82330b7e22043f887910b0215fc5a944fd9e1e3902240c61d0c910a0e08c815080cb0d8481f400f95d60a0c0078065090212845808acf0b7a19ac5b48555093208bc15b83910f2a1e743fc8b91167a2d2459b861d0f2112062518aea80cb19ac5678afb094601921e3c3e50f41019624c8b5716d215545af861d16d22c9c34a82d31f51003e575800f094601941368ac280cb2bac1418acf0b7a0294250800f078e10ac3358b690aaa13f444387f10ff61fd472a87611c6a41242059059019e179c2f480e90432068c305860d0d6e040c3b18765103220e43a0845d099207042bf86d5156e1154032400f95d60a0c250866b159e12645ad8391014a16f440d8b3d09462da459b85550e1a142c38a85091692187459286a90d2a297453289270902098c3c7800f00c22c1a40dcb6915d60a0c56784290b7a029403f866b0aaa141c28683e50f4222343f887fb0fea39347198e550ec238d4824840b20b2033c2f381a301f603e430584a308f60fec1da845d1036208c3a087c303821b548108b0f1dce415a567caf7006200ec567826d16092bde5b484a1161a1fec3cf906115ee2c12586cb6909422d1c2ac888695ef2da457b8b47110e2cbc3f8826304da38cc5868acf209e160403087f387ca1fca335c4a1007619aa589c5290c912bde2ad85590aae2bdc4268b488cd700f40188af7078f09b4560428395d60a0c3868205160219ac1c442838932128c01d8b690ab6128414183c716910a0e01d8b690ab60a0c1e3cdad110d0a0e5b4855b045e0f1c2508b39167a2cdc58e8391022618941638bb30f2a1f143c882a1053e16e42e1833916260a0c58383011649221e283850d1c8e0e9421183dd08e90f1e1e388870ce62c02443c2e716010f1e25184a116d2156c01d82b70f3621643ce87f9110e309c5c88b57164e0f1c5af4c278ab62d2459e8b25078f1874169901880cb00f45b48559084e0f7c1d187f11caa412422b87fb0ec2394405284fd078e018c03280cf04323bd40814be78a1614347f283d4951b15ec02b844115192f8e5b8869516592f7e794845a966f142c28685810afe2c1c73b8b3697a7141c286847a96a7142c2868b0b1cee2d32587c50b0a1a2c3c73b8b52977704641584bb38ab6397a5d7c57905de38a25d3c62d02320bac1584ba38af201247144ba1808a02725ccc0670b120f125cbc5191cd6)))) (q (q (ReplayFast.packedGroup 6 0x3a4c8a7c5010a06043c243514d80c60f0a8a5c32d0b4d029e72680a704fe069439851498ae6110c1d951478c4a0a7a205c5bd08154516018808ea287117c1f6913a8fe7160403087f10fe638cc7a4514180ae15ec7144f0184e215bc77281948963219478084b0a27f19fc38b505d8176417289dc07b227501ce0398260a27b315462e83df18c544ee2cd83d69f5315947d4496b842e08644b54e118e361ae476a8e110db518a631486270e2d2cb65968212a2731ab477751378cf619e42a851358dfa1b62899c72d0d2d44c633e86a6a10b056c842469786ea26f204ac7211dde211c424888b10ea1a5c37f8616812702540008092a1df165c38b4dfb9bd637ec5f84da9a1de36a234ec5a30d3a43f2897c5ff21f93fa62d18f9b8bfe3fa47cd47b98bfe0a443dc90fca25b17fc30a87b9052143f639090fc9fe317f439085a30c2e21cc43c88351fe1445e2d19116826300fc0984f5d8472151429e82371eb93fc64108ff08d3f168c34f490592022414016512b8c5a0aca88bd1170c2d3fa67f48616a253174420c50ff8e4243fa0c7c267031d2ece32b8bb290ab215477488210f812c3e58c8b688273159c5874133827200140994fd79fae0902416c7251059449e0f9845a9aef043c0868d76a22f3fa434b51058ace445a880c5d92209434e36391008e6b0ba48694681865a1cd2247c681091d3b0e3018ec2a1f315847be4a798d1229e239cc5cd0e711156282845497bf14145ef473b82b21cea6ded0f91b79370e10f8dc289a313440da51258b9a1062891cdbf1d9233f2890c3cb1dad2a260ac815b15110b0e2ad83e300c60b0a741c21f1d05447e22385ee96f72dec1f28c38a23b110c88e4fe381523f8a88ec5731d01446e0338d309dfb40f42b380431df9347e2b18d1e9d9340f47648ee6a233156c70551178abe156468e51158ab615842b38deca227187432551118ac2155468b510f98f6060c67a42c3806a0b0c124510d996e060c6ce510b9c2a065a7dec0a31f79442601f8b8ca20f158412451058abe0662750c7251d41440e11b824b005944061b9835aa1ff21942d18778a1fb168c30b4b4783462d1a0f4c55b03d13e862b38fa09d333a643094e9b8e4a3a6a87dc5811dc5196632c86aaa1f30e5c1ca83faa1ef049425350ed8d6e068c26448999e8a226476a4b378e2643b212ac72304a905860b08b36a1eb081c10680bd1c2943ce2e6846108313ace75981f1068d43c611090f09cf739ec73050f181963a7a676c06704b51e261b38788994332846b082c519d943be5e783e11b45432609382fa87a30a8c86483588793019c1e4407d87a201f26fdc3e11bf543b62328f34849b093404850eb8b7a091255cc4df157137263898dc9184d43a600b802501ad439e1e6807c9fa300447e850e58b7e34c2871c201064943866d28db107be367286fc043007e32da86ec59307b5436e2138cba9d1b178c74650d98c5a0aba854c32f21513dc66d68f70a1af372c6df83e517a9182629a8608a1ab16046a146338c5a18ca4b4c21b12d1182629b86089527068c0d08a928f5b157c3d650d38c5a31aa056c0ad0156084a868c011002603da867c121069a0aaa7f8c66d076e3fc425845cf8b9e0a12866c0b7042542fe04d90bea197058c44850c9840e0c8a319c633094d2fb634a8beca18f0f945c050c58e361462861c01b07ad1e2635b81a30f1122460d188908d3b3fa434e50c18b9e3a1a83dc1590cde41ea85fc14b032942f62a085470c111e260e087891cc13ca60d08f289f6b0d5c7da835892df1c7c097896ea1771f9c1a350a98e36086c85450b9847208f419050a986ce42a24b7c2170a32211c422877d0e8225bc0c350a98c7a42a428c50b79f461ae41b28895912a1b6a790cef906ca068479050b58b1616da740c5c50bdd37261e5848e984f181c61342a7854e0d626e1ce81030931366e48c4d1b8542ce00c802701b942c66d98d9d085630f2857cf3f08b142b625e84b902e60f5a319c23d073618cc2a850ab8e161c4c80cc5b50d5d017602e808e919b23244668550925b24a44968550923b246448e855085b70b6c68d4f998592339a37ac633094d1a866648f9918011a7635086f50d39123e24784b8972f032c62e48898e3e14420f5c66f20320a545cb888903d61f4475950a9908e2114445886d0d361bec73050a7843e056474150a58d6e068c36d878903813c2e7858f9e9ff33fe434d50a386963a1a850c63d0dc1427e3918518a13b032c4eb509b8046007407b4e839d06144a84cc2a318ed0c9e0ba8326a12f04bc1b38f45108e21143be8741030a07c45a343ab9e160eaa7b9c7230c7a3dca84ac163095d3dce7a283671ee5424e23885f4a12329a41968a229ce339c428c508f8afe169a846c36d05660bea307c5a30c1d422e38587130d5142261d680eea10f32dc65f83df198d1cd60ac8eb28237046c39a47d58e461f52842c66d09611f5610f87d4a0ff05640c34c418b46310218bc7d3062d3fc60fb845c8fab1f547b64ceb9c7233aa6cbc0431c8d340e337832d0d3d31063928d030a3130ee6cb8c411872109461d4e1d8da621421e4c5890791368621283a69517043c2444739886e1ce2290c03515ba0f8c03182c283130624290869a94f305d419249cb87d61fb63f68878938b37a41ef8df881fb146470e80fc81df) (q (ReplayFast.packedGroup 6 0x2b0c6df4df9872a0e5c8db8ceb04de41c45f08dd7006e46ec88f8df9205a46cc62e502d8ace40b487c51bb872a0e5c6eb83991be646dc29d8549084610942f781c6a373109c8d98c1097cb0e645f28425223e2fba8dbc8ed005600840138019120946d601b804317491e862af87a0a34b159c15b49358e1e1c1c35546598e4e1962476c397072a0fec2ce854d0a7615242a1892511da11c4235891d11722d5c48947798e4a1de2476c8ed121a14ec2a485ef124a153401383950a8600641cc80d9117237fc46891a5123a13ac49a4ced8b1233b288fc53b0a92447a8d9c0270032112406c51b18d5246be38786f0a35b15242f751ab81ce46a611081009ea308847a88518a34f17fc74d51a58bc624328d1c2211d3546860ff83888ef31de4288519f844a0de4732519d8bfa3a6a8cdcf450a2e19d2399ceb51de61cca7c9c2a305ed3afe1b28f9e9cd3032c3b045f1844239a20e0c3b71f263afa091c1a104361c8c75488471086211444587df0e8217c40e082bb0592048a689c5e31d35303e6078d12a33305ac0c94cbd9a16368c1688cbca2fb05a48b58324a1a3119c868516b8b2e1a247e4514385ae04e288aca310fa2288a738c21b1ce1171e2cb867d1f910ec621883b08b8b17142e387169ed705641968f6a9fdb159c7f65113999631ec1638c9aa20b0b4c1658dce9f1319fc7c44ff58a6e3fd2872c7130e161aba684d115220a34242aa8d06a13b345c34a8d1aa07340e470250698e5a4632828c16f097941163949050a01321342965001882e175a062c5590b0203127f9cff32002332c1768dcea0030bcc1778cac9fe7346c67e82f118f53f86374916a9ef305ac33e84bc9dff068c77f4f3f9e7e3a2a770c221213d3ace336815b0bfa03a422d8837095d18464478610853f187c15e829e864f1a2419344fd87ca13f41e34d8da0123ee24dfc227137d07ae2d181ea9b170d8c14a8f3d1ef23cba6c3c0630726394439884831f6536168348fb29b07166c63b82609a6342744bd4d2b88be394a269c5d109a6107a2eac45f227502ee05d85d50509339605a846308352ff62a085390b6d1776269912880b710ac6bc805b0942326a1d8d04508be0ecc00880131c7a0f5a02dc3b12002108c214805b00260ec41d98d851fe635fa1d8c05b007210a421184950762177467380571b1a36242bf855d071e027c087861d1b0a0fdc05d8bbd1a96018c11990e48bbb0ec424a838f00b6004c211822f05ba20fc3ca879b104a21646728d2b021e18745fe85dd077e1222695cd8b0ada3b82672c38f0afe36242eec55d0c3a177488943b1893e363a02dc4951b120ec402d85b9007210a42118393021e33940318d2b00ae36346c285550afe127c2ea8d8f1a96187411980a31a6134ae673849f17fa363a672cd7f00b6108c2148d83076234ac6724d838a6e14fc6c183ed076600441eb845f1b09360e24f8d8299cb14dc29f83ed00ae0ecc6728011083b117c1eb43b18846016c29b8d8680b70ec402d8423083a361e5c58bbc883b361c1ee849f021e10a4211914300c6363c6c28d8d083e10742bf84c308a60f147f08eb2a287361c800c3ed1afd361e24f842300ae016c1d98069200210a48cc8d2b1b0e45f46c14d2b88522ff40308d2b1b0a450c6bf519999ca45f4671500180c640046c7405b8aee363c02d83b1892a362202dc395076214f48cc802d00b615ec800cce717fb043c1c98039045e0b7441f8bfd20021e528ccc5770af610a424a8d85020e108c20f84c319ce363c41f8795104a3acc6c44d8d87ea3632532c22902d229928cbc67f1d6d1a7e336869e9fff05647ff86809db708640658edaa1430d9c850460f865a183a0e1c1a106ca070a8b4c72d22d13bfe10d88651dfe13228cac5690bd53bb62858eeca03b18bc15941ed8e3a4072082c34d056503fe07f81ed020907ae39281eaa3270e040ac87828c7718ec2ef86d6a3230ffc28c8eff0995432e39190ca854f1b241534e999d323a2a3e8c3630fa1463e39689bca19b0a0405990cca31b19fc35748d18bfe1dfa467c8d1119e00b28c5c26714f1451e0899146a313156c12151878b5616c42a84d1f8ab2347a7b4cf6914d946162a4853b0bd5460e29f85370b6d0b7e31e82dea30306a40f3504b8136065202bc0570af60eca12cd04b04b145fe2b0901321f116962c085a4a2fb117c20e517b8b7e17a214fc5810602169c42d8e330f8a096c005829e90d721ac7dd51798466028c3984771826a1dc4048511b8462446a8bbc2b522813b861fa83b29d9709cc5b443a79d960e9a1d5c71f07553ace30e848a912b156c56e8ee120991f4631e86b90e360a5419588950fa21f7c759517584363e1a8b9c6d90dfa18428b8c0e71e9920ee33e84b8906720ec419516f8cb619442a84e9f84363a7a8b6c58f07a5455e0229156a2d715c42f55169844e0e222e0c32d0b81135e0d984d6954b12345524e938ac63a4a8b3c48d153945963cf8fde874700f42038c8b07453d7e7af8ae6a2c7141428080a90b8610328b0c2d51f19457e271841ea2bb16fc755515b8162013406c4fdf85ba3f7a203c5050a02101a56cc49915b13a4e1d28e9322b3187428085030909455e058802ca2ab1404281861d074e3a4c242515390fe453a202c5050a0216f420243c18a0a140c1e04407814a101a8a8c0410742) (ReplayFast.packedGroup 6 0x229430b895580fe25162ce8274868708dc11c8944861f0d0c186830f1849253632e82f6928b16d413a46e1847a08dc64982c718e106ce0d989448dbf1b8437986de90631c3c384836d23420d621dbc3b7103220c422e86ff20bd0a7612d85290539252e1ac83550ba6249a4a4c5810ab6169a4a3c5892235223601b888c928b08f411d86cd06b903f610d80cb01f9250e2b183a4927f0f8c6cc493d978e0f7c5e5493787c20f946d349259d3a11a2489c0e108d124361398b5e91db17fc47647db8fb61e5a47ac72b203123b6128829091bf19fc19248cd86de26f245dc2270e520dc41c448b98b46234208dc11b0121170639085a30b812216727904c82470d8409148838e463aa23e3c557200621022f9c7211fd117ae10f90c48b87098413a454d8bfe43fa2a4c82110120ffc8938eb08a873bf46f4453b86ca39ca263d05521090d5e1aa835703fe1c1c1c444c58652362a256c59d10590e9e11181e70737081c0c94399894614b21cbc5b50a590e562ff8c02857f052c17a41d781963b62098c67f0d55037633f8320804f0c040139146805738cc67640278f8e303467640219caa1fc45c84019803209b41d34019874e00840138019073600ac1ee81d701ba04c404e81791b5e33d461e84ad117236548a18ca28263037467a80dd073236ac0eb8567007a46943ce87f91721037606e83a7003200ac1ee8021013903760eb83970056037426380430ace0e5415f8179004e00641cd82b70f3a1fe429d913d098a0f7c70184ad089222e46e580d7198e0b2c0db810f026113161ca8397227a0e6c6fa84c51b8e22e41658139197d14ee2b38b90857f0e9c1cb8399057d131e68683df1a2d13160138019072e3174256c1e51f7d115e1c08330871708bc25641d7872a34140eb8deb08ae0b4c1c54457872a34140eb84571bd512b601d80a51db9115e1cd83951bc618742b28d9d08ae192480a888488af0e9c1ca86951bf1075e1ca8d0500560f7425190df196e115c15a84ad072a0e6c6f1810f074e008400c82490f3a1dd40eb44ad874e0e5472f4457872a128c65b8d05098a23d215fcdf307be09cc6fe42858ace220a06ec273074d00ae1d38027050a108c72e839507320a141de802b084614ec2a484f70bd500ae142842308ae0e9c015839500320e641cd80dd094e05440c682bf077a12b47329184895b14ec2a4902685af0b6416b8cca81bb0a14211802700320374211853b0a920e541cc83bd0dd217ca1decdff17ca37742148c54857f108c8594285921a13d415f828508ae13cc1af854d0a760e541cd84df09d212b433284a7024e0ef446f894d128e252438f84c1968e1d1c75443bd8a9a00ac1ca8399077a0b4c15c8d8f1c0237ac1588ee706720d2c3f888ed1abd0ef62a6802b072a0e642048d9d05623b9c19c834b0fe239341de44ad89d2137c1af839507320e6c7d08ddd1bc612b431a84a3196e1304262c2d11b39130646f894d128e25242629174895b0e6c1ca8de3073237743468deb0c3a367416988df128e25247d484c7007622ec753894a8813359c1638db4877b36ac6448d4c857f0a141ca82bf1f4236fa15fc28508ae0afc1de82cb1f420e2a1dec93f128613cc46f8943072a0e5c1cc839b129a0d9449e84d7126e251c1c1840908e225242568bd31bae0ef46f144ad8e3e2242204c0e711750ef61cb839b02a612b425d894487170e546ce42bf850a115c15f84f512850afe16582d9057e0b5c65184f50a9a00ac010802700320e5c1cd8145119e13dc25184ed12be363c4ac82af172613044aa42858716336c013854905090e7e229847a871723341cb8d0d073634541cc8d11072a341422b854d00560e2c11980a90b860e7c3da8c8906720ac4673833b19fa150c08983a10fe23954412873108120ef47d54543872a3414013803d008230445618c7a873f0e5468285490ff20e7c2b18542919b0e646888395237234122a1c5431a3522e601380190892401a2a1c55f0ab2346468b84470dd2465222bc8cd056a0e5c22b8efd1a19115e013802b0042006448288cd056a0e9c03f854d0a7615242a183991dfa3444630847108d622e4492891d1226088474584571cb52f962128be498c30e6468883a7004e243472e8c60919b0e5468283a7072a233472fc55b1bf309cc6f348cd872a0ad41d388cd04ce34ea466c395072e375c2c480270056008400c8905074e153429d85490a86090c139809b0f2a1e5c6f38d9d119a38cc6ac914b19d9350e6888c61884e30425f2c42b18c10e9e2a6802b072a0e5c8db8ceb04de09a48388df905fe0e9c5f08da51bae350c8dd80350ace0c046bf8fcf055d0e9e1ca8397236e0e9c88f48ed9c9a32221d3cdf905fe0e541cb91b719d623b41379071045e09a472f854d00560e2c1cc839b0ac20e9c01a83e11bba378c6ce8d3b0b7a0c042c48d79055e0ad488387950f22187432e8dea874f0e541cb91b719d609bc83885611bf20bfc134854d00562f6c5e48bad236a2f941808bbd055e0ad41d34df9872a0e5c8db8ceb04de41c41348df9205646b40e3902d17ca2f6a8d6d02b084614ec8d6502b872e0e548db902b223f447c0e3502b9bf20e541cb91b719d609bc83882690ac240b45ed8bad236a33b481587a8a05b15840138395006a0f846ce8d3b19da38cc3ca910721f22c1c1658c55196e))) (q (q (ReplayFast.packedGroup 6 0xc34144823d046e009400b8cdd05921b843758e2d18111bae18682370c7e18f4144853d0a961bac67c86ef0bd91bae11b823d19ba0b243708239199e07ac11d831108a6390c3758cf310c239347198fb9052a33b422f8cf08dd716fc11b85e9085612846774327858e35ac614805b22ba43e2186c1eb116a08f411b8d6d19f60b1465482b5047a00a411c8017061a0544736828906be248447b88db0e420a5410c88fb0366429476e430d8d1a0a2411e823906f20c3449883271cda0c7c46489151d621c6c0a9821d1ff108ee11e82370476352466b82c71a9d0d8e0d18f46861b0a241bc836f06c507ae15a82890a9e14f4186866506f20c440f5846f124222d446d891911d2039c2ff8237047217c44aa882c83d70ad429e854f061a1994144801f002e0dc47ae807f013a2f94275892112021bac46288bf117a230c19581ea8dd723a42ff854f0a7a152c2a280e70d76306449646bb84420864471430d8cae1aec48c830d0c6a24c437584f511b51bae798851703650c3618686bb08f90c3618685b50d7625342a582890dd60c44376849f08d61c1448c8289205222d447480250a96039c3b6895b12c23d4c472915f18751db647480e7046e08e42f8807f04e91c164748237047209d403f87050652254445e8917129d1c1647488b111ae245c46946bb862211bc188801f004a152c2a286bb045211b426c84970946107c7bc819503260f64139820d21ca11a235dc54b05121bac31a828906be00a400f80250a96005c25186ed09da13a426c849f21d2107c35d88c112b62384467895d12ae0864097871d21491aee11e8237181e30ec15c82d1192a32642138bf6880308643c4431192420c4445a8f3f12421c1445a890f0622088447485ff1d4a2fd43b68eeb1d3623a46c5840108060e44073822d1d1617c476c8b57108600c403185550afe20e42f4824510c21aec0538d8709911db645a89210e0a243c752831111d21c942ff8d5f0f8221e460d8fa50c2e15543b684291db11db68bd88131f8d1c1645a8921062223a42ff82211d36243c38282210e4a3d144ac88488e0b243c47480e70bfe08846898b3d0f820a4460d85db0bbe1c9427f8f0d10461db4081810100c222bc3824f0d91d2039c2ff82211a262cf43e082911836176c2ef872509fe3a945fa839100ce3c343828ed89e1b23a448bc0e70be11c163f3828906be23a41c1822d006236347dd86b90eb6214c05386208623246418884ed11b50c4645a8f0d1242245c48789310e3a141447d86b90342086447480e70bfe0e0c11e823912b21f943c587051df2054c188831f11ed3c3648b88fb1232068478680cb09de2422786c21911d2039c144835f0f09254e27589529e1713ac48c43ad82b2056c1d64917922e0a2476ec3711261245e49088e9116a3bec48484e9123106ce47d81b3122d3ac62a7853d0a9615143368677125a253447b436392620d8c47b4b3d8d5a2cf2756c8e91242246446888b480eb01e403a473781961cda21dc0f50059002e058805108750006000800b02693a9e80283c48917043c24545498bfa152274ec6b710a2210c4514e73845e3f5a737c21d011a306660c90fc875b0eb46764e5f8b2643ba61acc3501dd006600c91869c9f00648b74e418032455a712c019230106a600c81a89c33006489b4e178032442a70ac01921e9380e00c91029b9300646e44e0180323dc2613c019184d37fe00c8e408277006409d4df980323d3a6fac0191e1937ce00c8e2481bf006406f4dc78032385a6d3c0191c29366600c8e18805b00640164551803215422c2c5fd0bc61c7435b8549113e1b5a21ec43d0b09360e33e919905e21aaa6b0c377126132fe10d8cbe8c6714e43194d2780f6360a34fc7210d3d0e8e21383a2820b048408247ef80761fba68fc5671a3d336e2ad8b0688a3114481443b187da0ec2668c38120f132fe38f8f0a8c6715043194c2b865641ea39dc21b212d08d611a873a983b00ec7de496f86ce25ba5e3c21721890d5607a90e686870cbc83e42bf9afa016c6164289851213dc15f430d81360d0a144c28909d60afa144c289047a08ec15f8e6f178e0afc11e823719b50a2648c84ff11b6086c11e823b057e39bc47d81a11b3223a41c1823704720c346688cdf05160a244908725061e0d52186c8db1b32009400b80d511d222d4073891909fe086c11e823b057e39bc47d81a104f61b4411c89210e4a32fc87888f7061a30748968d270ac20a547564c1d997e23dc15f872511d217fc07384ff047a08ec73788fb07060c3c60e83071ac1307627f874d10863a2a186c8e901ce0e0c11e8239183a30ac1868f4c9b3323a445a89191242362e60d87c11abf1ab47454ce9858e187c7d44cdb8cc20bda189c31303f918861a386210691253611e823901b90d8e66d88f0857f0afc1aaccbf11ed0afe11b823d06aa0bd44a68127057e1da449488c9123205641968e8286ab23c42a7823d005208dc29e823b002e01dc332872d22d226f41c4815103fe0d541b18ca10652232266dc9290fa223ea65fc23d04723186190831f18bb1c24601c20107112f9611e82391cd9188613d86209797089c73242bf847a08dc15f494d847a08dc4a64bc791e223ec1b088da86c723c4498836311f52e4e32b852c972331fc15d8ce892bf167430b495990ea386c11b82390bfa) (ReplayFast.packedGroup 6 0x238633e90ac91af16f48bf48d39c9e1422467c0b9016a1a8a464c2dd1b9d23162f682ae84a716f41c8855d0c3a094a461d11305ba23061628d8e917f0b141688d6687170e3c033838a835f06c40d7802c917b1aac33c82ae910b12dc78440d7809a062c0c680ad110a035c0e48544916b05a410948b181e611ea457cf6b07c6340a0f5c2a306da07aa442c01f015a013409d80d690bb08a48cc483186da1da240dc5671b2d204e22f8e76901b155c71344c38986124a3ffc5631cfd1fd60e482128fcb02dc10946a98cfe1aa23f1c6b906ca45d23bdc225035a0dbc0f34771947e28e43b7c5e314851db616e8efc8e6b19f43574075a21e2e92007c00f00e91c5e0078e5e8b8b003c2e24715801e4332386c00f20391c160078c68815b003c0564629801e18a2039c00f00e51b86007913e8d47003c3bd462f801e3aea2f6c00f0c5d16560078f62823f003c08f454f801e37d22a2c00f1be114f600785948a4b003c351451f801e34b2004c00f0011143600787168427003c109450b8dde122a284ce190d550eee00781c9207d0c56007807507ad083e08581b9026d003e10783dd062a0e74286850b001e0eec5a687f51d95083e284820f16011426136800e8a0f0e74783448b888e17d2107c20f062b2d0c00785070a1a11041fb847484a71e444308e4884233a2401d8fb6841716243c8400f9592082c2f6800f006a094c5b882110aca3bf41248b430f3a12843ba831515d600047c8400f801e2c02239c7971ab2402a108cac90a1614341ee821116d20f8c1f28b4d168611041e9853517cd08461ee82110a7910f601a8ee2880711343ff42118a0e14342208472841f094c77e400f801e17b2102c61f06022cbc4069160801f003c108820b0e1a081438a838905da09bc5b486a9041e0c544da420f84162f8a007c2110416094c107870d0e2a09bc1318b690d52003c1928b0b2282286c4e1854f0d2a168c2d08ad116921fcc1d24211841e08140cb420b9592125c5b1820b16d2127c29e84a30a9e094c108806115d60c5408787708423128c24f854f04162da429e86e10726094c284850d15d60c545a9810f1862018c09a85250a46147c2af876f16da39444128731087a0f14245840316b5082e3708b190422083c102820b159221dc3f98b2c8a7b0f7429e854516991c061c890ea8dd710ac7d046e1893e2d0a320c0352035094e12985ed8422083c102820b165909960088f2a84a719041378641056a2da4007881b05aa1b845878b0b16a645045a483df164a1fec3ac82650bda094c56846e18c82206c16a8b69056a1bac8a08b4904da1b8456846eb8e2a190440d82bb16d21c3410286af0712127c376826d0e6a2afc58e86e18fe621da35dc04701360a0a320c64116020b44575464189462dc41698b008c7f0f9477e42538066024457b82528bdb2cc42f68aee8c73043c16e8fb08bdb060c568454f8a9e010401b8abc8a9f2b940198ac08a970c04676402b80561e5218ac211041e081410583148a8b2b241f08b428a7b142c286916c87a316b42a8432785b2090c3cd879910b238d4325852b10b90c565968ac903062baa188c05f023509ee01f8ee284a701845a9423b8a8e14e42f7422d8cee42520fccec51072210c44441eb90620f441918707180506ce07980f51bf100a64428fb2803f007c01482891ac223c2014c311005211ac23788b5003e0a2447489210bfe24640d982211a2623841ba8940805300a445a8921003e0a240d988db06ea23c20d9c8e91df62422014c31108da22d40148221123100a6490871d11d217fc073801f05120e0c2a7853d0a9615144788901123a43fc27f892d129a23dc89c87c10fce306c148837506da236c47d81a1061e3be2012cc0918860b1c614401f9242007c01481eb05120e1c01288cd06f218fc014823d046e06cc38286e105920b7466e41b38a7a152c2f681eb005208ec00f88e9047a08dc116823911ee23ec4578931052a09ec31c864119ba30a46928d6b04a63dd487c4025851223a42ff801f005222d40f58025002e035419381b306e218fc47d823b11d208f411b822d047209ec18a88f7115e236c1108295034233746148d2503f200ec2b282530d7a3fba31fc23d1ada23dc14a88fa83670ad4144837d0672007c0d988f6864f1c9438e831512620a241b88952862b0ad414483391e160df2189c2dd192507e647480e705120d7c1c183470fc61f9c3f287e90fa61efc3a2831303f21c0418a43138626215a0fac71d0bc63e9206ec75b1f75007e00f854f0a7a152c2a2894d125900a600f854f047a14f42a582390a8a00a406e892c805300a419488f68053007c0fa8029124107d62a7853d0a961514496402983d600a42ce852c805300a445a81f5126213ac75641f591d217fc38e832710de23dc14a81f4864f1c7437388e883eb1ae4144835f11d21dcc3ef8745068e0c240fa8fa2805300a40d9c01f11d222d407381eb05120e0c494892111f606cc1c385ff06de0dc428088db126208640d1871d0d6e3c9c48a830d8cfa1aaa00fc01f06560cbc014c23d047223dc73688c8803f22d40f58311051223a42a7823d0052007c29e80250a9608e42a2801704760c3431e863f0dd60b1c16e8d250dc20a2c38283270bb217bc2f6892108da0de435d891d188211ac48247058512009400b8e2c8dd7)) (q (ReplayFast.packedGroup 6 0x7360ec81cd0425239654889ef06ca2aba1e6c479079a119c22f88e49bdf347c2b2855b1bdd2bde384870f0e262bda0c8d041165e064275dc38322e13ac606580fe9d5b17f40f64e8f8d6e3bc2733c44708f9396e7d08c949b3f304468284271a21350e6a18c10944f0514733496392c60ca41978a269ad333dc00d801d1ad130d606f86f0862b003c109831501e600b23f2c0b30fc92f1606980d11b4d02b60568f18927b02ec26b49379a6228e21eac3d307aa14fc821441f883e24dc49e40f5979203d46ce4b998892079a3e3c61d0f8d222672d8888934b275c1b28a2a80fb05cc03e456f8ade39f24b1c9a5136a0cac4d142d985b2368a07ac3e11b4901f607a807c927f30d45cc441f9b3e24fc5e240b5816a107a32fc2210436258a1b9c37305f9194e329865f0aa133861598fc320a12f0e2b0901304912ea667082bd1a152e6e5d482d3057a2e6a5d4cbc305722ea273fcd6319de0b1c6d14e7d85ee3fec17e4e5f9b3a3e8467a4e498dd2122a5f6cbed17e133c624684b319e1390e27680da9c7b1ba42fa4e2d8a161da23edc1e11d210cde19b87db0491389e08e82ae9ac3112c7f34d5f9ac2357a712c07908d138461138e169c1b0e1c1a9850c9c17080c7474df58b1e2c3a33ac6751e8937c60738e5a9b8f1a5487d47a38f4620326e1c32100f20c7a6cbce0520a62fba06cc43701b1317625c8c5d0975362673281ff21a5361e28687170d15134600d801d09a2003a343c687064135c60f28e9083bf077c06d431d870e0e141a98fd321823834286831d123135b622580da9ad704741594d69836a003a326c4430be9191e32685230c8d2d0e0a78b429acf39dc1fd4d61a20a33f41678d1a9abf33d46ca82d91b693576086810f1b11353e6a78cb69aaf375c5cc8d3a9a9f34141628d789a93379c5e98d1699ef33dc1ec4d43837a31ea567c55b0b022b3a696c9e1034228c2692cd150c4a339a67fc5651c1527a62ff85fd13d133de367871699e714d473e4cb38e564632652cc0f05a22af255fcca519ee0b146b44abd957a2afc214842b196533c62e684188243436408ec121023a084a362c7290d89174685e86288b9b17342e849499292156c82d4cdd823243da662c0431989335e22f8e3d1f99333e1f9890099931c8476d4ab99dc6379a37ac6f51571124601e8490998b00ec01f8bfa801b06f40064cc19dfa350a65fcd1719633bf46f34cab88563462654c9d1143a0d94505420585aa0812653c2891c49083e01c820e986315848bd46338a8e18ca318c63118612ad63908ab4887f10fc8ad4c998a063c9a12cc23104b1324e1c08ffe8a6314c46c340a78466029a31dc7210c7532461c090ca98e31c6c8504c6986ca384213dc58104f5166630f859893db02cc05b86a2939329ec54c8a9713da272454a8b1d842e2c7262fc1a11e8d0c8e19190b91b8d2fa667a8fed1b392e0e60884291a212dfe5f48b7f084a2e0a5f4c42b084e2fa2625c71f1f292bde57b850c988b139c5304c4186ca32fa61fce1917650dce17d8373056530c61a782ac817302e420d4b27942e286c59389a2980733f45ffcbd31b7d1b16362850c97cf29e4511413d828e04f40164be58e3629425f1c717161d2f465e88d93030632aa5d8ce4f0d4d12460208bf282df05bc248411f8012047c2534b958a7e0f6a5c7c2e516192e366d3802d0012064a2e9c5d31d0d251e1c7894696f72dec6224b858aee0eca4a7c281129e1c525bdc4291ae12da60b5868a86a30d4c38b8b6906a20c525b8ca970c7a2a625b6c58d0d152da674382810a7e430a2b7c63105ed05de33e817684e315bc13886010329124624884ba96c715a42f74ab58e461c6c55a4ad18ac6159c8808d208d930d743648ad096b715ac31486648273060c09c4b53923a36ca32cc67d0cb12d36389870b0d552d2636486cb00312d0e0a0802c8f971f2c7d54b3d87c2357248cc9190e2927164e28e0496631a546ab43538ba60d4a597c11d11892cb63668ef6929f006c4a74b1d825e1e221a9c3531d0d2c663148c6a8d531cb43544b0f801e0f62585c53d00e52c16387834f06450b2667d8cdd059231c24aaccf912aa329a580cbef1bd20f947024af79dda1a142a84aef84420956337832b04a92bae6f58d9d1af2379c14f8d3a9187444c4618f991a352b960278fe680531a540144ad18d961542564cc5f18b60f845c2491d923a2fba560ce2117012afe86d8cc4957b2fec602842517fd0f5e38b83d6956f2adc65c8b9507c2330255bcab707ca0f7c5c74ab7971a0f8c65846878d0e1a0c2a8496180a22c124aec547056517462e8850c92b7127c29649599b8641d24abc8591f1925561628d6a92a7345c68283df1a1925465d28d1707ca34124a7c02302ed253677e8c5492330d44109488592322f5203cc0791109252e6ca8dcb0d2a373a4a0c6951b8924c663190c718a924b65bd8c3e853f1a542ab829e8563398c158831e925302bc4a582809243402482548f191e2312a48ec183199124660c18cac922b2ec40c18c90921f1c9c37841d183ba0744109490985a23ec2482c051088a3f9a480c46908f123ee2b984430bdd23de16a8cfe91e31a5462741a98352084a46fc119005905b62e582ad02da237a474cab71f39239605e802c801b00e43ba875f0019237e46f83250b1a16da471c2b5055d) (ReplayFast.packedGroup 6 0x1dcc70d8c1b0e8a46a408180c9014616fc0188061019e36343ad8e330e62029c12d829719250f164ed89cf01ce266c2d389e1078a116c8d445a7939e0e0c4f187210bee1c4c2378b3713ae277487e85a30f72140c33688731cb20944445869f1d6e274c19589d11062395c4ea86b913cd0f164cd89db139e039c4f185f70e26088487f89d71e2e277477088d1108e210c424859f106a1dcc70d874502060944030803101223adc3a889d31ca20f1475e44c78442116c45280e90bee3b84421881908ba0ed403f8ee1109221d439184c701922762263c5f707520fec4af89e288b7386c4248ee08687155410f84ff0706039c3a28c1b2352040c03085810b7e00c4051808d0b4e216c7198731014e3d240ae87828193278c1a1899b1a8a03244f343438e4641dc42387d31116116c0ac832d068619bc3408f8f13a23bb414981270c6a351417c837713cd116e4e7897120ee212470d821f01ce040c04091a913a621d442188190ee6211c41a87231f4a17fc468842908b60a442cf825104b629e43d489dd100a131a064c72309fe23740bc822712e2088428c884310921dcc43a89e31cca273c1b8838301ce3b6460d8fa50bfe44bc4ea85f101920a443bf807f0b020184361809113ba1d44336866b0d7a21426a2c9710e3e088428c884910ea07d44e74d3d8bfe273a69ac6b70e3e45a44b8835f04423cca680c3f120d909fe2df827e892333142484963856a258a67fd091136133766ce828519e9335e7d68c72883b163c1f8841c99ab025c636424d806a09322c4c58921aa37da669cd6d08963ddc278847c999f03a46684cc180aa45222e0c5c1145132fe10c80cb037d2f063918bc08d3b17fc34e4bc18e4a29b23f6c5a321fa1fb41f34493894e047c27181d11b32124a2c4c57f0b1235125bcc58104b529fe5bc805b178104ee09d819294fb29fc53e85e314f51bee37d8698995f158475590f8882f105c2344b7f8e2e0f624a0cb7f12812b4684682fc83332b440cc4c9994ce168c5344c4d823a31324d2c9a51485313671390bd1189135626a80b8972b006c5ca4b7b96f63132640cda71bf2064a2e1c5410a7216dc2e14c7381da09d24aec34b12ba428a61bc249220e33fa547c60b1c3927b626883da931f087475d494d93c229ac1b28a3092832f745ec842916f9240666e88c48397445453441518396054247bc0e701e225fa0a0c6ef028123c61c6838f1ba5237e6368e0b0179234e6d182c71ac514f629e8260915f1ae435b8a8e8daf1c6c36b40fd81fa07cc3a9480d93da37e22d4ce190d5e16a446946538b5a194a16cc2cb05b1030e06180811ce50c9e36a83268f8f3d6c16b47af9fa235fa3d1c3f319ad1a160688f60879f1a141e747858e561cd23a1c371208908f611e88de8c431bec310430f86fe0c3a0b6c62d02d91ac610c87848d17140474e4673871e3a9a25bc723115d0eee0ff83ba864f157419343cd87023262158c2d31b250a0e33982d6829f23c461b4141888e037e14190bf0bea13ac2fa82831cca07fc25b80db01be12840a78141079a09bc13682b0879b0a0c06f8141029e17d4732820303fe12dc06d84a1056a08ec1ee85d90d620f341588267199e3a0400180db101a32fc6608d9f0d1634ec6f5803b1b8d0f3600f8dff1e0d0ac62fa872904760f3415881eb1da11ac614182f70bea11e422980df09420ad4368823b07ba1ac42e4845f017617bc2708d891cfa0bfc1fd912104ce1d0c68f8003197e1ebc77e87a31bd51ebe6868d1b1a2a335403387c68dc725046e0468b929a367a25bc0df029a0a0a1e5c4b70425037e2fa84eb05060bf42ba85ef0b9217d474080df1cca080c48040df85060bf41258ffd003e17d42ba80df20c60be411d919f0e52399406d826f04da07fc1e582a507990ac637183ca850717642fa87af050613ac50d898f0e461a2c50c42838bea2f2c15887af04760a0c2fa4673a08201da141c6731cca01dc0ff8bbb0506398c0098f58901b27e45258a4d0bfe12cc74d42b1a0960ac21e5c3fb08f211941e58d868d1725d450789f11db6274232fc75303e63d42158c5f509d60ac43d785d91436263c39184b30a32212450c89f110ea3e92259c21f0cbd0ac62fa87291ffa08ec16b85751c52450478185ef20c600542e282b10d16129c259826f07f50ac673281ff0402098c15847a38f46090c3ca87971c66356447b8ced1bb21a5440648f79a7a34d434a908e8f47341c6698d010d2a1e8c67642cf995e0b3c47b8c72859f0b3c1668c809e13026c7664f0788f23bde1f88468995f0b4416582d3195d0f3600f83cd07f531ee134806f04c123261fd846f07b50b6e70a819685af232416b82db18f50f3e1e784b8937317f42ff89b8919332b44648cfc9203240423e46318c62433c5854def87da3b5a4f7c01f07da27bc23c490187da240237accdd0de9347e6f78d1f1a16155c6834c7980763faa0c4c66f02b20622637cc6f1f5631e2720c5931f9135fe00f902f1c8133265de8d7907c235fa5dcc3df17712a1631e858495031bf474d4a73844a329a4f5c7210c29263e50d8a7313d62a145408cc9131d3bb6391869a996b32547d58cb49dd731ec7f68cb6970f00dc0208b869dbb03b46118fd49d97413c0188ec5a0423eea6b3c46707f52a462378d6693df0764234443b8bfe214a0ecc0f30875))))) (q (q (q (ReplayFast.packedGroup 6 0xf4246ec4470cb7050483141b586ea06d22d7c65b0b5e14b2085c10b206e083a017c02f01aa2dd2443c8872091236e6a990e50bad013e02780d8910f221c40a48d98162007c02287af2062369c0e848bd8af62e2a435cf77233e35b242fc2b91b1d095612a89368643426407683209043068c51740d98162036218fce77064105c60b8831e900b0f747f647ab8f56413a3d6c4f118890a6e35e829b1e251b8e2aa885e8797191445e41518796143208bc11702a11b165e782c717691ace3718d928d4f00ec4a4469f85ae286a327c4a505ed044650d8a170222284a303c6350a5916ee10b8f288b4f1c4c3878709002200540bb41318e5a04c22b8caf7097115a6101820d0325152621587ac889f349c076413985a204e2028d04d201641547d98eb31fed002e2218d6d1eee0144227800b2066447427889ee8a2b01146b044738ab62b741f18472849b156c1f180630499141e4ba84f992ca0ca44bb44ef8dde1932267c44100ad0eee132806b00220eec0ea8544819f028c715875d1c6a3ee4067836522f502ae02281cf158602ac3518fdc898f2fc46f583e51c0d0da63d987eb06d1122e22f83fa88430a2439385ab0b6230d200cc64f0031103e38491ae87d7018412643b78a0a17f46674395a0ba11b4210411194321a344d189f10bfe0e0c0ad866d0952087c391850f09fe41dc59384b1108621243b988511c3621d44ba86230bfe0e0c10f8fa501ce234460d810323520a442dd85150aaa028c0438111128d0d1e1068e24828338b40a08e668687286c4d18a19141a27c42c58974852f3f2463941b586da06d20a0c48b0ad215c4296814084ab13e42fa41778dc205da064c0c913c613ac26c84e90ed2279c4ef89d906be0e544e740c993c2278c12a86d1052e27944b8822110ca212443a8e1b10861dcc39280c9139e152460d80e711a23e942df81010b4217a4018886a84ab0a5c4f289710442219406482551092386c4218773139e15242ff8c1b01ce23443a28ecb020109564f3829713ca0d0c4cd897104422194424887504aa27441a3912f139d0d1e85f89d6852f0d0c4cd89710442219442187df1092386c1a389d307021dcc39284ff052e45a41af83b71cae0dc44e889d51e7a277c36286670cfa27740b189cf0bfe306c0738851068a1d321dbc9710442219442187df1092386c1a389d30702211c41a89e7098e199c33e89dd045a11fc1db89d50d720faa1dbcd4513b220644b883b70d6e277c26b83fd081e3a944ed43b78e4a13fc1db44c793ce0d0c4cd872d12e2088443288430fbe212470d834713a60a5c28686b307d614bc4ef8d350c6a24d21f5c34313361cb48b4822707021c9427f837d1b06277433b83b79a7a21421a3c343133625c4110829702d239d41498f89044e45a4396835f0dc21acc58289d506fa0d1c17181f31e490d0e1db89e1043e278c4b88865109221d470d88430ee6213c26383eb13ce1c7c46e88d9139e17fc1a144c7876e27844f183eb13ce1c7c27f9077108e210c424888b10ea131c4e98381065a19bc681869b151e3e944e744c7876e27844f1897120ee03244248e1b10861dcc10f82ff139e15242ff8c1b0e8a039c4688087209e3b1408044af8bfe3a8222dc84903ee3a8a1f5c3eb08b627921f5c3eb1725116e36883b713c2087c0649077108621243b98e1b13c6273c4b888d11836469c07385490b4245ec8d4808710d50fae1db859d13c225c44f188d1139d0ede4b889e307d6275c04684cf13ba273c073821d02b6040c3b1876b076e21e44ed84c703ea11b44ec43eb87d618d423789e313b61da4376869e87d7273c26789dd02b613bc4eb8971043a039c046845b13ca040c3b3877d100e20d40c281270a5a3e142ce866707d6141c257458b81ce17fc73744ef8b1616d427789e48b1713bc29689e489df278c39084cf13ba19b44e785ff0706140c275847109b2279c4ec89df0bc63a3a267c4cf13ca13bc4eb867d11e913be4b884cf13ca087404684ef08da276404689e3043a273c07381030ed621e40fa84c689df278c1ee89db08ee03a42fe84ef13ce1c743c2859d1d29133e4f1845b13ae0a5c238872f13b211bc7488e2d0b16274c3448c231bde143426791290779162e3b489cf0706116c4eb846f13b617f4282847113b21c84337858b13a20ddc1b689e713aa178c35c8ef08b17116c4eb846f13b611c44ec84eb09b2279c54289de88b7116c69e89e288b7116c4b845499c26273a22dc58b1cde278a14bc29713c50f161da8ed6852f15244f2829713ae17dc38990fd10f220844b885a713360f147f8845b17e9169e4b8854913ca17dc14b89d71cde162e07389ce8b0b03a445283b70ec515265a685a70b16278c2a489e111b618d472786570c0a279c2c289da8b4f278c2a489e10e161c4c2d3860513b61a9c31a8bb30d3d169e2d3860713b614d44f1854913c21c2c38988db0d4e18d461f869f93ce161626c84e913be16144ec45a78e161c4c46d8bb08a9325c42fb89e30efe1674872445b93ba0ed479a429793c6169c4ed85f708b61c8414b89e108e2276427584d913ce277c2f185491e750a5e14b845a898f13ac4f343438c2e0d0c7d2429792e2131c14b45a788a611bc4f0845b052e25c222dd0ab13c90a5e1e2821d139e039c4f185f711ba236427f90771d36234442188490b3e) (q (ReplayFast.packedGroup 6 0xf7c1dc8b248053177428d850c8043008456d8029092a00a466c81dd16ce01a40148b6f0a02140c5748b610c3a45646c2882f16961e7c1f68fdf0af62bfa0eecb6100d200a42228b6f158e0fdc45e8b8b2062154c0bc8ae90c722bfa0dec5050a064532034c4a100532d040de802916de0774563803700d22ba41b983c11d261ffc5b087f1099a39443c089cf08be2d2a1e0c3dd07c20f945a5833b16cd01a6563803700d22dac11d843f16b10e8e01b804115750cee22f841d09aa11d428e800e83bb06f401481dd07ba40c406b833b06e701a45b58ae916b2010411d433b8f5e2364276846308e907760348b6b037a007c022802916de1ff457480411d2608ec5b08b5903ba1eba11dc405191636820dec02115b500a6010806916de108c224843315be2b5456b84051022395443f87f10e962b4c8ac8ad880432dbc11d8029007a10ac8aa8b6116de08ec014855d085600845ac8501086613345244029805212545a04029968206f40148b6f06762d548ac882f0f3e1104250805715ce20fc57c433b968208ec0148b6f08622d8402b9159105e1e7c250833b21f22b8219dd159105e1e7c41f8afe837b2dbc11d85052092204401481bd10fe456459d833b085214041b984d914910dce280850309fe2a94551433b8a0213fc26f84e914c106f62829049102221fc8ac88150f3e43e4220805703790c362828503079108ee0348b6a828311045c5402980d22dac0a083dd16de1414281802904762d041fa83f7169e2b2c03183c3100621fc1fa9159092a2d9211dc3ed07e22d12014cb6f028200a20dec49515f900a62ae850316820fb41fb8b4b158e00a4595414187ba01a401e81bd02822dac5a583b916d105060de8141007a0f740348b6f12861fc4728830d047610ac5b98b5107f2273c566430d8a0a140427f847108d6137c558423b8a0613fc11d846f186e1234551423b8a0a14042819167153506f60a083dd16de158c1d180690a0a14045b58b590856117c2668433153905061ee8b6f007a3a4c5b0406983f62b6c22380690b9205042f7406996de08ec5a0856300d20f741d1803d088e17d43778b3312861fc43fd8e4d0f3e1fbc57c85750bde418c2dc8b151c7e13c419d80c9163e06f47af423b8ae601a411d89d116b108ee1fa83ed07ba2d2c2b9844317161414281823b07820f0c0318aca8477110c400880f22c6196c58b40698282111c1b9830d00d207ec5b78407093208ec59d91591052203c8b19063162108ee5b781fb06e608ec56d440795c608ec56943738df62d62186c6fb16b22dbc0fd86fb00d22b6c186855700422d02186cadb16b208ec0528b45088e141428085f516c61b442dc9183081a1a344088b2310b20b54323423b8ac60082034cb6f03f601a437d8407024e15cc28184431716452438180150f5a2c0c5b185f5230608ec3938f89061a065403a8af306e60b544e047ad85ba20fc3cd88590f2a3954221857311f617d483186d10c8e1a348c18b5d22c62c6a203c40719822b4a203c4430ae614142808057096a2bb45738ae116c602942b285b9081a31e440a406999822ba40fd86fb08861c0c8a485731716125456d857316de14040348b611826101c417916515f1101e2808c13105e20a43bb879f101e3cdc7ef916315ea4194578406980d22b12010c4270042101a08ac5631286045445643b987720f02381c44300ad1be6395830c89e3140427f87ac83f702fc2ec8d6d1eee07be381850103de07ec37c84ff09e2139c5598c1f1331326e1ef83c098bf11d42ee851b07ad30de28084ff14c11e8e21b87a296d3157c82349cf8a0a140c03183e1078510162128404853b0c0415c829c862f0c5c3a247159d0e273c38a853f0a8e05a45b448bfa0c2286212bcd0f1a1506a602681e104ad050e15c88bf193504ee00f8143031606a2079c223003e083403580f3027530be00f8099012e06a2610c47f21d930060d186b091431c7445048c186c2317a189c5611d560ada102cc3d1802318c6338c21040a30ba123c247186d0b2616483131182332a189c2c70625325e0978cac8f630a4c31a87b098e7086c7a28747038531161768388987f26d42d189b2986b0ae41688c9d192a0f7c64b4bcf85720b4464e4bb594820cbc4d44bb185a6332a59bc46d08e23dfa593c21d1d9d2c1639691970cfe09a43574af7842e41fa0d4c22303512b0e0ca809917192a161148df2945f1c9c32b830c86470054154832287ab117c1ea48bd888a22f24f7c223194d1bee0a089d08db31bec36c49e7865e42024f2cdbf1b9a1bac67e443b870610ea4f1d09d19e91eae2c087aa93c3025c04c81ae93bf1a54665457b8af6100a4eec55b1ef9276e3378eec93b3025c04c802c93af159c02182b70f3a1fe444049d58c5e1aba372c695209913761c9810f1fc9124e26e841a83bb077405884cd0dca33942a3849293a71c947a849d18b9210d42f7420b871e082a41bcec3106e421218bc3170f79273e8608e0c9337087c25745d381761c542e990c1068e1432490c5ff05211bee37986fa8b970b942e548f185da366a3fac26d032912462da8920868f1c4c1a34341873a12420eac39111e1035602680d503aa1fd2187c341061d05b62b5816c8d171c7c3454971851230d2419c4c910663dea4afc1f321e1251e0a2919891eb0a146a743d18b66) (ReplayFast.packedGroup 6 0x31bc1d087f1104a357469284891a2906e615a86391a0a315415a86351bc62cfc6f481b91aa90afe2dd82b5092e127c23884d908de0a9c25483dd0b921e043238d0518aa0afc6f18de90c5e3eaa323cefd1956304231ccbfb18ea32ec65a862f9fb23a222e4c49f09da11c415380db077916ee24b84a3093e13b441d83cf02d63b5c247847109d6136423782a707ba31ac7fa84190b76032406d8c0f157a30ec4e1896705a241840658efd18b116ee27584ed079e05ac31a847109b216421e7c497097505ce31785c90cba195433184d909da127c24b801f01920f3c2a885b91d2226ac3b483cf184611bc15382ef06da2b0403a8c7b04ea035c0b984bb0cce054c5a98caf22fe22bc5228a2d13f21c742dd80048c5f08a47cb45c98c6a13ac26c84ed0b2303244b589ab141e04bc5268a5114921c741b390a48adb27c450b897511a2286227fc6cf0c5d10162208012876725cc4c284af130d0b264d98965134223444d840138b920fd42b683b3002a015c7e084b5002610143958195093e13ac27f86ab026219e456888c50592230c45f891d13450b2616488bf1b6510161fa847c80270fd423e856d07ea004c2db876906da1cbc1bb862f09b21b3a00bc1a10809004e1fa80570ada16dc2c8858d216a460c1d98017002a004c25a849f08fa2a143b4872f069e1a1c1a18963059117be27680c88b930fd42e2c5f5083b13ac23e42af85ba12146da411d823a0fbc157841d0a723f021a7c50d069e1c122c2c2e3208115ee169885e872718bc38b83fa81bf111c71e839701bd0a9e27590928423026c63640df8bea38f437780de83770a9c76f83d08373043c1c985bf0ac2028c01d824910963abc5e182110f2a1e743cc80e70e3a39348bc875f019e3ee47dd86b9037606e436d889f0ed607bc02f8102897b1f2c8a34349834207bc3f3834882e712f425c81731a0104ee09d89ee8af311040018b8a88a311442238cd31c9214b406f43c387e60f0a2bace4b20a90f6e1a582c8807b00f401b804316ed0c7e63b83db0b2e0c7a203c3f7080d05c612e81708ae719bc1d1456382b6087404685848abf2d246a9455d979a09b44aa45598e3a156444586d90d32227437f8c468ab31c74439889b22e5148e2ce88d0873707fc1cd45158e0e0e1c1ac4505844e3c12281c43108d1140638587130b8a2d8a27fc49f169913c627b8e90899b01ac2344021804225da06acfdd00da3d0c03580d489373464249c2851bd1107622084a687ab0e341c78dd6862b0f5420e845f002200740b9847509aa147418a448d931225dc0108984890f1e6c2958d3e83b700d488441cf9fba01145d081cf03b61512242c2d11761112e4d48a41143e1f5451e443b976a283221ac229116910564ba8a1713e208846f88ee0880f0fd413a4281a1821c14011828087a711941e94005800a10ea202c005131d0fe60028a8e87bf001475d430f800a0c3a1e4c00518490eee0028c928747001472c4373800a464a186c00519a109ae00290b6847700147d14239800a1d3a0fec0050f1507be00281fc83bb00143a641bd800a1e0a09cc00510ad044e002885281570014428406d80da3d0a010c72312ca087c7c580050cde0cb40ac8723043e1df43e9888b1856061c340869b12ea049c149863505f20ddc1ba836d131603244bc898712e63d1435c86ad08750066521898b011a26da002c1dd02262dac00280190042035c251849715d202ac020845f04762d62055c00500320fc42c788e122d900160028b4a80330064135802103ba06f45958aff16c204e42518ae880332cac56381dd16ce1564135800500322d2c57f83f303de20543cf903d160e0b2c57480ab166907be00c8005169608e45ac9163080a07ba135c30d004215e4135430d8032098c1868b6716562c24027886b07ca1fcc5ac87a116d50c361368ac684d7001400c8b4b03f62d0211cc0b10f4507ee1f68402837b125c01040d78ad6163c81a4069856a3bf2002c069000a00845b0849d15d101a606b81bd00d22d9a0f7cb6b0a2a2c5a06bc0d7168106f606b8b41003206f421b81ef03f620044078b6b080a2d620fdc59d139e0c3411c41ef889600620dec1ef16d607bc00c80bf037907be13980d71682157c0f7800500420dcc1d183a50fe239444e78497158907be06b8b4107c22b1a0decd6d03de17d2089c1fb0031035e010800509362d82002c019004211fc0028577094a11142018ae917160f740de8ac6800b2d0400287f11ca209aa002c5010a060f248a78113090e12140028523074a391c1ee83e1084600640108ae9158e2c84026851f05d6035c1dd823c8793209c3ec826b939e0c3464d8239958e2c241358b668033008456d81dd06e60f2411c8b4b07be2ba48a78069104e21fc5b387d90fee273c1868881158e2c245b583f900310f7e010849716c108e6010849716c2008411c83c908be10cc2ee851b0a3a135400783d71c7a0f741b981dd15b62ba45b5842b22a10f2656d81dd007a00845ac823b1c922daa11cc50109fe298426f823909fe292a11cc50509fe294c56d81dd0856008411c84151fc22daa11ccadb03ba109c5ac40198b2208e481184350b9200648ca43c38866117c0388c5e83bb07745a043c188de124a1dcc2ef228106f60de880322a62d821b9c4a30041044e31281132049077624f802080d3))) (q (q (ReplayFast.packedGroup 6 0x3b4a06cc1b30ad103160fe87bf051d030e5988d5a8163233c6fc40a98c86099c75b40a5844e14142b4812080cb13ac733404f81960322005c6711d15000e0278003001605045e4404f809e33d40478db31b3a40ec3ce87f900ca220461e4065809e33d40058bc91b3a40ec3ce87f90086023c6d9804501b20192047c44700a3037c2e2404f801609b45e4403380162f240018423171642c2005c0330006013c201800b1b6200cc1378cf51b3a159c027803519a636cc00f900d00a21e741f087f91b4a163c224831500cb36846d54051801636c4019826f009e000c6698db31b3a33d472f8423084a014423e8dab0b6e42d428d80b109a6163428640518066002c6d88423084a36ac0588739087e134c65185250eda36d2027c00b1b6210140058db104de0f745f44033801636c40198c3d0006013c4e88dab00ca3674213805080cb110c0094051800627446d588dd1a9a33d46ce8e5f20760f743ca8e551fc638b41cf404f801636c420290b119ba00ce005826f1b61002e027800300ca100c6ce8051006634bc1318cf5001636cc56e8e5f1d2e10946d285d51b550196028807f006634bc1318cf5006a013c0058db3000630f456e86eb12061e546ce8e55088212d451c85e5194606546d589a9092a127c2ea8daf055e369408780c3058501460198d2f04c633d401a804f001636cc00183e307ca05746d28d9d1b5644ec2018453110e30f2027c04f1b560f740058db30aaa00cc6978b2904c602ec67a8d4d045e00d42df8add0f2a1e743cb8e510eae35640328da5071e018c2bf8521112a093423990551f6601440538791043a183430580e90cda056c31183c880cb0f741d8845f1cbe108c85880db01620f0423c404f801636cc2de83910b3a01fc2aa80331a5e098c67a822f006a013c6d283fb0afe019461e8add085202943ca81070f2101960318cf5006a08bc0058db30b7a0e4405f89051a9a2b740548521049a1e5410e8e4d1ca21cc4053882b1f66057c1ef404f87ba36cc1f68d9d084a397a005c00b00663232005c04f088633d42ad800311ba27440058d4d1b5617d461e89dd0f2a1e6c7268859092a127c27784f7191236bc6da8d9501921874032404f8b3a000c6ce83e513a236ac72f842708a230f2019c59d00fe094413a808f009e00cc6d9886b187a037c2238254811f013c0198db307ba0f943818d9c809f36ac001804f13a236ca027cdab04a2167403f808f187a013c13a408f811e03e407d80c4811f00c46d5815d00c203c404781730ea100ce2de8032818b00c42aa8061165236ac0ae80c502e61d443f8885b01222da46ce83b11b4a0eb405d900b1a9a182c1c780310aaa16040308231014616fc78d85330ce638ac5ef81a51f7105ce6d585811ca238cc82b81731b3a0ec46d2838f20aa19ac42a4173871a19ac0fd40c5806202fc2ec8b290a5605cc6ce90b1018a182c10541fb817635320b9c495093e36bc30e8db482bb0f8c1f28da507623672078c0311b56018404785490ea236747288e330762415c6d2905510aa3ba4051881d106a07ea019c59d04a205cc1c885550b020184118807f165209d412285330f1a1e4c3ae880f1c6a1fe460685e7078e2de43058d9d006630f401880a501e241247e2873f20b2102c074845d0432068c0ae81bd104509162ce825102e6155412c860b0bce21a443187f91ab20f1c2d28d9d07c609146d24173885205cc61e425984a2167403f8b290416367413a8245006636940788c3c848b09442ce807f151a09d2105c58107ca13f4122888c82e701fc2128d9d006609d2078c55504620f8c5948031014a10a40b9857501e2180c105810710b6218482682450bd1041e30d8063071e394472a87310a623ecc20581071b5e12a426142458cd21ad431b871b01563f2a105c429014a00c42aa82310afe018c1f1838f041614cc78d87931e2a09143a8875b101e303438d9011228a3f142058b79043a067435b830c83f7018c7288e330a623ecc1168b7882e702942148031046215fc031838f0aaa415c84482590f521e947198c0d0eae1d7c71d8e3510b61e4c8088fc5081617a48268483033a1adc41940338006111420181fb1b4a1f6c572806319463534019823312c2036c8a0809f036e0ad426e84951b5d00a6237802882a31b145ce40b9955e2a9c5558a9f132a43b47798bf480d302e40a881b900d20fb415383f308e2128c656817320522af205cc06908e2136423780b882a301a423884d908de0afc05cd12901724494672851b02a10afe15f84ed1d210afe03483ed054e0ef4093806907e611c40b9424f8bba02e48928ce502a101060218b86807f010401f906683730d7c3b440698b7601a4177876880d3125c2dd8663107613ac0348b8f0ed101a624b85bb0cc6128c24f84ed10760f3c76b847109d6136415f8e9102d603244b5801f0ae20ad425c87130e1e146c0a9863508de0a9c25483dd0372175c13b80690c7235dc682803f049e0e841a48c531bca376c6ea838b1a710e866be8d731aea30b4694838b8ac20e2a1a4c0c90c4a12f47d58381105e1ddc3e6813505420ce41d08aaf153e26544728f2301d20d221d0c1a118d22ab45548aa1132e1c8435f83b6849f081c585406986820e843f8882500d234547d58ce683730ad423782a709520f7412781b91dfa0d041d087f1104a) (ReplayFast.packedGroup 6 0x7dc34a8032811702e4136826f07f611bc238822b0e5e1da46b88e2d09d61364276808b077a1644303813a8117093c045413b86fa0ce42c881f1141d02e6136826f07f60ed4237847104561cbc3b48d711c5a0dd41bb836d05de0b8429684d9094e04ec23f84d113da0c7c67883b3077a032452880b912d61c6c4578a49034629344fc8a210bfe23dc18643b3877a26aa0f4c219019607a21d8cc6d1c1610d21d6c7451e220a3a192c71f12be3d4a0aec15d06490e860398cd504c10e4e2a38b6d0b990e464f28c48871b40e4001438b87fe068c1c5919109961bdc41e881f08b10e2e37986fd215e3aa21b1ca4d12fa28e44fc858b149d0d262bd840886830d9c1b143238aae1b92190c67b13a903c61a080f0862b164c1e942c58dda2e3a0edc04303b50b0e011832282170ca44d540a18142042a0c8c5ed032105de0bb850c857f18341fc40fd819603f2153c57b11a50a7e1518320851316bc2d44283856a0a0a12dc3db05ad0956462831b069d09366f58bd31a35043e1a58025021e0d2c6048c29058a128c5fc410f8696043c16882b909462fda087c34b180e0aec2518bf2804b00942bd810f182d07c612683711459016e115872f0ed20d7c0f8805b06da0ddc0fb80c912fa28845288a4d13f228b410c83810e3a17fc07381a10d720f345238d830ae6293a0fbc04f1316261c4b989790bc61c742ff86111f3d016e0f8876906be13ac2fa81f7009e0954118805b1316261c4b985e30e3a17fc30886de84ab36dc4c585e3130d016e27585f5057a0b54169805b1a3a33342558d9080b707dc0f8842b00b609548a084ab1971095668384a118f907de2758a0f04aa07dc12d8db904f728841958a4e84b707dc0f88a0f09d6007c679849f150a128c0df801b209621743fa83d9126e2afc12ccc3512a507de275876906fa1cbc357852d0cce06fc4be8a2114a229344fc83810e3a17fc37383a310de1adc3b98a4903ee306a12ac6350a5a0936528863d149d091602789888463013c4ba420b93120cac4bb41f181b6318a0dfc6450149061e42388450efa1d040c381f1037d07ee39489bd01b507de13b8b2c801f117c23a84d50bba147428d800f07ad07a62f188a0839308fc1658054834b0b541698c7e8317039c4688e8b0b3a210c3b988ed04e905ce2ff87630ed61dcc43c89210c2e09444a2415d9cda1a0c5dd414188ce33aa09dc6cf072504862bd9070821f0af46034107931626dc5218a6f0b8229c201ec03d1e1e2e7c0188c0a80db062c03640f3803e11ec083847c81e33314605803918e903b63288c270a49022e20c8b9508350216001871f056a05e419480850a0e3bbc4248e1b164e039c4f94085810a032438f9075108a21b419780ed043e143c4c483b30e5a463c2ce88cd06be1aa44bc86350d721b6a042c71f20ea21143a088430ee60cbc0768329043e0d9c097836312d21cec28b8e710256022c04281f3033e262445988b712e6260c4bc872d0cfe1cfc29787a90f6a17dc148828f04b6149c71f40ed8e3e02347778e1f0e76210c42480bf01921f7c70d8b2703e607dc0738959024e0aec166877b1f0227d206ccbfd1d0902b652e89b5131229042b18a5680af0fdc2208fc10aee015c25080ac8163025c05840ad84e602b205bc7b7015e072411e8928815b0bf44a5852d0d3d01566568ca105a20aec66f405380a60e6c113876908fa2e6402a40538ed211ec056822700a6065c02383890e1602dc054805501e604ea05bc22700a6065c3b4847b08c6011c144847d082602ce04b8b8c80a7062c02980ad8ed2407a054c0710999014e661805480930124029819480ab1da480f876908fa11ec02a80970132089c14480d9171a104c01183890e1603b438480a904da01fc0569169019202dc70a8193016603c408784a30f8d043e20a8a1a81e301543b4847d01b2025c04c822705122e3405683890e1603b406480b708f6104c70a8fa6816f09b41da876908fa108c8b4827300fe089c1c487190fca02dc0b5818b161e14fc2208e8701e20ad46018d4919321444423880707d20a146a140d98ed211ec14480d881db03b45c64055815a089c1c4870b0ed20a2470581970e7a059c02a8fad1be603b623d810f08f90156113819702ce0654321873d18da1c2c02a80ed1ca60f6413a853f0fb6014c2558e170a2a11f4743861880ab382c0ca8ceb00aa11ec23e8e17021f104c234400d996e003462a410783b2140a056c003021e089c1c487070ed245a405681951c1631b40cb864302ce041c42684ab04de098c6e78d6f1b960a7c69941078006170c67e810706b635ac6b782b90242036c2118ec9089a36fa090ccfd000635bc15c8c491a6228343279122820f048413a9183020e3a1a090c1071fa502b6001810f044e0e24384876902f209b41398267012e33f40548dcb1a6602b40c98cad02ca0b4466d827b0f36252c3ee8331060235bc3168107056502b603f8289031602b46248d31101a312467e8d5103d228f451f891713ed043e5e589a50ed2041e47f890312f628f451f800b13ed02ce11383890e0e0a240c9819713c21a8c2a780b306b503c6078822707121c1c38480ed1d6e041c103816506b22e245874107844e0e2438382890326065c4f08fc90d460d6c29f8e7881e3089c1c487070e120a2469b816b0d8612fc13389e122fa)) (q (ReplayFast.packedGroup 6 0x4fc4d9815b0006261c08f812f14da0cbc1968a19144a07ac5198017140504be0a081b70256261c08f80db027e26cc10b8a4d01fa296c0ad8161147e023475887670efa06140978a190cba14b41398b8082c305040db812b130e047c526813f13660584533846f0ed229541af84d901d230045314161836e036c10b8513072e21242518e1b1c423ac20a0c0c9049e03240a08a6d2266286409f89b309da299c0428a3f000603240a08a6d22662864396813f052a26ca0a0c0c9028213b45334141849e1c8c09f89b3043e03f452d815b0bd6211c44589e714320dd40d38a25065a050474187b102c1069e09f89b3025629342f580fd14b61c8c423888b13ce286441a9085076a210c41c821f02b607ac34b8a330e160dfc2718a6303f23ae40d38a5507fa244c0ee412b89e629bc1188a6702561c8c07e8a5b0cda04fc4d9821f0846247c27a84df213e03245318847108642a435b81a310661df441a87d3111620e450c9085114e071451281eb14661f8c620823b0b06094a0e2c1a30d6e1c8c336821f070232447b684b70d161154146893e833f087c28c8747118104ae09584f314dd04ae53684f5019204fc4d9823114ce108c38f8f45108621143ef874110da04ac46083650d723be43f18c411daa225c30f864910ce3912095c0fd14b63d1442388350e3e28cc0958a1906da07ac5128987070208b423f80fd14b604fc4d9815b1406039c4488a63127a0a1a095ca3301fa296c09f89b31e8a21143a088430ee6211c3be872d043e056c491891f025e0d041b3808512de3d1c0c281c514c604ac51f832903e6067c01886cd144a1b842da85f72116261c501828f0c6a0eb42df83aa852b0ca4512867f203108c61188471147d08c609f89b301fa296c23689870ac6295209fc2c314da261c09f84ed019208642758a6f01fa296c27484d9023e298c0d182310a0a28940b182948587261c09f84ed0192086407e8a5b160a13642748a2514c6047c0b181a3052b0f7c501413f827e065403f82951092386c4c38a6704420b0a14ac98714ce0884289427189ea11f209fc1450296032450c813f06be0d9c5e58a6e827f052c50c813f14ce09c438c8bc10e3e2c148b483cb14de289400183710cae15ec519852d052a3c04673427194ce05140648127130e3bbc260884514c61d0426f811f0389061e7638eb081fb03f453384d914c6061c4d984eb14de13b4064816b03e229b40448231930e0864093814b0f1228620f8c16b1ef2126404440fd830e26cc0f88187136603f44c380c909c213cc5318a4d023e068c118867d17821d4c75481271092386c758807f032908c606481871366261c07e84f30a1e29342708a63044205ac25f83b50716295478b847c81fb09c40c389b3044e0324537871f130e05ac04486c3024e052c03f80fd143229341b384c1046109c60c389b303e3088c4a34187800607c4533818714da41dc421881905be0cb4512868902ea280c13888a914a90b7e4c381f114ce061c5e0821f147e023477788491c360b0e08180e7140509c61e28ec2830f07c411b8a67147e061c27b8a6f010a44cc50c424fa33e29ba118c4df14c50626196818883e313b40c3c0c904622864097818714de0d9c0f8822b0e5e1da41be824f144a0ca465184d914c6128c58e86f914d9093e50c868902ea29e463b82c304a20a4c1a7834d0bee084c50180e104d20a443c287bd14da1f3c19782de846307c40c38a6f0192093c51282310fce202426c8c231842298a127c24f061a29b20f8c18714de299c0648271061a29b45e388430fbe211c44587d30efa0ad438f8231144a0bbc340866f065a049c149869b0c6a0be40f88986846308c463b430d8cfa197439686aa84e3299c064818714de2864854808514da28fc11bc67d0e5a40620c3c1871432196411b8a6d030e286413880c885df0cb457b4271849e289483b8843107207ac2708a3314c6068435f84c908fe308a127c32d000508de2758a66830f261c12784eb14ce1ca4064823706be0d8451986c704e229b409782171106061c279811e84e319f432b890f176614342798500849f0ca41978a251f1229b211bca67025e138453184c1145e2f02118c29305463be451941f19246247c50c867506da28ca0a0cf2f0fae427a09dc3670649047e0278a4c81ef08c450740b59ed2293a019c769045638b46b880330fea13a4275827109da08dc30084a104da37cc29a86c318da006c4648b0f19d6093a019c22b0e5e1da46b88e2d04da09bc01981e311e221343008c450942008c00e811f0a5a14dc27584e909b203dc0a080b508de0ef44e4403384de09b43b48d711c5a00cc267813b084607c427584ed049f1dc4102c93718c907c62118ceb001e0ef209dc4eb09da00cc267826f04da1cbc3b48d7103e20db409d84e9046e11dc4d580c91582283c49b812f19d6328c2328329163228842af86e0827700cc137813a83ef13a44d541f1806609bc3b4837d05de04ee29680b989d2022e1b189aa8067098c137826d0ed235c4716835f08e211bc04583b9228214b427584d909da0db4170803313560324528896b115e02e44578a4d13f229145168a4f14921c741c185ff11ee06841868a2114f2291c41b8455106502e652689f9148a292447b8732806700cc6658db518ce013c4b2818317e100ce2968205048a) (ReplayFast.packedGroup 6 0xd5600f8df28697007c6d3402d803e00b21a3c01f0aa1093e1278c3086830dbc70788cc860f33bc16e8da28603009c357429f86fe0a7a0e4c3070df106ee4aa81bb0391019e180806716f104fe09f8d7b1ae60f8c5db431f9cf6228a183c0270f0902de0138274809b013405b42ef8476210a140c2270e29088e1a58280831f13d472e40b39bda35f47c18cba8133026411480b281ab03540a2851f1e9503161c180c482eb29e40ba81450446063a16fc0e702720f243e183070e890b6e2368e4284ab046412a42d58a82097c820403ba07609048c4803b18ad0b261258e008583349c73b406581be019432640558582015200ec01f0046007464042af855e328a095c56502550ace202895a82ab05540ab873e853f06840f7428d873e4122141ca811895045e0088116806f00dc1d24271916202f2106ccb30cfe009c7c241778bba135420d90f319ca084c00d802302ed07f604681fc840f1a3c34986950745061605181851b1905b60518ec104f901c627483f31fba01c480b8e03056a108c03f84f309ea137c1068635092e081c8b5829f184633dc1c38c03002e05b47d78917129908361f98fdd00e2405c7018f4305f618cc37a918b15a1081e001807f19fe008400b891702db27dc50285a302d9080e3b885a301690786870827301e907567f68c0883932e4467c41bb85a20ae464f41af8ab62c4c21e416f85fa0bec1b68fc281db037c73340d7882211a203ec26f004e10148b4872d02621aac1398679050601f421184f3088e035c601849b049a0c9c36a80191749035e013839680fb1da42da847c80d307940f082f4804f03b42b582ef035e009c397822b09b213fc2db80690591009e16481af05de0c7c13780ed01ae05bc24782b31d0a009c1468c5c804f125c07682ef01ae01f423d848f1d0a0dd417882b5035e0c7c0b782b307ea0f7423c826f05b609cc134859d0866075401382df1361009e5f480271dd501f625180ed05b618d42ce807d07ea06ea03ec1af05de0c7c137801f04e603b406b856b04d20724235827100fa05bc6e4848f05663a141e882f506ea036c02c81d9082e00b20e4c2db01da18d42ce81bb839203b42b585b70b1a0bbc06c8bfd035e0c7c13780d71eca338427f838705e906be07681af05b6035c2ce8635092e1da462e81c8835f06bc17780ed0ad60e1c1b680d90cca11ac2e841af85de03b42b581af070e0dbc1b680d90cca2d6c31585d108c2135c27d41af80260bbc137801f04e615ac07682690ed211f423c820d0406323c1ab8e8505aa06ec10381ad06aa036c02c81ae841b1c443028c270c5a3ed2101c0bb0ed211f423c82db01da035c31a859d1dee080c10683890e1212fc0e442ef8dda03b406b831f09e61ca400f8e650ed2080c23e84790ca60bbc1c9849718b90c7e1348a79059309bc1648002861b07bc3e0892085f3178c74c42c984e203b42b587690e5e1bb416480d90cca11bc2e842c98ed20dd41b682b50dda15ac0768497093e128c16280d70e5e35c4134827305b613a426c84ff0b6e0f747758d5d004e23a44b289ab009e3042138c0ed05b618d42ce81c9802e0b240b6899b14d229643908f9a82db25cc5008095140903b632e80ec804f060c0138bac81db128c2da8269003e15ac3528c8701da2d240b6827304de0be403a80030cae16740e4838906fa13b413841c984560e140e4856c85f30b6c4d982db12ca0be411082db0b3a12bc4d042f985b60be44d884ed061a13a42da8476861b007c2b586ed0cba03b42af837c85f31da416d89b085df181477b42df89660b7c46a896d133e27348cd89c685bf26e475042db84e6128c0ca4027977a2fac0138be085ab0bac58642c38d960d62156c86f1c6d0a562fe86c11d6900fe01f8c74851b127417a42538bfe1c8430b424f88720922118c7ab0e8908b6337832d1dd907f6110907508b625620fcc6f30dfa185a0f9c9f7147a26a44bd8a4301ce087c4444021804226220e2c367192d06fe0a283a6834f1c9c21091b0830b178c1b4827e82cb3f246368b0e82c30cbc0014141844e0b6a09fc13f17722efa09fc3e107ca360208ec1031c3607f2087c5fd0e4a3d0202dd189207a3e7465c40298ed200cc716872f09da15a40ca8505044e412c139805b027e20c41b88029093e15e408e88c301ee0612014c769044e14143978e2d0066065413984ed00b604fc1b88831209611dc0c984d9021e0f0c2308029165e43840a0410f844e0e6c0c985691c5e0594276872f1c5a00cc825819504e6007c282876900b604fc4188371013201fc70a835312ba2f8c0b081bf034e043c2ae8259126d06fe07b913d14f504fe8258477032a0e6c2a2801f0ad22b0c276819302ca174c05e83c308c21c34275817906fa0ad417d8141093e43844a980f11a120cdc2d1813e834f1cbc1138193032a141404d827308ee1dc41a386af016a016c2d18016830b061445f8c64830b06145f982bb05aa301c0528c16830b141424282d1057206fc5fb416189da3a4427584e909b2000c0ca8273077a00a6276876906fa00cc113819307360654748872f0a0a0e5487983c3165e0d74387802900b6050489e8953186a03da0a0c1790ee224dc6198c111f063012097c1a10d720f22054c0bb0b9e02a2095c5612231047e4428d9481fb39f41564017828206dc09580fd14b6)))) (q (q (q (ReplayFast.packedGroup 6 0x74e50b8975002e3a2c42488750e4a3e944f841c98bc6176c0b787250f1e1e343ac8e3b03923d547a880e31c45072674588491c36210c40c8221018e403c5ab8bf5202222920ddd19f143a1adc0a28a1b044e285c4ba80171d161ab43929199142619b400289f0830b219442187730d5a213c2ff8e9b1d421c9476c891718361d140188185067a0cfc0ed800505be05fc34883351c62413a0c9c0170bfe285c1108e8b1db2245c42188490efe3a6c43a8555002e17fc3b9874500c2306c2df82330fbe00c40bb872d142e1c9406488f3143a07d46c680a7137a08ec1af862082ef069c1bc80c882df167c2fd882c81ef005c4ba80f70591059e0ed85bf014d04e60658f50821710dc6ee41058d7206841bf810506160c140f790ba820b1ae41bf8139005e1fa41818ef8814f1d1403080a30062029a07ac42308f900be10c812e804b0d0c00dc0330035008e354870c80371cbc11587690d1a13ac6b8850b041a008c59b80250d5e354c13a852d06b2189c29e8b0b0036074c08284a3093e00bc67583fb1a1224dc3b88ac102ce30540dd8336804b2cdc10687690a1635c42758027004a12640b783ef118613b4085402584562cdc39780271f0a19e42da8477004608a42d88395169a24d43b48d71080a00f4106850b03921a3427584a703c6161426c802504ca0ecc07a8c650ee241c46648ce9159103d601e893720e233246748dfa804b335c012836d0726253c80040258216009407a8936821722fc07b8c64804709cc296865d04561cbc139852d06e608343b4850b1ae20724275849f166e13b426c84a30052008c237800307e605dc0c98ca502162882011c4eb052e008c86c819303761dc40f0c25903c1064e45f80f7227a316477e8c148047005401190170696004c0c943bb8ade1bc21c8c46521b90c26310823a85bf17fc073838306120b7a123c003048e0f741fb848507221a5477e8dea8723121465842478006121406f83dd07ee32c486f84851dc643ec123852904ce1e6c4ab8d4684b7230c15a825b20d50d861a38cc686b33f5413a405d92421d1402e43019df214ec14990c8858f36a41638d64859b004400d809706c10a6e18086aa84ff09fc49041d78e4a3aa442488751c36210c3ef8773109e068c11083830bfe075c07381db1242306c8d589171f4a1dfc02f85810146031c2aa829b019d0806384835881d33d1442488751c361c742fe80e91eaa2d5c73588a51ede031c37141fb89d60f3c219847908be11f41ee83bb0dda1ba432b840703f639945e582010946125c33084bb000604441c882cd1dd50f3e219847908fa009c330849f1746122a1ddc43309d6127c23e847904d2099c24543b181ce08741dd43998bc6013c4c54327802e292c4fc897d120e03744d5431581f63c82070c0e11ea1069624281a51a4109365f28a4e8453004c0ca4209800202420eac327049906ce78480c882cf30e449681d482430ad413240d985ba328a04cd04917b1004e23b814b01323bd411484ed1c16065c1d881670012032427581b300263eb406c872b076e048407a8027169a11a421f826f126e009207ac0f51992009c2bd82bd04de095a090cfad011e048206ccfad011e2ff47ed80d902432a0c53d9061038d036606c859d0242005c5438a99152e2dc41b3832b0ee21562090cfad01ea09bc09041b3806613ac2768009019202641d8814b1dea0e6409384a10a36136425181b3150629ec50d85a31a9106ce0d98ceb12a20d2418a890083672a644c98a9708022a52004c4a109d608a404c81971c1600240a583b11dea06cc28d808f08ee00cc3b484a31ae20ee4695846101ea41c40e388c50af622fa0d9c51b04520264705800902960ec423b84ed00661da42518d71077211844628937011e009453e8c648357086460c409981321a8c0d98476813308243b48099029613ac0d543ad82ca163c2cb86ae86e716ac33d86ae833b05cc59340dd8bfe039c1c1822110ca17c48d388d113a6210c4278081010e1dcc60d87450b7e028c14d80a7814e067406e429b86e6077482781550f510676073819c84ff0184067419d834206741d640cf8b7e028c018809102361d443aa8e4d0f22033c14d827e879b03a4756423581c217c20b6ce8b108a21b43a088430fbe213c38f837f1d7e3be40d081c30d72226406086db0c3e08d40ed81dd01ca05b21e5c4f7142e03240d3835f06e2005c505872503423a7c27980f6834f195c04781a6878b19c428c43c3922a353200ec01500390f060238f2c8153006c054433b87e20cea007c433001d0ee604783bc876f04641e540a1807202820a8cb9b02a10e2e0c18908861b158474484871d5d07461c581d086130e0c184830b0619086e10d821913090ece1b68387070a35a20a3c14700b10eae1c3834e822f098408b8072874f111c2e243018e5a0c021d2d077108e222c3e98723065a056434089db0f623e3a1abc2b307f50d1e4ef8ca281af0d1c1ab80d683b70e0c07381bc8083089c04d86c2807f01040ed803e8593285c76c89f0803f007c1644099803e02621cfc01f13b10e6e00f8e108283007c0a040b1803e02c21cac01f0a1104f600f813c8513007c14441d9803e07621c9c01f16850e2e00f8bc486d3007c36441b3803e06ca1b1c01f1c9d0d8600f8e1686bb007c70a4359803e38021abc01f184d) (ReplayFast.packedGroup 6 0x5c00d8a05021e178c08ac4e913f1043e38e89f50372023c27684e91f3e227443a8973021e11bc08a89e90c2904560f489f8821f27dc2d1808d1c0a09cc5f740ff812a2812072c007140d02560038095140d038e1ba8024812b02540128e57041a0254012897300060dec1bb8e570a1e032400b810f1d1607ac42289f50e82068427982a91cd2060c65f409582c20254070d19f01910256391820d044e2f2c45d835f09c227d44ff84c10246049c8cc89fc800f25cc50280e3012a005c0bc82210e3e04540708e8b1d364674423884510921bf441a886d1c3621d430985a3028a02fc8d480ff01ca01fc0038091144e1d440b58e5113e627f482a8ebc828b06fc1af86dc826f01fc2f840e1822a05140e9871f0bc627e44fa89f30fa200941ba81bf01c2074208ac14502d226fc03f8235185d02560718095004a05840ac409581c60564001801720ee210c1ba871f022a04dc36a810f012a07ac3058691047627d209bd077109221d4422886d0e3e184c30a86950dfa1b5a08ac01720ee212443a884510da1c7c08a86130c2a1a5489a4115802e178c27a89f881c703240718025022a281400b88eb1d1605bc42188450fbe21b409b89f506da42fc14c89f6826f1c7c35c836518e622646208ef90db618ec2cc411581c6009408a8137134223ac47389f506ca028209bc939127619d453a411586da07ac502810f857e2682071c0e3002e28141108367063e1bf487f89f70d6a3dcc2ef90a913f223ac47381c9021e11ac4fd40e3802e1c7c0c38f53000e039407180cb1eaa197c09d82211146211440b8847106a178c17c91a3050610bc21681370dfa17e43ff87f10ff604547288e55104a1d6431b8841081a02448428a8b1dfd0b865af802485bf44cc01242db9abe009216bc221043e2592167c973044208642f78a0085931594124879d0ebe1e54726824f183a3ee418a8fba81e70ebc07942c7945226dc53583a514e10afe1d289f2857b269c1b289b682bb057479c425782a207dc1f082570af60b1a12bc25720de0af467142bb802611f2157c32f14d1035e06b847a8553242c19342a785e60092150c01714e229ac4c588b9140d0a661ee805284fb13b42758831146a005c4c48a71019209960f48a4e84b309640b6425b890a0aba089c3810cee044a0c3c221030d09668958054845b03e40ee817b02120c42050c1a10e3a145c050411b86e2069a031c219042e259202fc11b00be018c258422986ee0092106c4f3031d07de73f82a7175107861b6802483b711040c741d78b8e078209fcab7083e0aec09f407785ee01dc01241d3809a1dea0e1c831004906ee1688cac834b069467c80d91b7506b6170802483530db418e413d91be04f202ac2f500aa0092069c8db06c500b606980d10059064e17d88c30049008e396908b0045063e08889aa815f0534748404d809a0dbc748404d9d2206b4466870706b6013427a8ae4809b3a440d688cd0e0e0d6c49387090682463c278818f015e07ac6d682a9004a3fd402682cf04b5063e74881ad119a1c1c1ad89270a7e089403981a91d2206b4466870706b602bc0b6818f016d05b616b82fd0049059e0f5802482b3044427a89aa826f0f943b0412d83ee044600b8111025a26c400d89b4825b04b408885e3136213ac4db412d8e4225940968111026e267476d89ba826f108c09680db12ca013c27585f518c904d61bd8024825b044427689b0825330fc4d4411192ca231c465811104421c944d085ff1a2626dc1bc84e7135e1d241e289a6822325940278ed91341038605f80e0821b1c84638888f1f4900e61b387370bc6227c6384025802e00e40128471141e00e4012846f142225d408880cb021a08641e641118bde00e2012c03909d204440128038822311dc01c801305b600a2086c03909d62872050c0a1025239c207bcd53004e24d2043ce8b108a21b43a088430fbe088439286b903863afc29d88991df20d9444b8d41018e043413e82990f6a1ecc3ba8859026a192404387d481433a2c4228741044205b4096853a810f19bc1c08e8b108a21b4423888b0fa61df44218725065a1a047b590a7045a340c30f810d010e168482b87a90f4e1dd442c87c9026e192c15082bf1d7d00e600b80f71346285c01c8a1b0222282419690a702b225d40b380811d16213c11088ef11e627c416480a103b5044600b8a1712ea03dc01c81111d16210c3b98a791e3a27c20b3c017142e25d448b89f08073285c4ba8017044223bc479872502ce0f2c01c835f19520f144f84039879628740e988bf02ce032434680f71346285c4ba801711de23cc01c84df142900e62f185db0bbe3a2c422886d0e82210c41c8819168e2ce435b90ed114e00e409480c11a82120430e887d1caa20943c887311c4612241df8bf482cf25d40db819313e103de076822703761cb40f882b301ee059c0648f091d9a28341d684f504e622fc4e2416781ee28740dd81f114262c14504816322d20d7c50b8975002e3a2c424887510861dcc427822111de23cc392832513e20b242ff89171836059c7d240f7a33e13cc07b41bb8376285450d81d302f2285c4ba80171d16212443a88430fbe1dcc47788f313e20b242ff891718361d14129912f0b0201842d084e3009e033a0ddca1b142e25d400b8e8b109221d447788f3037603244f8912f03ad)) (q (ReplayFast.packedGroup 6 0x1f7404582ff0ed20dd472184eb0bea0ad400b8003131a0ccc10185a30409020610e805e80e31c842ff911680cf13a40064045802e1c842ff838306620114521897b147628ac017c66d02b600ba022c5ff0fda33b43dc402380c6005c4958a35136a2a4c7918004801b11f40068445001a012c11f802305660224029836d050210c41ae4023893e420c7ee901705fa0e142a284df03690036011800d04e608fc15a805b0f2a1e7472a87f9008a05e421180ed103611ec2298053084609cc1ba82e51e9602cc04f8e230215011602682670101008e00680230846137c029827301da08fc68482b501e209243ce87f91036000c113919904ce395c3ca8e3306ea0b941d98066804708fc17e838706da0034113847b0ba609cc15a8092801b08fc80b8fdd001a01147a581cf009a1a5c1008258801b08fc03f827304ce008c04a863501da342415a80f104921e54211879d00e2003472a80ed047e3424117835f06ee0dd400b80c903e60f542c480630542271489e85db051a1e4421986b51bfa3e1c64c409584ce08fc17e836d047e02060408192804719741399017047e0bf40c9836d0045003611f8bd3001a300a033cd491a76375c0338d78812705e411f80f100b61e5472a80ed1a1211ec229842317a6000c19b843301863f8c6ef86951bc1020637a84a714f23f0a02fc38301ce0472002c0e70bfe0e0c38e8365000a040c3b187650ee61f7c11d81dd10da0a440ab805e800b0d9407385ff07061c7404080410f821f9c44f80050522017e44b862080831e1c0f7817b0a7500f65608195031d00de3308024803b017c82584a100be026c113819702a6412c3ed800b179603fc45d82810292050472b8643003a0aac166803901da467c064821b004a01041ee8007012a00f401b802706b20fea01bc0170bfe0e0c27081f702a2066401b87fb0eb2024c04880e700c21d143e0829f104207ba04ac09b04de3b9429a889280bf0834005c03907ba001c02f89650222005c00589b1118e232c4da85ff2346025476c403181820d94018400b800e017c01c823700160d7c346801712ca0f744d689b1136e231c46582d7018203241b789a70d721c942ff91a3122e3a2c75085df10861ab43b981130461030639280e707063d14018891701823d42005c72d002e001c4b280e700720f741c18389137a085406489b1136e231c46587250016219401889171ea20af4060c8430342031c060822d1ce1017e07f80170072017c534809b217e00943218a230656000a02fc0e500bd00c62ff80e72346245c76c8e8b0bb600c4421877312420a3c0308e3f20e60242072c339000e0f7407280e704423a2c4e98d8b0be2469c42185bf1c7e00c43b987b512421d5c80d40e58136190c001820b01c9017e00385ff008200e41ee838301d21c940868a3714be24bc5388933131619b407382211d16274c6c585f1108609e401880ab00be0d140af81dc821b001c01c80e90bfe0f7408688f911fa25e451a80e70442274c6898095234d04360d9872506ca068482581271ce103a604d864314d6072c072d0bf0049025607385ff1d161dfc48b88430aaa167c3b987df04fe306a043cc1b1e3e3b5201cc0390222010404d904b0066021c13a84a11521021e043876906be026c705821104560b348258a65000e11bc47b842309da036c0648017003613ac2ce85b30b5a02541be827d027a1c8412983fd10f20a5439b897e812b08ac3978831189a0da2043c769042200cc532842309da036c397822b06a602ec5858407077100e600d84eb07ba001c1c18471135613b423780c911ee005c528897d149e0934522804114ca026c2ff8219209600cc5238a21094605cc3368163114a00bc5168831004a18f4086827b0bbe33ec1f58316800f001c2758a07000e021c418802509da0254072801712e600e406440e5822a001a014c4e9002600a204ac00700362812003c007010e0dc45038007010e0db401280950e5a2804087822703e22c1407f801712e60b3c4fe82b313e627dc0b1867709620ed4072859d004e09bc139877f04ae17dc0c840e5940202540878087000e03fc4fb81f113fa2c144f9836f01923d1400b82cf02c619dc25883b51092386c4b9836d004a04ec4fc868d01ca03a44fd82b321ca38e42198924821f03944d040ff8b6a2c14248809b06b20d5a072c087000e0db401280950e5a280408d85b50d5e19fc001832913e5001e50080e5000e03fc33f872d00fa1aba07fc0ff14020394003810f0e5a463c1c481ff019226840128087000e046c0e28289076e0b0a08dc08513ed043e50080e5000e01f45af40ff940203948b4800681cb021c04a811b140d0256500809501fe29da050c6b9060218d46a0408793ea028408789a1044e039400d872d03e22c148b489fd13e60d7c5008017059e281c4b986b91d1a27e404380c91e1227dc0e089fb0ba61a141aa40878a2e021a072c9f50142043c0728a01002e281c4b984ed019207a408a410f934213ac8cf8bcb01920d7c500801712e6068439290f109e627e2050c0a1140e043c2758a00821f005c07f80a113ea1c9450381a702ee0ddc0cf8024814327d408780170142280435c8007043e44cc8c7802506be021474689f713f216d411b906913fa13944f984c513fd028606489f5021e005c500836511d6239c0508972821f) (ReplayFast.packedGroup 6 0x8fc16d404d808e09a40138045024e001c0008293047e0ad47c980af0ed2023c037804d00e7399420790e280df00245ea8f0f00de02ec6e78c491b9a36fc6a8842b059101be5bd8bfe808f011425180450002011c11f800904ea097c047857d00e61f6c3b482ff000e0ad47c9804d047e347c0048f0f056e1e6c3ee879d0ff201bc00b4047804a011c7f682d905623712039c72912e101be0048dcb00de0ccc0a786b30b461a543758dd080df2f546e588771b250116000823f02da009c0338045056a002405b8fd50ed2065467583fb135203d4764803e80db25ec035c18b1479019e04a8024808b0a8c000823f02da009c0224057a1ae047c00e89a8808b1da400489bf047e05b400382b5008a015c330804c80af00245ea8dcb0c7e2f42026c017001208fc7d7818b1299011600b8009047e010e4b2818b136100060228269004e010c00082e3004a0e14026858517fa00740bc896300050136004800105c6009453c8643009a0f747f6800305a637aa026c00105c600940048bfd000626441698df51bf610ea022c00105c608fc0048275008a01bc1fd82d5070e098412a88ab0721011600082e3047e002413a82d5008a433c1c28072808b0004171823f001209d4021864309320112023c0250012131c16980028087000408c82e30086009c5a68047070e2312023c0270261010e000852d20d21912000c00105ca010c1c38385001208fc02c8001004e0654172862d132202dc318906906320c6c1628213008e049484d8d670089011e1d581d90c1101160048edd19d610ec00140438dda01340f2837c807f44345ed402b82021c840b940019ae2000440280448003023c023804507ba08fc004803f033209243ce87750eae010c886864101220004134802a80030004642402b8012443411f8199007e011c124879d0eae0f74048879b10b21dd46f380010055011e11f848501b232f2022c23f008a12141d38ca3034a0b7404d8306808b023c0048195047e00fc0cc82490f3a1dd4022804717a63bf41f086a100060ef40c1800f12ca2e5c0994047847e002401f819904921e743fc8bd31dfa250400781c711022e02022c009032a0114021910d031d0116211804300120654886823f007e066412487951caa01144d482690b3a10cc0018cb7001206548868965047e00fc0cc8de918aa03e407d82490f361f7422b879d0eea1e54719838b041e042411c81bd100e21ec69d8deb1bba0f9c077830d11ae17fc71b4045a21a00240ca823f04ea26a46758b01126210cc89d845320923772021c00917b500ae6658347035d00365be828d17b100260068025000600ac02287db0012000c00680250056011416582d30946015c06f83dd189e38243758dc4805700241fb800d0056009400480030086078c35d4043894615ea015c009000600340128485004e0b4415c83dd04ce00741978047009a019c0158c951906010c4a440678dda172c1be84f52065011e0048003001a009400e832f04ce121401382d101be0f7402386a11f41011e5fd8cb90d4e3212004c00901aa003401280951ae20026006802500ce01b41338009000612942bd811900d602c4014839f031a05743f281b104e10026033800d00d6014c03384a3001a019c0358009001a019c0358097070e011c133806d013a057411e8223069a022405880bc813b0034012823f050a07da044c23d005222c2035c04700da02741e0806b0399019e006802500ce000c24f848480cf00340128095001a00940338089014a08fc01480f511e90226044827304ce0e1c0019017001a009421d82d112c6421c53c916b1c820d3c6e1409b93ae310a04ac045000502260448273003603d4033872d001a009411f80a50d5e000c0eb82b905a2396a044c00d004a08fc13990170a5a1cb483486af000643640eb82d11dd50026211800908f9019e006825b0049011616581ba805708fc5e78abe801b00340a5800d094201141338273001a0ad401583dd0ed20b8c1788efd15d500ae02284eb005600347a1890d0ed20b8c1ba81710097001c04a818e808b00ac02283f708f9011611f802b04e601141ee80ed1a12099c15a8efd07e611e4229824315f6355a022c47d005700ac238802b075201fc006842304e6099c01583dd01be000c15a8ec9000e2d7c0228017009633fc48b848c80971f6c15a803b0f361f7411f82ff18c20ccc1758de903aa1aca022c2e305e22baa015c4e9088208fc006847b01da3d0c06a82730846049c15a807f16be2f4c27980a9002e352424d8c5503e635543068c3f183a07f464c400d801a0fdc006809b001a01140c7827301be091c31a800307ba0ad413383f31dfa00aa022c00d07ba0ad42118ec904e6091c31a80df0006099c1f9801d0057379c11f8d0900fe437c65b8dd71bd234ec0228249159e060430681890055011686f85891571003600680671c8600a4006808900ce3f0429c855300962e1403f839d000613ac15a823f202e099c418872f0d2e2b4400382ff14f2005c06482430f2a1e6c71987dd0666011405980e712f502ce2ff85a3139643f2044c00d00ce02247218028813f039c0d5408980ce063c139800d09d62d7c3b48375000e022404ac08b0127005c06481070bfe178c77d897b12ee183c4c44089801a08fc139806716be13ac2fa8d09056a390c07882490f36))) (q (q (ReplayFast.packedGroup 6 0x156000909c80a31a5c012404d9cae0092025c2e9004901161738024807f0bb4012403d8496009201dc00119f100d60008d1a80570004686401380023462007c0011a2d00360008b830e023442004ccfd0003003411f8009007e000403480da801b1124004c08f001200d4202802b17b6201411f8001006a009c0c9807704d200fc01d8dc3001a11f4275801306ea006c025400d89d2108c01d8009006a1014787803f056a08fc013819904921e5472a802b001e0a140068bdc8077002401a84051e1e00fc15a823f004e066412487950f8a000403b8193005600f423e84eb0026063c01d8a7f03c6006c003809309320bfc8a38bea807708fc01a8027080a09a40048f0f007e0ad401d403d807e0ad42118035080a09a40048f0f047e009c01dc19904921e547198bd3001200ac001800117562edc2a58bd6806b00d40288447006b08fc0048275005600fc15a8001007a00d401d87950f3a39543fc804507ba0b04004845308be25047738bdd01322df2022c03d047e002413a8001089d00f6004803f056a00d401d8ceb07f601343ce87f9007a0114773403d801200ac5ed4035894208fc004802b000600fc15a8001045e01540ca8b7504821e543ce8e4d0882005c0c78035007a24741e1884b01463ee41bb83750192018c0d08399121625f40aa805e809b00240158bee806b08fc0048275035200fa016c2ef0a3100ae047802d004e0174016803f0056016415a8efd00ba00d402b802d0056016c24e804c805b015c3ed806500ba016c016842300d50196015823f000201dc016842300ae0e3429681df18ca078c122405b8056002402e81c7007e0ad42a1404d807e0ad411f8d0904921e543e2800904ea00046be8de5228e0bfc7ea402d805a00ac249402d80ae1294202802b071a14b401683a9149d00b6202852d00560e34000823f001209d4520844f1b2d00ae016842300ae1ff4026802b004e08fc00480b7005a0174000804507f6349c40983bc808b108c20e806e8057000411f8077005a005c2f1842300ae00fc0048045072e001c00e837506ee05e4064898b1ed2018c07380cb005501361ee802d0846015c00b85e3008b0aec026402d80b6017402b802d0b3a09a40138001047e01dc1af803f056a3b2401a91070f3a1d7c00387db06da3154022809100ce005c74385ff0b720a3c1898773055900b611f800904ea0174000802d00f6166c2278d271faa0b042378dbd0c860aa2016c057000e002400b805b00ba00fc11783fb120625ec01682f100a61da44d480dd147900b611f800904ea016c02e83fb12f600d401f82b5220e1e743ab801704a200b43dd87e10f821e1c02b87db1d921e5c6ac800100ee02241b6837506ee28ac07d80c90602290a02dc05d00ae025402d859d04d2009c000823f00ee0f7401f8007070a1f6c1c3836d06ea025c000823f00ee0d7c01a803f056a441c3ce875f0f2a1f147198017019217fc032804500ce0a3c6a587bb0ee6000c69187e110de018414e81f91ecd025e2e9835080b7017402d4095800e01740048ceb07ba015c01f8001047e09a401380770fb60e141c3836d012a000411f807706be0024675859d00ca019c59e8090812b174c743847b0036460a048c009047e09d46aa859d00cd022662d8c3918ae0c8c628406f8ede005a035c33b0779019e01a803f056a441c3ce875f008a0e0c3cc8e350f2a38cc72685611f723eec722824f183a1ae40d085ff1c6e1c7407d886f07461dcc3ef89211f020c3c2c38f4880cb00d401f82b5220e1e743fc85611c8e315202dc3dd0002002411f805b04e901060d0804080bb128402b40598012009c5804057807e0ad402b8059006a09043ce87750eae0824000823f0326002405b826907ba00240ca805700b2000411f8193016e076c02dc44f19d501660c1800280af015c11f80090002064c05b8269198d015e11f800100aa00fc02c842300ae0dd406d405780ae1a8402cc035007e0ad4120879d0ff20f1c65b8057847e000424f8192809b11f42758018808f0a2c187403f804a00fc2518046807f00fc012404780020d2201fc0010286000a000c001093e000401f80250942096a01fc001093e08fc000803f094205b2022c0e701d6033201fc00100ca000420282e505c60ad409582430f361f740018009032a1014296801706be0ad41b6837506ee032400380630bfe00fc17f8045003a0cb44c48a3514e2039c38e8104808b1104025403f86620ccc1b0818317d900b62ff805c800300b40228001001208fc4de918f044a467c383806700de02dc5d386451fea0c647ab8594805b01140a682b5008a06dc0038001001208fc0b68027016e016c3cd87eb0ed2463c00b819500ae0dac01f802d1faa123467583fb00d500b600082a504ba00b4023403f8012065400b80ed031e0aa401f85e316023fb2023c009047e01645394045808a0004023864500de013402280470c8a0004047808900a705e400e805281131da403e859d000e0a4c0448743012209dc3b4807d0b3a005c24685ff18361dcc4378e37058d02461438017019212342ff877f144629a44d88a6103460ec2044c76900fa16740038293047e03f45fe801d002e12344688a2314d234b41d8404d808e08fc00482751faa0944022864500021da42968ceb07f6014c22540478002011c013804d00df) (ReplayFast.packedGroup 6 0xe1400c867d00120eb4159801f004e195c02d8a42801319f433f80170012148c00640198e5a0a6a00ac1a722d20052006c0e7002e003432b801594d600642f8400d8e5a039c00b86a9226200242f889d30032467c279804f055100265358a3d13622a248cf8371011a01ba002c001001200143688007005a002a002c009000a001c0298015002d0026002807d0e5a00248c780c922d21b4400080070016039c0e2812101ee0e5c834853d109a008413a40098002001403e918f01920d9c8b48007001209b48bb90d7001900260008005231e03241b38008800b001c01186d100160004002802d804a087400b85ff1a2600f2015c007002e00040088025855e000a011c005070a0094136800104de45dc01186430056016c3fa804918da065c39e847b08ca34ac03c87db07363834138402b947a29045778a1e804b001c0738005002e00040088a69147a18f43dc85f300e2094452c866f17cd004607380108047001400b8007002b011400688d1010230fa008c13703150016002801509220004002826f070e005439a917704da0e14076852d0d5e0fec1b98baf0b4e4344008891900cd0056002826f002a14b40248bae802b0004002826f22ee09b41c3800701ee14b487290690d5e2ebc42686290cfa004400a88e316fe04fc006c0170bfe0032002c6d1000a008c0bc800a804700142da83870da203dc8348321070a0004003800b01ce008413a805d00b1008600b800100fe000c19485f1144500161c380f7064200140f88385075a0acc5828017000e0e8400f8027016e016c03f89171479007e1c380f7064207c41c283ad0a5a1aac13985b10cf2065470580d7057500161c380170e3a03b40038373003e4394357867d052e004c01585e3071e001451e88ff01ba26a2002c47d000a016c80b80f2803f001c139800500d5003651e88ff120626a416b8068800b039c00b819d0085000600687691ae200cc00380e306be070c00d84eb019200044c58a3701ce068435880cb14a211c42208433003e003c03f828100be0502000c00d0ed2038c0648017011e00cc003838306be070c00d800508e200e4237821711ee0084011807f00b2128c000859d04a6004c43c85e3008228b2011c0170e3a17fc001802d04a627ac34a86910bc609ac5164021802e26241328a34800b001c00687691ae200cc01480170bfe1da407180c906be070c0318023000a43f443c886f10e21e1c3ef886d004a25e401089a6800b018c00b89a912f6240c51586b903420012016c01710f221bc43887870ed61f7c4368e13004a25e2011c0170036262451a802303d2136c045402181ce39ba00fc0170bfe006c275898b14e2027c521400f802e006c275898b14e226dc2c58a42801b003400380170bfe167400787791309003e076800d04de009c134801f006a004c0018007002e17fc2ce83830efe29ac00786d3040e29a200fc2290e5201cc3a18064801f005c38e800d0b3a001c2ff877f1236039c137802701da10140cc82730b6a01f416f806b06be0784064861702e628c4696821b10de384c3b987df0476020c3108744801b001c1c180ed002e17fc018801d02f2007c4c282e1131200840b3800312f200341318a79130219b4007898b045201cc0258c60801f25e400e8985043e005c39285ff0059003610f80170e4a22cc009800f222201542cf869120ee00b4421898b015604d435e8e9103f6003200fc017003e0b840038031003a0874073838300063a2c4e991a70be2210c05f807f02fe07740c5819b007a032c0278225026a038c0f381851ed221344a5401f85c229a40038031003a08740bc800319fe00dc131802f026a007c535402f94f229640ad866d04da059c51880170e42087407385ff070603b40648d2d005e0f240628a6b067e08a403982a7023d00de00b8a69043a001c0768013001e015401b813509ea202a01bc037019229a434a817919fe059c00b8721129a01d40be80568063001c00b85ff006226144bd82e1131243fc2d182d7001e014c01f87f48063001c170805102f2013402980e3008e0324007803100fe01b40354051802e01144688129002e362c119808100f5011600b8a3d1362162c534403d802e3a2c42188191b1608cc0bc82a901ba0e3c5fa846b1221007e028870901c6039c00b85ff007a318400f8dad008a29cc05f80d103da0aa2017c0170e4229e40b38a59005e28c2023c04d02f2001c00b85ff04c6039c023872504423a2c4688d8b0be2469c4e98843046616fc2aa82030ee61f7c21187450b0201840438903019d021e00380170bfe1dcc3a280610fbe08cc02682990b460a841af81e1125628d40538308808f039c02680170bfe28f45348a6b05322ad487e87b901c606b40f0886f019239b451887df0436288c77c8047010d020610e808d00ed01ee07a890301b900c600b801d043601dc51e88ff12f6240c0188a4280ef005c2ff8077130a43fc4c44077802e17fc07385f1183229a203ac0170bfe0e0c4c28a6b14d233fc073869102ce04bc518406f930a34b4040406d802e32642d1818b131101ae03680168087010c00b403b8076178c05c405b80b609b467540699a260372033c89301a50096050802480cb0eec012405f828e009202ec2b5022d007e00f8024800300044f1405b8002254a02cc00100e9015e01280011fe5)) (q (ReplayFast.packedGroup 4 0x13ac00b80010ed20d7c001898b13121c74004889d10ea001c2ff90fd0c2a25ec2f1847112f90026275898b0036262431e80171cc21b7c35b85e31306136c4be400380120014275800b0006001400484710002023c019801b09d60cbc05a8012801300143b48d710052001c002800f001a0024096400d800a023c019801b0076005a004c017000a001c007871d01ce00cc00d8001065e2ed44b18b270ed605cc43c826703ea022c53c846d015900160028985002e0004003800d1312058400e897b001215344c5821b01c1002600080050012003600b80070bfe00144c28001002200344c58b93095a05da008c01d0b6a05e483484f9000500363968373000a2614000897b010a259411381f1056645a40b2805b004e007a004c9890c7a001c4c2801712f602142a6869d0be6259410d820b130205d4064400580020024003801d000a00348bb802504c6087407380170bfe0f74001803d1d42469c2f889d3065e0ca421585e10f5634ea006c005001200ac00e40058012007400280010b6a41a45c98a290652000a004c00d0012001c0738005002e000400a8003233e032410d80191782004409c826d0c8613cc13d4019800e00045348a3d065601dc511807f0c8500561508a42801b002402880068013001c0738005002e00543968007000a) (ReplayFast.packedGroup 0 0x50036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27399 : (runProg 6 (evenMask 217) (s27399,get4 s27399 0) p27399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h84 h86 h88 h92 h96 h104 h106 h108 h110
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s27399 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3645,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z743 79),(R (R (R Z5323 u22 22) u86 86) u87 87),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1885,(R (R Z6896 u44 44) u108 108),Z1885,Z1885⟩,⟨(R u63 Z2824 63),(R (R Z7811 u44 44) u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z146,Z3847,Z146,Z146⟩,⟨(R (R Z1070 u86 86) u87 87),Z5555,(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨Z2096,Z7052,Z2096,Z2096⟩,(R u127 Z3056 127)⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4274 u22 22) u86 86),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1343,(R (R Z6216 u44 44) u108 108),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7248,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3242 63)⟩,⟨⟨Z577,(R (R (R Z4793 u22 22) u72 72) u86 86),Z577,Z577⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6726 u44 44) u108 108),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2598 49),Z7602,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3686,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u15 Z767 15),(R (R Z5343 u22 22) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1923,(R (R Z6927 u44 44) u108 108),Z1923,Z1923⟩,(R u49 Z2927 49)⟩,⟨⟨(R u1 Z199 1),Z3879,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1260,Z5795,Z1260,Z1260⟩,⟨(R u110 (R u106 Z2180 106) 110),(R Z7107 u92 92),(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,(R Z3097 u44 44)⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4302 u22 22) u86 86) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1389 u92 92) u95 95),(R (R Z6431 u44 44) u108 108),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u49 Z2510 49),Z7292,(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4937 u22 22) u86 86) u87 87),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1734 u42 42),Z6755,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2658,(R Z7650 u92 92),Z2658,Z2658⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z885 u20 20) u22 22),(R (R Z5380 u22 22) u86 86),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R u110 (R u104 Z1961 104) 110),(R Z6980 u92 92),(R u110 (R u104 Z1961 104) 110),(R u110 (R u104 Z1961 104) 110)⟩,Z2983⟩,⟨⟨Z249,(R Z4014 u72 72),Z249,Z249⟩,⟨Z1294,Z5992,Z1294,Z1294⟩,⟨Z2241,Z7142,Z2241,Z2241⟩,(R u127 Z3151 127)⟩,⟨⟨(R u106 Z495 106),Z4386,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1464,(R (R Z6551 u44 44) u108 108),Z1464,Z1464⟩,⟨(R u113 Z2531 113),Z7361,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3326⟩,⟨⟨(R Z694 u46 46),Z4973,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1786,Z6816,Z1786,Z1786⟩,⟨(R u49 Z2713 49),Z7694,(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3810,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z969 u87 87),(R (R Z5408 u22 22) u86 86),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u104 Z2006 104),(R (R Z7011 u44 44) u108 108),(R u104 Z2006 104),(R u104 Z2006 104)⟩,(R u106 Z3010 106)⟩,⟨⟨Z300,Z4154,Z300,Z300⟩,⟨Z1319,Z6103,Z1319,Z1319⟩,⟨(R u110 (R u106 Z2380 106) 110),Z7217,(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,(R Z3203 u46 46)⟩,⟨⟨(R u15 Z530 15),(R Z4726 u120 120),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1506,(R (R Z6655 u44 44) u108 108),Z1506,Z1506⟩,⟨(R u49 Z2548 49),(R Z7567 u92 92),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3380⟩,⟨⟨(R u110 Z715 110),(R (R Z5084 u22 22) u86 86),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1822,(R (R Z6851 u44 44) u108 108),Z1822,Z1822⟩,⟨Z2765,Z7747,Z2765,Z2765⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3658,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z748 79),(R (R Z5327 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1894,(R Z6905 u92 92),Z1894,Z1894⟩,⟨(R (R Z2855 u87 87) u120 120),(R (R Z7848 u44 44) u108 108),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨Z154,Z3858,Z154,Z154⟩,⟨Z1141,Z5639,Z1141,Z1141⟩,⟨(R Z2107 u42 42),Z7065,(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u127 Z3063 127)⟩,⟨⟨(R u1 Z408 1),(R (R Z4278 u22 22) u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1350,(R (R Z6275 u44 44) u108 108),Z1350,Z1350⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7255,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z590 u44 44),(R (R (R Z4797 u22 22) u72 72) u86 86),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u96 (R (R Z1655 u92 92) u95 95) 96),Z6733,(R u96 (R (R Z1655 u92 92) u95 95) 96),(R u96 (R (R Z1655 u92 92) u95 95) 96)⟩,⟨(R u49 Z2610 49),(R (R Z7618 u44 44) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3701,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u79 Z791 79),(R (R Z5351 u22 22) u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1934,(R Z6959 u92 92),Z1934,Z1934⟩,(R u113 Z2943 113)⟩,⟨⟨(R u1 Z213 1),Z3884,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1273,Z5810,Z1273,Z1273⟩,⟨Z2189,(R Z7117 u92 92),Z2189,Z2189⟩,(R Z3119 u92 92)⟩,⟨⟨Z460,(R (R Z4306 u22 22) u86 86),Z460,Z460⟩,⟨Z1397,(R (R (R Z6473 u44 44) u92 92) u108 108),Z1397,Z1397⟩,⟨(R u49 Z2515 49),Z7322,(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨(R u79 Z645 79),(R (R Z4942 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u106 Z1749 106),Z6763,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2681,(R Z7659 u92 92),Z2681,Z2681⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3761,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z889 u22 22),(R (R Z5385 u22 22) u86 86),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u110 (R u104 Z1965 104) 110),(R (R Z6987 u44 44) u108 108),(R u110 (R u104 Z1965 104) 110),(R u110 (R u104 Z1965 104) 110)⟩,(R Z2989 u42 42)⟩,⟨⟨Z260,(R (R Z4058 u22 22) u86 86),Z260,Z260⟩,⟨Z1298,(R (R Z6012 u44 44) u108 108),Z1298,Z1298⟩,⟨(R Z2318 u46 46),(R (R Z7165 u44 44) u108 108),(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u106 Z500 106),Z4408,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1471,Z6568,Z1471,Z1471⟩,⟨(R u113 Z2535 113),(R Z7411 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3335⟩,⟨⟨Z702,Z5012,Z702,Z702⟩,⟨Z1791,(R (R (R Z6824 u44 44) u92 92) u108 108),Z1791,Z1791⟩,⟨(R u113 Z2732 113),Z7710,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3559⟩⟩,⟨⟨⟨Z113,Z3816,Z113,Z113⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z5413 u22 22) u86 86),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2029,Z7035,Z2029,Z2029⟩,(R u63 Z3019 63)⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4254 u22 22) u86 86) u87 87),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1323,(R (R Z6151 u44 44) u108 108),Z1323,Z1323⟩,⟨(R u110 (R u106 Z2385 106) 110),Z7225,(R u110 (R u106 Z2385 106) 110),(R u110 (R u106 Z2385 106) 110)⟩,(R u110 Z3220 110)⟩,⟨⟨(R u79 Z544 79),(R Z4738 u72 72),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1525 u22 22),(R (R Z6680 u44 44) u108 108),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2568 113),(R Z7575 u92 92),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3395⟩,⟨⟨(R u15 Z726 15),(R Z5094 u87 87),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1840 u40 40) u44 44),Z6861,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R Z2778 u22 22),(R (R Z7761 u44 44) u108 108),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3666,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z755 79),(R (R Z5332 u22 22) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1900,(R (R Z6912 u44 44) u108 108),Z1900,Z1900⟩,(R Z2881 u24 24)⟩,⟨⟨(R Z165 u20 20),Z3866,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1154 u24 24),Z5678,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2113 106),(R (R Z7077 u44 44) u108 108),(R u106 Z2113 106),(R u106 Z2113 106)⟩,Z3080⟩,⟨⟨(R u1 Z424 1),(R (R Z4283 u22 22) u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1357,Z6311,Z1357,Z1357⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R Z7267 u44 44) u108 108),(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z613 u108 108),(R Z4836 u72 72),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6740,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2624 113),Z7630,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5359 u22 22) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z1951 104),Z6968,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u113 Z2956 113)⟩,⟨⟨(R u65 Z227 65),(R Z3974 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1286,Z5828,Z1286,Z1286⟩,⟨(R Z2214 u44 44),Z7128,(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R (R Z3123 u92 92) u108 108)⟩,⟨⟨Z480,(R (R Z4310 u22 22) u86 86),Z480,Z480⟩,⟨(R (R Z1415 u20 20) u32 32),(R Z6492 u92 92),(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R u49 Z2522 49),Z7343,(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3317⟩,⟨⟨(R u79 Z658 79),(R (R Z4948 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u106 Z1758 106),(R (R Z6788 u44 44) u108 108),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u84 Z2688 84),(R (R (R Z7679 u44 44) u92 92) u108 108),(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3765,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z917,(R (R Z5389 u22 22) u86 86),Z917,Z917⟩,⟨(R u110 Z1970 110),Z6992,(R u110 Z1970 110),(R u110 Z1970 110)⟩,(R u106 Z2994 106)⟩,⟨⟨Z282,Z4088,Z282,Z282⟩,⟨Z1302,Z6028,Z1302,Z1302⟩,⟨(R u110 Z2328 110),Z7177,(R u110 Z2328 110),(R u110 Z2328 110)⟩,Z3177⟩,⟨⟨Z506,(R Z4458 u120 120),Z506,Z506⟩,⟨Z1481,Z6595,Z1481,Z1481⟩,⟨(R u113 Z2540 113),(R (R Z7439 u44 44) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3351⟩,⟨⟨(R u110 Z706 110),(R (R Z5074 u22 22) u86 86),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1809,Z6829,Z1809,Z1809⟩,⟨(R u113 Z2743 113),Z7732,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3827,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1012 84),(R (R Z5417 u22 22) u86 86),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u104 Z2067 104),(R Z7041 u92 92),(R u104 Z2067 104),(R u104 Z2067 104)⟩,(R u63 Z3031 63)⟩,⟨⟨(R u15 Z320 15),(R (R Z4258 u22 22) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1333,Z6175,Z1333,Z1333⟩,⟨(R u110 Z2390 110),(R Z7229 u92 92),(R u110 Z2390 110),(R u110 Z2390 110)⟩,Z3225⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4752 u22 22) u72 72) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u96 Z1530 96),(R (R Z6688 u44 44) u108 108),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 Z2572 113),Z7587,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3413⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5313 u22 22) u86 86) u87 87),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 Z1850 104),(R (R Z6877 u44 44) u108 108),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R (R Z2803 u86 86) u120 120),Z7768,(R (R Z2803 u86 86) u120 120),(R (R Z2803 u86 86) u120 120)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3680,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z760 15),(R (R (R Z5337 u22 22) u86 86) u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1918,Z6919,Z1918,Z1918⟩,(R (R Z2885 u24 24) u40 40)⟩,⟨⟨(R u84 Z181 84),Z3875,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1248,Z5760,Z1248,Z1248⟩,⟨(R u110 (R u106 Z2169 106) 110),Z7099,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,Z3093⟩,⟨⟨(R u65 Z440 65),(R (R Z4298 u22 22) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1381,(R (R Z6332 u44 44) u108 108),Z1381,Z1381⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z7285 u44 44) u108 108),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3264⟩,⟨⟨(R (R Z617 u92 92) u108 108),(R Z4894 u72 72),(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6749,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2635 113),(R Z7643 u92 92),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5373 u22 22) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u110 Z1955 110),(R Z6972 u92 92),(R u110 Z1955 110),(R u110 Z1955 110)⟩,Z2972⟩,⟨⟨(R u65 Z238 65),(R (R (R Z3988 u22 22) u72 72) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1290,Z5957,Z1290,Z1290⟩,⟨(R Z2236 u108 108),Z7134,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u63 Z3128 63)⟩,⟨⟨(R Z485 u42 42),(R (R Z4357 u87 87) u120 120),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1447,Z6540,Z1447,Z1447⟩,⟨(R u113 Z2527 113),Z7356,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3322⟩,⟨⟨Z676,(R Z4958 u87 87),Z676,Z676⟩,⟨Z1771,Z6809,Z1771,Z1771⟩,⟨Z2700,(R Z7686 u92 92),Z2700,Z2700⟩,Z3536⟩⟩,⟨⟨⟨Z87,Z3774,Z87,Z87⟩,⟨(R Z940 u20 20),(R (R Z5404 u22 22) u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1998 u40 40),Z6999,(R Z1998 u40 40),(R Z1998 u40 40)⟩,Z3004⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R (R Z4125 u22 22) u86 86),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1306,Z6079,Z1306,Z1306⟩,⟨(R u110 (R u106 Z2375 106) 110),Z7192,(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,Z3199⟩,⟨⟨(R u15 Z518 15),Z4608,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1496 u95 95),(R (R Z6611 u44 44) u108 108),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u49 Z2544 49),Z7451,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3359⟩,⟨⟨(R u110 Z710 110),(R (R Z5079 u22 22) u86 86),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1815,Z6840,Z1815,Z1815⟩,⟨Z2753,Z7738,Z2753,Z2753⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3831,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1037,(R Z5518 u120 120),Z1037,Z1037⟩,⟨(R (R u104 (R Z2080 u72 72) 104) u120 120),Z7047,(R (R u104 (R Z2080 u72 72) 104) u120 120),(R (R u104 (R Z2080 u72 72) 104) u120 120)⟩,(R u127 Z3045 127)⟩,⟨⟨Z354,(R (R Z4265 u22 22) u86 86),Z354,Z354⟩,⟨(R Z1337 u92 92),Z6203,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u110 Z2394 110),(R Z7236 u92 92),(R u110 Z2394 110),(R u110 Z2394 110)⟩,(R u63 Z3235 63)⟩,⟨⟨Z565,(R (R (R Z4787 u22 22) u72 72) u86 86),Z565,Z565⟩,⟨(R u96 Z1542 96),Z6718,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u113 Z2576 113),(R (R Z7592 u44 44) u108 108),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3432⟩,⟨⟨(R u15 Z737 15),(R (R (R Z5318 u22 22) u86 86) u87 87),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u104 Z1863 104),(R Z6889 u92 92),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u63 Z2808 63),(R (R Z7789 u44 44) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3647,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z744 79),(R (R (R (R Z5324 u22 22) u86 86) u87 87) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1886,Z6898,Z1886,Z1886⟩,⟨(R u63 Z2826 63),(R (R Z7834 u44 44) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z148,Z3848,Z148,Z148⟩,⟨(R (R Z1071 u86 86) u87 87),(R Z5556 u120 120),(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,⟨Z2099,Z7055,Z2099,Z2099⟩,(R u127 Z3057 127)⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4275 u22 22) u86 86),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1344,Z6223,Z1344,Z1344⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7249,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3244 63)⟩,⟨⟨Z579,(R (R (R Z4794 u22 22) u72 72) u86 86),Z579,Z579⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6729,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2606 49),Z7604,(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3688,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z785 79),(R (R Z5348 u22 22) u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1924,Z6929,Z1924,Z1924⟩,(R u49 Z2929 49)⟩,⟨⟨(R u1 Z200 1),Z3880,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1262,Z5803,Z1262,Z1262⟩,⟨(R u110 (R u106 Z2181 106) 110),(R (R (R Z7113 u44 44) u92 92) u108 108),(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,Z3099⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4303 u22 22) u86 86) u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z6455 u92 92),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u49 Z2511 49),(R (R Z7302 u44 44) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u15 Z622 15),(R (R Z4938 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1735,Z6756,Z1735,Z1735⟩,⟨Z2664,(R Z7651 u92 92),Z2664,Z2664⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3758,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z886 u20 20) u22 22),(R (R Z5381 u22 22) u86 86),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R u104 Z1962 104),(R Z6981 u92 92),(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R Z2986 u42 42)⟩,⟨⟨Z251,(R Z4034 u72 72),Z251,Z251⟩,⟨Z1295,Z6000,Z1295,Z1295⟩,⟨Z2295,Z7143,Z2295,Z2295⟩,(R u127 Z3152 127)⟩,⟨⟨Z496,Z4388,Z496,Z496⟩,⟨Z1465,(R (R Z6552 u44 44) u108 108),Z1465,Z1465⟩,⟨(R u113 Z2532 113),(R (R Z7365 u44 44) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3327⟩,⟨⟨(R Z695 u46 46),(R Z4976 u120 120),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1787,Z6817,Z1787,Z1787⟩,⟨(R u49 Z2719 49),Z7695,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3811,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z997 84) 88),(R (R (R Z5409 u22 22) u86 86) u120 120),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u104 Z2007 104),(R (R Z7028 u44 44) u108 108),(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R u106 Z3011 106)⟩,⟨⟨(R u15 Z302 15),Z4174,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1320,Z6131,Z1320,Z1320⟩,⟨(R u110 (R u106 Z2381 106) 110),Z7218,(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,(R u110 Z3211 110)⟩,⟨⟨(R u15 Z531 15),(R Z4733 u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1507,(R (R Z6656 u44 44) u108 108),Z1507,Z1507⟩,⟨(R u49 Z2549 49),(R Z7568 u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3392⟩,⟨⟨(R u110 Z716 110),(R (R (R Z5085 u22 22) u86 86) u120 120),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1828,Z6854,Z1828,Z1828⟩,⟨Z2767,(R (R Z7754 u44 44) u108 108),Z2767,Z2767⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3661,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z750 79),(R (R Z5328 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1896,Z6907,Z1896,Z1896⟩,⟨Z2860,Z7852,Z2860,Z2860⟩⟩,⟨⟨Z156,Z3860,Z156,Z156⟩,⟨Z1142,(R Z5650 u120 120),Z1142,Z1142⟩,⟨(R Z2108 u42 42),Z7066,(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3068⟩,⟨⟨(R u1 Z411 1),(R (R Z4279 u22 22) u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1351,(R (R Z6276 u44 44) u108 108),Z1351,Z1351⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7256,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3250 127)⟩,⟨⟨Z593,(R (R (R Z4798 u22 22) u72 72) u86 86),Z593,Z593⟩,⟨Z1659,Z6735,Z1659,Z1659⟩,⟨(R u113 Z2621 113),Z7620,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3703,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 (R u79 Z794 79) 96),(R (R Z5353 u22 22) u86 86),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1943,Z6960,Z1943,Z1943⟩,(R u113 Z2946 113)⟩,⟨⟨(R u65 Z221 65),Z3885,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1282,(R Z5814 u120 120),Z1282,Z1282⟩,⟨Z2203,Z7118,Z2203,Z2203⟩,(R (R Z3120 u92 92) u108 108)⟩,⟨⟨Z465,(R (R Z4307 u22 22) u86 86),Z465,Z465⟩,⟨Z1398,(R (R (R Z6475 u44 44) u92 92) u108 108),Z1398,Z1398⟩,⟨(R u49 Z2518 49),(R (R Z7327 u44 44) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u79 Z646 79),(R (R Z4943 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u106 Z1753 106),Z6769,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u84 Z2682 84),(R (R (R Z7662 u44 44) u92 92) u108 108),(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3762,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z904 84),(R (R Z5386 u22 22) u86 86),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u104 Z1966 104),Z6989,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R Z2990 u42 42)⟩,⟨⟨Z262,(R (R Z4059 u22 22) u86 86),Z262,Z262⟩,⟨Z1299,Z6019,Z1299,Z1299⟩,⟨(R Z2319 u46 46),(R (R Z7166 u44 44) u108 108),(R Z2319 u46 46),(R Z2319 u46 46)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u106 Z501 106),(R Z4412 u120 120),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1478,(R (R Z6583 u44 44) u108 108),Z1478,Z1478⟩,⟨(R u113 Z2536 113),(R (R Z7418 u44 44) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3341⟩,⟨⟨Z703,(R Z5054 u120 120),Z703,Z703⟩,⟨Z1796,(R Z6826 u92 92),Z1796,Z1796⟩,⟨(R u113 Z2733 113),(R (R Z7724 u44 44) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3817,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1006 84),(R (R Z5414 u22 22) u86 86),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u104 Z2057 104),Z7036,(R u104 Z2057 104),(R u104 Z2057 104)⟩,(R u63 Z3023 63)⟩,⟨⟨(R u15 Z314 15),(R (R (R Z4255 u22 22) u86 86) u87 87),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1324,(R (R Z6152 u44 44) u108 108),Z1324,Z1324⟩,⟨(R u110 (R u106 Z2386 106) 110),Z7226,(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,Z3221⟩,⟨⟨(R u79 Z545 79),(R Z4742 u72 72),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R Z1526 u22 22) u32 32),(R (R Z6683 u44 44) u108 108),(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨(R u113 Z2569 113),(R Z7576 u92 92),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3397⟩,⟨⟨(R u15 Z727 15),Z5111,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R Z6869 u44 44) u108 108),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R Z2800 u120 120),(R (R Z7762 u44 44) u108 108),(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3668,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u79 Z757 79) u95 95),(R (R Z5334 u22 22) u86 86),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1901,Z6914,Z1901,Z1901⟩,(R (R Z2882 u24 24) u40 40)⟩,⟨⟨(R Z166 u20 20),Z3868,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1235,Z5700,Z1235,Z1235⟩,⟨Z2135,(R Z7095 u92 92),Z2135,Z2135⟩,Z3084⟩,⟨⟨(R u1 Z426 1),(R (R Z4284 u22 22) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1361,Z6312,Z1361,Z1361⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),Z7270,(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,(R u127 Z3257 127)⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R Z4859 u72 72),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6743 u44 44) u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2632 113),(R Z7633 u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3718,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5360 u22 22) u86 86) u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u110 (R u104 Z1952 104) 110),Z6969,(R u110 (R u104 Z1952 104) 110),(R u110 (R u104 Z1952 104) 110)⟩,(R u113 Z2958 113)⟩,⟨⟨(R u65 Z232 65),(R (R (R Z3985 u22 22) u72 72) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1287,(R Z5863 u120 120),Z1287,Z1287⟩,⟨Z2229,Z7129,Z2229,Z2229⟩,Z3124⟩,⟨⟨(R Z482 u42 42),(R (R Z4311 u22 22) u86 86),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R (R Z1416 u20 20) u32 32),Z6503,(R (R Z1416 u20 20) u32 32),(R (R Z1416 u20 20) u32 32)⟩,⟨(R u49 Z2524 49),(R (R Z7348 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3318⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4949 u22 22) u86 86) u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1761,Z6791,Z1761,Z1761⟩,⟨(R u84 Z2689 84),(R (R (R Z7680 u44 44) u92 92) u108 108),(R u84 Z2689 84),(R u84 Z2689 84)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3767,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z935,(R (R Z5393 u22 22) u86 86),Z935,Z935⟩,⟨Z1977,Z6995,Z1977,Z1977⟩,(R u106 Z2997 106)⟩,⟨⟨Z291,Z4106,Z291,Z291⟩,⟨Z1303,Z6031,Z1303,Z1303⟩,⟨(R u110 Z2329 110),Z7178,(R u110 Z2329 110),(R u110 Z2329 110)⟩,Z3182⟩,⟨⟨Z512,Z4498,Z512,Z512⟩,⟨Z1482,Z6600,Z1482,Z1482⟩,⟨Z2541,Z7445,Z2541,Z2541⟩,Z3352⟩,⟨⟨(R u110 Z707 110),(R (R Z5075 u22 22) u86 86),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1812,Z6831,Z1812,Z1812⟩,⟨(R u113 Z2744 113),Z7733,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3828,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z5427 u87 87),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R (R u104 Z2077 104) u120 120),Z7042,(R (R u104 Z2077 104) u120 120),(R (R u104 Z2077 104) u120 120)⟩,(R u63 Z3035 63)⟩,⟨⟨(R u79 Z341 79),(R (R Z4259 u22 22) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1334,(R Z6187 u92 92),Z1334,Z1334⟩,⟨(R u110 (R u106 Z2391 106) 110),(R Z7230 u92 92),(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u79 Z556 79),(R (R (R (R Z4784 u22 22) u72 72) u86 86) u87 87),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1533,Z6703,Z1533,Z1533⟩,⟨(R u113 Z2573 113),Z7588,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3417⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5314 u22 22) u86 86) u87 87),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z1851 104),Z6884,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2804 u86 86),(R (R Z7771 u44 44) u108 108),(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3682,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z762 15),(R (R Z5338 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1919,(R Z6920 u92 92),Z1919,Z1919⟩,Z2912⟩,⟨⟨(R u84 Z187 84),Z3876,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1254,Z5790,Z1254,Z1254⟩,⟨(R u106 Z2170 106),(R (R Z7102 u44 44) u108 108),(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R Z3094 u44 44)⟩,⟨⟨(R u65 Z441 65),(R (R Z4299 u22 22) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1382,Z6339,Z1382,Z1382⟩,⟨(R u110 (R u104 Z2494 104) 110),(R (R Z7286 u44 44) u108 108),(R u110 (R u104 Z2494 104) 110),(R u110 (R u104 Z2494 104) 110)⟩,(R u63 Z3265 63)⟩,⟨⟨Z618,(R (R Z4905 u22 22) u86 86),Z618,Z618⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6751,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2636 113),(R Z7644 u92 92),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3735,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5376 u22 22) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1957,(R Z6974 u92 92),Z1957,Z1957⟩,Z2976⟩,⟨⟨(R u65 Z239 65),(R Z3996 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1291,Z5959,Z1291,Z1291⟩,⟨(R Z2237 u108 108),Z7135,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u63 Z3136 63)⟩,⟨⟨Z486,(R (R Z4359 u87 87) u120 120),Z486,Z486⟩,⟨Z1452,Z6547,Z1452,Z1452⟩,⟨(R u113 Z2528 113),(R (R Z7357 u44 44) u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3323⟩,⟨⟨Z682,(R Z4962 u87 87),Z682,Z682⟩,⟨Z1773,Z6810,Z1773,Z1773⟩,⟨(R u49 Z2705 49),(R Z7687 u92 92),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3538⟩⟩,⟨⟨⟨Z88,Z3793,Z88,Z88⟩,⟨(R Z941 u20 20),(R (R (R Z5405 u22 22) u86 86) u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2001 u40 40),Z7000,(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u106 Z3005 106)⟩,⟨⟨(R (R Z297 u72 72) u86 86),(R (R Z4126 u22 22) u86 86),(R (R Z297 u72 72) u86 86),(R (R Z297 u72 72) u86 86)⟩,⟨Z1307,(R (R Z6083 u44 44) u108 108),Z1307,Z1307⟩,⟨(R u110 Z2376 110),(R (R Z7197 u44 44) u108 108),(R u110 Z2376 110),(R u110 Z2376 110)⟩,(R Z3200 u46 46)⟩,⟨⟨(R u15 Z519 15),(R Z4610 u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1497 u95 95),(R (R Z6612 u44 44) u108 108),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u49 Z2545 49),Z7452,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3372⟩,⟨⟨Z711,(R (R Z5080 u22 22) u86 86),Z711,Z711⟩,⟨Z1817,(R (R Z6843 u44 44) u108 108),Z1817,Z1817⟩,⟨Z2755,Z7742,Z2755,Z2755⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3832,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1038,Z5542,Z1038,Z1038⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R Z7048 u44 44) u108 108),(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,(R u127 Z3049 127)⟩,⟨⟨Z364,(R (R Z4266 u22 22) u86 86),Z364,Z364⟩,⟨(R Z1338 u92 92),Z6204,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u110 Z2398 110),(R Z7237 u92 92),(R u110 Z2398 110),(R u110 Z2398 110)⟩,(R u63 Z3237 63)⟩,⟨⟨Z567,(R (R (R Z4789 u22 22) u72 72) u86 86),Z567,Z567⟩,⟨Z1545,(R Z6719 u92 92),Z1545,Z1545⟩,⟨(R u113 Z2577 113),Z7594,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3433⟩,⟨⟨(R u15 Z739 15),(R (R (R Z5319 u22 22) u86 86) u87 87),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1868 u108 108),Z6891,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u63 Z2811 63),(R (R Z7790 u44 44) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3649,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z746 79),(R (R (R Z5325 u22 22) u86 86) u87 87),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1892,Z6899,Z1892,Z1892⟩,⟨(R u127 Z2846 127),(R (R Z7846 u44 44) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z150,Z3849,Z150,Z150⟩,⟨(R (R Z1072 u86 86) u87 87),(R Z5581 u120 120),(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨(R Z2104 u42 42),Z7058,(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u127 Z3061 127)⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4276 u22 22) u86 86),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1345,Z6228,Z1345,Z1345⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7252 u44 44) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3247 63)⟩,⟨⟨(R Z587 u44 44),(R (R (R Z4795 u22 22) u72 72) u86 86),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u96 (R u88 Z1646 88) 96),Z6730,(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u49 Z2607 49),(R (R Z7607 u44 44) u108 108),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3697,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 (R u79 Z787 79) 96),(R (R (R Z5349 u22 22) u86 86) u120 120),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1930,Z6930,Z1930,Z1930⟩,(R u49 Z2932 49)⟩,⟨⟨(R u1 Z201 1),Z3881,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1264,Z5807,Z1264,Z1264⟩,⟨(R u106 Z2182 106),(R Z7115 u92 92),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3108⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4304 u22 22) u86 86) u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z6456 u92 92),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u49 Z2513 49),(R Z7320 u92 92),(R u49 Z2513 49),(R u49 Z2513 49)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u15 Z630 15),(R (R Z4939 u22 22) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1736 u42 42),(R (R Z6759 u44 44) u108 108),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2670 u20 20),(R (R (R Z7655 u44 44) u92 92) u108 108),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3759,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z5382 u22 22) u86 86),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u104 Z1963 104),Z6982,(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z2987⟩,⟨⟨Z256,(R Z4042 u72 72),Z256,Z256⟩,⟨Z1296,Z6007,Z1296,Z1296⟩,⟨Z2312,Z7150,Z2312,Z2312⟩,(R u127 Z3153 127)⟩,⟨⟨(R u106 Z498 106),Z4400,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1467,Z6559,Z1467,Z1467⟩,⟨(R u113 Z2533 113),(R (R Z7389 u44 44) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3328⟩,⟨⟨(R Z696 u46 46),(R Z4988 u120 120),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1788,(R Z6819 u92 92),Z1788,Z1788⟩,⟨(R u113 Z2727 113),Z7696,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3813,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z999 84),(R (R Z5410 u22 22) u86 86),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u104 Z2009 104),(R (R Z7029 u44 44) u108 108),(R u104 Z2009 104),(R u104 Z2009 104)⟩,Z3013⟩,⟨⟨(R u15 Z305 15),(R Z4178 u120 120),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1321,Z6132,Z1321,Z1321⟩,⟨(R u110 Z2383 110),Z7219,(R u110 Z2383 110),(R u110 Z2383 110)⟩,Z3212⟩,⟨⟨(R u79 Z539 79),(R (R (R Z4735 u22 22) u72 72) u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1510,Z6663,Z1510,Z1510⟩,⟨(R u49 Z2550 49),(R Z7569 u92 92),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3393⟩,⟨⟨(R u110 Z717 110),(R (R Z5086 u22 22) u86 86),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1834,(R (R Z6858 u44 44) u108 108),Z1834,Z1834⟩,⟨Z2774,Z7757,Z2774,Z2774⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3663,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z751 79),(R (R Z5330 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1897,Z6908,Z1897,Z1897⟩,Z2870⟩,⟨⟨Z159,Z3861,Z159,Z159⟩,⟨Z1148,Z5663,Z1148,Z1148⟩,⟨(R u106 Z2110 106),Z7072,(R u106 Z2110 106),(R u106 Z2110 106)⟩,Z3071⟩,⟨⟨(R u1 Z414 1),(R (R Z4280 u22 22) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1355,Z6288,Z1355,Z1355⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7260 u44 44) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3251 127)⟩,⟨⟨Z602,(R Z4813 u72 72),Z602,Z602⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6738,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2622 113),(R (R Z7624 u44 44) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3704,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z811,(R (R Z5354 u22 22) u86 86),Z811,Z811⟩,⟨(R (R Z1948 u40 40) u46 46),Z6961,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,(R u113 Z2947 113)⟩,⟨⟨(R u65 Z225 65),Z3886,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1283,(R Z5815 u120 120),Z1283,Z1283⟩,⟨Z2204,(R (R Z7123 u44 44) u108 108),Z2204,Z2204⟩,(R (R Z3121 u92 92) u108 108)⟩,⟨⟨Z470,(R (R Z4308 u22 22) u86 86),Z470,Z470⟩,⟨Z1404,(R (R (R Z6476 u44 44) u92 92) u108 108),Z1404,Z1404⟩,⟨(R u49 Z2520 49),(R Z7333 u92 92),(R u49 Z2520 49),(R u49 Z2520 49)⟩,(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨(R u79 Z647 79),(R (R Z4946 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u106 Z1755 106),(R (R Z6774 u44 44) u108 108),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u84 Z2683 84),(R Z7665 u92 92),(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z905 84),(R (R (R Z5387 u22 22) u86 86) u120 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u110 Z1968 110),Z6990,(R u110 Z1968 110),(R u110 Z1968 110)⟩,(R Z2991 u42 42)⟩,⟨⟨(R Z270 u22 22),(R (R Z4060 u22 22) u86 86),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1300,Z6023,Z1300,Z1300⟩,⟨(R u110 Z2326 110),Z7170,(R u110 Z2326 110),(R u110 Z2326 110)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u106 Z504 106),Z4420,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1479,(R (R Z6584 u44 44) u108 108),Z1479,Z1479⟩,⟨(R u113 Z2537 113),(R (R (R Z7429 u44 44) u92 92) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3342⟩,⟨⟨(R u110 Z704 110),(R Z5055 u120 120),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1798,(R Z6827 u92 92),Z1798,Z1798⟩,⟨(R u113 Z2738 113),(R (R Z7725 u44 44) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3823,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R u84 Z1008 84) 88),(R (R (R Z5415 u22 22) u86 86) u120 120),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R u104 Z2058 104),Z7038,(R u104 Z2058 104),(R u104 Z2058 104)⟩,(R u63 Z3024 63)⟩,⟨⟨(R u15 Z317 15),(R (R (R Z4256 u22 22) u86 86) u87 87),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1331,Z6159,Z1331,Z1331⟩,⟨(R u110 (R u106 Z2387 106) 110),(R Z7227 u92 92),(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,(R u110 Z3222 110)⟩,⟨⟨(R u79 Z550 79),(R (R Z4748 u72 72) u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u96 Z1527 96),(R (R Z6684 u44 44) u108 108),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u113 Z2570 113),(R Z7577 u92 92),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3399⟩,⟨⟨(R u15 Z728 15),Z5148,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 Z1845 104),(R (R Z6875 u44 44) u108 108),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z2801 u86 86) u120 120),Z7766,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z758,(R (R Z5335 u22 22) u86 86),Z758,Z758⟩,⟨Z1911,Z6915,Z1911,Z1911⟩,(R (R Z2883 u24 24) u40 40)⟩,⟨⟨(R Z167 u20 20),Z3873,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1236,Z5756,Z1236,Z1236⟩,⟨(R u110 (R u106 Z2167 106) 110),Z7097,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,Z3086⟩,⟨⟨(R u65 Z434 65),(R (R Z4290 u22 22) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1364,Z6319,Z1364,Z1364⟩,⟨(R (R Z2477 u44 44) u46 46),(R (R Z7278 u44 44) u108 108),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,(R u127 Z3258 127)⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R Z4874 u72 72),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6745,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2633 113),(R (R (R Z7638 u44 44) u92 92) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3719,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5361 u22 22) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z1953 104),Z6970,(R u104 Z1953 104),(R u104 Z1953 104)⟩,Z2965⟩,⟨⟨(R u65 Z233 65),(R (R (R Z3986 u22 22) u72 72) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1288,(R Z5870 u120 120),Z1288,Z1288⟩,⟨Z2230,Z7131,Z2230,Z2230⟩,(R u63 Z3125 63)⟩,⟨⟨(R Z483 u42 42),(R (R Z4312 u22 22) u86 86),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R Z1418 u20 20),(R (R Z6515 u44 44) u108 108),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u113 Z2525 113),Z7353,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3319⟩,⟨⟨Z669,(R (R Z4950 u22 22) u86 86),Z669,Z669⟩,⟨Z1765,(R Z6806 u92 92),Z1765,Z1765⟩,⟨(R u84 Z2693 84),(R (R (R Z7681 u44 44) u92 92) u108 108),(R u84 Z2693 84),(R u84 Z2693 84)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3769,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z936,(R (R (R Z5394 u22 22) u86 86) u120 120),Z936,Z936⟩,⟨Z1989,(R (R Z6996 u44 44) u108 108),Z1989,Z1989⟩,(R u106 Z3001 106)⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R Z4109 u120 120),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1304,Z6063,Z1304,Z1304⟩,⟨(R u110 Z2330 110),(R (R Z7183 u44 44) u108 108),(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3195⟩,⟨⟨(R u15 Z513 15),Z4600,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1494 u95 95),Z6607,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u49 Z2542 49),(R (R Z7448 u44 44) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3353⟩,⟨⟨Z708,(R (R Z5076 u22 22) u86 86),Z708,Z708⟩,⟨Z1813,(R (R Z6834 u44 44) u108 108),Z1813,Z1813⟩,⟨(R u113 Z2745 113),Z7735,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3829,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u84 Z1020 84) u92 92),(R (R Z5451 u87 87) u120 120),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u104 (R Z2078 u72 72) 104),Z7043,(R u104 (R Z2078 u72 72) 104),(R u104 (R Z2078 u72 72) 104)⟩,(R u63 Z3036 63)⟩,⟨⟨(R u79 Z344 79),(R (R Z4260 u22 22) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1335 u92 92),Z6191,(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨(R u110 (R u106 Z2392 106) 110),(R (R (R Z7233 u44 44) u92 92) u108 108),(R u110 (R u106 Z2392 106) 110),(R u110 (R u106 Z2392 106) 110)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4785 u22 22) u72 72) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u96 Z1538 96),Z6713,(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u113 Z2574 113),Z7589,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3418⟩,⟨⟨(R u15 Z734 15),(R (R (R Z5315 u22 22) u86 86) u87 87),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u104 Z1856 104),Z6885,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R (R Z2805 u86 86) u120 120),(R (R Z7782 u44 44) u108 108),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3683,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z763 15),(R (R Z5339 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1920,Z6921,Z1920,Z1920⟩,(R u49 Z2920 49)⟩,⟨⟨(R Z189 u72 72),Z3877,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1257,Z5791,Z1257,Z1257⟩,⟨(R u106 Z2172 106),Z7104,(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R Z3095 u44 44)⟩,⟨⟨(R u65 Z446 65),(R (R Z4300 u22 22) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1387,Z6412,Z1387,Z1387⟩,⟨(R u110 (R u104 Z2495 104) 110),Z7290,(R u110 (R u104 Z2495 104) 110),(R u110 (R u104 Z2495 104) 110)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z619 15),Z4917,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1712,(R Z6752 u92 92),Z1712,Z1712⟩,⟨Z2647,(R (R (R Z7647 u44 44) u92 92) u108 108),Z2647,Z2647⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3738,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5378 u22 22) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u110 Z1958 110),(R (R (R Z6977 u44 44) u92 92) u108 108),(R u110 Z1958 110),(R u110 Z1958 110)⟩,Z2978⟩,⟨⟨Z244,(R Z3998 u72 72),Z244,Z244⟩,⟨Z1292,Z5960,Z1292,Z1292⟩,⟨(R Z2238 u108 108),Z7136,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u63 Z3137 63)⟩,⟨⟨Z488,Z4376,Z488,Z488⟩,⟨Z1455,Z6548,Z1455,Z1455⟩,⟨(R u113 Z2529 113),Z7359,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3324⟩,⟨⟨Z688,Z4969,Z688,Z688⟩,⟨Z1783,(R (R Z6813 u44 44) u108 108),Z1783,Z1783⟩,⟨(R u49 Z2706 49),Z7689,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3794,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z951 84),(R (R Z5406 u22 22) u86 86),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z2002 u40 40),(R (R Z7004 u44 44) u108 108),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u106 Z3007 106)⟩,⟨⟨(R Z298 u86 86),(R (R Z4127 u22 22) u86 86),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1308,(R (R Z6084 u44 44) u108 108),Z1308,Z1308⟩,⟨(R u110 Z2378 110),(R Z7215 u92 92),(R u110 Z2378 110),(R u110 Z2378 110)⟩,(R Z3201 u46 46)⟩,⟨⟨(R u15 Z524 15),Z4618,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1499 u95 95),Z6619,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2546 49),(R (R Z7456 u44 44) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3375⟩,⟨⟨(R u110 Z712 110),(R (R Z5082 u22 22) u86 86),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1818,Z6846,Z1818,Z1818⟩,⟨Z2761,(R (R Z7743 u44 44) u108 108),Z2761,Z2761⟩,Z3585⟩⟩,⟨⟨⟨Z139,Z3842,Z139,Z139⟩,⟨(R Z1046 u22 22),(R Z5548 u120 120),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R u104 (R Z2082 u72 72) 104) u120 120),Z7050,(R (R u104 (R Z2082 u72 72) 104) u120 120),(R (R u104 (R Z2082 u72 72) 104) u120 120)⟩,(R u127 Z3050 127)⟩,⟨⟨(R Z375 u40 40),(R (R Z4267 u22 22) u86 86),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1340 u92 92),Z6211,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2401,(R (R Z7243 u44 44) u108 108),Z2401,Z2401⟩,(R u63 Z3238 63)⟩,⟨⟨Z568,(R (R (R Z4790 u22 22) u72 72) u86 86),Z568,Z568⟩,⟨(R Z1551 u86 86),Z6721,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2593,Z7595,Z2593,Z2593⟩,Z3434⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5321 u22 22) u86 86) u87 87),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1871,Z6892,Z1871,Z1871⟩,⟨(R u63 Z2814 63),(R (R Z7809 u44 44) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3654,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z747 79),(R (R (R Z5326 u22 22) u86 86) u87 87),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1893,Z6904,Z1893,Z1893⟩,⟨(R u127 Z2849 127),(R (R Z7847 u44 44) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z152,Z3854,Z152,Z152⟩,⟨(R Z1074 u86 86),Z5608,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2105 u42 42),(R (R Z7063 u44 44) u108 108),(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u127 Z3062 127)⟩,⟨⟨Z406,(R (R Z4277 u22 22) u86 86),Z406,Z406⟩,⟨Z1349,Z6256,Z1349,Z1349⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7254,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3248 127)⟩,⟨⟨(R Z588 u44 44),(R (R (R (R Z4796 u22 22) u72 72) u86 86) u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u96 (R u88 Z1647 88) 96),Z6731,(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u49 Z2609 49),Z7611,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3699,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 (R u79 Z790 79) 96),(R (R Z5350 u22 22) u86 86),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1931,Z6931,Z1931,Z1931⟩,(R u113 Z2940 113)⟩,⟨⟨(R u1 Z211 1),Z3882,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1268,Z5809,Z1268,Z1268⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z7116 u92 92),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,(R Z3118 u108 108)⟩,⟨⟨Z459,(R (R Z4305 u22 22) u86 86),Z459,Z459⟩,⟨(R Z1393 u95 95),(R Z6464 u92 92),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u49 Z2514 49),Z7321,(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u15 Z634 15),(R (R Z4940 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1737 u42 42),Z6762,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2671 u20 20),(R Z7657 u92 92),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3760,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z888 u20 20),(R (R Z5384 u22 22) u86 86),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u110 (R u104 Z1964 104) 110),Z6984,(R u110 (R u104 Z1964 104) 110),(R u110 (R u104 Z1964 104) 110)⟩,(R Z2988 u42 42)⟩,⟨⟨Z258,(R (R Z4057 u22 22) u86 86),Z258,Z258⟩,⟨Z1297,(R (R Z6011 u44 44) u108 108),Z1297,Z1297⟩,⟨Z2313,(R (R Z7164 u44 44) u108 108),Z2313,Z2313⟩,(R u127 Z3154 127)⟩,⟨⟨Z499,Z4404,Z499,Z499⟩,⟨Z1470,Z6564,Z1470,Z1470⟩,⟨(R u113 Z2534 113),(R (R Z7391 u44 44) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3331⟩,⟨⟨(R Z697 u46 46),(R Z4999 u120 120),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1789,(R Z6820 u92 92),Z1789,Z1789⟩,⟨(R u113 Z2731 113),(R (R Z7700 u44 44) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3814,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R (R Z5412 u22 22) u86 86) u120 120),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u104 Z2010 104),(R (R Z7030 u44 44) u108 108),(R u104 Z2010 104),(R u104 Z2010 104)⟩,Z3018⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4253 u22 22) u86 86) u87 87),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1322,Z6139,Z1322,Z1322⟩,⟨(R u110 Z2384 110),(R (R Z7222 u44 44) u108 108),(R u110 Z2384 110),(R u110 Z2384 110)⟩,Z3218⟩,⟨⟨(R u79 Z543 79),(R Z4737 u72 72),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1519,(R (R Z6679 u44 44) u108 108),Z1519,Z1519⟩,⟨(R u49 Z2551 49),(R (R (R Z7573 u44 44) u92 92) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3394⟩,⟨⟨Z718,(R (R Z5087 u22 22) u86 86),Z718,Z718⟩,⟨(R (R Z1839 u40 40) u44 44),Z6860,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R Z2776 u22 22),(R (R Z7760 u44 44) u108 108),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3665,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z753 79),(R (R Z5331 u22 22) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1899,Z6909,Z1899,Z1899⟩,(R Z2880 u40 40)⟩,⟨⟨(R Z164 u20 20),Z3863,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1153 u24 24),Z5675,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2112 106),Z7073,(R u106 Z2112 106),(R u106 Z2112 106)⟩,Z3075⟩,⟨⟨(R u1 Z415 1),(R (R Z4282 u22 22) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1356,Z6292,Z1356,Z1356⟩,⟨Z2454,Z7264,Z2454,Z2454⟩,(R u127 Z3253 127)⟩,⟨⟨(R Z612 u92 92),(R Z4822 u72 72),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6739,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2623 113),(R (R Z7626 u44 44) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3464⟩⟩,⟨⟨⟨Z35,Z3706,Z35,Z35⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5358 u22 22) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1950 u40 40) u46 46),(R (R Z6966 u44 44) u108 108),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,(R u113 Z2953 113)⟩,⟨⟨(R u65 Z226 65),(R (R Z3911 u22 22) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1285,Z5816,Z1285,Z1285⟩,⟨(R Z2212 u44 44),Z7127,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R (R Z3122 u92 92) u108 108)⟩,⟨⟨Z471,(R (R Z4309 u22 22) u86 86),Z471,Z471⟩,⟨Z1410,(R Z6488 u92 92),Z1410,Z1410⟩,⟨(R u49 Z2521 49),(R (R (R Z7338 u44 44) u92 92) u108 108),(R u49 Z2521 49),(R u49 Z2521 49)⟩,(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨(R u79 Z656 79),(R (R Z4947 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u106 Z1756 106),Z6785,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2687,(R (R (R Z7673 u44 44) u92 92) u108 108),Z2687,Z2687⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3764,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z915 u86 86),(R (R Z5388 u22 22) u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1969,Z6991,Z1969,Z1969⟩,Z2992⟩,⟨⟨(R Z272 u22 22),Z4086,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1301,Z6024,Z1301,Z1301⟩,⟨(R u110 Z2327 110),(R Z7176 u92 92),(R u110 Z2327 110),(R u110 Z2327 110)⟩,Z3175⟩,⟨⟨(R u106 Z505 106),Z4454,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1480,Z6591,Z1480,Z1480⟩,⟨(R u113 Z2538 113),(R Z7433 u92 92),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3345⟩,⟨⟨Z705,(R (R (R Z5073 u22 22) u86 86) u87 87),Z705,Z705⟩,⟨Z1799,(R Z6828 u92 92),Z1799,Z1799⟩,⟨(R u113 Z2739 113),(R (R Z7726 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3826,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R u84 Z1009 84) 88),(R (R (R Z5416 u22 22) u86 86) u120 120),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R u104 Z2061 104),Z7040,(R u104 Z2061 104),(R u104 Z2061 104)⟩,(R u63 Z3025 63)⟩,⟨⟨(R u15 Z318 15),(R (R Z4257 u22 22) u86 86),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1332,Z6168,Z1332,Z1332⟩,⟨(R u110 Z2388 110),(R Z7228 u92 92),(R u110 Z2388 110),(R u110 Z2388 110)⟩,(R u110 Z3223 110)⟩,⟨⟨(R u79 Z551 79),(R Z4749 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u96 Z1529 96),(R (R Z6687 u44 44) u108 108),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u113 Z2571 113),(R (R Z7583 u44 44) u108 108),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3412⟩,⟨⟨(R u15 Z730 15),Z5163,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1848,(R (R Z6876 u44 44) u108 108),Z1848,Z1848⟩,⟨(R (R Z2802 u86 86) u120 120),Z7767,(R (R Z2802 u86 86) u120 120),(R (R Z2802 u86 86) u120 120)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3672,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z759 15),(R (R Z5336 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1913,Z6916,Z1913,Z1913⟩,(R (R Z2884 u24 24) u40 40)⟩,⟨⟨(R u84 Z175 84),Z3874,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1247,Z5759,Z1247,Z1247⟩,⟨(R u110 (R u106 Z2168 106) 110),Z7098,(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,(R Z3092 u44 44)⟩,⟨⟨(R u65 Z437 65),(R (R Z4294 u22 22) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1366,(R (R Z6331 u44 44) u108 108),Z1366,Z1366⟩,⟨(R (R Z2478 u40 40) u46 46),(R (R Z7284 u44 44) u108 108),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R Z4875 u72 72),(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6746,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2634 113),(R Z7642 u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3721,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z5362 u22 22) u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 Z1954 104),(R Z6971 u92 92),(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z2966⟩,⟨⟨(R u65 Z237 65),(R (R (R Z3987 u22 22) u72 72) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1289,Z5950,Z1289,Z1289⟩,⟨Z2235,(R (R Z7132 u44 44) u108 108),Z2235,Z2235⟩,(R u63 Z3127 63)⟩,⟨⟨(R Z484 u42 42),(R Z4316 u87 87),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R (R Z1420 u20 20) u32 32),Z6536,(R (R Z1420 u20 20) u32 32),(R (R Z1420 u20 20) u32 32)⟩,⟨(R u113 Z2526 113),Z7354,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3320⟩,⟨⟨Z671,(R (R Z4951 u22 22) u86 86),Z671,Z671⟩,⟨Z1770,Z6808,Z1770,Z1770⟩,⟨(R Z2694 u120 120),(R Z7685 u92 92),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3773,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z938 u20 20),(R (R Z5395 u22 22) u86 86),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1990,Z6998,Z1990,Z1990⟩,(R u106 Z3003 106)⟩,⟨⟨(R Z295 u72 72),(R Z4110 u120 120),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1305,Z6071,Z1305,Z1305⟩,⟨Z2347,(R Z7190 u92 92),Z2347,Z2347⟩,(R Z3198 u46 46)⟩,⟨⟨(R u15 Z517 15),Z4602,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1495 u95 95),Z6608,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u49 Z2543 49),Z7450,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3357⟩,⟨⟨Z709,(R (R Z5078 u22 22) u86 86),Z709,Z709⟩,⟨Z1814,Z6839,Z1814,Z1814⟩,⟨Z2750,(R (R Z7736 u44 44) u108 108),Z2750,Z2750⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3830,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1023,(R Z5504 u87 87),Z1023,Z1023⟩,⟨(R (R u104 (R Z2079 u72 72) 104) u120 120),Z7044,(R (R u104 (R Z2079 u72 72) 104) u120 120),(R (R u104 (R Z2079 u72 72) 104) u120 120)⟩,(R u63 Z3037 63)⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4262 u22 22) u86 86),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R Z1336 u92 92),Z6196,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u110 (R u106 Z2393 106) 110),(R Z7235 u92 92),(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,(R u63 Z3234 63)⟩,⟨⟨Z562,(R (R (R Z4786 u22 22) u72 72) u86 86),Z562,Z562⟩,⟨(R u96 Z1539 96),Z6714,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u113 Z2575 113),Z7591,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3420⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5317 u22 22) u86 86) u87 87),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 Z1857 104),Z6888,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2806,(R (R Z7788 u44 44) u108 108),Z2806,Z2806⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3684,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u15 Z765 15),(R (R Z5342 u22 22) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1922,Z6922,Z1922,Z1922⟩,(R u49 Z2921 49)⟩,⟨⟨Z194,Z3878,Z194,Z194⟩,⟨Z1259,Z5794,Z1259,Z1259⟩,⟨(R u110 (R u106 Z2179 106) 110),Z7105,(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,(R Z3096 u44 44)⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4301 u22 22) u86 86) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1388 u92 92) u95 95),Z6419,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R u49 Z2509 49),Z7291,(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u15 Z620 15),(R Z4918 u120 120),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1733 u42 42),Z6754,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2652,(R Z7649 u92 92),Z2652,Z2652⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3739,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z864,(R (R (R Z5379 u22 22) u86 86) u120 120),Z864,Z864⟩,⟨(R u110 Z1959 110),(R Z6979 u92 92),(R u110 Z1959 110),(R u110 Z1959 110)⟩,Z2980⟩,⟨⟨Z247,(R Z4002 u72 72),Z247,Z247⟩,⟨Z1293,Z5980,Z1293,Z1293⟩,⟨(R Z2240 u108 108),(R (R Z7140 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u106 Z489 106),Z4384,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1456,(R (R Z6549 u44 44) u108 108),Z1456,Z1456⟩,⟨(R u113 Z2530 113),Z7360,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3325⟩,⟨⟨(R Z693 u46 46),Z4971,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1785,Z6815,Z1785,Z1785⟩,⟨(R u49 Z2707 49),(R (R Z7692 u44 44) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3799,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z952 84),(R (R Z5407 u22 22) u86 86),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 Z2004 104),Z7008,(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u106 Z3008 106)⟩,⟨⟨(R (R Z299 u72 72) u86 86),Z4136,(R (R Z299 u72 72) u86 86),(R (R Z299 u72 72) u86 86)⟩,⟨Z1311,Z6095,Z1311,Z1311⟩,⟨(R u110 (R u106 Z2379 106) 110),Z7216,(R u110 (R u106 Z2379 106) 110),(R u110 (R u106 Z2379 106) 110)⟩,(R Z3202 u46 46)⟩,⟨⟨(R u15 Z525 15),Z4620,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1500,Z6628,Z1500,Z1500⟩,⟨(R u49 Z2547 49),(R (R Z7482 u44 44) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3378⟩,⟨⟨Z714,(R (R Z5083 u22 22) u86 86),Z714,Z714⟩,⟨Z1821,Z6848,Z1821,Z1821⟩,⟨Z2764,Z7745,Z2764,Z2764⟩,Z3589⟩⟩,⟨⟨⟨Z141,Z3843,Z141,Z141⟩,⟨(R Z1048 u22 22),Z5550,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2083,Z7051,Z2083,Z2083⟩,(R u127 Z3051 127)⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4273 u22 22) u86 86),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1341,(R (R Z6215 u44 44) u108 108),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7247,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3241 63)⟩,⟨⟨Z573,(R (R (R Z4791 u22 22) u72 72) u86 86),Z573,Z573⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6723,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2597 49),(R (R Z7600 u44 44) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3437⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5322 u22 22) u86 86) u87 87),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1873,Z6893,Z1873,Z1873⟩,⟨(R u63 Z2815 63),(R (R Z7810 u44 44) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3644⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27399 ok27399)
