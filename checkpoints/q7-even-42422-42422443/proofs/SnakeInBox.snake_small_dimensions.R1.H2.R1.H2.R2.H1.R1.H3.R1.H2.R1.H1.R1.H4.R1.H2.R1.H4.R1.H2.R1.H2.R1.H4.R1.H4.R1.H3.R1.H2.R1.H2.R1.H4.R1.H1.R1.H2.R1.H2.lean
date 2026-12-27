import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s28517 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 963864889196724268) (lf 90119) (lf 90119)) (node (lf 102816082665643) (lf 6862945485923151052828) (lf 102816082665643) (lf 102816082665643)) (node (lf 123709890977949) (lf 9298167939321234718810) (lf 123709890977949) (lf 123709890977949)) (lf 3457297)) (node (node (lf 13624254603) (lf 981890282822516800) (lf 13624254603) (lf 13624254603)) (node (lf 2039961) (lf 9150359772062875484200) (lf 2039961) (lf 2039961)) (node (lf 1621361843598311464) (lf 127558113624156) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3178821)) (node (node (lf 151738242007064) (lf 7084234350616960499728) (lf 151738242007064) (lf 151738242007064)) (node (lf 13356277897) (lf 7822284272944942678060) (lf 13356277897) (lf 13356277897)) (lf 16040911023) (lf 3309941)) (node (node (lf 1237135) (lf 8265105194513416765456) (lf 1237135) (lf 1237135)) (node (lf 133605361377491) (lf 8043735279319965663286) (lf 133605361377491) (lf 133605361377491)) (lf 8658067565) (lf 878296495538143256))) (node (node (node (lf 7158066364012550996100) (lf 954858789453594670) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351139264859291660) (lf 7895981168451274506268) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 1843297) (lf 120955406614536) (lf 1843297) (lf 1843297)) (lf 3522845)) (node (node (lf 11610988683) (lf 981897979403911246) (lf 11610988683) (lf 11610988683)) (node (lf 1532061) (lf 9150422822457658785832) (lf 1532061) (lf 1532061)) (lf 16040960235) (lf 3178833)) (node (node (lf 1253401) (lf 8855139796094808195088) (lf 1253401) (lf 1253401)) (node (lf 15772377291) (lf 9150539918246993887276) (lf 15772377291) (lf 15772377291)) (lf 140753663541480) (lf 3383707)) (node (node (lf 10805780625) (lf 6346436649659320827928) (lf 10805780625) (lf 10805780625)) (node (lf 696389) (lf 9150512907644345892928) (lf 696389) (lf 696389)) (lf 2105595) (lf 1135014318682636312))) (node (node (node (lf 13355835527) (lf 927841589735833654) (lf 13355835527) (lf 13355835527)) (node (lf 131403384971407) (lf 7600923335263932383260) (lf 131403384971407) (lf 131403384971407)) (node (lf 1892547) (lf 1359910) (lf 1892547) (lf 1892547)) (lf 3244331)) (node (node (lf 5301985295) (lf 1008922877850550356) (lf 5301985295) (lf 5301985295)) (node (lf 21475885121) (lf 8043735271623384268840) (lf 21475885121) (lf 21475885121)) (lf 1639378441399517228) (lf 3539291)) (node (node (lf 14698127515) (lf 7822194185559232315408) (lf 14698127515) (lf 14698127515)) (node (lf 129755929673868) (lf 7822284274044454305838) (lf 129755929673868) (lf 129755929673868)) (lf 16712130803) (lf 138549404860483)) (node (node (lf 56628540153895) (lf 7822203197156533583896) (lf 56628540153895) (lf 56628540153895)) (node (lf 135254360244374) (lf 8855446067257749012544) (lf 135254360244374) (lf 135254360244374)) (lf 8657969217) (lf 963877533110681628))) (node (node (node (lf 10268778629) (lf 954870335869190202) (lf 10268778629) (lf 10268778629)) (node (lf 135252212498582) (lf 8265123215508996046876) (lf 135252212498582) (lf 135252212498582)) (node (lf 7986798631) (lf 111063828348996) (lf 7986798631) (lf 7986798631)) (lf 3359031)) (node (node (lf 79724190736521) (lf 1135026963804553306) (lf 79724190736521) (lf 79724190736521)) (node (lf 178126521409602) (lf 9150666016837537234984) (lf 178126521409602) (lf 178126521409602)) (lf 7584211047) (lf 3309929)) (node (node (lf 121506840682637) (lf 7600923328666862616592) (lf 121506840682637) (lf 121506840682637)) (node (lf 1071970524325265550) (lf 8043744282121173909550) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 8389615723) (lf 954842291477438480)) (node (node (lf 7046766631) (lf 9298023787849274884120) (lf 7046766631) (lf 7046766631)) (node (lf 1126020867820175514) (lf 8265105231896812109908) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3227907) (lf 963862690173468712)))) (node (node (node (node (lf 1204357) (lf 1080958479508570156) (lf 1204357) (lf 1204357)) (node (lf 102816082649227) (lf 7895963154052764991516) (lf 102816082649227) (lf 102816082649227)) (node (lf 16980353243) (lf 9298276037806919712880) (lf 16980353243) (lf 16980353243)) (lf 3293461)) (node (node (lf 13624369291) (lf 1080969474624847936) (lf 13624369291) (lf 13624369291)) (node (lf 1531963) (lf 7895990182247599030312) (lf 1531963) (lf 1531963)) (node (lf 16712016101) (lf 111063828348996) (lf 16712016101) (lf 16712016101)) (lf 3293509)) (node (node (lf 5838675991) (lf 8043465042451602014224) (lf 5838675991) (lf 5838675991)) (node (lf 13289160840) (lf 9150449846254446313516) (lf 13289160840) (lf 13289160840)) (lf 62129856946281) (lf 3424633)) (node (node (lf 2214830097) (lf 9150593946049359642640) (lf 2214830097) (lf 2214830097)) (node (lf 8929206034056162730178) (lf 9298167919530025418806) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 16980599005) (lf 864780748853870616))) (node (node (node (lf 107761535877253) (lf 981880387217866798) (lf 107761535877253) (lf 107761535877253)) (node (lf 15906218125) (lf 9150359765465805717532) (lf 15906218125) (lf 15906218125)) (node (lf 140752589652128) (lf 8117333081340843999244) (lf 140752589652128) (lf 140752589652128)) (lf 3522847)) (node (node (lf 11611021453) (lf 1080977171206242382) (lf 11611021453) (lf 11611021453)) (node (lf 1581229) (lf 8043645199630836695080) (lf 1581229) (lf 1581229)) (lf 16040943787) (lf 3277139)) (node (node (lf 10805780617) (lf 7084306408210998558736) (lf 10805780617) (lf 10805780617)) (node (lf 14832722117) (lf 8855401020266358947884) (lf 14832722117) (lf 14832722117)) (lf 137455464243410) (lf 3506559)) (node (node (lf 15101075617) (lf 8043537104443686584344) (lf 15101075617) (lf 15101075617)) (node (lf 14295908548) (lf 8265096213702441074752) (lf 14295908548) (lf 14295908548)) (lf 2056431) (lf 783715955829489692))) (node (node (node (lf 7305658333200028598407) (lf 981884785264377910) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130853629149326) (lf 8855301932278463594524) (lf 130853629149326) (lf 130853629149326)) (node (lf 1925283) (lf 107763280150566) (lf 1925283) (lf 1925283)) (lf 3391789)) (node (node (lf 13892722831) (lf 1117009268907638868) (lf 13892722831) (lf 13892722831)) (node (lf 2105537) (lf 9298113868637915480104) (lf 2105537) (lf 2105537)) (lf 16980484331) (lf 3440993)) (node (node (lf 14698111115) (lf 9150359758868735950864) (lf 14698111115) (lf 14698111115)) (node (lf 1695823) (lf 7896134300734210031662) (lf 1695823) (lf 1695823)) (lf 16577880279) (lf 756694357259911184)) (node (node (lf 100617059377319) (lf 9150368770466037219352) (lf 100617059377319) (lf 100617059377319)) (node (lf 67626206978131) (lf 9298239982621621616704) (lf 67626206978131) (lf 67626206978131)) (lf 17249050849) (lf 1008913529384468508))) (node (node (node (lf 11342651529) (lf 981891933633462330) (lf 11342651529) (lf 11342651529)) (node (lf 2039991) (lf 9298167905236374257692) (lf 2039991) (lf 2039991)) (node (lf 15638257863) (lf 129755526299716) (lf 15638257863) (lf 15638257863)) (lf 3391803)) (node (node (lf 79724123619464) (lf 1117015865977405536) (lf 79724123619464) (lf 79724123619464)) (node (lf 1613957) (lf 7600842279266732589100) (lf 1613957) (lf 1613957)) (lf 7449960495) (lf 3260781)) (node (node (lf 270363) (lf 8265006115321614434320) (lf 270363) (lf 270363)) (node (lf 7584096273) (lf 8265123225404600696878) (lf 7584096273) (lf 7584096273)) (lf 8255135803) (lf 981891930814890000)) (node (node (lf 11342766217) (lf 8043735262827291246616) (lf 11342766217) (lf 11342766217)) (node (lf 68725987057755) (lf 8265123246295321624660) (lf 68725987057755) (lf 68725987057755)) (lf 3318163) (lf 1080956277062393896)))) (node (node (node (node (lf 1204359) (lf 1135001675037114412) (lf 1204359) (lf 1204359)) (node (lf 8633859947400709554314) (lf 9150341751067296202780) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 123709890928797) (lf 91268592222216) (lf 123709890928797) (lf 123709890928797)) (lf 3408153)) (node (node (lf 15944059559947) (lf 1116999922857476160) (lf 15944059559947) (lf 15944059559947)) (node (lf 1414197357163397146) (lf 9150368779262130241576) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 16712016041) (lf 115462009143366) (lf 16712016041) (lf 16712016041)) (lf 3227975)) (node (node (lf 10268893331) (lf 9297843639466133225488) (lf 10268893331) (lf 10268893331)) (node (lf 15570862216) (lf 8265069181109560524844) (lf 15570862216) (lf 15570862216)) (lf 8657969261) (lf 3187075)) (node (node (lf 4362346521) (lf 6346382606463792283672) (lf 4362346521) (lf 4362346521)) (node (lf 1744981) (lf 8855392020763685584954) (lf 1744981) (lf 1744981)) (lf 1153060609606910172) (lf 954852741401444376))) (node (node (node (lf 4764803079) (lf 1080959575597277230) (lf 4764803079) (lf 4764803079)) (node (lf 61026049810471) (lf 8264925057125391384604) (lf 61026049810471) (lf 61026049810471)) (node (lf 194620672491586) (lf 1146892) (lf 194620672491586) (lf 194620672491586)) (lf 3260709)) (node (node (lf 6346382602072256233604) (lf 1135020368882270286) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16980123805) (lf 9298023796645367906344) (lf 16980123805) (lf 16980123805)) (lf 9224444023324234301610) (lf 3424599)) (node (node (lf 3959660571) (lf 8043537100045640073232) (lf 3959660571) (lf 3959660571)) (node (lf 14832722061) (lf 8855446056262632734764) (lf 14832722061) (lf 14832722061)) (lf 24965513300) (lf 89620667195420)) (node (node (lf 19596148776) (lf 9297915701458217795608) (lf 19596148776) (lf 19596148776)) (node (lf 1540295949585891398) (lf 8265105220901695832128) (lf 1540295949585891398) (lf 1540295949585891398)) (lf 8658067577) (lf 837759151358033948))) (node (node (node (lf 9740061028098951421958) (lf 1080971125167358006) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 2506810) (lf 8855364982673246896156) (lf 2506810) (lf 2506810)) (node (lf 15906709733) (lf 120957688315946) (lf 15906709733) (lf 15906709733)) (lf 3440943)) (node (node (lf 13892706439) (lf 1008923977362178134) (lf 13892706439) (lf 13892706439)) (node (lf 614467) (lf 9298122875837170237480) (lf 614467) (lf 614467)) (lf 16980517101) (lf 3162467)) (node (node (lf 1946378253) (lf 7822203192758487072784) (lf 1946378253) (lf 1946378253)) (node (lf 12322920480632667160590) (lf 9150512897748741242926) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 16577650871) (lf 819744752043212816)) (node (node (lf 127005875364007) (lf 8264979098121896673304) (lf 127005875364007) (lf 127005875364007)) (node (lf 12765696388745191374874) (lf 8265096221399022469198) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 17249018049) (lf 1134996726765027356))) (node (node (node (lf 5033271307) (lf 1116994973108994106) (lf 5033271307) (lf 5033271307)) (node (lf 12282306713) (lf 6862963506918730334248) (lf 12282306713) (lf 12282306713)) (node (lf 16577781959) (lf 1654858) (lf 16577781959) (lf 16577781959)) (lf 3350935)) (node (node (lf 14161207443) (lf 1135039058432458864) (lf 14161207443) (lf 14161207443)) (node (lf 12027736546106338197510) (lf 8855220876281263800364) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 110620845065368920025317422) (lf 3285391)) (node (node (lf 221199) (lf 7822347307946563190800) (lf 221199) (lf 221199)) (node (lf 1522263958689046594) (lf 9150593962542034059310) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 16846315739) (lf 1080971122617221136)) (node (node (lf 127554691580040) (lf 9298113859841822457880) (lf 127554691580040) (lf 127554691580040)) (node (lf 68725718605853) (lf 8855446078252865290324) (lf 68725718605853) (lf 68725718605853)) (lf 3293449) (lf 819749701120606252)))) (node (node (node (node (lf 1335435) (lf 864786796906020910) (lf 1335435) (lf 1335435)) (node (lf 3020251149) (lf 6862963500321660567580) (lf 3020251149) (lf 3020251149)) (node (lf 16980353237) (lf 1114120) (lf 16980353237) (lf 16980353237)) (lf 3375389)) (node (node (lf 1206988891270283277) (lf 954876376337989699) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 1581243) (lf 7084387486198430908456) (lf 1581243) (lf 1581243)) (node (lf 7315742795) (lf 129757136912476) (lf 7315742795) (lf 7315742795)) (lf 3244363)) (node (node (lf 14429642899) (lf 7084252365015470014480) (lf 14429642899) (lf 14429642899)) (node (lf 99740291233317385788735498) (lf 7896161321232462676012) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1153054011731837160) (lf 3416479)) (node (node (lf 6510092321) (lf 8264843990133075312664) (lf 6510092321) (lf 6510092321)) (node (lf 696403) (lf 7896134310629814681664) (lf 696403) (lf 696403)) (lf 1007735) (lf 981874339165716504))) (node (node (node (lf 10134560903) (lf 1135014320159031342) (lf 10134560903) (lf 10134560903)) (node (lf 1360147563759878158) (lf 7822239228152575868956) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 1876163) (lf 8707854071681992327180) (lf 1876163) (lf 1876163)) (lf 3326247)) (node (node (lf 3154239499) (lf 981901277938794580) (lf 3154239499) (lf 3154239499)) (node (lf 16979959965) (lf 8265069178910537269288) (lf 16979959965) (lf 16979959965)) (lf 68727060930605) (lf 3391835)) (node (node (lf 10404369013426366930954) (lf 9297915697060171284496) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 15906414733) (lf 9298239971626505338924) (lf 15906414733) (lf 15906414733)) (lf 8121147479) (lf 102265520676922)) (node (node (lf 2392108) (lf 8264916047727113371672) (lf 2392108) (lf 2392108)) (node (lf 12618104419007622332438) (lf 8265123235300205346880) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 8658034801) (lf 927831143905607708))) (node (node (node (lf 9731907719) (lf 878307492936286266) (lf 9731907719) (lf 9731907719)) (node (lf 65424633159703) (lf 8265096193911231774748) (lf 65424633159703) (lf 65424633159703)) (node (lf 1892455) (lf 107763548586026) (lf 1892455) (lf 1892455)) (lf 3162419)) (node (node (lf 1140973581) (lf 1008926174237950042) (lf 1140973581) (lf 1140973581)) (node (lf 1663171) (lf 9298140890235679752232) (lf 1663171) (lf 1663171)) (lf 15906676909) (lf 3309923)) (node (node (lf 10537361549) (lf 9150368766067990708240) (lf 10537361549) (lf 10537361549)) (node (lf 130855776895174) (lf 8265096203806836424750) (lf 130855776895174) (lf 130855776895174)) (lf 16712130793) (lf 878307490117713936)) (node (node (lf 8486322021408760414342) (lf 8043645190834743672856) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 121510733373595) (lf 8265123242996786741326) (lf 121510733373595) (lf 121510733373595)) (lf 9482761497348356702400) (lf 819747502097350696))) (node (node (node (lf 5033517067) (lf 927848738507571264) (lf 5033517067) (lf 5033517067)) (node (lf 1581209) (lf 7895981175048344272936) (lf 1581209) (lf 1581209)) (node (lf 1908841) (lf 120960372670546) (lf 1908841) (lf 1908841)) (lf 3473729)) (node (node (lf 18522275864) (lf 6198790635077291409424) (lf 18522275864) (lf 18522275864)) (node (lf 15503909063) (lf 8264961094718503436332) (lf 15503909063) (lf 15503909063)) (lf 16175194287) (lf 3506545)) (node (node (lf 1319063) (lf 8265096187314162008080) (lf 1319063) (lf 1319063)) (node (lf 118211795902611) (lf 9298276001523035996206) (lf 118211795902611) (lf 118211795902611)) (lf 16846119099) (lf 734172511369134104)) (node (node (lf 32438747488267) (lf 9298239960631389061144) (lf 32438747488267) (lf 32438747488267)) (node (lf 68725718556701) (lf 9298239993616737894484) (lf 68725718556701) (lf 68725718556701)) (lf 3293453) (lf 927836092177694764))))) (node (node (node (node (node (lf 141841429250054) (lf 981879287706239020) (lf 141841429250054) (lf 141841429250054)) (node (lf 96218878664843) (lf 7084306414808068325404) (lf 96218878664843) (lf 96218878664843)) (node (lf 14832853205) (lf 9298239996915272777818) (lf 14832853205) (lf 14832853205)) (lf 3490065)) (node (node (lf 11476787339) (lf 981891934036115520) (lf 11476787339) (lf 11476787339)) (node (lf 16711688345) (lf 9297933724652820332584) (lf 16711688345) (lf 16711688345)) (node (lf 16175145191) (lf 129757136912476) (lf 16175145191) (lf 16175145191)) (lf 3195205)) (node (node (lf 1237015) (lf 7600743184681767469072) (lf 1237015) (lf 1237015)) (node (lf 15637995657) (lf 7896071249239915102252) (lf 15637995657) (lf 15637995657)) (lf 16040714415) (lf 3342709)) (node (node (lf 87971266216078) (lf 8265123208911926280208) (lf 87971266216078) (lf 87971266216078)) (node (lf 120410953375891) (lf 8265096208204882935862) (lf 120410953375891) (lf 120410953375891)) (lf 8389501021) (lf 783715955561054232))) (node (node (node (lf 9463472261) (lf 954858784151855150) (lf 9463472261) (lf 9463472261)) (node (lf 11611234445) (lf 8043555121041219354652) (lf 11611234445) (lf 11611234445)) (node (lf 1585337444088905760) (lf 6272640659568023879692) (lf 1585337444088905760) (lf 1585337444088905760)) (lf 3359007)) (node (node (lf 86321394720901) (lf 981897981551394894) (lf 86321394720901) (lf 86321394720901)) (node (lf 2072763) (lf 7600923341861002149928) (lf 2072763) (lf 2072763)) (lf 16846266603) (lf 3211601)) (node (node (lf 1677910025) (lf 9297861653864642740240) (lf 1677910025) (lf 1677910025)) (node (lf 14698504331) (lf 9298113870836938735660) (lf 14698504331) (lf 14698504331)) (lf 140753663525096) (lf 3408255)) (node (node (lf 15100813465) (lf 7084306412609045069848) (lf 15100813465) (lf 15100813465)) (node (lf 120960574963908) (lf 9298086860234290741312) (lf 120960574963908) (lf 120960574963908)) (lf 2105591) (lf 756694358065217564))) (node (node (node (lf 11208417415) (lf 927848737836482614) (lf 11208417415) (lf 11208417415)) (node (lf 131403384938639) (lf 7822284264148849655836) (lf 131403384938639) (lf 131403384938639)) (node (lf 1892515) (lf 120957419880486) (lf 1892515) (lf 1892515)) (lf 3309867)) (node (node (lf 9731956875) (lf 1080980469741125716) (lf 9731956875) (lf 9731956875)) (node (lf 175930450911264) (lf 8265096200508301541416) (lf 175930450911264) (lf 175930450911264)) (lf 1639378441600868396) (lf 3318163)) (node (node (lf 12550627475) (lf 8043555114444149587984) (lf 12550627475) (lf 12550627475)) (node (lf 129757137682572) (lf 8265006131814288850990) (lf 129757137682572) (lf 129757137682572)) (lf 16712130791) (lf 734170311808974864)) (node (node (lf 56628540137479) (lf 8043564126041450856472) (lf 56628540137479) (lf 56628540137479)) (node (lf 1108003719927611542) (lf 9150593972437638709312) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8657838145) (lf 981874339434151964))) (node (node (node (lf 11342520453) (lf 963872585778118714) (lf 11342520453) (lf 11342520453)) (node (lf 1581239) (lf 8855419025868775440412) (lf 1581239) (lf 1581239)) (node (lf 6912794663) (lf 1605700) (lf 6912794663) (lf 6912794663)) (lf 3424567)) (node (node (lf 88520417976457) (lf 1135026965952036954) (lf 88520417976457) (lf 88520417976457)) (node (lf 178126521409602) (lf 9298239969427482083368) (lf 178126521409602) (lf 178126521409602)) (lf 7584211023) (lf 3178861)) (node (node (lf 14832378013) (lf 7822284257551779889168) (lf 14832378013) (lf 14832378013)) (node (lf 7584096335) (lf 8265105211006091182126) (lf 7584096335) (lf 7584096335)) (lf 8389615707) (lf 954870333050617872)) (node (node (lf 57727112241161) (lf 7822347312344609701912) (lf 57727112241161) (lf 57727112241161)) (node (lf 1126020317460381850) (lf 8855401042256591503444) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3260675) (lf 981877088682983464)))) (node (node (node (node (lf 1335429) (lf 1080958476085649452) (lf 1335429) (lf 1335429)) (node (lf 129205167055019) (lf 8043537106642709839900) (lf 129205167055019) (lf 129205167055019)) (node (lf 14832853149) (lf 76974940848136) (lf 14832853149) (lf 14832853149)) (lf 3326229)) (node (node (lf 13624500363) (lf 1080969471201927232) (lf 13624500363) (lf 13624500363)) (node (lf 3959775259) (lf 8043564134837543878696) (lf 3959775259) (lf 3959775259)) (node (lf 16712081641) (lf 8707773037675025088580) (lf 16712081641) (lf 16712081641)) (lf 3342661)) (node (node (lf 5838659591) (lf 8264825971336519286800) (lf 5838659591) (lf 5838659591)) (node (lf 127556637982856) (lf 9298023798844391161900) (lf 127556637982856) (lf 127556637982856)) (lf 7584211053) (lf 3449251)) (node (node (lf 4362346525) (lf 9298167898639304491024) (lf 4362346525) (lf 4362346525)) (node (lf 8043744303020015894674) (lf 8855301948771138011194) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 17249050861) (lf 878307490654584856))) (node (node (node (lf 1006706695) (lf 1008901984982138926) (lf 1006706695) (lf 1006706695)) (node (lf 129753983303820) (lf 9297933718055750565916) (lf 129753983303820) (lf 129753983303820)) (node (lf 140752589652128) (lf 107761535320076) (lf 140752589652128) (lf 140752589652128)) (lf 3178789)) (node (node (lf 10537246853) (lf 1080977173353726030) (lf 10537246853) (lf 10537246853)) (node (lf 1581213) (lf 8265006128515753967656) (lf 1581213) (lf 1581213)) (lf 16846250187) (lf 3293523)) (node (node (lf 87971199107208) (lf 7600815242275805528080) (lf 87971199107208) (lf 87971199107208)) (node (lf 15906463941) (lf 8265123224305089069100) (lf 15906463941) (lf 15906463941)) (lf 8389599317) (lf 3539327)) (node (node (lf 8265006124671490523280) (lf 8264898033328603856920) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 120960574963908) (lf 8855392024062220468288) (lf 120960574963908) (lf 120960574963908)) (lf 2023663) (lf 878297595318222876))) (node (node (node (lf 1122313) (lf 1008906383028650038) (lf 1122313) (lf 1122313)) (node (lf 130853629116558) (lf 9298023790048298139676) (lf 130853629116558) (lf 130853629116558)) (node (lf 1990851) (lf 107763548586026) (lf 1990851) (lf 1990851)) (lf 3457325)) (node (node (lf 11745222795) (lf 1135023665269669972) (lf 11745222795) (lf 11745222795)) (node (lf 1597507) (lf 8043744278822639026216) (lf 1597507) (lf 1597507)) (lf 15906726061) (lf 3490145)) (node (node (lf 14698373275) (lf 9297933711458680799248) (lf 14698373275) (lf 14698373275)) (node (lf 5302214727) (lf 8043708253324154880046) (lf 5302214727) (lf 5302214727)) (lf 16577880247) (lf 774708755769425936)) (node (node (lf 96218610196615) (lf 9297942723055982067736) (lf 96218610196615) (lf 96218610196615)) (node (lf 67626072694811) (lf 9298276011418640646208) (lf 67626072694811) (lf 67626072694811)) (lf 17249050817) (lf 1080953531236483100))) (node (node (node (lf 6198790635083801870468) (lf 1008908582051905594) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12953510057) (lf 9298239962830412316700) (lf 12953510057) (lf 12953510057)) (node (lf 15638257831) (lf 1622086) (lf 15638257831) (lf 15638257831)) (lf 3440955)) (node (node (lf 87970662170764) (lf 1135030262339436640) (lf 87970662170764) (lf 87970662170764)) (node (lf 15369674949) (lf 7822203208151649861676) (lf 15369674949) (lf 15369674949)) (lf 7449927759) (lf 3309933)) (node (node (lf 270359) (lf 8855301925681393827856) (lf 270359) (lf 270359)) (node (lf 184725470298128) (lf 8855419035764380090414) (lf 184725470298128) (lf 184725470298128)) (lf 16980599027) (lf 1008895936393117712)) (node (node (lf 15637749927) (lf 8265096191712208519192) (lf 15637749927) (lf 15637749927)) (node (lf 53332555816989) (lf 8855419056655101018196) (lf 53332555816989) (lf 53332555816989)) (lf 3326211) (lf 1116985077504344104)))) (node (node (node (node (lf 1335431) (lf 1135014320024813612) (lf 1335431) (lf 1335431)) (node (lf 8633913990596238000266) (lf 9297915703657241051164) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16980386013) (lf 93467615510536) (lf 16980386013) (lf 16980386013)) (lf 3424537)) (node (node (lf 24740957921293) (lf 1135012670153392192) (lf 24740957921293) (lf 24740957921293)) (node (lf 12550758555) (lf 9297942731852075089960) (lf 12550758555) (lf 12550758555)) (node (lf 9150666052579048063144) (lf 120959567364166) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3260743)) (node (node (lf 10268893319) (lf 6198808649475800924176) (lf 10268893319) (lf 10268893319)) (node (lf 1663051) (lf 8855364991469339918380) (lf 1663051) (lf 1663051)) (lf 13577380161132323242088) (lf 3219847)) (node (node (lf 6509830169) (lf 6420169582758764707864) (lf 6509830169) (lf 6509830169)) (node (lf 6241820755) (lf 9298113878533520130106) (lf 6241820755) (lf 6241820755)) (lf 1056891) (lf 954870333587488792))) (node (node (node (lf 2617434119) (lf 1080971124630487086) (lf 2617434119) (lf 2617434119)) (node (lf 61026049777679) (lf 8855220867485170778140) (lf 61026049777679) (lf 61026049777679)) (node (lf 1892581) (lf 120955675049996) (lf 1892581) (lf 1892581)) (lf 3309861)) (node (node (lf 1171471) (lf 963886879429279828) (lf 1171471) (lf 1171471)) (node (lf 1417373) (lf 7822347321140702724136) (lf 1417373) (lf 1417373)) (lf 1941613) (lf 3490135)) (node (node (lf 6107144219) (lf 8264898028930557345808) (lf 6107144219) (lf 6107144219)) (node (lf 15906463885) (lf 9150593961442522431532) (lf 15906463885) (lf 15906463885)) (lf 204517485248596) (lf 92369916026920)) (node (node (lf 19596148776) (lf 6420241640352802766872) (lf 19596148776) (lf 19596148776)) (node (lf 1540278906820018198) (lf 8855401031261475225664) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 8658067569) (lf 878304192388087836))) (node (node (node (lf 1188972292932182022) (lf 1135007172595253302) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 1499191) (lf 9298086840443081441308) (lf 1499191) (lf 1499191)) (node (lf 15638241477) (lf 127554758180906) (lf 15638241477) (lf 15638241477)) (lf 3457327)) (node (node (lf 13892968591) (lf 1080981571400237142) (lf 13892968591) (lf 13892968591)) (node (lf 680003) (lf 8265123222106065813544) (lf 680003) (lf 680003)) (lf 139104396091565) (lf 3195235)) (node (node (lf 6241361947) (lf 8043564121643404345360) (lf 6241361947) (lf 6241361947)) (node (lf 131405532717255) (lf 9298086850338686091310) (lf 131405532717255) (lf 131405532717255)) (lf 9150697582724241866934) (lf 837759150552727568)) (node (node (lf 6715398561535624495238) (lf 7600923333064909127704) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12765696388745191309338) (lf 8855392031758801862734) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 17248952545) (lf 1135014318951071772))) (node (node (node (lf 2885804043) (lf 1135009371618508858) (lf 2885804043) (lf 2885804043)) (node (lf 16711606441) (lf 7084324435803647606824) (lf 16711606441) (lf 16711606441)) (node (lf 16577781927) (lf 120959835799626) (lf 16577781927) (lf 16577781927)) (lf 3375425)) (node (node (lf 14161240211) (lf 1135039060579942512) (lf 14161240211) (lf 14161240211)) (node (lf 14430101703) (lf 9150368781461153497132) (lf 14430101703) (lf 14430101703)) (lf 16175194347) (lf 3408241)) (node (node (lf 188431) (lf 9298086833846011674640) (lf 188431) (lf 188431)) (node (lf 1522266157712302146) (lf 9298167915131978907694) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 16846315707) (lf 1116982327450206224)) (node (node (lf 1400875) (lf 8855419023669752184856) (lf 1400875) (lf 1400875)) (node (lf 68725987057749) (lf 9150593983432754987092) (lf 68725987057749) (lf 68725987057749)) (lf 3178765) (lf 837764099630121004)))) (node (node (node (node (lf 1597579) (lf 878307492130979886) (lf 1597579) (lf 1597579)) (node (lf 7315234859) (lf 7084324429206577840156) (lf 7315234859) (lf 7315234859)) (node (lf 14832803997) (lf 120955406614536) (lf 14832803997) (lf 14832803997)) (lf 3391773)) (node (node (lf 86321394720907) (lf 954876383787122766) (lf 86321394720907) (lf 86321394720907)) (node (lf 12953542813) (lf 7822257249148155150376) (lf 12953542813) (lf 12953542813)) (lf 7315742763) (lf 3293515)) (node (node (lf 12282159239) (lf 7600761199080276983824) (lf 12282159239) (lf 12282159239)) (node (lf 14698537163) (lf 8043735273822407524396) (lf 14698537163) (lf 14698537163)) (lf 1153054011731837160) (lf 3506557)) (node (node (lf 10805813401) (lf 8855139800492854706200) (lf 10805813401) (lf 10805813401)) (node (lf 6241820741) (lf 8043708263219759530048) (lf 6241820741) (lf 6241820741)) (lf 1007727) (lf 1008895936929988632))) (node (node (node (lf 11208302727) (lf 837769597188259894) (lf 11208302727) (lf 11208302727)) (node (lf 1360147563759845390) (lf 7822257242551085383708) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 1876131) (lf 93469628776486) (lf 1876131) (lf 1876131)) (lf 3375401)) (node (node (lf 5301723147) (lf 981901280086278228) (lf 5301723147) (lf 5301723147)) (node (lf 1135012671697289372) (lf 8855364989270316662824) (lf 1135012671697289372) (lf 1135012671697289372)) (lf 1639378441600868458) (lf 3440987)) (node (node (lf 10537361555) (lf 6420241635954756255760) (lf 10537361555) (lf 10537361555)) (node (lf 15906611341) (lf 7822239238048180518958) (lf 15906611341) (lf 15906611341)) (lf 8121147447) (lf 105564055560256)) (node (node (lf 1368103) (lf 8855211858086892765208) (lf 1368103) (lf 1368103)) (node (lf 135254360342726) (lf 8855419045659984740416) (lf 135254360342726) (lf 135254360342726)) (lf 8658034785) (lf 927848736091652124))) (node (node (node (lf 10268778631) (lf 927843788759089210) (lf 10268778631) (lf 10268778631)) (node (lf 1396180759362191382) (lf 8855392004271011168284) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 7449944167) (lf 8117450191423830261802) (lf 7449944167) (lf 7449944167)) (lf 3277107)) (node (node (lf 1140973577) (lf 1008926176385433690) (lf 1140973577) (lf 1140973577)) (node (lf 1728707) (lf 8855446054063609479208) (lf 1728707) (lf 1728707)) (lf 16980484269) (lf 3342691)) (node (node (lf 121506572230797) (lf 9297942718657935556624) (lf 121506572230797) (lf 121506572230797)) (node (lf 113813011087502) (lf 8855392014166615818286) (lf 113813011087502) (lf 113813011087502)) (lf 17249018089) (lf 927831143100301328)) (node (node (lf 8486322024707295297670) (lf 8265006119719660945432) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1126020867820241098) (lf 9298167932724164952142) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3162371) (lf 837761900606865448))) (node (node (node (lf 9597722763) (lf 954868685058244672) (lf 9597722763) (lf 9597722763)) (node (lf 2040001) (lf 8043555127638289121320) (lf 2040001) (lf 2040001)) (node (lf 66528037642281) (lf 1802332) (lf 66528037642281) (lf 66528037642281)) (lf 3506497)) (node (node (lf 151738242007064) (lf 6346364587667236257808) (lf 151738242007064) (lf 151738242007064)) (node (lf 14430036103) (lf 8855256905078282829868) (lf 14430036103) (lf 14430036103)) (lf 16040943823) (lf 3539313)) (node (node (lf 1319055) (lf 8855391997673941401616) (lf 1319055) (lf 1319055)) (node (lf 133605361361107) (lf 7600923349557583544374) (lf 133605361361107) (lf 133605361361107)) (lf 9298289549712696230074) (lf 878287699444989976)) (node (node (lf 58827831894059) (lf 6346436651858344083484) (lf 58827831894059) (lf 58827831894059)) (node (lf 123709890978005) (lf 9298276022413756923988) (lf 123709890978005) (lf 123709890978005)) (lf 3326221) (lf 927848737165393964))))) (node (node (node (node (node (lf 1106053) (lf 1008900885470511148) (lf 1106053) (lf 1106053)) (node (lf 129204361732267) (lf 7600815248872875294748) (lf 129204361732267) (lf 129204361732267)) (node (lf 139103053766869) (lf 9150666047623862812768) (lf 139103053766869) (lf 139103053766869)) (lf 3178773)) (node (node (lf 13624270987) (lf 1008911880586788928) (lf 13624270987) (lf 13624270987)) (node (lf 16711491737) (lf 7600842277067709333544) (lf 16711491737) (lf 16711491737)) (node (lf 16712016103) (lf 129757942218856) (lf 16712016103) (lf 16712016103)) (lf 3227973)) (node (node (lf 1677910023) (lf 7822104113566684741648) (lf 1677910023) (lf 1677910023)) (node (lf 15637979273) (lf 8265006130714777223212) (lf 15637979273) (lf 15637979273)) (lf 8855513644349823500462) (lf 3252619)) (node (node (lf 1318945) (lf 9298140877041540218896) (lf 1318945) (lf 1318945)) (node (lf 133605092909203) (lf 8855392018564662329398) (lf 133605092909203) (lf 133605092909203)) (lf 14020102025499227553884) (lf 837759151089598488))) (node (node (node (lf 13221568645) (lf 954870335063883822) (lf 13221568645) (lf 13221568645)) (node (lf 15906218155) (lf 8264916049926136627228) (lf 15906218155) (lf 15906218155)) (node (lf 17181712604) (lf 91268860657676) (lf 17181712604) (lf 17181712604)) (lf 3408159)) (node (node (lf 9731940485) (lf 1008919577168183374) (lf 9731940485) (lf 9731940485)) (node (lf 16980074669) (lf 7822284270745919422504) (lf 16980074669) (lf 16980074669)) (lf 15906726091) (lf 3244369)) (node (node (lf 1261025489527685128) (lf 6346436645261274316816) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 15772246155) (lf 8043744281021662281772) (lf 15772246155) (lf 15772246155)) (lf 16577880275) (lf 3441023)) (node (node (lf 12953329809) (lf 7600815246673852039192) (lf 12953329809) (lf 12953329809)) (node (lf 120960574963908) (lf 7896161332227578953792) (lf 120960574963908) (lf 120960574963908)) (lf 2105583) (lf 774708756574732316))) (node (node (node (lf 13355901063) (lf 954863187500105782) (lf 13355901063) (lf 13355901063)) (node (lf 96218677297294) (lf 8043645193033766928412) (lf 96218677297294) (lf 96218677297294)) (node (lf 1990891) (lf 127554489745446) (lf 1990891) (lf 1990891)) (lf 3326251)) (node (node (lf 9731956871) (lf 1080980466318344259) (lf 9731956871) (lf 9731956871)) (node (lf 175930450911264) (lf 8855392010868080934952) (lf 175930450911264) (lf 175930450911264)) (lf 139104396091627) (lf 3375457)) (node (node (lf 14698111123) (lf 8264916043329066860560) (lf 14698111123) (lf 14698111123)) (node (lf 1062970471896088716) (lf 8855301942174068244526) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 16712130775) (lf 734172510832263184)) (node (node (lf 10847144907794660253702) (lf 8264925054926368129048) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1794139) (lf 9298167925027583557696) (lf 1794139) (lf 1794139)) (lf 17249050873) (lf 981891931620196380))) (node (node (node (lf 10268844169) (lf 963877535123947578) (lf 10268844169) (lf 10268844169)) (node (lf 1499305) (lf 9298140883638609985564) (lf 1499305) (lf 1499305)) (node (lf 16040927463) (lf 120959433146436) (lf 16040927463) (lf 16040927463)) (lf 3506487)) (node (node (lf 720655664502898824) (lf 1080987066810892384) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1745093) (lf 9298275998224501112872) (lf 1745093) (lf 1745093)) (lf 7584210991) (lf 3195245)) (node (node (lf 14832345229) (lf 7896071233846752313360) (lf 14832345229) (lf 14832345229)) (node (lf 6510206993) (lf 8855401021365870575662) (lf 6510206993) (lf 6510206993)) (lf 8389615675) (lf 963877532305375248)) (node (node (lf 7046766601) (lf 8265069170114444247064) (lf 7046766601) (lf 7046766601)) (node (lf 1810525) (lf 9150548947436481200212) (lf 1810525) (lf 1810525)) (lf 3285391) (lf 1008898686447255592)))) (node (node (node (node (lf 1597573) (lf 1116987276527599660) (lf 1597573) (lf 1597573)) (node (lf 6862972516324592599178) (lf 8264898035527627112476) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15101305045) (lf 7453115184498247565320) (lf 15101305045) (lf 15101305045)) (lf 3227927)) (node (node (lf 7453250302387237781643) (lf 1080971125838446656) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8254873643) (lf 8264925063722461151272) (lf 8254873643) (lf 8254873643)) (node (lf 136905372803241) (lf 115461874925636) (lf 136905372803241) (lf 136905372803241)) (lf 3162439)) (node (node (lf 5838921751) (lf 8855121781696298680336) (lf 5838921751) (lf 5838921751)) (node (lf 127556637982856) (lf 7822347323339725979692) (lf 127556637982856) (lf 127556637982856)) (lf 7584211049) (lf 3506553)) (node (node (lf 6509830173) (lf 9298239956233342550032) (lf 6509830173) (lf 6509830173)) (node (lf 8929188018558074372242) (lf 8043735281518988918842) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 17249050845) (lf 927831143637172248))) (node (node (node (lf 1543577607) (lf 1008913530592428078) (lf 1543577607) (lf 1543577607)) (node (lf 1433647) (lf 7084333436405832597532) (lf 1433647) (lf 1433647)) (node (lf 17181712544) (lf 108861046964236) (lf 17181712544) (lf 17181712544)) (lf 3195173)) (node (node (lf 11610988677) (lf 1117005968225271886) (lf 11610988677) (lf 11610988677)) (node (lf 2072769) (lf 8855301938875533361192) (lf 2072769) (lf 2072769)) (lf 16846250155) (lf 3359063)) (node (node (lf 1269787) (lf 7822176171160722800656) (lf 1269787) (lf 1269787)) (node (lf 13624713357) (lf 8855419034664868462636) (lf 13624713357) (lf 13624713357)) (lf 24965513336) (lf 89619861889040)) (node (node (lf 1368227) (lf 8855193843688383250456) (lf 1368227) (lf 1368227)) (node (lf 14765695172) (lf 9150539929242110165056) (lf 14765695172) (lf 14765695172)) (lf 140754267586798) (lf 819744752848519196))) (node (node (node (lf 13745036271623) (lf 1008913531129298998) (lf 13745036271623) (lf 13745036271623)) (node (lf 1071952929991475342) (lf 7822347314543632957468) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1990819) (lf 111062083518506) (lf 1990819) (lf 1990819)) (lf 3359023)) (node (node (lf 13892706443) (lf 1135023667417153620) (lf 13892706443) (lf 13892706443)) (node (lf 565315) (lf 8855401018067335692328) (lf 565315) (lf 565315)) (lf 139104396091621) (lf 3514795)) (node (node (lf 8043618171440365453450) (lf 7084333429808762830864) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 7449731147) (lf 8265069182209072152622) (lf 7449731147) (lf 7449731147)) (lf 16577781975) (lf 878296495001272336)) (node (node (lf 127005338443943) (lf 7822239225953552613400) (lf 127005338443943) (lf 127005338443943)) (node (lf 12765696388745191374922) (lf 7896161339924160348238) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 17249018097) (lf 1080971123422527516))) (node (node (node (lf 1138699) (lf 1008913531397734458) (lf 1138699) (lf 1138699)) (node (lf 12953510041) (lf 6420241649148895789096) (lf 12953510041) (lf 12953510041)) (node (lf 16040911047) (lf 120959567364166) (lf 16040911047) (lf 16040911047)) (lf 3473723)) (node (node (lf 87970662170760) (lf 1135030264486920288) (lf 87970662170760) (lf 87970662170760)) (node (lf 14295801989) (lf 7895990184446622285868) (lf 14295801989) (lf 14295801989)) (lf 7449927727) (lf 3342701)) (node (node (lf 270351) (lf 9150449830861283524624) (lf 270351) (lf 270351)) (node (lf 1728595) (lf 9150566940944269787182) (lf 1728595) (lf 1728595)) (lf 16980599019) (lf 1008913528579162128)) (node (node (lf 128104447402121) (lf 8855392002071987912728) (lf 128104447402121) (lf 128104447402121)) (node (lf 68725718605909) (lf 9150566961834990714964) (lf 68725718605909) (lf 68725718605909)) (lf 3350935) (lf 1134999476013858856)))) (node (node (node (node (lf 1597575) (lf 819750800632234030) (lf 1597575) (lf 1597575)) (node (lf 8633913991695749628042) (lf 6420241642551826022428) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15101304989) (lf 107761266884616) (lf 15101304989) (lf 15101304989)) (lf 3490073)) (node (node (lf 1206980094371930122) (lf 1135014321366990912) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 16845856939) (lf 6863008542915004121128) (lf 16845856939) (lf 16845856939)) (node (lf 1925227) (lf 115462277578826) (lf 1925227) (lf 1925227)) (lf 3162443)) (node (node (lf 14429659287) (lf 6346382602065745772560) (lf 14429659287) (lf 14429659287)) (node (lf 12175328519692063694914) (lf 9150512896649229615148) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 132507192107241) (lf 3375485)) (node (node (lf 4362346513) (lf 7084252369413516525592) (lf 4362346513) (lf 4362346513)) (node (lf 5704933445) (lf 8855419042361449857082) (lf 5704933445) (lf 5704933445)) (lf 1056887) (lf 963859940656201752))) (node (node (node (lf 4765048839) (lf 1116988376039227438) (lf 4765048839) (lf 4765048839)) (node (lf 1360112928808026126) (lf 9150368772665060474908) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 1925349) (lf 127552744914956) (lf 1925349) (lf 1925349)) (lf 3326245)) (node (node (lf 3154255887) (lf 963886874261880899) (lf 3154255887) (lf 3154255887)) (node (lf 2072749) (lf 7896134297435675148328) (lf 2072749) (lf 2072749)) (lf 68727060930667) (lf 3539287)) (node (node (lf 3959644171) (lf 8855193839290336739344) (lf 3959644171) (lf 3959644171)) (node (lf 15906611397) (lf 9298167914032467279916) (lf 15906611397) (lf 15906611397)) (lf 2023543) (lf 94568939282476)) (node (node (lf 19596148776) (lf 7084324427007554584600) (lf 19596148776) (lf 19596148776)) (node (lf 1540295949585891350) (lf 9150548936441364922432) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 8658067553) (lf 864780749122306076))) (node (node (node (lf 1188972293469052934) (lf 1135014320695902262) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 3691307031) (lf 7896161312436369653788) (lf 3691307031) (lf 3691307031)) (node (lf 15906676933) (lf 129753781469226) (lf 15906676933) (lf 15906676933)) (lf 3506479)) (node (node (lf 7600842263877932630150) (lf 1135024764781297750) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1614019) (lf 8855419032465845207080) (lf 1614019) (lf 1614019)) (lf 16175177901) (lf 3228003)) (node (node (lf 6241361933) (lf 8264925050528321617936) (lf 6241361933) (lf 6241361933)) (node (lf 113813078204559) (lf 7896161322331974303790) (lf 113813078204559) (lf 113813078204559)) (lf 2039929) (lf 864780748316999696)) (node (node (lf 8486322024707362447522) (lf 7822284261949826400280) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 121510733439179) (lf 9150539936938691559502) (lf 121510733439179) (lf 121510733439179)) (lf 17248952513) (lf 774711505823563816))) (node (node (node (lf 2885902347) (lf 1135014320964337722) (lf 2885902347) (lf 2885902347)) (node (lf 16711606425) (lf 7600833269868454576168) (lf 16711606425) (lf 16711606425)) (node (lf 15503777959) (lf 127556905664586) (lf 15503777959) (lf 15503777959)) (lf 3408193)) (node (node (lf 115459056910483) (lf 1135043456478969976) (lf 115459056910483) (lf 115459056910483)) (node (lf 15503843527) (lf 7084369473998944649260) (lf 15503843527) (lf 15503843527)) (lf 16175194343) (lf 3457393)) (node (node (lf 1288047087359016974) (lf 7896161305839299887120) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 120410953392339) (lf 9150666020136072118318) (lf 120410953392339) (lf 120410953392339)) (lf 16846250203) (lf 1134996725959720976)) (node (node (lf 32438747504683) (lf 8855446045267516456984) (lf 32438747504683) (lf 32438747504683)) (node (lf 53332555767837) (lf 9298167936022699835476) (lf 53332555767837) (lf 53332555767837)) (lf 3244301) (lf 864785697394393132)))) (node (node (node (node (lf 1335443) (lf 927837191689322542) (lf 1335443) (lf 1335443)) (node (lf 59926403964941) (lf 7600833263271384809500) (lf 59926403964941) (lf 59926403964941)) (node (lf 16980353181) (lf 127552476479496) (lf 16980353181) (lf 16980353181)) (lf 3473693)) (node (node (lf 9731940491) (lf 963883580894396494) (lf 9731940491) (lf 9731940491)) (node (lf 16980123835) (lf 8264979106917989695528) (lf 16980123835) (lf 16980123835)) (lf 7449960491) (lf 3342667)) (node (node (lf 14429642887) (lf 7822122127965194256400) (lf 14429642887) (lf 14429642887)) (node (lf 15772278987) (lf 8265096202707324796972) (lf 15772278987) (lf 15772278987)) (lf 132507124990184) (lf 3539325)) (node (node (lf 10805813393) (lf 9150287705672744402968) (lf 10805813393) (lf 10805813393)) (node (lf 6241820741) (lf 8265069192104676802624) (lf 6241820741) (lf 6241820741)) (lf 974959) (lf 1008913529116033048))) (node (node (node (lf 13355786375) (lf 864791194952532022) (lf 13355786375) (lf 13355786375)) (node (lf 96218744414351) (lf 8264979100320919928860) (lf 96218744414351) (lf 96218744414351)) (node (lf 1925351) (lf 107763280150566) (lf 1925351) (lf 1925351)) (lf 3424553)) (node (node (lf 3154239495) (lf 1008922875703066708) (lf 3154239495) (lf 3154239495)) (node (lf 1581121) (lf 9150512894450206359592) (lf 1581121) (lf 1581121)) (lf 13429788193594314407980) (lf 3473755)) (node (node (lf 10537361547) (lf 7084324422609508073488) (lf 10537361547) (lf 10537361547)) (node (lf 129757137682628) (lf 8855256906177794457646) (lf 129757137682628) (lf 129757137682628)) (lf 7986798647) (lf 119857706909763)) (node (node (lf 30239724216359) (lf 7084333434206809341976) (lf 30239724216359) (lf 30239724216359)) (node (lf 118211594469526) (lf 9150566950839874437184) (lf 118211594469526) (lf 118211594469526)) (lf 8658034753) (lf 954852741669879836))) (node (node (node (lf 11342520455) (lf 927848738104918074) (lf 11342520455) (lf 11342520455)) (node (lf 12282290327) (lf 9150539909450900865052) (lf 12282290327) (lf 12282290327)) (node (lf 7047274567) (lf 8707854088174666743850) (lf 7047274567) (lf 7047274567)) (lf 3309875)) (node (node (lf 1140957193) (lf 1080983768276009050) (lf 1140957193) (lf 1140957193)) (node (lf 178126521409602) (lf 9150593959243499175976) (lf 178126521409602) (lf 178126521409602)) (lf 9298240007368016167084) (lf 3178857)) (node (node (lf 14832345243) (lf 7084369458605781860368) (lf 14832345243) (lf 14832345243)) (node (lf 130855776895118) (lf 9150539919346505515054) (lf 130855776895118) (lf 130855776895118)) (lf 140754200477928) (lf 927848735286345744)) (node (node (lf 1384489) (lf 8855301930079440338968) (lf 1384489) (lf 1384489)) (node (lf 990912328639266970) (lf 9298239990318203011150) (lf 990912328639266970) (lf 990912328639266970)) (lf 3187075) (lf 864783498371137576))) (node (node (node (lf 10403029131) (lf 954870336271843392) (lf 10403029131) (lf 10403029131)) (node (lf 1384601) (lf 8264916056523206393896) (lf 1384601) (lf 1384601)) (node (lf 1621361844068098150) (lf 1900648) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3522881)) (node (node (lf 18522734616) (lf 6420151563962208682000) (lf 18522734616) (lf 18522734616)) (node (lf 8486466157489704943750) (lf 8855274919476792344620) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16040943791) (lf 3178869)) (node (node (lf 1269911) (lf 9150539902853831098384) (lf 1269911) (lf 1269911)) (node (lf 120410819158163) (lf 7822284278442500816950) (lf 120410819158163) (lf 120410819158163)) (lf 2072701) (lf 756694357796782104)) (node (node (lf 10994736874783114616842) (lf 6420223628153316507676) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 15101305051) (lf 9298167937122211463254) (lf 15101305051) (lf 15101305051)) (lf 3375377) (lf 954857689941966892))))) (node (node (node (node (node (lf 1138821) (lf 1008913530458210348) (lf 1138821) (lf 1138821)) (node (lf 129205167038635) (lf 7822176177757792567324) (lf 129205167038635) (lf 129205167038635)) (node (lf 121510733455517) (lf 9298240000213807661152) (lf 121510733455517) (lf 121510733455517)) (lf 3277077)) (node (node (lf 11476885643) (lf 1008913531800387648) (lf 11476885643) (lf 11476885643)) (node (lf 1116998272919339160) (lf 7822203205952626606120) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 16175145189) (lf 108864805060676) (lf 16175145189) (lf 16175145189)) (lf 3260741)) (node (node (lf 3691192343) (lf 7895891089861657165840) (lf 3691192343) (lf 3691192343)) (node (lf 15570878660) (lf 8855301941074556616748) (lf 15570878660) (lf 15570878660)) (lf 1974385) (lf 3375481)) (node (node (lf 2214830105) (lf 8855446040869469945872) (lf 2214830105) (lf 2214830105)) (node (lf 133605361344659) (lf 9298113876334496874550) (lf 133605361344659) (lf 133605361344659)) (lf 16980599021) (lf 878304192119652376))) (node (node (node (lf 13221601413) (lf 963865988708352046) (lf 13221601413) (lf 13221601413)) (node (lf 130303739125901) (lf 8855211860285916020764) (lf 130303739125901) (lf 130303739125901)) (node (lf 15101296800) (lf 93467883945996) (lf 15101296800) (lf 15101296800)) (lf 3490079)) (node (node (lf 10537279629) (lf 1008919579315667022) (lf 10537279629) (lf 10537279629)) (node (lf 16980074653) (lf 7896071247040891846696) (lf 16980074653) (lf 16980074653)) (lf 15906726059) (lf 3162451)) (node (node (lf 10268893321) (lf 6420223621556246741008) (lf 10268893321) (lf 10268893321)) (node (lf 8634058124478159274122) (lf 8265105209906579554348) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16846315731) (lf 3473791)) (node (node (lf 15100813457) (lf 7822176175558769311768) (lf 15100813457) (lf 15100813457)) (node (lf 14765695186) (lf 8043735284817523802176) (lf 14765695186) (lf 14765695186)) (lf 2056439) (lf 774704902311346204))) (node (node (node (lf 13356032135) (lf 954870335600754742) (lf 13356032135) (lf 13356032135)) (node (lf 130853629149350) (lf 8265006121918684200988) (lf 130853629149350) (lf 130853629149350)) (node (lf 1925315) (lf 129753513033766) (lf 1925315) (lf 1925315)) (lf 3375405)) (node (node (lf 11745239183) (lf 1080980471888609364) (lf 11745239183) (lf 11745239183)) (node (lf 1581217) (lf 9150539916047970631720) (lf 1581217) (lf 1581217)) (lf 16175177963) (lf 3408225)) (node (node (lf 12550627467) (lf 8855211853688846254096) (lf 12550627467) (lf 12550627467)) (node (lf 129757137633420) (lf 7822347324439237607470) (lf 129757137633420) (lf 129757137633420)) (lf 16712130743) (lf 878287698908119056)) (node (node (lf 10847144912192706764806) (lf 8855220865286147522584) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 51133398278219) (lf 9150666030031676768320) (lf 51133398278219) (lf 51133398278219)) (lf 17249050865) (lf 1008895937198424092))) (node (node (node (lf 11342585993) (lf 981886984287633466) (lf 11342585993) (lf 11342585993)) (node (lf 1499289) (lf 8855446047466539712540) (lf 1499289) (lf 1499289)) (node (lf 16577798375) (lf 127556503011396) (lf 16577798375) (lf 16577798375)) (lf 3359035)) (node (node (lf 720655664502898824) (lf 1080987068958376032) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1876165) (lf 7084333445201925619756) (lf 1876165) (lf 1876165)) (lf 7449960527) (lf 3244397)) (node (node (lf 990879889489084556) (lf 8043645186436697161744) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 7583948817) (lf 9298122879135705120814) (lf 7583948817) (lf 7583948817)) (lf 8255266875) (lf 981874338628845584)) (node (node (lf 1333122667058085896) (lf 8855364980474223640600) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 53332555817045) (lf 9298122900026426048596) (lf 53332555817045) (lf 53332555817045)) (lf 3293443) (lf 1080956280485314600)))) (node (node (node (node (lf 1138823) (lf 1116999921515298860) (lf 1138823) (lf 1138823)) (node (lf 8633913991695816810658) (lf 8855193845887406506012) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 139103322218709) (lf 8707493781512778776584) (lf 139103322218709) (lf 139103322218709)) (lf 3375385)) (node (node (lf 1155085) (lf 1116998271643877440) (lf 1155085) (lf 1155085)) (node (lf 67623924883483) (lf 8855220874082240544808) (lf 67623924883483) (lf 67623924883483)) (node (lf 16175145129) (lf 120959433146436) (lf 16175145129) (lf 16175145129)) (lf 3211591)) (node (node (lf 10256777044238889312262) (lf 9150269686876188377104) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 15570878600) (lf 8043708252224643252268) (lf 15570878600) (lf 15570878600)) (lf 7584194665) (lf 3539321)) (node (node (lf 2214797329) (lf 6198808653873847435288) (lf 2214797329) (lf 2214797329)) (node (lf 8929206034056095482002) (lf 8265096210403906191418) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16980484317) (lf 927848735823216664))) (node (node (node (lf 2617319431) (lf 1080959579020197934) (lf 2617319431) (lf 2617319431)) (node (lf 25841409253391) (lf 7822203199355556839452) (lf 25841409253391) (lf 25841409253391)) (node (lf 876647) (lf 111060070252556) (lf 876647) (lf 876647)) (lf 3227941)) (node (node (lf 11611119757) (lf 1135020366734786638) (lf 11611119757) (lf 11611119757)) (node (lf 16980123821) (lf 9150449844055423057960) (lf 16980123821) (lf 16980123821)) (lf 15772246187) (lf 3408215)) (node (node (lf 1946378251) (lf 7895963147455695224848) (lf 1946378251) (lf 1946378251)) (node (lf 15906611403) (lf 9298140892434703007788) (lf 15906611403) (lf 15906611403)) (lf 24965480532) (lf 89620398759960)) (node (node (lf 1400995) (lf 9150341748868272947224) (lf 1400995) (lf 1400995)) (node (lf 47834326425623) (lf 9298113881832055013440) (lf 47834326425623) (lf 47834326425623)) (lf 2105473) (lf 878301993364799516))) (node (node (node (lf 22541666230281) (lf 1080963977066709046) (lf 22541666230281) (lf 22541666230281)) (node (lf 2506806) (lf 8265069172313467502620) (lf 2506806) (lf 2506806)) (node (lf 8929278100447367282850) (lf 1392682) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408175)) (node (node (lf 11745222791) (lf 1008923975214694486) (lf 11745222791) (lf 11745222791)) (node (lf 581699) (lf 9150548923247225389096) (lf 581699) (lf 581699)) (lf 16175177957) (lf 3539297)) (node (node (lf 1286173) (lf 7600842263873569800208) (lf 1286173) (lf 1286173)) (node (lf 5302181903) (lf 8855364992568851546158) (lf 5302181903) (lf 5302181903)) (lf 16577781943) (lf 783715955024183312)) (node (node (lf 100617059360903) (lf 7822257240352062128152) (lf 100617059360903) (lf 100617059360903)) (node (lf 12765561280206010400794) (lf 8043735292514105196622) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 17249018081) (lf 1116982328255512604))) (node (node (node (lf 2885787659) (lf 1080966176089964602) (lf 2885787659) (lf 2885787659)) (node (lf 16711688375) (lf 6715389554328785485864) (lf 16711688375) (lf 16711688375)) (node (lf 16040911015) (lf 127556637229126) (lf 16040911015) (lf 16040911015)) (lf 3506491)) (node (node (lf 87970662154376) (lf 1117024662070427760) (lf 87970662154376) (lf 87970662154376)) (node (lf 1630279) (lf 8264925065921484406828) (lf 1630279) (lf 1630279)) (lf 7449731119) (lf 3211631)) (node (node (lf 221207) (lf 9298023783451228373008) (lf 221207) (lf 221207)) (node (lf 50033618231379) (lf 8855446057362144362542) (lf 50033618231379) (lf 50033618231379)) (lf 16980599003) (lf 1080953530431176720)) (node (node (lf 15637749897) (lf 9150539907251877609496) (lf 15637749897) (lf 15637749897)) (node (lf 51133398294557) (lf 9298140914424935563348) (lf 51133398294557) (lf 51133398294557)) (lf 3211529) (lf 783720904101576748)))) (node (node (node (node (lf 1204363) (lf 837765199141748782) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 6715389547731715719196) (lf 1417261) (lf 1417261)) (node (lf 139103322218653) (lf 111059801817096) (lf 139103322218653) (lf 139103322218653)) (lf 3244315)) (node (node (lf 1206988890464952330) (lf 954876381639639118) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 137451504222362) (lf 7822239234749645635624) (lf 137451504222362) (lf 137451504222362)) (node (lf 7449976939) (lf 120960372670546) (lf 7449976939) (lf 7449976939)) (lf 3195211)) (node (node (lf 12282159251) (lf 6420169578360718196752) (lf 12282159251) (lf 12282159251)) (node (lf 12175328513094792527882) (lf 9298086849239174463532) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 141303419347177) (lf 3391869)) (node (node (lf 6509830161) (lf 7822122132363240767512) (lf 6509830161) (lf 6509830161)) (node (lf 5704933445) (lf 7822347334334842257472) (lf 5704933445) (lf 5704933445)) (lf 1056879) (lf 963877532842246168))) (node (node (node (lf 9597689991) (lf 1135002774548742190) (lf 9597689991) (lf 9597689991)) (node (lf 1360147563759878182) (lf 9297942725255005323292) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 1990885) (lf 129751768203276) (lf 1990885) (lf 1990885)) (lf 3162407)) (node (node (lf 5301739535) (lf 963886881576763476) (lf 5301739535) (lf 5301739535)) (node (lf 2072733) (lf 8043708250025619996712) (lf 2072733) (lf 2072733)) (lf 62129722712109) (lf 3359067)) (node (node (lf 6107389979) (lf 9150341744470226436112) (lf 6107389979) (lf 6107389979)) (node (lf 14832672909) (lf 9150666019036560490540) (lf 14832672909) (lf 14832672909)) (lf 8121147495) (lf 95668450910254)) (node (node (lf 2392104) (lf 7822194189957278826520) (lf 2392104) (lf 2392104)) (node (lf 1540295949585793046) (lf 9298122889031309770816) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 8658067521) (lf 878307490923020316))) (node (node (node (lf 1188972293469110281) (lf 864793393975787578) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 7986405415) (lf 8043735265026314502172) (lf 7986405415) (lf 7986405415)) (node (lf 129757943210180) (lf 7453367404769078444074) (lf 129757943210180) (lf 129757943210180)) (lf 3522863)) (node (node (lf 1187857) (lf 1135024766928781398) (lf 1187857) (lf 1187857)) (node (lf 1630403) (lf 9150566937645734903848) (lf 1630403) (lf 1630403)) (lf 16980484325) (lf 3260771)) (node (node (lf 10478164982626875817996) (lf 8855220860888101011472) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 131405532684431) (lf 8043735274921919152174) (lf 131405532684431) (lf 131405532684431)) (lf 1693423836756623464) (lf 864770297789153296)) (node (node (lf 8486285992611741450374) (lf 7896071238244798824472) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 121510733439131) (lf 9298113889528636407886) (lf 121510733439131) (lf 121510733439131)) (lf 17248821441) (lf 783718705078321192))) (node (node (node (lf 5033385995) (lf 927847087293972544) (lf 5033385995) (lf 5033385995)) (node (lf 1581225) (lf 7822194198753371848744) (lf 1581225) (lf 1581225)) (node (lf 9076870068535266164902) (lf 1720402) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440961)) (node (node (lf 5704491033) (lf 5756068777307456864272) (lf 5704491033) (lf 5704491033)) (node (lf 13893165191) (lf 7822239236948668891180) (lf 13893165191) (lf 13893165191)) (lf 16175194319) (lf 3482023)) (node (node (lf 1319067) (lf 8043735258429244735504) (lf 1319067) (lf 1319067)) (node (lf 133605092925651) (lf 9298239972726016966702) (lf 133605092925651) (lf 133605092925651)) (lf 16846250171) (lf 1135014318145765392)) (node (node (lf 58827026571307) (lf 9298167903037351002136) (lf 58827026571307) (lf 58827026571307)) (node (lf 68725987057693) (lf 9150666041026793046100) (lf 68725987057693) (lf 68725987057693)) (lf 3260685) (lf 878307491996762156)))) (node (node (node (node (lf 1597587) (lf 927848737299611694) (lf 1597587) (lf 1597587)) (node (lf 7315234829) (lf 7822194192156302082076) (lf 7315234829) (lf 7315234829)) (node (lf 9298167940976811344028) (lf 129751499767816) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3490077)) (node (node (lf 10537246859) (lf 963883583041880142) (lf 10537246859) (lf 10537246859)) (node (lf 1532077) (lf 8855274917277769089064) (lf 1532077) (lf 1532077)) (lf 7181262891) (lf 3457359)) (node (node (lf 14429905047) (lf 8264843985735028801552) (lf 14429905047) (lf 14429905047)) (node (lf 13893197963) (lf 8855392013067104190508) (lf 13893197963) (lf 13893197963)) (lf 140753663541484) (lf 3359103)) (node (node (lf 15100813469) (lf 9297861658262689251352) (lf 15100813469) (lf 15100813469)) (node (lf 761941) (lf 8855365002464456196160) (lf 761941) (lf 761941)) (lf 1720445434587955310) (lf 1134996726496591896))) (node (node (node (lf 11208351879) (lf 878307492667850806) (lf 11208351879) (lf 11208351879)) (node (lf 131403384971431) (lf 8855274910680699322396) (lf 131403384971431) (lf 131403384971431)) (node (lf 1990887) (lf 111061815083046) (lf 1990887) (lf 1990887)) (lf 3162411)) (node (node (lf 5301723143) (lf 1008922871206674499) (lf 5301723143) (lf 5301723143)) (node (lf 21475368992) (lf 9298086847040151207976) (lf 21475368992) (lf 21475368992)) (lf 1639371844329750572) (lf 3490139)) (node (node (lf 12550643867) (lf 7600833256674315042832) (lf 12550643867) (lf 12550643867)) (node (lf 120959836651660) (lf 7822257252446690033710) (lf 120959836651660) (lf 120959836651660)) (lf 7986667575) (lf 123156241842243)) (node (node (lf 56628003282983) (lf 7600842268271616311320) (lf 56628003282983) (lf 56628003282983)) (node (lf 135254360342678) (lf 9298140903429819285568) (lf 135254360342678) (lf 135254360342678)) (lf 8657969249) (lf 954870333855924252))) (node (node (node (lf 9731907717) (lf 954865386523361338) (lf 9731907717) (lf 9731907717)) (node (lf 16577388711) (lf 9298113862040845713436) (lf 16577388711) (lf 16577388711)) (node (lf 7047274535) (lf 108864805060676) (lf 7047274535) (lf 7047274535)) (lf 3326259)) (node (node (lf 10035172900632860393480) (lf 1080983770423492698) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 21743837250) (lf 9298167911833444024360) (lf 21743837250) (lf 21743837250)) (lf 1957999) (lf 3211625)) (node (node (lf 10805813389) (lf 7084387473004291375120) (lf 10805813389) (lf 10805813389)) (node (lf 130855776862350) (lf 9298113871936450363438) (lf 130855776862350) (lf 130855776862350)) (lf 2056315) (lf 954852740864573456)) (node (node (lf 2751782921) (lf 9150449835259330035736) (lf 2751782921) (lf 2751782921)) (node (lf 1126020867820241050) (lf 8043744303011894837332) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3219847) (lf 954855490918711336))) (node (node (node (lf 11476770955) (lf 963877535526600768) (lf 11476770955) (lf 11476770955)) (node (lf 2039977) (lf 8855211866882985787432) (lf 2039977) (lf 2039977)) (node (lf 1621357445551800360) (lf 1933420) (lf 1621357445551800360) (lf 1621357445551800360)) (lf 3547567)) (node (node (lf 18522734620) (lf 6862873421732043227152) (lf 18522734620) (lf 18522734620)) (node (lf 15637995717) (lf 7600923344060025405484) (lf 15637995717) (lf 15637995717)) (lf 16040911055) (lf 3277173)) (node (node (lf 1269903) (lf 9298113855443775946768) (lf 1269903) (lf 1269903)) (node (lf 133604958691475) (lf 8265006136212335362102) (lf 133604958691475) (lf 133604958691475)) (lf 8389615725) (lf 774708756306296856)) (node (node (lf 10994736881380184383498) (lf 6715371533333206204444) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 139103322218715) (lf 8855446081551400173658) (lf 139103322218715) (lf 139103322218715)) (lf 3408145) (lf 954870334929666092))))))
set_option maxRecDepth 524288 in
private def p28517 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x351a391c4f70a311c8617983c08e3f13dc29047198b6a1c5e1fb84228e271354672471189f2091a30dc18d0c351c2e0d68d74861b06b418647058a72354a37fc1ad1a691bde2dd84228dc30624650456d8ada1b820ffc07903fd1b7e10f8d128cb3127c32c46cd8baa147a361c2cf0dbd1afe0118cd08cff150c677431985a20c6218bc2d1062d0dc6169837085e30b3c178460d8cfe183233ec67f0cf9195e33f865682eb1b340ba461f8d9a187a338c6cd0d7d180e36686028c2b1b3430a40038ce2000a31ac6710c6917ee33885fa8cbf19c432f45e78d86179a2fcc6c30bf11aae36186aa8deb1bdc37a469f8dee1a7a329c6f70ca5192e37b864a8d631c2c35846f18e321c5a35cc7190d7119a638c86688c931c6432446d38e421b4a2f5c7210bd51ade39086b68d5b1c8435646678e42199a330c7210cc11bbe37886fe82731c1409c46a58e0a1a9234cc7050d3117d638285f489e31c4c27846a38e261a8a313c7110c4d176e38885da8d4f1c44353459f8e4e167a36dc72b0b3d1b66391859e8daf1ca42cf46d58e4a167a369c71f0b3d13c637784f088631b5c21846d18daa10c2314c6d30861189e36884308c471b6c21846178db210c20bac62702e9183631481748bd7188c0ba41398c2e04e2087c60d021d000e2f580028bcf179c00145e38bc6000a2f0c5e10005176e2ed8002862b0b4418a437385a60dca6afc1991abd34c60d68d309a6f06bc69b4c9b8b86326a68cc1a51a3108360d7820c842306bc108420f835e083a193c2d9064d0e2616d838883b306b40ec41d5835a07520edc1ad03b5084e0d78212871f0b6c1c7438b85b60e2a0e9c1ad03a508560d7821485fb0b5c17e4d7f89ee329a6b2c2d71ac934be0d78d2e8a4706b42914429881a10a26bec4f90a4135ee1278d0f01fd35e60768d77807e075a30dc4230d8e1c6430d81311992055c059808f01c9184e38586129aeb074c0ec846f04910c3665481d908d60c326b9c245019e031c03546258c4a05d26b8c0ff1a4b349416e463d8e1618f2359c6cd0d65198e38586629adf13e428d4d6d834203b26b5c52f05ba35a634487008c77193431d4d678c121c02121c5ad0486060a6b2c04708ea0bf26b1c0cf019600826b0c441002a075a6afc5c3084535761cc83a11919356e1fa8d3c9ab3031c65e4d57822a35026aac0c30305354e2dd8d5106de1adc35c87210e321b14357842302d60ed2310c67f0c4134f60cc8d3c9aa304dc2b48d4f86de0f426a6c4f509e6113a6a5c6c90e131c2c3844d49831a0fd42114bb397562ecc1b78bba9a8f11ac2494d458b46169c2c842e1859a03f469282e09a870b6c16a83a89a83153417c83c09a7f15341e04d3d8b8634ee2118cf5058934e6099836f079d34de16c84af089d10a60d184288c8b126c037843103fa1b6c33886449a6b33c46984d33802201aa698c03b03b133c6239846f0b591b862e38cf0871b0b6c1c645f18dc21b0c2f845ed835a11ac0ea4461816a08ea0e3c46104ae10c40e385ed0db534be257808b0425322e24d849f191534b61238d2b8a0213f422742dd859a0b72694c5d3085917a608a83be83ff0b4424f85e903fd349e0bb817d025507fe03c81fe8d131b0c3444ced998a03f2304c6c30c110b8e166815505c633b4692c68b0c1719c43054d23833e1684690c415085515ee21e843f0af532a623a8ca89a3f16a417983589a3b175c2154d1b89ca02d411c46f38e2e1c643794d19818e03aa68bc5b5193534562db82c285bf0b3416f4d13893601bc66781fd1a2318fc3154d0f81de1812686c56b0b8a16b2685c1a719ed341e2eb8d069a1315642ad85ac8cb301e40fe40ef8e221962074c0ef02f603a2683c1a90859341606480e69a07077c61e45ef8bde1a0a020c2d70082034c17e4d01804204ec0c14cff8ce61936390864c99fb1b1c67dc7190c3515ae2b6856b089d33e60d28cf7818e03b20ebc1ad03ad32a60d68ca8996b034c65a4cf58cf61b2e36686ca99e715dc678c4f30b5933be242855c99db0e8407f4ceb83be33a60da805319cf18b42f7c7130bdd339627c851e99c7171c2c84ce18dce18ba66fc4790621337635687210c1d336e06e809699b310c437187110da1335e2c1839f0a61335624c84be99a70a4c0c146e78e0a1b9a668c15f01c602c22f2c5e50dfe14c2667c21f03710b8e1d082e2999b145c28a85ac9997154408f83be999306340ba84230c461c843624cc781fe331631886078de2181a34ac6950e2217ca04cc1550131330e0848539024a155c660c6150d9a1c3265fc4f70a3d32f627c824a9977041c29d825b0aae19843908706997315bc1ef4cb780fe02c2291c46b03d6097402181d88a3b14742d285229963196438886fc8c6f32c431b4cb58a060d7231cc50306c117b62f686388d1b1c4434a45dd8bba1a32659c68d19631c4436e463f8e2218fa347c68f0d2d315e24d849918ad1aa62f286a88dbf117417845df8bbe1b7a32dc5e50cb51a3e2ef868e8bd30c5c2f486428d371a5438886e28bd317a434d46418e0a1902657c45f0901180637b8600823b046408e8020995b046c08b80208227044c08880209957147c22885209953011c0ec4ca786360d72652c1710aca0a442c28ca38cce1c8438a4ca18126037a64fcc27043e315264ec03f0086060a64dc1990585) (ReplayFast.packedGroup 6 0x14c2f8847e9e3b183435a8ecc9e37117423f468f8d1e0c5a77fceff03693c661d082e09e2f01bc04b4f15895e022c10a46318c62335a789ce3908fd1aa624f83168d271aa43494e3b9c7606da673cce703693c4606081749e1f11d402381da9e1b122c2ae4f0b8c5618cc317868d0bf21b9c18b809706ce12fa704ce0903713c2634482dc9e0f3bfc0dc4f058b6232ea6ecc08f1bb13c0e04b85f58bea18ba780c1b71dff18cc77ec68905bd3bee03f820c9df306e429786318dde18c277bc03b03a53bd62b286d28cc319843394ef3835e06b41234ef1870a0f0a777c5650b0939ae0108d631cd53bb62e98d909dd716942164ee9834e34a2773c17b06b93b96259851e9dc7181407e4ee189660d0276fc5a30b56146a042c08500f60d0276ecce7036d3b6e0a5857907bd3b6606180c5004137160d185c91b893b5e6d186e09a3b06a468e4ed58a9e0982769c1a708593b4629f810d04b537fe0fa8e2e8a03031c6ff850119f13b3e1fb81569d9b042429c83b49d97198c3354ec987ee2b226ffc2631bfe346403f80c705320aa47078213087a34c467c4ec787e20fbc5fa4ec5831a04cc1f58d9b9b36108a737c18d1cdd3b0e0838ec18a76096a75fcebd165e0fac5154ebd87d20fdc5114ebb98fe087c6184eb9823e0f0a75bc193024903c607980f10305140612482450a0209dc1318d308823067c20884269c9f034427b8e4e9d6b050419083e0995716842b985771956113a759cbd506ca25f2758c36517413abe0bf82ef06aa0ecc1b683dc9c2b0fcc69e413b8836385409d80209cb7084427d8e5a9d5b029c0744eab8a06034c1af4ea19d422cda754c30105fe07c26efc1f51bbd3a961488ea505893a9e1488ea58cd219d2751c07f0c953a8659983691291192e25382108c8f13940fa82210c8e192c3268679047205b46d24e9f99fe08e21e9c56907a538662048e189d3b07d411086470c96193433c82390b2e0b1274dc1951a361704326867305853a662b48e6c9cdf04c42b483eb052239bc0ab4dd385ca10642b7831b1b7636741ed833d02fe0dec2648dd306b53a5e06781cf04953a5601180b09d270dd41df4e7d8a0639f2748c18104c13a3e25682129d1b05bc1484e8b8ac6161209dc13b02cd3a2608481749d0f047c1e04e85822a0f02652c1f519493a0e0f98d869d03358c1254e7f85b60b641ee4e7d81a6092a736c1f51a3639b41484e7b996a34bc6c34e79864605241f04e77881a109a739c31b1ce539d6086853f0e5539ce2d085a51ce30f840bf835c9bcb37940ab4e6f8c3e19ba736c6690c9d175e2eb842c9bcf04c42b28de702ad39ae10182489cd304543904e6782660f42732c17f07c108061008d8781a6361a731c5df0d0538b60cf8e2c9cc333440354e5f9aa6108a72ec17f01d9396e257835c9cb30db41d44dbb8ade36ea269c4d30a3d395e17b835a9cab33ec0ab4e538bda32a41874def842208342578dee9ca31ac43644e4f85ee0d7a726cd2f0679392e1b783cc9c930b140ab861f0cf5382670482dc9c8f174c3894e4588f2012c1854e43891e13dc7134e41820a093c32d85e2827b04ec09e80208ddb041c09245fb8bf61bb271fc5490b5938f627782389c77120471cc5df0c5938de313862a9c6b16941254e3386ea0f7c2d383be9c63176c31581b89c5f04c42b282909c5b174c2154e2389f2031c2908e2301d938ae2e98d209c5316dc7124e278baa1482712c2c50b0a1bc433a4e2383da32f2710c5c71b31387e0fa82909c3b0b941884e1b9afe0c6c06880cd07ba0df401044178b92105a70cc56f1c2f05046dd4e158156059a709c48f0e4538462e484131b21383e122824b09fa084a706c4d11bd536d620985c91b69382e16e81b71c1318d43454e07858638166c781249c0715e41f14e01891e14826ffc06719f137f629f810d076d37ee26a851c9bf3159409883f70b6a063436286c70cce33ec378829102ae1614037849b097e1b8c31f80ef0c4e07f4127853d09da1b4a6fbc5731be537d606280ec9be7050c14b4df1840209226f7c14b07c137b626a8deb891e14726f4c3270681379e2c28de58c421c726f1c06701d11c7e247871e9bc303240764ddf826e15a41484ddd83be037a6edc2e506110f4e09b83d29bb307cc1154dd782f606040954dd580ca35b26e9c2f5089d374601d81d69b9f13dc0648cbf01d60ccc1ae4dcd843630ea6e5c4df0a3d372623581d69b47368c1624dc78212049220bc19f082e10aa6e2c4130855370e0a083e09b8305fc0734dbf82660fc46dec56307a536ee18d83e09b73087c6678db799c213026dac1a9085536ce18d8cb49b63029c0754ca58aca161465287150c9a08e2690c19f1a4136be0a5857907c136b6179835a9b570bcc1af85ab078136a60f982489b4f062c6d2c5c10589368e301867a9b43031c1244d9f8c9619e26cec4d70b21366e67e81569b33134465f4d978266055a6cac0c71b1135a609881568a6735a42994d938b260b1237dc67d0df536460d3842a9b1f185433d4d8d8b06307a6c5c1330ac6353a6c4c4f90491361e28182489b0b13bc11d4d838ac60f426c0c6b1076935d621185851aa71bc43634d35834610b2689c0a702cd33be36986c499a300dc01c818299431144249472b82ea1b5a394c4f706bd1c9e007806a88631bbc218472588a2)) (q (ReplayFast.packedGroup 6 0x3f5611f82411fa9334e842902f19a542562548210a127021c0c1509199e2076a6c0c6c906da3602847c8950a5621f2846c17f07bd422e02f80e89cbb05dc72e5089835e22047eb8856a0d305e4834508799463bba677ccef0f2d33261f581331991405e1fb90171d9d4216254820ea1071acc33d5081801e033c707504d880e413283fc5391a9541f6074907b86720c4283cc5a50b563c3283bc3810a5141d60968296a0e70cec28e5071887e1114282506f82f20efa836d009143d41ae053841b1f6a059a834c18101d5419e0c080eca0cb05f465c5063888e1412830c2e50759417e1b68ecca0bb0dec18d83daa0b7128426e505989523da282bcd8b0ac6415635c86d8a0a71194249505185e640f27c7c4ff1f1d413e2d285ab09221572826c37b1f4534060898d00a097019c68550498096330a823c5a90b560ddc294504585b60b5c1dd47818efe1e04227480f901a203c2274807900a201c227504387fa0f6a820c2fd008a098281fc1af035a3f2a81ec377077540ee1bb8ccaa073068c69450378282059a81ac0d5030540ce0c68918a0630194074502f8106084266eccdd1d6d40b60848ff0a05737fc09886690c493d6e0258f5a9cbf397c7774fdb8a763f6c7e65029890e408a6bccdd11af1409e0a0840b07c1409629d8ef4835306a46945023899e1472810c11f04c132ee0de8cbaa03f04341da447f88fe383a80ec5a50b56157280dc04b03e124fe1b48363127d40660c9818f1265405e67e8422a02b00f41ad4db1833a36c2809c5b507e6108a808c3fd0849403e0bb83dea01b0dbc1da500b99ba0492804c3f71a79401e2068424a00b3e1419d8d90a00706346b450018a720eda218c4310a613f567ea81828be300c42f88f1a9fff02946564ffd82f20f027fdc6b90ce93fe61b18a7c8beb3c5c2fa81b49bcb04cc6f28e8a9dbb00bc029cedd00a53fde6b2804104893fd62de8ff0925724d44958ff386c624ca7f8c1911c0d3f7603e8fdc9fdf059419e4fed881216427ebc14b052d3f4602381d68087010c7eb4637805e17ba23fc0cb1fa1071622f81c50c6e11fa330c5bd032219827f5cf8905752e7e5cf836517813fa60c88f3385863ccc2ab4fd582fe3f541224139827217827f3c40306ea0e8a7f2c53b020e1caa7f1c523030500e601d803904c13d460028f509fc30b9c22b4fdf99520c227eec15901613f6e77a87069fb3158c3694fd784ba0762330cec30cc20b0a7eac293010e383a7e9c40d1a393f4603f824481cb060407245f18be2014a677c56919dd3f3e00b80b09f9b14ec2ab4b1386ca2c4a2f7c0530bde0b7a231c4630aad3f2e06382449f9308fc2824fc7818e3f160ce80ec9e5b3cb407f4fc3874235aa7e0cd2f0681398e73182de9f7f117c23f42d385a63cc276bc1951dad39ae7798e6a995716a46554645843a19127d7c5491f5d3b3e0c68ece9f3b11947ce4797831a1e5a7c1c3eb1f053ef60cd812a9d8f0fac7634d9d883236726c5c3ef1b1534e61f78d389f6708747d94ef18a923bc275ac40b1d693eee0c58d149b7710246dd4e178816385a751c2271d453ee606487289f6f09dc15d4fb582ee05fc075413f827e0a5a7d9c06f093607f27d8ce0f04193ebe226844b023a008417d83c09f5b0c7c066835a9d0f15447434fab88ca119c2d64fa7880e3e9a200c4011c593ea603f807b04913e9e1ba8fa29f4b147419c80e89f4705041ef4fa1833e109a7cfc5ab0b5214a46a64f9d894211442274f9b818213bc1a84f99983203746184f97833a03140c14f9584d209fc0ea405183be339c0284f938192060a3cbc3eb08451e563ca8797089d3e460c58195032223da7c7c4fb089d3e361fe831b1ce610ac0bb817b07c216a41ae4e49831a170c7244f8b80fe084a7c4c5a50b5216427c3c5c50ab93e160d380ea9f0704cc7c0c18d02ad3dfe0c58d689efb0bbc23c8306998f331c0db4e39843e38e27bdcab315860d8c5624f4f9e9e29627bcca0506c628327bbc6ad0e0d3dd62dd8ec49ee72f4c5f8836512f534461e383728cb306e468886589ee33bf432e4f139e2606da7a5c0ef0c4e094424a8f4a9edf0b941d44f6d85ba1a04077824f1d860b827b5c1e91a613da603f82109ecf3d0c1834f6586ca2c5a675c02f19d53d8e1a582f0838b117c01781e303893d8625382129ebf34f45394cf599ea357a7aecbed17e60fac52e4f5b85de0c2a36ac4a709b911f62ef847c88c71c2436a42f1806a118c1784f598b0625fa7abc5e10d323d127aac1930b76108c6a5cd4b0aad3d4e04584af064d3d4600780b0817f02ec05f85da9acf03f46b385309c7b030471e4e9f818213bc74f42c18b820b0202bcce700ad3d3e52f83e914ad38962db85631c49343e07e8d0f04a1398e731847e9b8305dc6e04f4d8b9e36427a5c28904253c2e03884991e15181e30385f68d571aac32e4f23842210f40eb4e399e4638e40da4f4980e2025a7a3c14107c53d16038831789320c5a349c3730d261b0a75cc5511d713d0e17e803d06213d060db824f1e7f03bc3154f3d9a2a3cee2f586729b6f36dc0db4f398316392279bcf110dad3cd624d84c09e6719f438746e98dde1ba2798c2510cbe188a797c5bd05853c261278f090cb93cb62ed86049e57126c25f4f29843e06d2793c1b31e4b338425f4f2388ba3c86287847e9e3f) (ReplayFast.packedGroup 6 0xf062a283c0a2a3173c212514f894a0c9a8a6c4710b5915ee2bd8faaa297349c0b351499de600846b1803b0495451e0d6824ca28b06541625143836e331666280f89b4706546d180dea2830b6416a84470872137419e513f8742318a89ec4151f4144ee1cf83a118c931e6219843d09b90e5e632839718f144e60c480931bc944de25184dca26b16a42d0851aa267120c243856aa26316a42d0851e9d4b07d42e084e5226208e40b681711d4944c6327864d0cd219cc14881691b49449e0d191258b9e10b2883c48d21c7173429050b788a210f42518d09092542c60aa8c34a14f08fc89750998b7e16d45e4507195be0fc4506504d8432314a382c3e70e093f262548fc8a07b16ec8584fdf831e42da7e8c5b9214d3bc62a4903c9d6b173c7694e418ae2413270dc4751fa1327e08c8ef0986f15d475a46e5820e390231bce7f1c3512ee25d86a30dc9119615a8c3708ca13e487186370a3a0c1487d4c3789a21192260d119193e086461b446588ca3e2431b9099056a130418083292151130683886372132140c897806508ca3e242be84c1060642a4156833120d244942aa8fdea1ff2bdc0de8aea89834264281846521c615f418383530981426615a85ab0c6e42641828f8721fe01942328f8920e20ab4892833720d1426684c85550afa3f7a84cd071224e0ab4151863721fe01948299125213205e40c09106a24f16ac7c390ff0c6e01640329071055a4494143811f21560c1a88ec1e7223718f433b50ff88ca4474838863718fe01640eb822d1f1243fc198911aa20f03ac063847ea0c7049c0c14465855a11927efd10718c53dc61798e8688cb136c2c7846490bf31f4299c1e1188111967b8863700ca41c42be85ab05460adc42f82870aaa3e1c2328303060a14ca7e5cba914860fac5d34533875a12847e590850a0a42a41998fdf073e14cc8934fdfa20e31927e5c0c71f9611fc697833e90bf3dc42d5826103020a8c259906918f6023c23f8339073e418c1d6885f1ffd3dc62c790710b5218dc2d286ff04d241c431b846f19420adc02c81d7045a44747b88339065619666278c310cb231c27b8c4d720e218dc02c81d70a0616a42d286ff04a606b402f8307075a0b5c6b28d2b1fbe0e147d7809d1ee144be01d81d6a25b05f41ef4ff99ff229fa895c3d50a5144a661a81e118493dc62be8f71073e322c893cc4b185608640aa8a1e9ee331947b8824e8cb3086432c5125850e448e2d58260a24311bc0ea4fc988de3f2288fc03100a5447611f90e2a237313c36f8c30a233086c64f5117990a44560f28c1e9ff33fe453a46a980f21aa231bc63701d1444e513910d86c62872299c53305bd43f658f8b1d06c62c3231bc0a9221a43f431b5111834204aa31bc637221a13e482c857d0b5216942c8833109831304887c3a1191714c4377868705bd13066258c691916086c26081b8a21b134431b510b872e0b82882ce09182918de31b910521fb16a42d283370b213f7e2d485ab03ae14a46954637a1fa3f7c06b86369fbf41c47ef846f20e20c441348492a213031c6bc41d788de075a882d0fd20e215f406b833906220c2423284930aaa09a46548c19220a441e16f86870dde14b2882cedd1879440e0f08e3aa1fb0ad417390fca203143c60f50fd89ae43f287fcc71189e43e432c50fd886a0a8c7c590fb98c60b7c3458635037243e6627821b18fd43de87c90f7183943e60f281df188943de0f281e1182143d660f821b18253b760ef8edc8c6f18dc879cc1921e3077c62050ef83ca014a028c02f00a143b660c81e518f943ae56d90e99a7a2ab2873d021050d41c6033907101d1438e25482a3041d41c603385a520e216a42c890e3066e07ac18850e5847e4252871d0711f12077406b83370c6d1306319862f0d121b9c16f90df0981438663f8c4f18fa31ac75d849b059e117471b81b8a1bf086c625509f895214124ccc999213d43763338ddea14b04c479c466d8cda194c71e509fa14a427a86dc0f1071543660c890d78a723cca86ac1f51c7942b60cc81910f3541c683880c709b6019c0748339013a0c4415181eb1c1d41c6268806720c603a419c90d520e242b47ce8310a1ab019c13280e9066603241ad82f721220ce40ee80d70c6d217e42f887a8c6f310463186371831434e61885f5189d43462e08512a19f0c6c1ad50cd8b82144c37d8da4a19716641484fff813a3ffa2fac2190be9217e3fe88c31042191c42f50c98a720ec2863c2d705aa0c224ccd0a50322062c4cc50c581520d02861c56302660fc41e850c181523e124cec19103162672857c4a9042a42bc0418182a17f10142c850bd89aa427238bc5b10e2d421e8438e2ea177350422750b18b7a42c285cc4b31bcd42de0c88187123129161f48a44a16b15fc3694ffd9ffa10b2859c53b1e65339e206833c80ab339c02a438f88060e3c1d450518b5641447c750b18b622f1272fc3f71cbd42be04390a2a15b110c2248504a0c70b5c83150ab88da0bf2831c2d920c642a6064835aa0ff41fc21150a78b7616f45e04f338b7a3cca7f4c5bd1fd142960cc818d03262652851c4a9042903960bc80e4a13310cc84c50a194960fac5df506782f2419a84fc9db030e291a84ec1af0455426e05480e8a13310d428250638882418a848c5a90b4a424203ec07d00f6060a84bc0270161))) (q (q (ReplayFast.packedGroup 6 0x3a2a922c2d505b6357291fc2d705b614ec29c883f1d7221fa91cd2390eb248cc43c923f06ca221a921c08f068145ae2e6916aa483106443e523f8eb2174c91e8ce5082622541fe88830ac638ac3db8133081a21f41f284d50fee45b430c86b707320f4291ece2b00360b5400682d9067a0cfc26a80b0a4770b5c16d8115077948e69198879111a0d9c3ac50458a8a41128c2c2d905b615bc8c25237881648b2919c503246548d642c85631c06220a919c2d705b2034c1b0523185aa0b6c1cb522f89ee0d62916c1411cfd48ae16b82d909be138c1b0889aa45338ac0579140a44f0b5c16d81070212211a31cc0d30c714896259833ca4470b5416c833e908f211c75c88b6a307122c8c15221995239f281bc19b206d487e1fe91708d0b1a141b5521d88120c9a90dc089064d486625084a30b59485e0838eb6a42b4024489503580fa40d2909cd2b089e129c124521194b62eac5f8920fa0122fe2906c5a10a51482e09e819d030603ac04d8caca4130f5420f52078942129c6d05205996a46d2589c94716262cc2901ce8f059216b2900ce7b236947fe55d836515b547f6213842502f616941244cb9881232e28fdc5cf1a4147e67d48e94a3ef0de41d4447188e2151417e51f588320eb28f9c5cd20f341e429051f18b4609828f7c2a1196d479e25391e68d571aac1284d2d888a34b217cc2d705f240ec22751ed85ae0be408c83bf070a113a8f5c5c70a410e3e1c783ac93ab273c4ea51e98b4616ac29051e79ec2083c041824aa3cb3ea48a449e786ca279a805c1092016400266ec10919ba40028f1ceb5224e01aa855c4f721554786063824aa3bf03243524227894e089c7c551dd8b9a122c6be4d2589a2171c6b746f38de6144a080cd25020140862a89020a3b70bcc3514d2d840a34b28dad1b51ac947660ec85ed007e09228ebc0b702a319ec301817502a2037a8eac3f11bc945ee10680cd22f5474e07786270bb6070c12751d18b8e13446724ea78b8e134475351cf84c607628e6c0c71b61472e0478ecea38b174c26a851ea323031c7c290c18ba63bb419d851ea053031c8604ea7891e146a0a2c14506fa0f726d5c0c91b560bcc07283091bcf0cb48544db5820e18326ccc5b702660fc479c49ef8a9609824f4cda702623a9a4f1c6490c9d273e3c8827b13dd27360f185568f23273448282ab132e0aa44db809303121e443c98d9913e216c46da89ed0baa341c4f583f706ca278c27b8cbf2052148425984c70906379c89c844f139e27a42b98527232136d64e689050556265c25c836906ce27ac4f18f8d238a44e44f44d99939a24146cc89ed06d236d26ccc5cb239636644f151cb939a24141b28db59b6a27aa7ecc5391fb147161f28d1c9d1b31e46504dcf834a373a4e6c263238a09dc15489b7139a269c13d82990a0227bc4e789c10a7606f47464ecba24217b42904e8d8aca07d4746817102e60a44765825aa39308348e3c08321253a360fa8565046a194432786630cd23a3412d51c5855a27c28e1c47b03cd47060c8915a891b123428e51bf867e453c1a350dda1ba19ca8dec4b91c49461e10f9186a37710f421a84929923324464351b9888210e424951b7888610ec2495147835e451a8dacccb195146ce0c88195121545a633b87090d62184c1b485bb200204248b3915d1d6e00c48b451b180de176a303c60701f932461ca8c90a35f0fb46a84e6787de399a8d6c5950b260dbc1da83d10d721aba8d5cd4d0a41366e0c68d9a87ff17241ff8424a327173c80841498292464a8d4c1151f79469e33e82c4a34b10348b851a3881a46860d38426a3230c6c1ac919106b9467e18d82f31cc9467618d8e70a3370c6c19e51998a8a1c828cbc17b08590eee17983baa3170b648c551618b4a168c8b0519585e639a42d58358a3270514010519182fe0d541f143bb877a0eec0c085ab06bd463e0ce8d04a0df44942a2906ea31b17242098424881f1724207518b863a113a8c4c35906b616ac0c083c29ccb0d641ad85a91cc9461e7858cce9c07052c701518588120f6a2bac5710aea113a352c4f706b91a8e064835e88cf119c2a4844e8d231a9434846978d461a5a8c1c5cd22c9460601e8306a2ff01ec040835ca1770b5417390baa2fb174c212517ba10a3c541ae51798a8e16b28bbc18f009e330a8bac4f9220d45c60d184269fc716941af41db993a076a065c5d509f2032c2904e8f852a3a3a2bdc4f9197a45c412340cb89f2175428f84c71a3a13e42ea851f0b1e09dc14c80cb07fa15ea067cfe31979032e27c826305520a640658213048e092406781d88197003c06581d91979149e29385250b5945ce2a485ad0a4e0f0a8b8c0cb042545be23581d89947328c14846858d4a1a128b6c1890126055a82ec57120b945ae24585189b0b03046c24d8f89de06f423046938b86066416186770e1214e42ab915b0212363c29c85c303320d8c2868d3d058619dc33986b10da6400476683c900621a4a8b4c6770d6240041b28f1b19661b0a2a0c5430a82113a8b3c5390aad103e2078424a2cb15142ae51638a8a4586179872103020d7a34acf490d2a3d128afc5d30a4145760278d8f9d6e363c64d515b8b7a0b0c33b86b107323b32800c1092001456624284890ad5455e2e28590a2ab0bcc755515389de19dc33d86730d623c4436983cb0769) (ReplayFast.packedGroup 6 0x136c05844d38b8e134a707c2ad075d324e16b82db0a72324a2bdc2d705b614e429d857a9bcb3bb416a82d9067e02a48a04d619c8a3fd244fc47b22cd210e16b82db10863ae444f4cc98b6a3b1264acc9b00291d3616b82db0212041c3a64c938a761d32464c2d705b614e429d924c912b13bc79b47fba1f21fea448c2ab075d21f616a82d710f922363e48f7f10d9221e08685ea9107138c27288a7246620b243fc0b70ec521f6183830900d246e243cc6731b49217600f88f28e0719ec7dd46fd81263ce2297cc4f043230c21cec2d505b648c41c9839d1919000e92287fb042e431c00d844705960b5422082d705b235ac6438c890a5e1bf438180ef049e094412982891ed6084c6248c59006a01e40014859a48a350c464431980061a7418c483f80e238c240dc5b519911fee78387fa8dd7126425f8efd0dd51fee16a8c628fef16d480b47b788ca36823c5c2d505b20b6c64483951929146e23c851a8e9b215475c88d68c1b107419e458f896644621d7c58f110e18341d7889505aa0b6438d88790eb21edc0c687fb0e9a0cf443f8419247621f407b878a8eb3461400d82d5083a029c8df474d8eb2206c362874c8eb30ebc44a801b0c1a1c6c8c288830b1e221c16a83e507d61fdc8df474d8b1e221c3ac878b0212183438d874d075e22548c2888310f20b5416c87fb08460cf48d692409037183438d874d002a206c43c80c10eb217ac084878a8e9b0ebc44a9185110604cc09b874d0f6d1d663068065218d1c6e16b82d9215118361d7889500360b5400682d910b2183438d924701611c6e38d8887075e105c44a460d8c1a22343ac883f06d2221a42cc3af112a1c6c4438413244520fe1d7841311291d3615388588e3720fc3ac460d8eb20ebc44a860d082620fc443460d875e2254268860c875f1d34259871b110e0b5416c883f075e1d6241fc36906ca223400f8878875f0d041d787f7814e1eda3a6c85d0e9a223438d88870b6a0ebc3db8f7505aa0b5c16c801f10f20d943ac80a7067e0f942c287150da648fc448848b060d1d3638d88870e9a0b5c16c83631bc91d361b487588e370ebc3db857d082b0b5416c841524520cfa306c2d505b20cf21d7cf75002a206c16a82d90e36224491f85b110ba411436986d90e2a19a46ff87f7075e06243ac80a9218a0cfc25983e50b090ebe822871b112216c47ba885d002a48fc77088870db604c470782d905b61834081874d10fe0424086878b107e0ebc44183fd07b6169c13082711ac10ebe38d8891247e16c47ba885d1dc2221c36d90450262383c306874d10fe1b5c338857d05ae0fc41e8908f075e10346495045a08a061c3c590b9247621fa85cd045030a1c6c44885b110ba48fc16d82d910b2380c4418ee1110e415c73b887ca08b3dd416d82d910b2380c44181330e3622442d8923f10ba1b6c77088871c1e18343a6887f0212415c3c591a510f91d36081874c9eeb0b6416d856524693b8642e871b112216c491f82d905b606341fb84230d8a1b2c36b8ef52469217600a881b05ae0b6426f84ef06b221e238dce0f0b1e221c2da885d1106411443f8cc902121c6a707c01510360b5c16c80b501821d646f2d0a910f1217642e82d505b6100c1d1485d90fa03dc38dc2810f15163e2c7924510f9163e206924e803f0b5c16c922e802b0054280885d111a48cc43c801f20520d8c443401f803e00542c785010576007c00a858f0a02225442e888d0b6648cc43c84e30f6e10e422382d505b20b6c70188830266158c1f8829f0fee137425c8e8b0e361c5430f8341011e3e046f28887030e1b4c3c5923f224e2242477c4b3248521762c78015003e14043db8713110e06346ca81f3112a0b6416d91dd11221c5c362866710ba38bc4418e0310b121760c687170d8e1bc41fb85b505aa0b647ba808f1dc11c4e27c9190803f163c00a8713230a0a7400d82af018e383c0d2801f088205340c1804303d203b2389c85d110e1c4c91988790ff713443fd485d9c220052389c0151c220b5416c871310fa106419e47138e26023c443858f0f6e0fd40c6923310f20b5416c833d0812220c7c18cfb0d8e1bdc44891dd0ff70d8c446458fa39a00521a2c2d505b2029c20e8344802b48e4477858f0029032e05884c0802b005491987fb01960aac3dd83650f911fee00a923305561eec1b387cc8e8f097c0ec458fa47223bc2c782a90e8d1d3616b82db07791d1e00a8747029e006c00680b1089610e422382d508820b643a6923306ca1fea3a6c807019613741a04747829e006c00680b1002a48cc16b82d901261d1c065874d114e30bc1a58c2c8e9b024c0a7801b001a02c40c483e5088e0d9445885b50532084c42e90b909811d1e0a7801b001a02c421c844709ba1c4e16a82d90681163e15692388af7213475c88d0802b00543b680cb055215ec20a87468af7494400d800d029e02c43a68439088e15f426e82990036111c10984c0802b494c3b8871324a61dc415580150036111c220800d0e9a02c414c857b042613042c78fb7239d494e91983630eb94946156877691df48e4155925091d3494c47485bf11dd494e2dc85bb11cd494691c801b001a488c15480b0a49f0b5416d83a28e271754389524d8f5e3ae43e0524b8b7211ec8bb5249a4920fe41fb88c0a4931efc1f987c8a48f136c19e4ee19dc2)) (q (ReplayFast.packedGroup 6 0x1ecc20e839c801b0b2c00d8d43001a03dc430400d85b60b64701829d068a00346a188bb072b0fac69e434581ee0b2a14ec015053a0eba16bc2a70029003600a801b001a0a8c43642cb85960b5c00a91850036350c43088690f0e0dbc91d88648597006c6a182d710c20e8416542d785460052165c2d505b63232006c00d0029007e2b08628802b006c42c8d4305aa0b6416d82cb10c2233470185b111760054460801f11360b5c3df841f0c1a0cfa16bc2db05b2380c45d83e905aa0d943b180a7068212cc6a9829b075d00566a182cb119a10543df8d4305b60b6400d88611c0622ec099856310b216c421c82d505ae0d143c99227030e0e5444d8895104a00546b08f32872b061c91382d705b20d6c059857a868b40e443e42cb87b6216429587d305b60b6400d88751c06238c0998d43073a107c1a283950f160b5416b82cb06963242165c7d305ae0b6416588b111ae42a41ad83590eee02cc2d281891a6a1e843a68f1c87b70a8400d88590a5621d21a2c2d505b60e6464642cb85ae0b6416d918924761eec07b878e82d7119428f401b868a05ac20a801a82d705ac00dc01b10b20b2c6a1852b0f7d05a60b48ca282d7350c0b583db118105ae0b5922d0596350c1ed88bb07d234f4448416b87ca216416585b10aca350c205816b07b610e44608d3d003e00541d7889b104a13bc36b86cb0846064c91d879082d70b2c42c852b10b20b2c2d885651a8610e446088bb116e04dc00f889b02d619ec36b84ef192a20920b5c6cb0d6619c42118dbd02d60d2c1db401f8e36007c3b18369118d0f6e42c852b05970d1400d87d3246e0d1400d87d3059644f447642cb868a238c00d87d3059621646498d43119a16ec1f3870511ae0f6c36286cf0da6111c33e8c94888f111c41c43db8dee064c91d87a085970b6416d855f0ad23d1c471401b9a860d1400d88cd05960ebc07b82790f410b2e42c834500360f6c476818d0b76350c46682cb1a75111e27784e510ba22c21edc859068a006c6a188cd059604c425f83db0b7216f447983af1c620ff44718447235a04343a6885504da1e8225fc2d905b6157c2b4904311c50f6e42c83450036350c46682cb19260b5c16c82db07b622c4919801f1f1a20e4479918911c6139428d88d687b721641a2801b1a8623341658c9302620f6c4798e3107fa238c25f8839002a13e438987770dfa471440944bf82620b5c16d84ef01821b6c36b86711aa2235c75c923b10aa1e840c38db487b721641a2801b1a8623341658c9309c61b5c33883db0eee37941fe88e31aa2111e46b923b01ee1e821edc859068a006c64984e30a0e04c40c480b70e561d3443e87a085970b6416d83e507de0fd447182cb11d9006e0a78d4305b20b6c00d83e524920fc41fc88bb059739fc1ed81770b4210aa00dd2451a86006c3c982cb031609e41d742cb888e49146a1889b087221642d88657104a00543ac84e309ce13ac8d38d43248a231c00a88590b6204c416586cf0e3a108c77788c10da21c4c37387630dfa12fa3acc5b10aca1b6c33e8fba8caf159409882d505b213bc36d86d90c421bc40ab88ef1ddd111e00d9245087221642d885650262350c16592330e36007c4128763118e062405a84e50db6188432b81571a3608ec03781fb23a63b8a00dd245087221642d885650262350c0c392270036111c4128895113615ec38d80b50ec515ee16b82d906b2137c39544479a86489c0c39233002a226c69e8fbb118219ec0ba902910fd006e922843910b216c42b281310512350c00d844704261ffc2bd8825002a3eec37e86730ec61b4c063922b1b2a231a2bdd227030e04c46ff866f0c3e3c448b6889b0e361d8a1a2d1850689146e82a8d50889706446d2443990b2350c16b82db10850d161a2800d85aa0b64209833f001a0cf21a2c8590872112c46d85bb05aa0b64268801f11460d943b48341068a0cf404787c507ca04c46cd444b88722164225857b09a215a42e3828905aa0b6419e834107ca10740478e0f0b7a223430c8dcb0da5112e26888591a860b5416c85bb0896146c3df83410c1b023c762451b89a20b5416c860c8897134416a82d90c1a0f9c42c87050b76007c26885690b8e0b5c16d844b11921eec3e08eb90f5e146c00a87ab09de1b4c36286f7032648ec3bd451b8b76357c36486c50e121b4c7e684df0a35112e2258d5b0029112e26882890036111c10a87fa887321646a182d705b20b6c4748439118e239c46f870507ce234c2258d3d002a20cc27791891155112e16b82db0e0a234c75c88510a7615a41f382d919de1b4c3e686c50dee065c8c487590ee110e621c88db06c6228c38d83690ed110e647488591a860b5c16d85690eba15ec46088830dae167c338865308721d944268eb911a20dbc733844a8ecb23a444188590af61b5c3598d4311821104468844b247603dc3ce444b8f92229c3ac83670ed911061b7901e8873112c21c844705aa110416b82d905b648cc38d882d0eda346c0fa880709b6462419e88d107ca35423aecd4306d21d7438d876509c6139444d881f07ce34f400a476591d20da43ae83630ec9210e29c853b108d1d9638d88591a86226c38288430a7633bc3ac87ba8ebb21646a182d705b20b6c3b187050eca0d8c8c4875c9aa716d46af8d531d1538c6776923c801b006c00684171c22) (ReplayFast.packedGroup 6 0x1cc439d8d990e79210e0c583f11b3208747124839909621041b1884e906f113400e838e8f7f06f43df44e1883613823fec7fd068120d61ef91be906716a42904817831a205a3fbc18d0fed20be2db8eee905b17546e7482b8ade42fa40acfd5102920a62e79006904f17546724825833246ca410c1951b49207e2e19098903b100c82e434580fe0d1240cc003045a067c6b148178b6a397a31bc4030c6d20562548cd29027079488f4717830e1c5a3ffcd871fed1ff61a3840b064d1fee0fa82a110d51fbe15587f48faf04dc74c47d381920d723e6c1ad020e04243ec90210fc11e6e0d69021119e0424133879a8f93023c3e2c04f01bd1f062a28f868f7f326c3ddccff04751ece42b81310f691ebe3da83f711091eae442875506ca21da0b4c5650b6e3bbc0b48e288f531eac1fb87a88f571f0c1f487c68f530fc446c47a18abe158c2b290888f3b19cc326867b016a0654230879384b205d23c8c5b7228a3eec3a241c7838e0a423c7c19f04ca09f413f87f10efe203429d8661046308c4369422f845e17aa379c19f1112220427286f28f1742b444281930f111e1e05380a90f491e0e43983e910cd1dee29c86d28de716cc3794777831638a2379c6f31d151dc63d880930ea51db61f283fd02ae04cc3f141c783f6071a3b4c217003206bc00580ca8ecb02bc84e476389ba13023aec255051b09943f84245851a095412b872a833f067c0d681af0e22091228cceef1c4a14623acc2e506811d3e00c8449068248741a3474d8a6a098239bc5b7228909160cf82c9207e091439b876f06ca22a2122c19f207e09144728737848a067c16487370df71bec3b54737848a067c164871d86d20d9c452471b8e960da440246fb86c61d6a32bd0d10df60b0209fc1af027d19163d187e70fba1f543f687e3031646f2321c8b90f7a1ff443d88cb0a7b024c6cc45198ece10543a942c981a6140c8a34245833e3bcc0d681af048a070e0bd8eea833f070c3d4819f0a320b2440c853d1056356c69e882107ca0fac1728829067e0d1c18d84d1103a0d8c417453da31a067a0e1c2b7033f20dc1648819033e20ac0e18e151041070e0e188290a7a102c830419f838620a429e840b028214640cf8166838714f441b81c307d20fb441584111041070e41b82c91032191429e81c30fde389425c882f1c5634f441546298836418229ec1c3059220643d488370576105441483f10c8a14f42598e248a7b070c3f78519035e130228cc64503860b2428c853d0c86183620a82ba8a7b070c00580190a3202c416488191c2220ac29e81c30016006428c80b11c2220ac3d48629011e3e0c414856f081218342c84519856e029c3a781650c521914321865710560d9440e831b1c2e16842d4871b0a32399417f833c8e371d3c1b4882e8caf38ac7c6882f06ce2072322c2c9103206640c5882b227a1ea2321c83710520b2440c808f03861fbc32184b9105e19146cc87a88c8b20a416488191c56006c4154643859220642db808f23aa1ea40af8e2507d20fb44158e77104118a604781c3059220642598629106e16dc32187a90576062c20a91d51051190e16488190c5220dc2db843b0892070c26e8333067612cc04780a71c561d3c4158195228a19dc33d86750d62180c3788365103a13dc1ae83590166060406f804b05e6209c15088171dde0fa44148eaf1f7a04243c146298c520adc3d4462983860b2440c84d1105e162c19c833b011e0064005814f1b4e02c433d8d910c3e20ac7c18829082a205c80183f5075a20820e1c1c3056a20da0e1c1c309aa0acc3d482c910320a7c40b81310c5220ac1fb909d011e3922314c29f102e070c2e982c9103216dc26a82b30f52427404790a50c370f94212453d99f619d464d44e185ca0d1a24ec48b0e45070e15a88370592206415987a90316345433c86f50ce6199c41785c10e6e0a7c40b8e2f03861e0c13e826705021f5c40a883508f614ec295849d0a7a138477a453d8c2e182407e449d893a12d428941c3859220640c58d150cee1c242e081ad03862054810826904ca209c41a889f0fad070e16488190316345433986671c5e159409886750de219ec30f86770cc6170439b81070c36055c2c2806f1f661914321853d0bce070c12d461b859220642e083e507ee0fc441588291f1a207427183671dea1d3c29d8f4d10691846047909c85930b2415587a885930b241568836859309ec41a852b10420b2413c878285930b241fb8d0710550b2616482770fad0b26164826310290b2614c8817106a16c40c382a90fde184408382c90c3518462b281310c1e18443338cfb0de238bc0ab821d0b09186e16392171cee20aa164c04b009e1d3c0d28299102e0b24769861b10550e9e20683a6882b052c20a460d9c2220ac2e3882f06c639cc40e457b8cde1b2c00a45618b763f3228dc46b03da34c2275c0030b4e45647c344bf9a36278c1104481a2ce3ddc800444788be07842404441998a06e221cc3ef07f20fd4600441d831a062c0c48968882b06bc2bc829687b7062c0c48754801b0fdc2c24003801a155400143af8b9a3c321cec679057d0d161118e8e85b714fc22042d981260b5e0fa8c2685ab1b3c165c67d1b490a760998f3c80370fa469e40158b6a108a006c2db001a350c16a80151aba1efa00ac2d7001a005400d8d4310c2)))) (q (q (q (ReplayFast.packedGroup 6 0x5bc450840b054e16842e68fa3115a0db429588971f4e0ed444e42a78196067c3fc81f510ee02d439b86730c9a08e426f859d032a148423c848b1e6622b2146c19f03ea02d439b86730c9a08e427484ed03ba38dc0db42319c56032c1b287ab100a21ac0ca85b7054908be12c80cb033e08bc11887b90f6a1f441b285b70f8e1e442e98ded0ce619d480382bb051a193437887bd082a38f43e183ed04363a2a118c0cb054e22bc1b28230854f032c12c82a706ca08bc15c8415053e146433d879104b214f228cc1890c3e14643fa888101260fc46cb4519851a024c6cc88d92072174c3cc90070a310ae66f682ba854f032c1178ded054d08be0cf80cb016a0ae414f822f0f72216c457887703121cdc098867b02ea187c081861109aa471484e91cb1149184639b86730b6e067c0d685ab09be098477a879d108108be06582b9033e02d41b2853d045e06543e387d10f461e4481c84d50cf61de484e86030f9108be0658365045e08c647585d32072401c3cf80f7119508be065818905720a7c29e8365033e1e4433d86730c9a08bc43587e50262363c788879b109908be065819f05720a7c29e87910ce619346c2818909aa471484e851d0b56023c2e987910cf6187c36586770e1219cc0d6903909160a1c8738261020605e4117842b04621db229ec7ab0ba640e480388608573032c00c800b057602c420a82a706ca0ae43d288050ba640e4803877f0a3303dc32142b9854e0d9415d8415035e163c15c87c70f861ed43e885d3200e158c0ca8e2907da190a15cc01908920c9c0cf80b5002606b422181af0312024c6138c25185e0d2c61682fd2042210c0de82550fba1fb414e87e2854f0aec20a87f90f7222bc43b853d11410966065801900160aac15482990162096420882a9055a0064155800b01620a9c14c80cb033e06bc1b281a9100a21ac16c87c6854f10ec22481af0ec6202212cccab10b5032e0cf875b01961dd412c82bd054e1d1442e82990e9619b43a942a785560966208876f04b21d9412c875501961dd43ad84110ede0a9c0cc8e2b0ed50a9e3a587550b6e0a943a98415027e1d9c2d085a9054e0f941f48e2d0ed50a9e3aa85b7058a19d43788ee50a3109663aa80cb0eea1d6c0cf874507b609643a582bb082a1e443b3867307e2366438e8e2484b3032c3ad829f0e8a1dd43aa85b7033e13bc12c8752819710443b780190892171c065875f09a21064172833d10560c9a065c2ad0eb646343b584110ede13443d582a701961d4a153c1990b861344152874b05721d141fa81310c223ce2152c19f03ea3a7c16240cb803206bc00582a7054a032c3a544118df61e343ad8411231a1dd2208c19f09ca16cc208875f0a561dcc89391fb0e8603dc3a244119a0e06bc20890071cee1d142d0817704b20a5c3a9478d833e13941b3918d115e16cc3c68d0710ed1e368c688af228a19cc6698cc50f19334e0d191271cee22b42958896998b46344578cc5115a173c4148d21112e03dc3dc4cc5835a06bc2958897200e39dc2d185a102ee05e413082971082409442d42598262067c06081ad07b61d54162867b0ce63c443268ef5020608ec29a825904c21d42656c7f3082a200a336c1f50cda37fa655c19f035e1ee416c87f88ecb13543b2484f8ede1f2c0c4819f09de06b42db87910cf619cc78886d3020614d43ce8261109d328e151886e851b0aec20a819f10061e9440887f90fea158c0998fbb09de16dc33986d30f3a0a3238ec64d043a38f237dc71d0df532560cf875511021f5c42b4c93822604aa2b8c571070e3e8a4cec40b028226721d2c37d07490c8e205809f06460cfa648c489090a113a33fc3f122710dee172856f0b8a20ac33f83a31b3a13241bd844e991b04f40b349e3811612bc108499d833a344a479c0d1004123be739889091db0a5c0c1823d1aed10161ba8e93080a4192474c1331b063fec7dd48e786ce3fca471cedb0662380a46fc56307d21b4c362801491b70fec21581791d25235e04e80e688db11b48a648d58836050431b831b01560cfa001c0032425234e001920a91a3000c74048cf800634b22bac0030ae9119e00184668293000c0a448cd800646aa464c003229104f6001813c918f000c8ac454180061502460c003226522ee0018ffe9173000c82848b780063e3a459c0031f3d22c60018f9c9157000c73548a780063b6209dc0030275228e0018d2a9137000c65548918006374a446c0031a99220e0018d0c8ad7000c2b5487f800632b2089c00302250476001811c8043000c010444f8006113a43ec0031f52340474a48759f6a02322fbc00300be479407545e58b06130a04cc0990b0617942fb4871835a217a436c1ad035e21a662981e118752196172830690c31e243da80f710f52176154875490b30ab44084855833e06b415a82b30552214c43987d10eea3f7c4499021026202d415f88d51d1219ea428c795056a214c133879e893b173424e4795889a10ec22484430fe2099c3c042318b6e08c438b8851119e174c42a42318cce067c226843b0892110c3ca87850a7215941188e2e90ab16dc07b885510a3042429c885090ab401c459422f8cce067c43887cf133a04c41178e2e90a327347f84843833e07d441d88470542105414c87ad1092210c41e484d90961d441b28840908f20ec15188528e63) (ReplayFast.packedGroup 6 0x214a29ecf8d06d223aa25fc2a9056a224a146c8590fe9071e15987ee827f1c740cf813f0e5a071c3b785b3051a085c42e82b3053e1d143c887530cee159433189e903f207ec15290a51e2e09fc13e82650be61dcc3a1875123a63b0a152c0cb07ee0a92006c5650196003477782a58ed60fc47c68766851b071c3b7857d033e10ec22481af0e96137425c876918aa0a840fa8752838f19b43aa80cb0afa071c146808f054a12fc3b384151afe0aec0bf817b0816059a25fc01b0ed50a96146808f038e1d2c33687550b6e032c0d78e2b1f1a1d143c887670cea158c1f886f10c350a36336875501960a343b58e2b1f1a1d146cc8766851b071c3a5819f0cda1d5468b86750c9219ec3658199019609fc3b990130ebe09f417287430e2e1d1469e82a108360fa43a9876703ea0c6c9128220838f032c27b885d05660a7c26a87910e8a1d4c8e2909d0cf604c43b5808f0c3e3b3a09fc71d027e37b4146813f042e032c1a482b3053e071c44487cb10de06542db82c50cf61b2c15288dd1f1a23941fb8d5e854b16dc162867b0ce215941f88d991b7e38a466a869b0a79071e09f80cb051a0a7c15982170692067c0e387b110ae369c1b4867b0ce621ac338864d1f1a346c43381ff1b7d071e2d9819f09ca04fc065871d051a0acc10b80b5069206b42b282a5097e06546d2867b0ce619f43268461038e1f0c09b81750da61844081853504c21eb20e3c19f09ca06546d286730c9a118433e867b0aca16cc05a8131038e06b40ba86d30c22040c29a82611091071e0988da50ce6199c33d86710aca16cc0cf84e5053a36fc369803305a2071a25fc5b30f6a22040c483f1097e187c3388d691b7e14f434e8635036114f63548f45210d12fe2b285b3033e139432a86d708c2095c153c26510790a9606582b31f1a0a94153867b1b4a12fa153c0cb05663e34152819f09ca02d425f8da5054e1eea25fc36911090a9e06582b31f1a0a942b285b3033e139405a8da50cfa0da43e3813102ea18443cd884a851b0aa409fc71d04ee04fa117c4e50972329209fc71d0afa032c09f822f054e0a3415d84150f510a3615084bf0e7e2014442828d10d512fe2be83e9097e220440187830e7a0a3225fc3e51ce61c7a153c71d027e08bc06584bf054e1054205831b1ce6050470b83dd0abe15ec29e87f48af7032c0ca8e29096632fa29ec19f089a00740d7885703ea347c1c68f0105ca316a153c19f054e1fd429e87a1110a22041508857026e15ec70f42a7854e34f446c42a7832a16dc16286730cce067c226843b0892110c15085931bbe0a9a2c9cd3d10d512fe11780cb097e1ed469e87c6897f15f415d8415035e12fc2c9855f0f42158c14b8803025a1bf225fc57d0576105425f80930e36221466488808e370a940d785b71c521bf4259812d052e168470944bf889a10ec22484430fea0a9e69e8806845f141c06583490032002c7158f8d016208bc3fa87a5100606542db82c51b320fc42b1867b1c5219c43278dbe845f174c7c68e2b09ee0a9c3da888102660fc48b686190d6e36fc189835d045e05ec447842b081a14ac43d42a78afa0aec0d781950b6e0b1433a86f1054e1f0c25f86fd0c3604b42af82968c37163c2c244bf8ba6186a153c1950ba60a9c30d8e24854f06bc2c7413f8e3a15f4065819f087611240d784dd0e3613043b4808f02ca053c25f8f8d1a42348c2d7813f0e6612e41538c830c8e219c1f68cc68e67067c44488dd10de065486e82c4897f053c0cf81af097e2394150886f03ea31441f98cc6897f067c25c83690ff612fa38dc0cb10121fd438d819f032a3694339864d1a3616cc7c688030ac61e3a38ec71d0eb61ccc3f6471d8242450c3ad87ed0e3a1f543a4809304f21d3a3adc71d0faa1d240cf8019035e002c15182b70fb602c416c87a28e671d243be818f0f9a004c005806b0e3a1f540cf80b50e6606bc3ad87a305560a843ee87db0e6e07d433d8c1302ea013409a85e78bce18cc0db475b8e92063c3e6871d0faa067c05a80930e9e0a6481587da8e9f053c2be87dd0576366420a87e28e3b067c3a480b501960acc15a82a9053e1e8c3f687dd0fb60f6c7dd81310cf619cc338871d0e9e1df43e685ea8e9f099c8ca87d9110e1f8238ec313063636fc3f146fb833e1d240de87508cdb390c065464f9e8a1a6c66a46118f261b6a29ec197227a221228cc56f1fd91046206906087ff13743b442b98efe013c3ea42a7992a1fd2152c19703121f1a12cc31b068508c61f888e8845f173c8cb835c81970964208822f11522224065880905660ad414f87cb11e221bc2b28131109d032e20880cb11520d944728889032a08c41508d2110de16bc1524231842e032c0ca819f016a104421d8019089206bc00587cb0162024c2c784c11d3a328c26e422f84b2067c06580b50032002c11782a3056a0adc05882310f7221dc42d87f9031204c40498e9d09661d3c8c688a51c920fd417288968463171c0658365054e0ae411887ab200e3714430423181960d940ca82308573463443542a7a31a2012118c19f054a07d42c98e3d0c9e19a470f8ddf02621f0c1ff87c6845f0964065822f05420acc11888af112621cc4088365032a0a9447585af1a4108c60cf80cb016a08c443b885b0ff2159439b81f50cee19cc358864d0cce08e470f8ddf0b3a)) (q (ReplayFast.packedGroup 6 0x304c1828f191895002e0b4821902d2067c0fb81f9019604fc0fd8135033e00640d6800b04a2197432f8609046a02c40a780f8846b30940df862283f71ce43a0841505421cc20fcc169019604d40cf800d03ba004c0d681af00160484027806b182630440fb821b043206fc60f8c0b06663cc41688c1682d3032c0cf800d016a04fc39a88110fe632b415082990f4a0f743fa8d9907e204cc3c8829d012219ec3388d8307321b9468740cb826a067c006813f03ba00640d7800b0512032c0b4814f057602c416c81f904f20ae20fcc19f026a05a4065800b029e04fc14482bb03ba004c0d681f9037a304413c806a83f306bc0cf800d02d20064065800b029e02c416c813f05120aec13187f082d3032c09a819f001a077400981ad035e002c0fc8169038e07d461d8c13037a01ac13382791079071e0e387a482d304d400680cb03f2067c05a819502d2023c06f86010c0619e41ff8737051907e602781df033e06b40d78c3b03ea11020b4c135033e077400981ad035e002c0b48c3b182207d40358121088105a609a819f037a00340ca80cb027e077400981af00160afc33d86730cce05a40358c1303ea0a2c18c416985120af415d819f035e0484133879510a607d42c78ddf02d221241f29036819704d40cf800d016a04fc10b82a905660f7406587d10f6a1e4433d860303f2037c047909d096613543e584e5219a11e443841f9809e1102065c00d05520acc1ee8135033e02d40658349035a04c40fd84bf0e7608d404782a51ad2186430e8cfb0cce1adc30086251c5e037c0fc802d009e17843c4869904ce1aa441e8dbf037a220418d8c3e854b1ebc1f88f8d110108d60fd909d09660aa425f8135001a07740658013035a002c26a888906d222147c6888107e21bcc23c847b21ee223c140806a83f7003415482b307ba04d40cf81dd088607ec84e84b3046a159471483e507ee21c423c84d51942454447284e5219908d60fd909d001a04fc065857b09aa23c20fdc00d05520acc1ee813f019608a40fd857b11e2147465f84790b9a23d4859859283f7023c0988135033e003405a85b70f223ce433d867307ca0fdc1fc86030cce17ac06f8e2f005a013c0fc80fd0c0a176c39791710e7d003609f877503f6217414f82b30b6e1e443a987450cf619d40c5861f0de20034259909d011e0a946b441fb83f604fc3ba819f003206bc005874b03ea1d4c20a82a105321d9c3a280b10eaa158c1f8858f0eed07ee09a81dd002606b40d7800b046904fe15a813f026a07740cf8013035a06bc00582a3056e1e943d881f5187606f40ef81fb0f5904fe0a782b5055a0a8c1ed813f02621ecc3a982a705af18041ce413f826a07740cf8013035a06bc00582b5054604fc3a5875303ea08d661d86fb03be07ee133806b182504fe2be82b5055a0a8c09f86030032053c00580b1026a067c0d681af016a0a9c16c82d7056a15f414686730c9a067c05a81ad063208d423081fb09ca36e440484d1188d0c660cf80b5035a06f43ca87f120423a2440042d79bba3092153c19f016a00640a7800b016204d40d687f30ee21b840ef8c24827f067c33d813f016a0a3431a82bf10ad0a3615f828c827f19ec337819f0e961d543a98d931c3d04d609a813f0eea0a8c3a982b50e960adc3a28131033e0ab43aa818b057e19cc3338e1f0ace377c3b382a7017202f40fa872d01960d240d7831906363132153c135027e1dd415682b50e960adc3a282a30ea604c43aa818b0e3a18d413e82650e861d440838174826b186c09f819f016a1c740658019001604d415682a3056e02c415382d70f4a1ec40fa8401228a19cc32686670472377c2cd87c31c3e04b46dd4401856e16f413f87ce87ff07d405a86550cf614f216bc71d027e186c09a82ad05460adc00c800b01620a9c1ee82d707fe19ec15f43ff85461fcc09882ad056e0f740cf80b501960ffc40484e51b4e19cc326823b0eba05d21ffc4f71d4d0b5e38e813f0c3604d415682a3056e006400580b1054e0f7406582d7057e19ec1ff812d026636ec43343ff833e02d430186e102ea048c13e878485af024c30d8135056e006400580b1033e06bc16b42a787ba067c05a81ad035e0a343d987b510ae024c0fa8635184605d412a82a687bb06540c487b4826b04fc09a81950312224c15587d0826b186c09f88110876112409a8873082a0a8414c83ff11c21f4409988110126224c0cf80b507ba1b8415f867b0c3e05d40ab8f8307de048c47586430f3e174c21443dd91c21f4409988110126224c2ff860119f619e40ab8f83228a0fbc47585bd0c8620a447a41358c3604fc408819f016a1c7406581f50c2204b40988135026e1f4447082ab112610041ee85fd0c02193433c853d8472165c8a24401819614f447843dd8556224c0cf81f50e8202d420088eb193619cc326823507ba037c01785e687bb113400e808f0636385c20583dd067e0b9468f838c8c23067c05a863502ea184413288528c23041c3084635833e07d432a866f0472166c70f461b827e067c05a871d01960acc14f82b5097e21cc3e88195026215ec47884f7220e23d42de91450cee19ec33181750b260954761861184fa1e7a2c9c29f042e2154428457b826206540cf80b5035a13942e08da70cf619cc32684611a3614f4470856902ea091436981030e9a) (ReplayFast.packedGroup 6 0x1aa2257cc7f10aa212425d8e1b0dde3aec27c8fa91b2a011c17f81ad090e120c28380d70e2612bc69b80a5100e0bf41a4868518c51c4e42a88490976386c67285c706063f1c75d84f91f521c4c02382ff035a120c8ef82fd236a029419e8745004112ee87c88551d76085c03f90e510a63ba47dc850701ae147c05385c7065a0cdc1728c7118d631ec24c834b09760c541f48ec7149d214e42a885306110c561b586970629214e10b8ebb00fe439436681ad0906212407180e103da1d2442986ef01463e2c2b682ba8d233104635869118e1215642a90f890af0bec01046919ec60d2c34848559d76085c6ac90590d9a06bc03f8efb10a62124377906704c2444414348538d9a3aec424802301c6038403280590042050c0c1887f050d1a3e04e811311760a1a24fc49f0d1d12ee25d836a90a31f0c15d468f80f20d2c3478f62909f0d2c7a2869706d51f8e4f187e29087437c6344795810e084c108814309f22322399c3e90e6515ae7d280671085133622f9102898b1314266856b0f2921367808c6282d7171c0b5484b8b8e119429048499bc637ac03383391087123c1884841831e247a41fc2991ec1206603081291032033a35fc0230e4e1afa41ec1810a46092a41dc523025520ce9018007001e005c8b788d08f6b3a4465e45719f5202ac19e88d1095e0c9c2b88d368d7f1afc3da482b87fa37a2409c4b1089d0ef61bc83bc8df71bec74648079f5e47b464f45738aee15cc64847e580fe416490146fb8df632823edc0591be91e8e22788a7019603d23cdc7db0fda1f9440b87a28947029c26882bb08a2120c22484a300b21e6a401c5b90aad1fee2dd85b1180d1db614b85730ed91fc61d48d5d139d1fbe29383a88fc70c141a0413b818604ea3ecc4691a7d1e0e2d68cf30f05112605284a308911f466588cd68f8f169c3e347cf8c961d546aa47cd8a8215723e5c3f714891f2690c84dc8f8f12c42a747c38af23f5a3ddc341068e0c8420f47b99fba40d23dac0231fba03e226bc4d70992153a3d9cea30893027405380211be60aea21dc449087613723d8c17d030241a44698ea30f5d083665b807f054208323d7c29705751eb618f835c8f57168441947a1833a059a3cfc5a704c1076e67881da8f37397414b458d8b1216323ccc17b205e10f40ed47958a9e16b23a4c00f0e911d2e0358025060d028e051874a8f2700ec84047918b8a45e2239c22d033e16b4125854f08e607623c7c4f9045a067c2e685410b591e362d68cf10a9e07623c4c25f0b591e1607a80208947128c3c1c573089d1d2600287488a9b38fc2a6844e8ef33d2c3154777923a258c4bc900912fd1dd68f782268ee739ec6b242b985720f9c1f4897e8ee3064c480476f9bee0a5c3b6c577089d1dae4b8836312f11da62ba90768b1b16342d6476782ca32da3b2d20906811d8e0b291f88ebf34bc1a1454f8a9e152c227475d845a067c10482930226060a3adc57502920f82123d1e7048d1d5614980871ec11d4e2c3858b0b5913f627e82a104251d4604180d48e9f278c1a0474d82f638d23a3c4730e8d1d2e0ec813d10fe060a3a4c01111911a1634282de8e8b0de41c1841e8e8707ac6a3474180fe12bc69788e3064d1a46348836a8e7f27bc143473d83d2374239dc129024e01f239cc1a501d51cd61328f0e87a300bc22f8f1e876704f40c143b18d921b1435886b707620ecc2cc83d08e67158c00a86c90d8a1ac435b83b307a305bc1e847318dee3944864472f806e4052396c56b0b211c762ba84aa878704741e1471b82920f7a37dc5871f551bce2328882840f081c25846ef8b4616ac28f46e598a2086c64146e19e163ca22f2c6e70bc91a7604e8020864b0c94010469b8b0631ea25fc4f3097d1a1e1158d37068517ce78b91b10be519b679f8cce895712ac1934661a23a0b0a0f3c1bd03cd18162ba83e0888712641688cd919a903fe0aa84430c0a03fa169c49905a5181e3038f488cbf03ac7da865781ea229a01acc4118d630c4638852f059e00d441f4655828e050c0104643822e03d231bc1a1018e060a31ac04f031e381441041e783ce446c64d46239032093230ec3631215186e1d082dd0d0e1bbc34080ef05c214c4782824e8c230e846b8460989ee0d7465a902e8c0311ac28d85171136113c2a585ac8bff034c39445fd8b763f3466092168bcf097c12e90932405178611f90a28b2f06748354593996a396a2c7c5cf22c915ee4f18dae83db00ec0f68dc88acf3c0c0dc453d86d22ae2276c437092513a606e8812897f131c28f44438d4e3442214c21b1e69105623482fc88030fa45054135826a2f421ffc3e707da0fbc53484d114cd0f761b28b9687b7016c010439d816e1cdc0ca8f3a86332c8c1f48b1a85b30fcc1f38b2e857325dc1f98984854f0d9c5e842a5832219848598107037611e480d8ff4851b11ec32b4235828218dc17688d483f7131c267844e83f311942e2856f0b2207de2d684c909ae15020b4c007001e021c035813f8252418a09ac36506ce2fc207cc0231cc1032e2ea8526801b386c743400b826a067c006813f0196002c154829f056621cc39c88570f6216dc7dd86730c9a03e441d81bd08c213b42748f3081f306b4810826710c61e14084804f1fe1002e06581f901f2002c14c82790f0903e60fc8135035a06bc61d81df10da))) (q (q (ReplayFast.packedGroup 6 0x29da366cd5900ce000c14a8a6d23e617de0018295050e17dc4168a748bef0a5400189a114de041c54082870a760a6415682ab14e22a0c4fd85650b62061c09888948a8f06848848dd4844f131c2a782608007089c8339111000512ee27c9120844f0194001c873000613e411380e920b2419c40b81dd0a0e035c8918e1b06120cb46388c6b0976313a1c2c487089d089e774881704c6205c14a822720d20e1445d4227800613e40ee912f0b56098440b4003902e089c07490c104c6000c2418487044e03a40538e5d052a0e142a3832d05ca0cdc30287bf10b231ea2a3c8170a8e000c11380e9013a029414a838521e6120c24380a70bee073c0108d9520ce397414a82bb041603d4227838706fe0e4c42c87be8bef089c87981dd0893386c18443858fea204440290090f0d089e0018385102e089c0f686cd018e365401d81ad060a017c1818fb90892038c45d85f7095e060a224c1ad20d23ed41a0834701163d4c01083d501e9089e001838503da47340638d9508d606b440b84510a2e481c2a78783044e1ce415d43858006151c1828817052a017c1818e871f720e1437786cd0892029c04e8847035e067c3fa877f101a1fe441b880110a221aa224c6ef0bfa205a1c2c81704c6000c181850701ae0e141998690870b000c28b82950a8e3ba440b83031d0e120c243804b08f241a44f784bf03f6203c3c0878b100240f466141d19f4a0c2a001c003077901be03785668007017c02c851d0006457c71388710a4216bc8f487ab102e11240e884750f66017c02c87ab052a21c432a851d0a8e12cc0259069070a0aec14b89e3060e0b9419a8d3f072636bc42c886e87271ef469e87be870b0a542a385970f7a1e844ce83e51a7a26e459a8b2b03223892001c8710a8e205c0ee87f100be01646e880c711a614749038d950f2a14842d78e270096457c14a850705760824010887f01ea408c001838706fe0e143de83931a7a21be58289b9205a2c9a3f8c05f23d2205c2fe809d108d17f683482608893098422490688a8f205c2a383ae838f12cc2ea81c703f6032c3f787f11aba2c842fe8af6902f21bc0ee8501102e17b48798295060a220689f88779c12318a40bc1dd10de17546be87f39d96217a0e3c811038e205c3f9487389a205aa437c86d03ba0a1a436c5cd091641e2435c1910b7a0b0c084915b0a72454c58d486785de4002431c1091c0d21865398a81134229e48e08a768cab04f432a485ba436060a42ccebd05b22c8a3dfc9b9163a03dc512400d801a40823decb09161614ac58047a387da2caa3cdc4751a6235948da844f05f20e0420f43ff9c06107a1c9c3930f463f2c3df8a5f0f36295a1c9c3ff08721ef43d140ff872603fa0becec9140d02360be808d10fd211e43f82608fdb0c1c238855c8f9f310c6288c73093e31b209dc5b51ae90396053819d01ca37040738f9702751efe763900917dd1ef61f98a648f63029c6e087a086d73f0c61e429586d60a548f947a987ea0fcc50947a38f460ffc21c8a608f472fd45f4879b87d20fc41ff8a588d4322ec072436b86d60a541decfa50621046608c83bc895f04f40a182ba828f023409e814705750dae032836b013a03840718023052a212435081ad0076008407884af1c4e1a3e27c912e895f027401084af014e134442482170576050c34780f48d4312bc1b5833b013a029c07080e300460a5426890230d42389c02c8eed095e12cc42482990f4621c43cd47a3804203c445946a1895e0dac6ac8ea3014e0a548f487ab09a2212410b82bb052e05f431bc261050d0dae8189069052a12bc2688849042e141c06b863706560c04635852f0d2231c442d90a70696389c1b582bb0d420a2407782508c6f41a414a91e9109218dc3d184f9225e09823d1c63700be41a414a91e90f5612bc26384d12046085c713915f04c206b43d18d95239a074415d844f041214a4464837f070e107c17147a3852a212470d83068c6f12bc2638849042e18dc27c82870e7240bc297463790920a54277ce27050d128e654830685c730c463d82e318c5112643f8fa90f610a562458295014e12bc22481a5052a216425180ed018a212467c8dc920ce397428a845101ae0ce4052833b098e3bb43e7913b09061e8c83087bd117a0fdc46544a3895e0c0c199850701ae098c28d869088930a5405384af042e212414a88590946019472e90670c6e35b40628dc91d4606846f083330166114406b82bb05120cec7768daf090611240cf82670f9e1ea445787ed108e224c47584ef0f7d1f3e60d8edd1885128e14a80a7094518066818c148947216414a84af042e0aec3008e5d20ce1f3c43084a3052e06b43cf486190920a1a3e7c4af052a145c263851508a221247518345018e356423981cf050d180610b82bb095e141c06b83030666131c3008d9503da1a42300c51508a206bc75186011ab10a56257821720d20a5468c81a50f9e14ba14ac859052a14ba42ecc2b0432312a14ad069052a216e2578217033a47343e74295895e114425381af109203a428a8517042e0aec14a85ad0a9e0194143485989a212be257851c90ab263c4d889a31b3226a2429c3e714c90116022811505f91d1607883a88e27117c0f08e628d2f21fc089828687a3078c1e846558caa0aea342c08902920c9a257c48b095d12ee1a5836b0d2e) (ReplayFast.packedGroup 6 0xab463c81a51f6a33448348f9301d6030c325843b00be197c3d988a7055603d41c180348f670bf47b387a1865615c201ad14f083e0cfc18080348cbf03ac453906905ca3d9c1bc865e8f3330d482687988a7b2944490836514cd129649591ff1256239c29e41c789b2179c25281c681ff30c46388c7b01fe31da3cdc8b706bd1dfe451824a894b0aa441f41c789b20ab426c82630552058463c8d310f361374252877f038d1e6e22a81c683c3078461e47999e0e319a3c7c5bd20591e2e01d8ef7018e1c2a26cc4d9060a1e1e14385fd84a61e1a26cc28709b217f426c828704a6002c2f38787004a0cd40358697084a00ec8f845fd834e3e142168427018e168c19a83071c3617f236fc47b12fa0d9c5ea449f98de3114629849f18e9159e0048d3289b31b7c10b84cb09b20a1c2b3800b0a9e00e40358025110111d670d84750ffd159e06b8c3111020cac2b3807118e11b7e143825302c2197406b878f04be1e2c23286de8f1f217c7a0478b8bb2094c90c84dd08aa1e1e631913f1e1119761278f410cba217c344803b05be01ac0128c628f0311943a946df85461d4c12f885f23ce434a1b5c45f06d511ce42e8ef885c7313c61886df18fd09ae58e894106ca2c320b0c13d02c20cac239416185c6021c8f487ab027a058426384cf0006179c3c0864b09f21e3c65e8e2704d51e0617184730eff0c042b8429b85363c1a239c08705c60e8e283824685c704f4001803b00d600941d1832f05c50e8e001803b00d60094043868f0bce058409e83a30c9608f47b0915f098e1344267800b067e0d7423983068ecf088c3f2429d83160a723b1c2230ecd101e11e8798874b101c1d247558186235a3a7c435119d1c9e2dc87fa8e33063438c471d8b7635220fdc29503f51c4e1128754852b0a5400546e9a07e002a366c06300ba019c00580208c87063c8eb46378336452a2fdc4a1216d07160f181c488e70a843cd43ff996a386a1d1c003007601ac17481c6853721747809129043221a2123cc7d18c61c4c62041c78a5e2202043c16100061afc00183050606120c245813d0a2a114428b81610bce002c0fd84d1097e190c68380cb010e0cfc0e3821103da14bc113cf070c6d071e18287ef038e091c131851a838f0a6c1ff4087844e000c0058483027a07ec28a851702c211442458305097e190c0658d07057a134423c85e700960cbc8a7871d0bf60e8c2398edb199a021c2a58d5d0a5e071a113c0030016120c09e81fb0a2a145c0b0845109160c0c18284bf0c86032c68382bd09a211e402583590e5217fc1978181205e07b41d182271aba14bc14c81c7838e2c72321c0030bce002c143854f0a4e1e0c7b08d5d0a5e21da2fdc32f0e3a20d2239c74908e6149c846416189aa04f20adc16102b603e22b8cc6b189e31c424f8c40827b000c00585fb0ae2171c65f8ce50d9a018402d86430252049c03e9035027a3a52321c51d0d9a016c2b885c70a3e13cc6728cbf060a000c094812706820d1c20486e910b5179e00387268ae314742b8864306061b3402d80610bf60c140018129024e1ee427b835913c643ea2b8c6430a3a0c0c366805b00c217ec1828487090617fc27c8003001647e40cd887d0a3a1d8c2f3823d0ae11ba604280d48c87147432183050dd217ec3f1851c8c87147437786cd00b6018481c85fb060a121c24191310006002c4138655024e206432185e78bce1c4239ccc69043e30aa321c0f50016190c1508fc08c870aec105844f06fe190a366c5fb00061afc28e83050d9a1ba626088808d9b14742fd830506061d3c28e848709061bbc89885ff068234dc7a9912b068d190e1a387650a521eec227463798b23224624849f190d17ee28e8305042b085c44041698006002c10a4083810605a22f3c2670a3509ae0c0863683a30d041938403068d000e00180a903a1076e01088a710e907460018dfb03b609ac42481d120d21bbc130846b1f6a000c6e88d950406179c84e83050bf6190c18184871d56113c1c38327218917ee83481d10dde2124130846b00061a3c6e88d950406017c46444bd8dd212f22fbc527077d179e00182051b2915ae7a485fb19a91536823888c83a321240ed806503a1151e08e83be842b22344094087810e08521decc1b03be310a00ec01d23d90a5600180a9217909ae26a800283a3000c0e882a9050d076e84d800283a3000c2458dfa82d715342d64003877a000c0b581e903d609c46b680c7052905ae1de800302d611ac2a3416b877a000c032854708ea0742001c3bd000617540d287db02d607a40f5826b1c4639743d581da82d706942ea83bd035a15ac3a38d9509f2031c6be85e71065000e77480031c1a0ef47748003035a212c0b586cc8ad735e46e487ab19e1000e1de800303d207ac2b542959e1e0742001c3bd0e72000c14a85f68e731734134827f23ba3b2a1dec873077a09e41de8003052a09f45418003052a29cc1de80652072419c53e90091f7a27ea262c5c7098a147a1dec873077905ae23285c7090613140b546cd89160a1a1decee9052a000c1de826904ca098c2fbca7d150629cc39c8a80877b35641de848f00060a54536848b0bed0ef61de851d09a21b34134806700060a545418003052a2a043ea90230a3a098c539873914fa174c80288cd030227ba39cc295000640244fd85970a56)) (q (ReplayFast.packedGroup 6 0xd403580e30bce3a540ad83ac80d700d401c83050492021c079815901c21d140359125060609ec1348629033e11340d7838f075a3f9c1f2833106761064322835b044e20e40de82e39b9a311a079c03502b2038402c80f3007101ae01c8305006a008c0d6806a849300d412482d381c61afa124c0350072021c8dd830504923da487d91bb08a21bec2c584dc849300d401c808701f2008c8db84b100b202740108305060603c405382d30492071c6b98eab08fe092c3a08e030b4a22c4769833d08ca107a169c039060a17f428d40f982fe038407c4249806a056407080590072021c8db80f3860a008c0794159807200d42f38e9508360c141d6406b807607b403580c701e71d1434e403984920c0401c803501e615540ac425d8a1e320a124c0f30491056619684468287057c0ac818281e700d4011803b00d602a4079413da40a386a079c035004600ec035803901e60c1c07080e3000606b43a382690f1634c47c3807f087a116463c802104260cb4078828918ee31c41698c7e81e70384071803b004632a412e8e1b035a01f40c18021028603cc9004039807204f417180d70602135c01a43158a5a31f2171c2e3006a04f407080e300b200e41808023062a140477b44d7865a0ce463e8c7f0a1e1a42171c035027a02a426b8039060200d409e80e101c60164011832d013a0b9c19c82e3035e15c226bc03906020a1c01a813d01c2038c02c8023062b06b412e807d0306008407980d7065a0cdc19c8c7d18fe31ac6388c7718f6143c24c834b078e0c52258c6bf006904f601c8035065a04f401a802300d600ec18082230ae104f601a802300d600ec2f383391d2a04f4196913d0e5e1e82257c5ab0f8d115e4c68c0706ca2f72075c5ab23c100e607580390a02098c77b824990be2132075c039006a02a401c8059050e00d407080e30006008c02582492042027426b845701d61a5c423802105c6060c2d185a7095e0cc42c842e3850e1a5c423802103060b8c2d385ab0a9e050c77d84b089af0a1c26b80eb90e203aa26bc697108e00840c184d7095d09260d6825d0e8e060c0a4865508ca1e04151858d067a34bc1248e1b1ba210f430e40eb8fce1df43f080eb0fb9187619e835f243513d61a785ea88ef13d423b4039806a008c01c4397873e0e5a2fdd0b1190117d652d891d06d229621eac3d52275175e5618ac506d224b2238c21708e102661cf809887ab0f546ae452d8a1e31fa223cc71188231f46358f631966111a276c90d0c3a240a26cc35b06b23aac0bd8181215d11f6276894085c7140439f877e859f488475540eb8b8240b201cd18100d500d601a80390aaa03ac1678301060a085c63e8c7f18d606e4287845d08fa18b2167d13f1df235ac39c40eb806a0b8c180830509b20b8c18080390a5a0c1402c827b04d200d43a38ef71a621e2c7c380c708b203ac0ce82bb04123aec63581b9059e1de22b3cb1d20da2c8a296c2e306020c14012803500d600ec26c44a38a36128a276cb1d06d22c7a26ccc3118fe31f4635885f1c7113362d585a90a5222da264c34703a21d9224fd1bb064d058620683ac807300e401a8161053e08ac78a83c198fe30c48c38c7082c30b8c24f906906020c1401c803502c20a6416391c921c105861718305007200d40b0804b050e003463f8ebb0782143c63e449f85c600941808305006a179c035803b006e127c15482991f62438224fc2e3050e0c14129865c88e730d48c38c7488e3278c26043c1960e2cdc4dd878f165100e601c8501050e094c01a8c7f186219b412742e3806a0e6a01cc03905520a643c9806b004a0b8a1cdcebb11010b8e01c82a9053239ec01a839b0bce08b40b083072376084c171439b84c605841818ca91a0e1e8201cc287007200943c340398ace179c03588c90b5600e20f0c82b068d071e21f84ec80df0e6c63d403d86d22ea201ac035007a15540378305078101be0f08301006a071c134803d0aaa035c10b82250f160cac24f84cd184a01bc61d41e1807a00d40e380d704d20c1c654822503c1071e0e38305007a00d42aa83c1842e089489f8f0708e5071e01e82250782071c01d874a838f00d413485551952071a153c369054d10ee4b18d3d12f10f0626c803486d7053c14dc10110b900f60b0803d006a076c2ac878102c200f40ed85e706d6058401e8305006a076c2be85550a5a1c0434482df227e11ca0edc4510bf6137202fc43709b900f601a805f0b9e10b40bd8425065e0cd4183901d0aba00f41ae847080bf00d402f85c503b60a6c02c846523c20f040d784a713c61f4c3e684550fd90f0601a805f03b60a6c06b885f21a50a6e02f85e705360dae1518f608537002c01a805f03b6171414d845509921f3214dc0350aaa071c18341db8b8a00ec3a3855c80bf058463c803504d234c402f86d508aa076c2aa913f0cbe0dac71d41db806a09a4698885e80bf058463c803504d234c42eb805f00b241a47da80d70876078422a830106560cd417284dd0eb60f040ed8445071203d20f0c799053630ac62581e10be9175e0b085d718f200d41348d310bce192c73e87a190be129232fcd6b18cd175e0b08c79006a09a469884d98aaa071c3d08306838f0c0489f829b08e500d626c82ad02c200d41548e8c806b136415484d9038e06942eb84d9038e14041318ef702c2) (ReplayFast.packedGroup 6 0xc2465484830a2a010428b86bf2072002c69382c7033604ac08880450f7e00a443742c78a2a145c22882bb11361e0c3b6846d0a4a3a8c4f1832f067d021e0438b048197252c295894880870c4428a851709061144259800b0a9e010c810828705560b1c14c8d29098e07ec23383770ed2032c20f839721e622ba2a7c3110a2a145c2418451011a002c184865d04c6131c0fd854f0a4e1fbc3c18645114a479c879885d10c20ccc297465d8a2a145c25982871952341c155829903f6032c3f78d5d21e622c2021c451008617dc253921904be1972457cac315922b041f488ae916305f4457c9cf15362b0c56490190aca04ea079c04f01e51f767c889948f531ea43ee8ade915b016c649408d89aa0aa4046485989062162454c03506211cd60f4873503d60c3a452cccb20811d4611e875091471054184432f865e1f7c20f48a185ea1e6a404cbd512fa0d9c5fb477f8dd21dfa11ac295046903460688e568e4f1084393440782fe101a3a7c6e90e9d12a6439909a848312a412047e384ca1f8a403c00b0006230a3f3c00b000620220cec00b00061f9a0a3c00f028d028e0ce80a28fe316c485a4437886e201a27ec4fd21290dee204837a83f310240fc477584461dd2223cf4f088e1fc244ec6390269225e496891301ee23e244acad707d62b72449cb3516560fc4512476b8d9a0c2209acf73026a1daa447c50310df1f943d6483f8c223192409cb0d12820d9c58f47e585ee21da3d9cb13127e25141b38b108a7b14f43f283690a7a204c3f2413586d204d23c3c36912291c960c987868483090481746dfa1063b3232ccd9f04410f6e03083da8bf7065c81944ff82aa17d2265c2f509fe0d62046c215066a023410b8639044b155477c408d842a0cd404686590252109c2658301060a0ce419582b30c720b942eb85f5044a1c9436f85fa8e4b20e42b8465989b6023410a83350672089419584cb0cb21c9417f85708cb318dc3d94639873e31ea1b0cca90c720d82265c27d011907960f581e904e232d441f886e811b002c10a845506560ce42658659050e153c11281e504c20ba404641e58cb200d410a82870d22094c0f24839996a386c41c4889902e221e45b835c90df0d641ad803f2121196632c821506560894754857089d330cc6408c1b09d231b232cc1e903d60c3c10a8339065608940f581e910de08b432c488586da08c20f2cc7d183207947a0488398360374619484b8732325a3d9c30f22e2099c65490f71f321eca15cc2b910951d36212874d084d21f613f87ec90f70df407a4877902e0d7a3d6c021102e1eb243acf1918cd20ae415896a90e7019c438c065006921be39a81f090d7119c74244d99e2a1362415c82b12d121a66eb824a90bb3a441ae42438a46090c26b46df8dbe3dca42dc04f19b91ea63d4817c9097212c4bc485985ea0c2a429cae515ba0fdc508484b93160fb44c148499c1230f2422ce0918c90106020824a8e6b1cd470d483f83e209c4787483986b60d6406881d6906f27140278a8c906b2f3c4bb836717d520ce77f8c64905b32040f28c1a90570d8c1b4896086c3386c0e99121007e0d8240cc367173913b627689e506ce27d2393c7270b6a16fc6044817819a23ca409c3631235204676a828688d311a4188480f9f563282406ca5b123a0d9c526480197f22f5c1b3897e8fff0d9c5d147fda10640020bec17d15851fee08a83bf02d7168c0b547f597b20d9c5ff47f194d20fb453047ed850200d23f2c53d123e0d9c527416b8b4e16ac0b5466d9d5632a433647e384ce00d23f0ca59012625e23efc57507c51f761fc8a0c8fb33eec55147d592de0fdc48c47cd822a45ca3e3c3310d4900260048fce8e8f0d1c3a383408f7f02ac04f81128f73289448a836514391de624d87788a9b000c005854c8f431e8453e47b3925224cc90a893883a3003c7a881d0811b060404647a186ca29d23cccac3125a0d945594793866205a23c7c0af09c11e2e0c4890a8f0f065c0c688f688030fdc200477d8ba6401a2fbc7d9089e119c2fb47799e4a06e23b9c52707111dbe056802886ef0ddc1d447478636107a0a6c01102991d0619a917c8e73174c6b7472f866e0c42380c2ff0681012617d80488df70da453e46f39bf21c6235fc7ef03f515ce599857312911a761af80d11b911a462298d468cdb140c069824c8cbf106c1d6465d88d64762040c081095511b62d6846d0aa50536007814d193919163b98e1a87ff0ffc6b2446988d2328230ec4b90b6619fa2fec403233915ce1b28b148a53106483042d385ca0b4a234c4690611135e64e8dc88993024c7c144b1818e40ba23fc8b706b1116656e8369126d115e6d282c31fa23012223c43907e6214a1eecd2f1969017e222805e85e310341a342d388320d1a124c7fd0991079e22f8f1282c7258c1ee8ba882bb115c0ae898b06ce2f6a0aec36306d225ca0adc54508ca171427585ac82b3177417840f98caa1eba079c18f2015038e17a918a810f0d9457f406b82c605740c140598b4a109201cc4ed06d2279a01ac039060a085401c8035060a11e4011804b049201ac02c801323c644fc13d8269033e21ec3ef88bd03ce211202cc03505a612c402c803501f200e412484850912008c13d809d014e008407885590ab61bcc15d86550ae61dbc2d6852911464162035c039060a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xea227dcd07143509b60c98421095a289c1b48363122a2874064846514561054809826d0d9242a46d686b105de28846fe8269142d12b600184f70f710f0e50f8003144e1e941b18a1d09f60b9480e848910e6324445c8ddb103a288417784651446064c5158e590e650ec6033812a875316942d58ffc86a70294845426d80ca09b4033803484db13dc51385bf00ca26440c984230d8a1adc367867d01920d4c2d583a9014a09b42328a2a84db0c6c511831f06261e942b1826d079a28841b683c28753039c0d282c51435033651280cd0636288c2278041144e16fc1b4891500ca1a8c8ed899105de28840c9842307620db41b783a9143d113e1948c7a819b28943e9835d06b224540668369144e0104174830101623e62020ca2500061ee42a68041132109b6189831b1446158c725404189ee000c48a81970ace010423c848b145215ec181835906260c6c18e844f1445010627b800306220c1c03482f3008228841778003122a065c37b86c90d9e1ac433e8dfd1936285c1368a1a889f13dc0018915032e1e9423c848b0906121c514844f0af60184181887706be17fc8178df70dee286425686c48af716ec18482f320fe28822b3c4f700061e941f282d322fe3a546eb885906220cbc65384871d7e171c396454d80061ee448a8a2505ce0b4c2a6454fa2d2326a2a6c4f7000624540cb854d091e0c4471383070096286c1798a210212357c36486130249153627b89fb0a9a28848b1915505e63dc45148a15060e285c2dd8479197515364fd8003122a15341838479091628a42dd91768a9b27ec27b8003122a0bbc42d8041945201048b542e789ee035c8bf8e9501620ba418883090916123c17782f3145227ec42d8a2085a70f9427b87a505a60c6c19f8e7109960b9c2ba42d394463afc1f384d105a6287a2a3c36d199512be0328de3095d1496032803501d913ce4518310897f0194257c03501d112b635b83d2895716dc2c2417d8f5205f2215c3fb06ea236c21585a7201d03562538608806f00dc06a41d584be07521c7c25f071d128e73e85030f1108462d1920c830b12b4108412b830a07ac06b812a88db069c6f0439380fe396a11fc3930f7a10542b34185830a082e39a81f0830b03a439780e920f603a404781f10396073406380ed030a342c8338e5d0dd2426c13b827f04ca0194001809d014a008407a820b0546119473d8da103e6387431c90fd072e0afc33a8649044231f42878b8517ee0a944f6420b81d20d146858fc71cba1ba400182bb0f5e1764105823f0a4e3f8422744698af61f0a1a2c5a9068a36820d0c51909561642095cc191dba3102032c0650342419c09542fda0423b5417e4467890a427c6844449912a28421eec3dd0cd9105620a83f507e628aa1cbc3971751011e0d680470041105659a83f914490e5e5cb836317550e3e7e485ac86ef0fac72443259d7e224a17cc6130d62371c7ad9000822320940884289904a11a40c78968842b184463441ed830e1e2a0e8c1ed0891046e460913481e718a407981d1042a47d415d828902420e4468740f38c520744197851d091e00d4184848b050e121c241821500160eb48fa82bb01e640ec00682fb05f247dc192857704161e4a079c21503a21df41d6840307ca0ea4197851d091e00d418482ef09160a1c243800b01e60ddc0048f5106620e3c20a83ff023611143044377890e120c0148759072e1302079c0f31a7a119a192c029064a1d620e8c1d1065e17541bb84870a9a147a0e8c2ab065e175413c8277042a00d428f8cbf061213cc0e890aa88d3209408889da81e726e453e8945164e03cc5994467936a29cc49e8b0910b62c0a228c7cb21410e8e57a8d3d15f1020e0eb8082823712bc130818102361a9420a43979a6e022c7a9837f1c9e00821bbc32f0a390dae00b83790a8d0d5e59a8f65129507260e48e7c865f010414dc1dd1099091e4158b9f06d22062088c1970ee101167058c648083010443e804104d201141848ca9091615642ad8111227e46348fa90f30bad04462458451011a1f22022c041050222a2020c041022216942d4880f048e1f8c01a86ff1a6a44fc02291f5058d011604681110082091c01a8279227e16942d4880f060e34d4030805b024e04a40058045026a0d5c32a8182808b09e40938129024216a400583ad0676205432a80448223010412387e3006a04442518dc523ea162c2c3880f227e0b1a088c041011a091c01a8279227e1f8c259805f02220db414d832f227a45c469a83fd0b5e0e248b08813100220d440682310cfe258a197c08d00823a3463c8d31058f217c2eb429b811a091c01a8279024244fc31482bb0512343a088c041011a091c01a82791d1a31e489f806100b6049c00583a90caa03d443781350222168c69a4247808211a2088c0350bd23d9a041c5ab2042098408d90aa80831344020404394a629a41b289228083010c046800b008200d4030805b0caa049c09485070fc6128c041877506661c4481a922f0606091a041c7e30946133c046800b006a018402d8655024e048408884830a2e14540fd829b0106149c3c2429b80161c443b682bb227e053c314829b14ee43fc42441118fc6128c1d14045a27e1ebc1b588808087010413c80348083010c1888041022a145428b8451001612fc2fb4041808609e4188808d04ce) (ReplayFast.packedGroup 6 0x31c07080c5042e43e424b84b1092a278c0178c1f183a305c28782d10936304422f8fbf0c4e1b72017c21721f212c421e817b00a613c4231802f080e311a231c46300a513c606b850f07a2085c620849b896210f40bd840680a7030c06380e1018a085c87c8497096210f40bd8053005e3114203c5fb04ca101a24bc1dd1e4643da029c0d700a5118e06b90ee88b70b440388f56859b183c7ef87dc8467205c1ad40ef8a76118a05fc00300ca26b2039cc8b05be3f0c2c0857f0d021a0c3088f19030e03bc1288131049e0e8416680bf0522126c31380730dfe116c7f24073805601cc2ed40bf8a76041c166866b0cde19a4331870902ea1b647b68fcd017e116c2848497046613c225ec49909791c3e17280f28dff36d43878fcc8dd30e7c42546bf83163cba298c0ff21c50f2e43883ca897b12f429846b38c4e1a0416e467f9c363724185465d947a085c13d82bb00ca274407b8529171d076621f826703b118566a28f86886f111421b45fb819a35e21a9c191058501661f78058852b0a541a94013802619722a5c8731b550a2e0c28dee85130fcc30a41118512108408841ed831a07b2124c03f0ea107864398754835b0664210899900ca17ea0a3c1e10491001e0038146814706b4051424585160912121c1eb0485115e64d8456889b152c42e4437889a10da336c5b511bd19962ce879c8cbb00143f246558ac60fa41e6416b89ee355c8ca82f31cd2458418e87cd02d607ec2438ede8c8b268403289248c6b0c6c3e94615832600522cfc5b10a76167a307c1870312062c480460990e6342a2a0c33b095d1416063877e83eb07d4737422f8b6608ba250c4a10a0911c62388340899f077401a44158082105459183f716390fb60cd8c8c875f127426784c70a820eba15cc13502ba0fcc1f687f5057105660da8ceb0c560d9c0ac413b8ac60fa409d45f782fe05ec0b345ef9dce32320f7c1ef0069179e07f851e8b4f0ce419742d985b21e8c59a4595895202322c8c5d31af901ae0cd80650016018402d812700d63232014c2e90051149e7de806500161efa120c35904820d6a28bcfef0681145624d8cd91e5507562d385a319e2075207fc003065e120c28b8515066a0cac19c81fb0a4e03fa2bdc02f01ae17ba2b3c1e9006913ee3f18f6a895b17e466d43cb8e76179a1e4c35906ba0c046eb436b86d6215a1e1c82505850ede0ca80de875300bc0ef805486a70b9427b82f3060e0d6477884870906462a173c17101b2055a147c1d91cf909b61d483c881e7000c07940598266353a020c04104da287a020c0591322019448a8041144e0da414742d384b606ec73e404180b2264481c8040851f4694512426d80b226441368a25224e28a46e283c284db01644c88065122a10840208369144d04760d280cd818e1492033c3130eb101661368a2700ce0474512805906d20d8c48a8a1d019a03246538ebe84db0474020c003144a01643d280410f720ba40668e4f0f5a00241694067823a289402c826d1452019c510828f0006476c889406780ce27ec08e8a250b7601641478003144e11ec1b18481143a0bbc351426d823a289402c87a50b8a13ac8bc8a170b5a041c29a8545144209b4332825b03763424033885f13f509b608386b30c2a37f475b82ef00961564187406780ce0ab450d406780ce09b4514811d144a0164147848f144e0d8c3498a1d23b62882136c49100cf09b414780671c3909b6136828f922a0474512805906d21ee451380cd05ce0b4a136c11d143e000c5138a2500b20d8c50e80cd01920f9c6538a22823b09b4510828f145204742b3428f86a609fc09089fb0273013c092c0351831047608e812513f609b45108059031e013c09c8d07081e286c515915f10da16dc23c8cc3145104e64fd826d1442289c925857a824b468c48a83b7142a09b45108109031e04948be8d291a0e103c1fd817b143628ac51185b704fe28a429c91450cee454c3588a1d20020bbc39441258af60edc5138a1504da28843d384fb0b7214e427280b5031e04242258e9b0cee19ec33986130d6205d436981251d9a01d41e5828f009a04e21dbc26d1442341c50d83b72382104450f43b7876e09fc51443b7895a24544fd804f1a0e286c0c8826d1442042431a8125144e183c30986ad0cee0b0c2ca85bd076e28a4177848b060e45f419a87388af720a451444ad9a0e286c1368a210006289c2e0904b13f6112c33b87091d6a227c51443539d6a2452136c4ad144e09b45148eb5122a01641e48352895b09b48c18a2884db09b42568a268a9b123c8af44ad8efa46341e18a1e87930bcc8b0919706bd09b68c68a2b0a56287c80391a322c20d4c48a411da346245202cc11d0b4a01648038a1e80b3047402c841304da0f0e2958a2a80b3016408e426d8b5628a41d78a2704da28a21a9c367143909b608e8353143a0ea41364353823a3ad41b38914823b289408e84ad144d04763c385ab0f4a000c51383c306c628741798fad06a6047439043c3a21a09b651084df09ee289c2a68a250b7e0da448a80650192264413683b1145227ec29c847b22ce3d54240870d0e0e0bbc35986d3219e3b341e48a2284db09b41e1454d8b4a34d44c88a210a9a28a42d290070acf287c8e084fa8a9b28842d28d351322042427b8a271d6a341c48a8a1b0c6a413c4fd43a985e6)) (q (ReplayFast.packedGroup 6 0x1240d380e7011e38446d883b907fa4682024c0c10006067c1d88b5b0092031c15e8db1242101260018bf100922e140e78065000627b464d86770e12198c30985c306e6056c5fb8ec30a7627320e7c065000627b40838bf1193619dc358867b018e06445f18d3d1bfa0bbc7558bd3069e05d46d8815314b501260018bf1193619ec36586770d62170c0638d3d08862f4c6d88a5b0f2e2fac23283e50ade39e400180c71b62296c43986a1193619dc358867300ca27b43c88bf7088e2f8c02481cf014a12fa0e7c02107061c6a024c1cf0091111e0c881092002054c27a444380ca000c4f691551d562f8c177900104d22fda1cbc199032227aa199c0c107622bac19981a701990cce0018b1f0b8201944db83530cee1ac458e8065136e000c58f90fd22aa2c64199869316410cce8aa8eab16320bbc6fe826915ed097643980c100062d6c2e08065138206440cf82c30cf61b2c69e83e50f6228bc804879716be07e45ab4245968e3dc459d413b86c62d1a060c25d01823ad40cf825d018209ec5a08003048a0e5c5d4813b0a061a8c17781f9174e000c5d585bf018e45546d88ba514861e5c36482690d6237f45be413b9752140c0018bab175e12e403289d5032604ec31a8ba6848b0974060827b0489097612e850104ee2a1c0018b5b08f616e40d28065006a0ab45af833316b211b41318299168e2cec59f84e31fb50cce0018b5b06c62d1c064852484bb2d044398443174a097455283331a162ea2199c06513aa000c5d585b908f6120417784211d56111a12ec87300062eac2dc80c700ca275482583971f8e03a42818eab196a0bbc1998ca7066212047e5825c888f000c1cb444380062eac8aa8b970c120d8c5d4424589522c02060cbad0a022d72029ceb510e6069c029846d1499014e0298cf7145d014e0018a5b09c601944cb8a43032229742de80c1089619ec339864d1b0a08e41228053147109160f980c1020e14ec78886d3048a04b42af82971475014e22181dd00a5110e1328a06887b3acc5f94439923a29341b28a58810f021c49e44078082062c0c4893c86ef04cc1bb43759d260dd489643b997d62fe45d58d9914b50ece2238ec708722fbc1fb8be886e7064437643718cee19cc33186672196096a0c2c6c719f61b1433381851ad10d360cd83b2848302346f541859bb238ba071c0e3110d043e75589e30481042e27b8eab0d3903164398301065d01c67dd867b0ce2062c7128dbf21860b440388cd50ad61b8c34686a71e8a0dc405b829d0216176a019d0391a0e031401991271b8a44f48d2810f14ba296c5218a5f0b620d9c0ca8a4d22e245547c683e514aa295c29c82c314be158c52186730da6142c714410f818a00cc6e291a5021e2ebc5fc85c106ce2f5c8b88f8d196a034c28183e517de0c4c09986fd1646061433d867107a637c45c941859b4e2eba087d1a5021e06147dd8baa830b043c06291a506ce3eec5cb91a5018a043c7dd834d07e2158c0998033196a0c4c6df86c10d6e188438a9155174a16cc0c482e70b0a142c1338184869b043c06291a5069a0d9c2038f8d1f762e9a087c0c5031200cc89391a50cee19ec33986b10c3e043c1a68367080e3aac7c682ef17da45c48aa83e517be0b9c29c8267170204342f583b906e604c43554407a34a487c5e7434da34a487c5f5410f8cea1bc433d86710c3e19cc89380650266158c1f88dbd218645b41898cb5101216c40878bd3069a3a2c36985370885043e1b683f103120d9c5cb8d350b46366471282e70bd20a7422d810b179903166e2913d234a0194090891d12fe25ec90f89771a0e258c070806512fe247403280c481c30fc42b18133031619ec33a861f0ce21bc40ab8dbd095612e430340339b8a44f48d28065021e24744bf897b0ec2254407084e50182341c8b8896307ca0ff40c58fbb12ee19cc14e8d991c4a193425c8239047600cc2f9410fa24e371489e91a51a0e45c469a83e507fa16bc0878a5d14b6290c5178a5f14ae0d9c0ca84e50ac629341368a550a721b4c43c410fa24e043c5d78bf916be2fec5f783671b4e2f5c1368be70a7204cc05a81890cf605d40868b8704e22b2423d8f32821f062469a85a10b5e449c0878beb174e2d5c5f683671f7602d42728bcf0ce609b43268bdf1a3614e40f98ef5171a099c5c0810d20ea17aa087c1890266043c5d58d991f76389433d8671230e36f2087c3670ac6062469a85af224e043c5ae8b47168209b47dd8e2516aa19cc285877a821f02d40998189021e2f545d6826d1b4e3664712829d17ca19ec085867108b636f2087c4e5016a158c09981890242043c3398fbb172e09b41338ba5030b39d45be410f89ca02d42b1864d0d6e17ac3698d1b08c236f429c853b0d5200cc34c810e81c337148d2806512e225fc7c689770ac60384136897481c34694032897b12a213946e2897f224e25f42d8913d123a14e436986731a0e03167dd89628187283c0498a7e80a72974521805314b201944cb8a070006296c23d85b906a619dc384916714aa06447698e1122c2297c52684e3219a12e4254804080a729740328997140e000c52d847b0b72290c1a986770e12459c52a84210006296c1b18d3d149a476c0648dad08ca0c6c223402f800600bc10b90f90962031c07080c9018606140958435087a119c249402f8186) (ReplayFast.packedGroup 6 0x1eba03dd09700f63d440138cb7065a0bfc13b82630e1615c207dc0fb00160bfc013845304ba0ad41598223065a0d64119835b08fe16ac2d285a9099a0e1c0bf817b06fe0cdc21683b304861f3a12ec0fb05fe3aac0138fdd041a0cb41ac835b0b5616942d4817b048615c20a3ceab09b103ee17f8de681eb01fc7478cb709fa3422037c4f9091e00d43a4806f04ba0c0c27c883d01fe01bc26985ff0906005c18284fb04961c443a7817f0446051c07a406f860a22042478035000603fc27c8061060a04846318ebb21f20b7c7d480b10ec61a2c0a7806f0c1603ea19dc0ff0a410cce2f38520800303740da8ce90c66000425642f582124032167c59b04710546027818702a10b0e358886685633954312411787161dcc008811703ae0982146d17d09260c3a12ec0611155093625d84ee848b35fc20f424180fe3a520fcc31d08fd07c6001800b1119078673d917a833f123c0f8418f8a3620ea0adcd2f09810556155804082771efc7de40df8856168c2d0837481470bbc6fe4075832a3cca002c005001e22b2038c04900a604d425182ce80a701244a88053033e01c45ac836906ca2d6c1d78b4680e301c46838b4080e301d4024895100e227040c782bf0cf619c402980df145e028c8a8906f07fa0db48c68b5721862d7a051c0750092254403889c1031e0afc33d861f014619ca06fd1fb00a5028e03889c116aa0424029804912a2063c8fd9151145e0f9417385eb0266028a03ac04912a201c44e0818f057e19d4324867310462d642e1815516aa042406f8ff11a7a2bac02680db01ba04ec2f584b302a6088403a8f2c82ab2d64029804912a20da41b28b5b168e13dc8b1413b80a601244a8836906ca2d6c24e8b4681bf012403889c112a20234029810922ba0da4543848d16b50306187809b9c36217a038c04912a201c45ad8053224e026a038c0530b9a122c13a82850fe62a1a029c04912a2014c038818f032e270481c8b5880e301c45a080c104f22702063c335065d03060388b410182341c5ac40c181822d54090805300e22d042ea8b5d009225442dd8365168e13dc7278e01150e45dc42d847905de1d2c18740c180a601c45a085d5009225440d48b59018e1b2430980c1009e2a1c38f8365168d031e5ae805300e22d040d48b590b7601244a883650dee2d1c27b82f306b20c6c5ab879707d228bc1588b5e818301c45a0804912a2341c5ac921706ca0912038c0530a0e2d740248951032a16f40608b592072174c4e080c7150e0b0c02786770cf6184c3018dc716aa09b45a3917d1a4202dc1f28a2f01be3b5c8c683fd16be01c45ab40c78092014c0608b5904822bac4a88e2b231a28bc5af80931b322d5c1fe917c8183014c063848f018227045ae804912a20d945a384f723d6153c69e8b5f16aa0fa41798b57063648ba063c0c113822d740248951032a014c5438c9b0a9e34f48ae804f0cf60d945aa83e502e6180c5a380df05e6023c0aa87290bee28ba060c049193619ec3658951032a014c5ae819f06ca2d1c27b816b16aa14e437b8f3307ca11e429091eb1ce62d7c1f48b5680a701244a88b5b00a62d041b48b59018220843398b5d0b720d9c2868b47231a09b47c68b5f16aa3f645ab40c196b6014c5a0804912a2208433b870916ba16e41b39167168e09b45aa40a387fa2d5a04dc36916b1014e6838b5916b601241b48950809312a41d880c100922a1c0298003158a01944d381911b4a19ec36585c11ef6031c6d88a07158636cc3cb8ac080a70ec40248609150d012619980c1076201940cf804900a6056c09d8b5913d62fd422584b90cea19e432486f501362f4427190d1051a2fcc23c901d018e028c04784be814736a4110409b80ca27ac22586750c922fd425c80c710e63aac65a850305ea0bdc18981e114b2463c047809b014608840f9824c83c301944f5844b0cf619c45fa8dbf0c6a2fa209dc15b00ca03040cf83b10666012402983970b82097433d86cb027607840fc871916bd07860608049027601940ad825d0cf61b2c1b1871917ad04ee024833b0276031c0f0433b82b601244398333076203040cf80c906763f14517433b80ca097402983970b8207e212ec5c106a6345c4f841f98cf61b2c21180c71b6236cc1d941e186c636c4526415b83c2056c0cf88c708ca34220f0c1cf02b6067c06083b10666012402985c100ca078412e8b5913d62f84225867304d22e0c29f81f917d20cec5e884e30da615a4151865c84bb073c0ad80650182067c1d883330092014c1cb836304ba17040fc82691b4a19ec365833b149a1e5c5e7433b85460f720f0c7c102b5073e4398eac82b721cc756806501820ec400183330092067c029857d057a0e5c22b86770e1219e437a81cf03c211ec0ad85c11006167429b8513096612dc7c491db086222fc1b1889883c311ec2e088030b3a14e429b8513116a12dc21841cf81820ec40cf83330092014c5f98d3d1eba0d8c232863517a9056e1f280c10762067c199804900a6056c69e8bf282b70f9406082bd00ca0ec4001819f06660124029839708ae19dc384847b050e056c69e88030a722f820adc4650aa21632073c02f01d9014e43982bd034e03a475a81e1014e014c0c58da70cf6187c0d380e9014a023c8d083e506761a5c0ab802f025a060a024c8730006030415e8b5b018e))) (q (q (ReplayFast.packedGroup 6 0xdb436f4019811a1e3c1c88913125224e40c68313043e10340198e77200e20a447c81770b42033400c86770cf61ac43388dbf1262037c1ef905f125d087e18989291226062c28384a5063624c44948913127236fc16586c0831b24a4046878f12260b943ac833d011e106420189391b3224c208ecabf0fb22812051c3e50146100c204811d011e063425f8924831b04740478a8314fa01040c683690f4229fc18d81f5099648bc27b82ef05e629e400a86c90d9e1ac433e8dfd1f7629bc53985d5089a07ec39182ff0e8d04765418a7d0082063400a86c70d9e33ec33e8d691f7629c414c8a7281af01642cc82f4814729f41f28f5f055a29ec20f80411506028c53e83690e1e29fa051c11d14f229f40c683e5124a028c53780150d9e19f47dd80d714e5047608e89250006152c7fc411d94fa0da43d0829514fd028e086853f14fa06340018a7f06c60054336881b14ea1b2426f80b30d62028c1af40d794fa000c53f80d70c8a047453684e5043e09bc066421f83261c5c33686c50a7214ec35b8a7914de151c861421587ee1bcc0498d6880d701ac0b2800483430194005811300b600dc1a6414d84ce2dfa035d13d00d62ea415b8281178a14ac5e1406b8836066c0b3817f00d618da05fc003017e04ee07b8a0e80d3172c0d0400580ca002c0cd800500520fb43df813b00ca002c014819b000a0fb404782b70556099c1a682810c52169c0a6833d18fe0c041828069227a019431c80b3009608541b0922f058d085621e903d042905360cd80050052019400583ed056618a42d382b70542053c1968d2f029908560b18da31eb210ea0a6d13b042a20fc2c190f9164504ee032800b0052066c002813b07d900a6030802900c2149a002c065001600120a0c1410299086610c821b043e30a219fc31f0681081e2bb82068217123c085429d88660a720f2c1e510710bb62a484368033064479740138022004a003c019000d0b2630d8fc2853b10fc45042358592223a117c0b717a507d618d8838828b0c6c0a2881d116e22242fe82ed0aea0cf419f80ad18f106a61ae85a91b8503360668add1a0e06a40fa80cd227a2b720fac29d019a463456e41a9819a06a456e40cd872e03345708003126e0d941ee40cd83ea2b9411a8a11075e2a042da842110a6063425c845906c6069455e80cd10e6032468283931522023c11791d515421f0c56b43af85520e5e557823508420e5c0fac2a3075e2b8411a8a1103ea2b1c1b4893700ca03dc4d741f595420ebc57087eb083207d45578c9b0cf619c417283b107a60d8c55e43d3883223ba1d8c2351422108456b844906ee0f4c0478313067d07d655082b515020ebc5708235142210843f585cb08b20d8c0d28abd019a21cc4488a911a0a2b5c04781f4875f000c49b8e2106ca2af211ac3b107f62b84001893706ca2af41558aaf033234541d7867b046a1b2c56b83e900290fee21081cf08b10f7655e833b8baa0cea1d8c2b715c90ebe1d781a99c5606a21d7cac71c2a2b720d4c5d30352404456b41a98352463457241a9942240e44d783af03522aba1d7cfbb0cf619c40c583f11c4a36fc6cc80f709660c4c0478ac705cf10341a1429d875e2b845728aaf14220ec449b829d1f76068c33d86711cee0b9c5638ad707330e6486143b1875e01944d783b114210a7614e8ae085cf3e341b38abc853b2abc7dd867b0c3e26bc0c583dd126e0d9c55e826d1f1a2b3c56b810907e20b9c14e43dd935e0ec68d180f7158d0ebe557839795ba214c69e40e98d961c62073c0e701d10e162a2840486ff359442f4375812608821b9c07f212d0cee27b833b197d086661c821918b90d4e275841922ad07de2418384811317140fb4085810a02240c1434f8b7a16e458343199c3644841af42d982f63f8a146c53d01ee00e212ec46f0941032e03d8883019508ce03d87ce83cf06b420e8a468197032c4a04039807213b20afc31b2329037e1fd80de829b045471940fb8c6206da000c21f000103d689e80f501f610942e4809e81f7031c07ac5412341029e04f832f066a0b9407f8507014e217c067cc8103ce310a053c85f02f9027e19783351a3a023422a809f0daa44dc3d78177084d027e3a0832e80f70b6418c8b1c80e3114c013830500e2000c03282e5013a033c09580f5055a114c19b91a1014e02a41968003060a0bfc8dd8d4700f63da404f40f5a36e124c6a386971021033e03882e5060a1244242833701f646840018639009208b47ca90f31ef501ee00181c71a8e1412038c2ff00f6088c196807103d615c2038c2ff00f6088c19680710ae1027e879817d0f9d01c6229802705fe0c1403d82b3065a0b9419b82b5001611ac04f80710eb60ecc63d407188a60bfc18282e508d6027c03d82b305520cdc14f800b019e122c14081ab029a15d42ad8f95045a18e403840cf80f608a41968337042e1a44283863918f631fc63885830979027e19b9151051901ee0138fdd00f60594155815f054208cc1728639060a3e8400580fb004e0ce404f8c93019e43e413540cf9f1603d477d91bb050e1bbc06782490f6908ce03d81651f4203ec1728639091e04d203dc0271fba03ec65b833705ca01ec12e848f0466227212ec07b066e0ce47a89097004e32dc1968fdd00160bfc229857108d637243b68feb1f5108ce8c684250b42) (ReplayFast.packedGroup 6 0x283c15b8ae304b603a4556425b81ca2b142958283019903a60728ac50486283c89e80e915b508560c4871919fa0852121c243224e033412d8ae301ca14ac562425b9b8a090e12d8ae315b60ab4121425b95b602fc49a81890fd21c643638cfb042a2a7c14c824381ca2b141fa90e8833b0b940bb40e581ca2ab4154819c81cb06742948ae3017e039456d84a5011a0b943c78177141e2b5438181ff8c3e19c47c18dbf00cf023c033419d833a039456d852915c602fc49a84a505ca05dc56a8629141e030c7c181db8c321adc72c90c2838b0d4c0cec2e502c1039620780e5033a2b32072cae301ca0f9406f8ad51f420fc4507419d81ca0f948b889ad1a3a20a40668aad0a720b9414387e319be3fa20c9cffb0e6d0396206839105ca011205fc0bf155a0aa400d80bf155a0694032803501ae039a05fc193234203945078adb017e402457140bf95b6326c69e86730c9a039450783eb15aa064c05f8ac5056a119400d863501ae0b9455d833d054634bc54f90d50f6e2a3a0c9c0bf158a0af41f2840d21d5039605f8597158902fe0c98adb01ca033405f84170a562b8a0c9c0e91ab6283a074c2b71c2a2b8a072ceb515b6326c33d80e5158a356c0e78a0e81cb3ad456d80d700ca00d40ce80e506a6283c0748ae2831b06443fe8f2e830f440460e416181ae0cba0a9c2e905da42ea0a0cf43061d035e06b887320f9035e43980030256035c25481da81af000c439812b0b16161c40785590f01006e0a98161167207fc0c38b0702c22ce400d8b2902a614e406b8b31028226ec084827704c629fc57d819300821c5c1fb86c91eaa184c331818d242d064e0c382e682c3058458f81c5030f035c59881530b7605044dd819300362ca464d867705ca1c2417c847922cd05860a981411376006c59491c10389054e59b827b02a6035c5988b071a7a058459683e904850586583801b165205044dd80d7166234f40a981090fce30dc15b8b3907e62c7c2cb8e41128e32448ae82e51c3a29fc1d283230d99054e06b8b310fce01040a983f507ee0fac58f8b3906f62cb20a9cd3d160d035e8c68b3902a62cdc8fd8d0722a2010458383fd01ae2cb20a9c1531a0e2c1a0a9c01b165205044dd91c108222c7a06bc5b7028226ec0c382c50cf619c433b86b100362ca406b90c3163e0db41d3414182c22ce40a98b31224e2cdc0a081ff8a562c7a0b0c1531b8a2cc20a9c141163e01944a3819702c22ce480986cf0cfa1cdc0a98b0682c3019421087b30fce0adc0208161165a102418d8dbb1ce603440a482e9065e14620b0c141163e0fd403284210f66251c1b2801b1652065c0998161166e09d457d810d05b646b435686c51a910586099801b16520dbc1fa871d0a721c1439886c90d8a0bbc358864d0d6e3aac1da83cf00b22bc40b981ff059d05068d2814116620ab459c8153855609bc02040e381c61e6a0a0cb31160e326c33b866300ca251c0cb801b1652099c13e828115f629fc59b8ed1037614cc859401b82a62c7c0a0801a82a70b940a98b3104b6058458f425b82a6006e598801b1376096c8938b3684b7096c2958b3884b7006c6e289ba82a7054c0a0cb1f04b601040a08d5b160d0506156814084b70adc0a04153a3ea050600d89bb1672054c1f283f707e60fa40208b1f02822cb20a9c01b137634f413c8b068037054c12d8b310326006c59b82950f660bcc7d682c3058e2c7c16586f70d9e19f464d82e785562c1a165c3f307ce2ce470c8b2c858f0464172876a85870a544a38121027229fa14ac1cf02a5006e00d815304b62cc42a2827b052a12442448b071a7a073c53f8121128e013c01a82b716721f246c642958b421694684401b80362c7c12d8b3102a60adc59c83f31a7a0a5200dc5450aba15147c38b3904b62cc40a985a10ba23e9c583801b16590a5613d8b0684b744f40a9c041030e054c59c8295160e0b0c12d8b1e8587402459882c31f7619ec3388d9907e238946df808f1a7a12cc18982e716610b0e06f8b2c852b0a5402080f71fa62c7a14ac1531672010459885b504f62cdc38b86c90c26198c384826304ee2bec53f8ec30a76273490b425b81ee01020a9c04102a607148c68b311ab62c7c1c283951659054e0a9918d1661054e59b81530082096c14a871c84b7096c58f42958d9e19f464d81c484b7101459683eb1a7a07161568b0682a701040c385350aa2151457d8b37020e0ab458386bf0cee19ec30986630e12096c8c68b311a7a485c2b08153038a05d405a83d084df202c379829915f9090e15b8b3883c70b94882418d83c6096a08ec32f021f0234195835b06b2043c0bf817b0b5616942d4811d03ca15c208ec32b0ae2159c121830e80330aa408e82b500310476046878f05ca0da408e831319ce0cf45558a0d08060634569411d86d202343c7850705ca04742528aab141a05dc569821f056a2b7a10fcfbb1ff636fa0c6c2e50eb20cf404784191b322b7a0bbc403233504761b3808d0f1e141c1728391001600cc73b9007081e20a41788ce702ee05ec2d185a10b4a033404780a1015a04740c6821f05de0dac42a826f20022b445048d99154d09be35786b50d7219f42258a031b7e2ac210fc35f093e0c1a0c6c9a915522adc225826d06be19dc1618aca823b20a40668391006610341b38f8d01be0f7c4d2811d156a)) (q (ReplayFast.packedGroup 6 0x296c0488bf9175601944f681911a2a19cc3338dff0f862e42048cbab003602540248e110ade10245f88e79193619cc326809f17a643540488b90813f119431a409597562fac0e78a5b012a38441ca8bf0812b2fac52d81331756006c024806513da06445fc83b91a2a087c1f8867b0ce63894326821d1c7a116c08280bd02e90246024822d01220a2c3e1409197560f941fe8d3d17e102360d280d710e6039c2548b1e80db039c00d400f80da296c007807b856e2fe2007c97b001e2fc409a8091011e34f41f283e9000e09645f5406d92f6003c04882bd17e2326c33d86cb0e320232007d13d14b601b4047897b032a0af4049808d163e3eec33d86710b2a01ec5e98f8d17d6087c327800e80f73eec02786430206041c0848b8517c6154403d406d92f6065416b897b032a01b4029804f076e02dc5e98eab05de02cc04881dd100e09b414e82f717c606345fb8269051d02460278bf10b86368c0b9915c811b25ec0278bab024207745fc88c50126024458f84db231a2fc464d80d902a204142ed86e3098600d460f407b900e0efc1b6823117d60ff41c08343068e0c8485d407997560ee41db8f8d045d01b605a87c480bf017c031c2a91755017e0b6817112f602d402980b717a608045c88e7d0376361c0f983711a2a017615a8bf8807f02d405b805303922f4a01dc131053e2e4200fc5b722ce400429c8f1b08ba1b742ef85dd0c4e007c36184e70db5007600e807105660ad4114803b0a0e085c0dc8f070c5e31942f28c68807700d4038812110e645c419e83ad0c7204d4170831b0766319200ec331042e3c1c11480710446085c6348c4b18c2315c3bc8079037218ac31f868d03fa1aa411683670696317c1818e1b182a33ac61e400f843e430c1e38e24800f003c02e8161067200fc00e82b70b2a0cd41728007091e1eac8138e2b0076082c0f483010a5e08ca02ec32b02c100fe01d8595003a131c10782a1001d00ee0b08595001e0adc0a78007003a123c00181dd09660cac01d803f04fa09dc3d585910222131c19c83351b8617dc1728cbd1b120a840f481f30426032c0368639087a058c79786750c9208840db86330bf23e6404a403f865603546c3403b803a45d4003400f803a1354003827702c200ec195801d000611540058007091e141c0ee87ab23d2003c0cf8ea900ba018c23b80f5007e129c3ca833505ca18141d980ce807f000c00580f8801f001c132801d000600ec0b082e505d20cd400780070a9a07a424787ab06560ce422a800b007e07340e58cb503f61d6c1d984e91aca0bb40f682091f6d00fe78784e9076639e41458850801f001c0f48161007600740018339091e13e419a82e5013e09948488f0f001e439442883b309d100ee268801d82c2035c046845501ea001c13f827704ca007463c805f09ba176419a82e52432154c44e82f3023900760b0833520c2035c0b080f506720cd4072400781ea035c0b0800705fe03fc1728335021e2272003c03f0556030c003901d0a61001e01f816106720cd406184d10bee131c195801d01ae023401d80c5000d00ee01f801d01ae0234325803b0336029a01dc01d01ae0234325816105ca030c01f8339066a17dc00582e9065601ec3d58dc30076029c0d091a921b61ba43cc40a782c20b9406184d1007e0ce419a832b01ae02343d58dc3006a14bc065407b89ee029a01dc0c3007e007406b808d02c2002c17282e906560ce419a84d1098e1eac42f8dc3007620b403d852f018b0a84107403b806a00ec1f640c3807e007406b808d02c21154005832b056e137463c905b186e0b941748339066a029c25282b910be374441640a781a217ba01fc161066a0cac1728339003a00fc26880c302fa320463980a71c36031463685310696033441c8ab30a562afa053c0d709a2029a062c5071c361a3c6368c1b110617c2061c03f09a2007406b808d02c20cd4172833910be030c34781d7105a003c20a90950a5d030e00e80d7011a217c0b0803f09a20cd419582e51c4e0aec6d783b3105a1f8c77b403f803a035c0468161066a0b9401f84a50a7a04d442f81d504ba1d4c63c815d0e7a0fe4416403f81ae058419a832b05ca20e442f86390bad00760e980c301ae02340b0800b0f56349419c82e9066a00746c4871102fe05ec01f8c8d0f5d00760e980c51a4a058406b808d06720cac65a84c7066a0ba417284f90a6247a43d580c308aa1c4c1f08167014e0aec1d9820909d20ffc00e804682cf053c0b3817b033632f41268253048618e43cc4243905a0e7c6bd41ed9b1205fc0bd81670f5d03160b0833502c20b940628eab018600d402d80610252074c06b808d0016169c2688c8d014e18e4135852f057609243ae41d381ae05841958cb505ca0cd444e413b875a44ec02440e983da1c9442040c783a600fc18c40c3818e175413c84d101fe341c6be816106720aac13b8263006a394c42f80c2818f031c683816106720cd417280d701cb0adc31c8c3109fe31ea063cd0701ae05842ca833908aa0cd417286d50c7214bc23e40c3806a000c70e80c702fa220c44b40bf81d226b40728ac5017e0acc09d40bf848602fc49a825b05560a6450780c3153e341c09887f715b5096e12180e9135a03945628aad1c2a2b6c07b8a0f23f614ac066424381d226b40728ac515c60adc09d40e98486) (ReplayFast.packedGroup 6 0x12bc04780f903e601944cc807b06c601fc2d980071a7a280c5398aa323aa00bc2c9831b155101ee2be8aab14fa01ec32c8d1481f312bc05480f9034a000c05f80fd06c603fe003887320ce39740738f9314e903f643981a5007e001c0738a7c81f315f4257808f007e01944cc80f91556283468a867b0c3e3dfc0ab8a9d025a04cc5698579053e1eba07cc4af0152001c69e90f914e503d6439830a807f341c8d084af00ca3ad4439812b050e069c003906708da342c07387db081a0ff40528331066e19fc81082fd0e7e089c1c481af007d0396189865480f301e456c840115a5036600180d781ce3fe206ac003017e01944d283631355034616e868b0c16382c0ee800701fa048401a8c1f222a077c16440cf85ca003a062c2b50189032e0998b8c818b001c2e382b70006031419b84131ea210642be80cb091e033c8e88dc9197e44fc3cc8c8b0c01033e06584870906123c15b8003018a002c003811b066200247a885c7004609041818169088a033c27c878d0c45033e2478dc90ae1020e003851f19ca020a065d073018b001c001800b0236338a040c33d01020d1a061c42f1e4d00c60c88f2f0cee1c2435886130cfa371c0278030817b32142c18c80816f0cb43e940b3974625bc1b28bc4814f15cc135852b06ad02562e385188127001c6f54091800e1472044c53b0dad01ee53e84b915bd01e61e2907108020fac509406387161ba202fc5c1069e2c2202ec42505b2109a026c1eb000e098c41385ec809306540c58920807f14948338e5d0cad00ee67081b8803f007c15b803e803f00fc01d8b8f001e09ec5d48979050227ac00f8171026e2fa4024840b000e0132024c5c1011e368c027827f1585007e01d8b8f17ea09ec01f8565175225e439b86730cce0a440f9800f0566007c02983670091013612c82a68093361c5e8403f84f600ec01f82bb042e089201fc27b1752003c01d8b8f12f2296409885c100160ad458e87e10dfa0d9c1f28bd1007e455c25980890c8e140c029403f801e157c75289e91d06014a01dc27b054200ec1518bf4807729644bc8ba9001e15f47dd86750c920a7c58e84b90c3a0dd45f481f30af2052c3d7401f92f239b458e400f803e02fc03d8a5b009225ec01f8bf7009a2fe42d880c51756003c4f6805f0076024c8528d0e8077018c01d8be3003e02fc0268bf9018a01ec52d8bab1f7619dc33180490ce63b440e086750de2199c00789ed00be231458f829f172238bc28a882e807700fc5fb804d17f200ec4f6807900ba0aa403d8a5b009a2fe403c803b13da00fc5fb8bab1f76025433d4079807600cc4f6403b803e02fc024800f1756341c024801f017e003c01d8baa80c7007c05f8049170a018c4f6800f04c62eaa031c2671709017e03d8a5b07ca0fdc8b88bf0809b024400f80bf009227b400782ad175500fe0678049003e02fc007828113d9007e13f801e807702f45f8807b14b615f490780ce803f01ec52d804912f6231401f801f17e20fdc10a8d3d17220a645d5401f8076006c01f8277003e01244bd8bab0e6e19ec301857d00f6296c0498078803f017c4f6807b14b600ec00d803f04ee018c024897b17561cdc33b87090d6219f45fb81dd118a0134091801f17c609b45e9839d025e178c32d825080c701244bd8bab0e6e19ec301807b14b6024c2be83b9026201e47c68123073a2f4a02fc03b17ee00fc019805d80f6296c00d804912f62fc41fb80a701662eac67d86750e6d00fe13e8bf9055a030c5d5403b80c601244bd805d17c602dc5fb8539019619dc331803b016a00fc029403b816e2fdc065867b00ba2f8c02f804912f601ec52d818904e22e14086803b02e902de142805f80be09fc5fb405f80be27b202ec27d13da01745fb805f819619ec024897b00f6296c0c4803b04ca2e14083805f02e9017602e857d016e2fc4248858e816f01ec9078a5a812b02dc04a8bea816f2fc4024897b00f6296c0c483eb016d032e03d86bf14b501ee89e807b17e100c60c68dc70062007a03dc07b01a2032c4f640d1818a01245d58421026a345c69e867707ca0fa43588beb233e0c6c7328be30352042475740cf818a2eaa065c0cb05562eaa065c2b717f244f45f88049026a032c1408beb07d22fdc024897b032e02dc33d8736819701244bd828117ee032c18d8e170b5207941e480750a662132065c5350a7239a45f140c5855a2fe41558a5b1a0e01244bd88c517e2085414c8b90818727b4024800f017e099402489ed001e02fc5fb82a5170902f61568bf8812337145f882b714b602f41f58090817b37145f882ad175633d41568bab1b8a326c5f840b78d961bda053c0a70556296a053c03317e2029c1fb83eb17f202460488bea814f006c0198bf105062fdc05380b3809225ec0498bf120062e4409a81891f0213240b7812d17d615e404a831b17c60f8c29c8d810ded029e67d86c7009225ec0c482830dee2fda04ac04902be04d201fc04912f605cc05b803f17a60b4c5c24091881201244bd836517a639cc046c0070a310126046809114b62eac04a8bf9009202a47dd86730cce0a7c5c88e2f03e6001c1154095856a0122048c2b3009301244ce80948093025400d806513da2eac0c88049045a296c0488bf91a2a19ec33986cb0cce37fc5c880a713c636bc1fe871917e1029e04a80490036)))) (q (q (q (ReplayFast.packedGroup 6 0xef441941438216001c6f580732072024407982b5056600743a3410b82160c14048410b80e6375c123872880e701cc04840aba2fe05da039c007093a13dc247833b03de042c184824322fe01cc0b28287067a02ac1aa8175028501ce08580f3000e1274247833b050e06a4121824903de07d489d833d06360ecc64c8c8f00e630820fac0f3000e107c12281f5030247c465f4249a2fa34a40bd87c68487042c003839a8353120c27b81a88217123c003849d06760a1c17f80710e52042c0c089ef0485091e17f80908487121c0fb81f9063a1c02120c14f108644fc6b84233891e05cc89881a90576107c11f83b311da0a4c372423185ca339a117cebb014d027e0ca809e845b00ec6254185a2762112059c007035a34f437b8ab11406061454c400b80160f6a001c0030165029e00180a68453000c2b9422780060a32112c0030f310126001804881d3000c074401f8006007a0e2c00b0389054e00581528033000c00c41f7801607da0fcc00b03f10886001837283cf000c0f340878006021a106c0030419087600184068437000c21e4213800610e2071c00b01c5083e00182cc82d7002c0b5420b8016211a104c003078500de00180368403002c39640438006010a0fdc00304d507b6001824683cb000c23e41d7800609220eac00b10d5074e00587ac8073000c01c41d180161fea004c0030011073e00187d4839b002c3ef41cb80161a120e4c0031ea1058e001816282bb000c0ae41c180161e6a0d7c0030be906ae001853c826b000c09a41a9801613120d3c00b0d2d069600184a48343000c3bb419f8016324a0cbc0030839062e00187b28313002c2ba4149801605220bfc00b116505f60018ea082ef000c74a4175801621fa089c00b022502c600180b082e7000c0d54171800624120b7c003121905b600187568043002c0104169800624920b3c003124d0586001891282bf000c4944157800625020a8c0031295051600188fa8283000c49e413b8006257a09bc00311fd04be0018952825b000c48b412b800624ea091c00312b50476001894c8237000c4aa41118006253a087c00312c104360018910820b000c4c441038006260207fc003125903f6001897e81f3000c4b140f58006261a076c00312d503ae001894281cf000c47e40d98006256206bc00312150356001890681a3000c48740c9800624e205bc00312b902a60018918814b000c49040a3800623da04fc003123d027600189568137000c480408d80062592040c00312d101fe001896c80f3000c491406d8006262a034c00312dd01960018984808b000c498403f80062422017c00312cd002e0058003839e21cc0958065008a01a414384af007e21cc00180a900da17648338e5d005e0d1425187af071e03ac130402f895e01e419b802f00fe026c07a407f895e01140328069050e01b40548079066e21cc72e90670576000c8dd8f69052e07443cf407990e612bc022806500d20a1c0368e5d20ce02a415d809d04a600bc003800300fe01c48dd833d00f211a47b48327052e16a43cf8e1b0d4501e6032804500d212bc017828704a601fc038822d027501b625780a900ca01140348287005e0a8c232857d04a6000c036825f0b1a01fc03891bb22763e2c03c800701a231a203cc03b00f2314201dc21b007610a203fc00710e6445c41680798fa2093a036c87310be01c4887860080d312bc05484af0aaa00bc439826900d201c489f8309195235ac3004069895e00bc1348045007e21cc42f8ca901ea0cb419b882d00d20aec6d78865076501a61348ca901ea0cdc0038614808b12bc43981a519f201a472e84d7005e01141de83370c02001c0738f0680d312bc022887319f2069401788730fb620b442f83370cfd01161f2806d00f212bc04e82af008a21cc0d2803f000e419c72e80e71f26010459583ef163a0b94034833c80f3172c046406d90e6069400380e700f201b4257803f0152105203cc4af007e02a4192406d808a069443990671cba03b4257803f01520294402887b114d011643981a5008a378443981a5095e001c00180a900da12bc0548873034a001c03c80e7008101e61b18873034a001c1fb80e7162d011643981a5000e000c157806d034a21cc6f084af014a0d8c15781a5000e21cc72e80ed01ce1fe40208045114e0fac587837d1971011601f800321fa0fd4020402f895e00fc054802f034a01fa017c03f000602fc0228f7901aa00bc17280f71ef500be022802f00ca119403c807b850e094c7a04079800e21cc2e2851900f216b468485450a86050203cc0070b120202022c4af0152027401f800710e6032402280a306620cdc2c9883921ea210c2bd82e2808b01e4257802f013e119405b803f22762b0c5608a0707d6011203cc02f095e11943e9832d23e900be032803f133212bc0178003017e023c56f8a131562207c1b1837719362afc56c867b01ae1b2c0be8422805f12bc0548065007e03644cc857d005e05f403c83e5000602fc257808f0c1a03e47bc83f700f607cc42840f9800e000c0a282eb02ed036601f81a5095201fe03f834901fd035e003819c80ff0694003887301b100be257803f000e21cc00180f900fe00bc0d28cf90952278c84a87d301ad00be25780a9005e000c05f803f095e023c07c81f300ca266403d84b91ebd00be00180bf007e) (ReplayFast.packedGroup 6 0x3a00fc003003d02fe00180be8037000c00d418b800607b20c4c00303c900e60018038830b000c393415d800605720c1c003035d05fe00181aa82fb000c0e34135800604d20bbc003034905d6001818a82e7000c8dd416f8006207a0b5c00302f9058e0018bb282b7000c0b7414b800628fa0a4c003172904f60018b44822f000c4e3411380062d3a082c00314cd040e0018bfe8203000c4fa40f580062d92079c00301e903b600180ec814b000c05240cf80062922062c003178d02f60018bc08167000c5c5409d8006266a04ac0031775024e0018b748123000c04e408b80062dba043c0031465021600189f28107000c59e406f8006222a031c0031061013600189dc808f000c5354043800627e201dc003179100de0018c02804f000c5bb401d8006298a00bc00316d500266db8eff09323182002c003066e0b940048639000a003c09a918d00232f5c1b380fc8013002419b800480130cdc0018027000e31fc172832d196a18e40078009007604046294005800e31fc00280bc8013001c296400580060cdc31c850f019d000e0488009000a001c24384830916011c81c870f000607dc0c7856d00221a1c1174011808e005c00181f7031e15b40498005090e07c404a903904f21c3c2458009000e0f94194822f040e007400880cd0166010a008c487000607dc00b804701260bfc04a9039031e15b4182870f1d0a120c693841f010e099c1c6801122de43ca00ec00303ee005c023827905fe025481c818f0ada1c3c7428062802f000c0fb818f0ada1c3c0239039012a001400387ba8007011c0048005000e1114001830500b6049c03081290682072c042806f0039000e0418445008e005c01b8487009a0bfc0ea8095207209e404f848b08f200240028f990006020408190d70209021e0c483df06520732041c445008e005c01b8487009a0bfc0ea8095207209e43878063891611e40048082809b005c01b8445008e09e438790390916121c23c809500120014003834702b607446ae8082802f0014003804d002e0d0c1f280c5012a011c81c8279013e122c23c8009010e08a485982670745005e0268445008e1c3c81c8483090e002400280071ea6005c2e38201065214bc89f81fa802f011c0048327002e3d4c3879039090e02540028007083e0ecc1a3821905fe07ec0ea8062809b00240028007009a3d4c115404d808e1c3c81c8095000a001c1a182b5083d011e38780930916022c8be83fd0ba6013402382868117022c062c005014f001c75d408b809a0024245808b0906121c04a8007047e07042e383e504010136049808b001200142ea8175009a341c053830505320ccc842852f21e6044a053c0071a0e1c3c15685d5090e0254002834702b605fc199408b8552122c2438093050e1c3c04585d322fa391c1fe800d238a063c08b817e811702540b9809309160ad43878035000e0a1c10b800504560a7c03980a70a46069c0458c71186231fc87986e0814f063c0048005000e09848e381d70bc2060c05383431ea63c5474b8148814f02540028093000e141c20f83d907ae04f46388c6b1f3230c44278c7e812b024400380051d76122c71582b7000a001c27080090566029a023c48701260ccc2d584f902fe003408b4037800e025200ec037027d0016048804701260f2c01a8005003a05da023c70f008e0aa40238175031e1d9c00480071a0e031487c81fa818b0244038913e808703342958ade8007000c29583f31a7a074a001c0031ab6010a041c21b0426058c0d080750a722f9c8048be0808f011c81c81d901e60c240048093227e099c1128ca921e5011e049809109160764184828703be03cc00480c5031e020c10b80a1015a088c1058047236a11d470d83831c8e107c1d981848107063c0b580930122122c0ec800706120a1c0ef80f30906002406281c9057613cc04190e7023e16942e9823302e6052c47641df83b203cc0048007015e38ac28b8165054234bc89d824103f50766038809080d7276c0358a4683a72f0c758807e8383010404381fb01ee34f44dc41ad8b4617a20d4c0a9148e0d941b48a4100122922071c0e3005d066e41b811a80bf141c02f410b886a042a074c12101d1063e00386ee82eb001c413416b800e44c20adc0070ec905660ef815882873bdc72941138f4205a2085c44503f10406111820c800b0a0415b913d000e04040048005021601c41598113072208ba089c629000e3aec0fd410b8012001c079913f02ca0a84159834102b607ea080c10104fa071c89e8005021644fc3148165000e0acc23881e4821744f4003830505fe114c03882b31bae070475d818a820309f4133819b031e0404182845320a621a2080c19b04ce063c73e913d227e197c09a409f832e06b404f81e681c70dbc04640ab8b72144a01ec03d01f101ce174876e80533aac0d2402182460adc096401381420082004c0731c4205ac04880ab002601cc81c8121000e375c39486a505fe03cc01482450e8e0c6c00483b30716323c8858c968157024427b801300e6038c0559039000e0c14079874681c70484003814f0a3a0c14631913f020100a67de8029063e044a009c0910286038c0038deb00e613dc00982b503b2042a071c48700e6375c071410b89ee004c0a1810b0ede074c0798073000e085c81c82b3197e08441c383b3083e)) (q (ReplayFast.packedGroup 6 0x2ed41b7852d18fa31dc0be838880b3019c2958042808f010c033852b008e00e403f91fb01ee02a2023c02900ce004c1368f8d008614ac023806513b2277c2b185cf000e47ec8a8899500b21af43298035024a01b44de8c7f01b6142c11d81bb21e501b61c88503196a1dcc1948d5c80cb04e401440478052004c136813913ad010e009826d00ce16cc0148043011a03e4414840d234a01fc02e803908f601b2021c0330086011c2088bac808f010c0098f8d00ce47ec4148a43174e187477c4043808610444ea40438052004c136924b08222e92009c01300ce00a4021810f1732011c5cb80331052274c9258ba0808f011c2958ba0808f44f452091270135010e009913d00ce0d9c054808d0086011c295807f224e0212023d13d00ce16cc01480f9006620a4172820f007201fc184847b2091010e0098367011a138c03385b305de010c23c82ff008e03e401988290072120403f4047a27a02a400380670b66011c1fe83d50679011e046802f0ac6016403286b9016e1b6429c826900fd010e014837f0027004c023804300fd011e89e8829224e011c04483671482026e07b89d2811302a4042c0f70071004e009808901be0212044c02f06ce2e6a042c013227a02141b380f9015203dc044917107fa0d9c017408986ce00e2042ca4117362e5c1fe80f722e2274a009c007227a019c0448a41002602146df90c306260db41188b9701ee274c0d68d34810b2dec01486bb0e120212009c08900ce043c89e8a410c3a2bfc0038e8719960bec04d82e505e20de40568012813714ac5cb408989c6019c2b183c5005211ec003913d0b660d9c0b680a907e2026c05584b9096a027435e86710d721a7c04480b71d0e0bbc05085370c2e1b443448641014a029c1898f5306a23e6c05d81fd01460e4420682dd18b5029e0548ce701f203dc1338038814b0b94051c52b01f1028627186d8813b44f405480670ac600a423d85b321860db466580ef016d026e2b186f90dea19c42cf90c30a8e02da033d18d00ce026c5db4067a31a06ac8c6802900ce46945d79127179614e423d917107fa2efc69a85a50b5e44f4525809d0e0e155a04ec36f0d5a1adc8648d3905de0c4c1ac4067a31a27840338bcb23f620a452580f7175d019e8c68067013709b40d5408f80760314295800e80cf2784034924b176d00a60148aab231a2ac40478067017e00642958aa4811f0044539406780ce03340af80bf06d247ec555406780ce268c066815f017e280c1b48aab105203dc5524029805202fa033c281019900fe00d8369166900e6033808f231a043404e809b0142029401c803f11d2028a033c08f00ce05c40538039007e0db41b7906f01a9023e06b809d0136029469e4067813a026c01c803f0142028c047810d000e087c0338d98814f0274053808f0219029e0ad809b014200e401f80a3014e03847dd40a78a560342052c039007e028405183eb07e2035c8c6810c813b004404e408f80220ad40a24039811e0aa415a810d0142028c04d80392012035a01cc0a5056a043405080a30072026c7dd815b01ce1394053919301a1029614f8136807300e415a810c807300e406b80a101460ff468e809b014a3eea053c67302b616cc2958ef502e214e406f80d4814b19cc333803901ae0ff405080a3053e04dc71781f323f900e62108db30071028600882b3028902761548144811f00440a240858a7611ec401400b85e60464005830880fb46641dd82f303020db4072835a80f3028419f406d85de1202032c53f20ad011e0078b9706ce03e2021c367174100de008852d0035008e008801a803b006c0ab8367161900460038011227e029c00883370c71005614d80348023070400883ad014e10440e0808f18fe008c06583e5066205942018015013a0074021806513ed007625c81011992021200ac03709720054082810301e604cc0ed916c802b03a469e80150d8a199c02381a9003a01b465a817e80db021c6ef82990295011e00a86c719f616d469e8ec51ad2025414c8148806f057465a806d1a7a019401d8037008e09ec0c28ec480cb14441b480791d8a0192036c0e914d201b46008b73026602d4158810702122e247b88bfc8023029c63f8023019606bc00784b90a1e144400880fd06d22fd489e8f8d04da297c5f78be7026601f41f283310dfa32d45d7805305321f5c5c9407da2a234745fd90d9175d008e053821702e6008c093812900fa02c40b281c72276029c0b982170046049c094807d0162071c0b2800718fe04841d680a482e7060c0538527042e088466f8121014e149c10b822110ea07246eb828104ce09f40b9830d1ed239f412585a51a6a43cc0bb41c7860a00120e0c135014d029600784b91acd01e605284b900f102764cf84b9013906be4f884b9001d032e15181af0196001c10b81350ebe13020d7c007042e032c1518e4d0307001c87c413580e20012065c1af066e106420980cb227e04d2065c1af011e102420c841307ca001c63f82b70382060c0078511055a0a8c01e90a501963ce20e0c1af066e001c63f857d042e0a8c0f083a1045906be20c8413000e130415b8217054607840d0c1a102690046008800e835700ec3ff8068834f006c095836915dd069616f8c1480530da40af4003800600a20d0c003044d01260018048831f000c3a1400f8006) (ReplayFast.packedGroup 6 0x37c5a4818d22ce0b947be4033881a45c47c689c304da01745b082ef0319009e0198067004d00ce006803300e204f4804808680e30da4006811d201204b2019c2b3006500360088d0700e200341548aee801b0aa4006407180220aa400d406b807646940294069856a01c202cc02100d20da402c4069856a008a010c05900420da401340598042048c00882b50255008602c8021002204aa010c05905520474804802080b3016403482b300222bca02cc06b00de0da408b813d0a9e34f407a805907ca0fa48cf801680eb0acc036407180222b9a037c00b04fa00fa036c011136501ae155806980d20da4043406980d20da4804813c80d30044154803280b30da402c400b83ba002a032c337060d01661b281128017002c1548011001601646838aee80b30044019c01b001b0da4095400b80220034019805900160da40d38021856604b2005c0590016008402981c5002600cc003806500cf0da4091406586d23eec1b1867b03fe04440ce812e80b3002c0108053038a004c019800d00222bbc08d8b73056628c47dd867b0ce2016402fc36716990166003819d008701845b44021801a0084021803503363062021c2810015008600580130042326c33d86cb0086356c0964043856e0a040918289007100861b48032801700cc009800b0086019429583691ab60082021c00b002600cc2e0800d000e004401f811b16e2065423d8f2f06ce19dc5a6863d0e12459c5b18043006a066c8e1818703760074783860080870bcc0858fad022a054c89f400b806600340038013002200fc02982e500be2bbc08d8b7108f60d9c5a680790086002c02c8b62808700fc5b8811b06ce2d344e2924b00862d8a02fc03300be01961b480d880bf004c0cc8f2f0cf61b2c029906107ca1bda019c0110036003404580130066013e159808680674024014c2b5004d0036009918d0052009c00685cf23f620a4808808700a600ec00b400d8052004c049804f01ea44f40438033001a0a1a019d18d004e00cc8b8803b07fa005a027c091231a009c03180310a5600cc08b40298026004401f804f02560d9c574826d15da00a4579847b00b314e403a40298022013c095836715d209b45768013032a170401f9127005226ca027c5950a5a013c8b88033227e165463f801d066e0ca4239404f807e00d4023801d0181011e0088880807f013c546803f227a27f201fc03f008e004a01fc04f151a46345498fbb0cf619c40b380bf007e0d9c542826d1f1a00645448a8b1b16014a027c167009b0da405f4047855200fe0088a6c807b0d9c4df401d803a085c003830518fe01c40dc8f9918623c2c04c844f18e1007617f8305003a004400d81751d5600f42428011183231ac0ac8f95188100f617f84530022006c182818f183231ac0ac8c40803b341c8c68007002231fc00e815102820b9489e8157008200ec07583fd0d3500ee7dd867b0ce20e6200ec01100360d9c17f8305003a00f401d9150807b00f458a401d8022006c1b3918d007a2c5c172852b003900f602e832906b6070c1ac403b866e3e62017c369137100a60278862803f004415b801f227a00bc009801b00be082433d86710ce60a1c0038028805f00fc0a84029803631fc285817502d600a40ce841b05ca3dc419e83130fe20eac2cc85390b060db41e68b24805305ac2958188803f0044090814f0881004e00f8011002600a41b482b5003500a615a81408027007c0b7801300b2027c026845108461b1435b8047000e00a40c581a900760da40b68069005e36fc861807d0626038c41c8cb5007a04741728c7f1882318c25a81bf0d6500ee009818b00b206a400f816f013e013422884230d8a1adc0238007002200ec04a8dbf218601f40b182e518c61bac63f4059803e0044032836900b101961598140809b00440338065009a050405480af1861019600f806b00da013602380650052013c00f8369009901b600f83f70026065c03387190d8e33ec6b4813b00220a7c0a04067803e004c003801118fe019c076818b06c60c6c34a8c7080d700ec1b4806880cf0374032c0470fda3062026c2810099007e0098081008e00a400f804f0502276a00fc013008e0194033801f050203dc4ed4067808e0a0401a83910022078a032c01300222c141598a4680c3430c1b68f6e808f011c03080cf002602f40768011003601bc15a803b042a0a7c0594061808e004402cc2b30035011e014804706d201fc23d80110282004c0c5805900720acc15a81cf1eaa14d429c853b011a02dc08f872080b300a4023836900fe11ec00881410b7e099c05b853b05660ad405480691a961c62023c013008e04840358bc3005211ec0c5805922aa2ec429c88030026062c65a83131b662ee40088b050e1a19c46df806080b3004c0408bc3005211ec0c58b4309ca01640dd80c708c23dc43288bb10e1214e44014061856a2f1202cc02921e2011c009808100522f0c60c8059168601840de814c80c313948e1863b08c10166094806103163aac0698235060203c46ae87450079011e0098081178600a40c589db24962ec4021cf71050d004e00984110086449c062800f231a14ac01d404380261044007804d008647ec07b80ce8087004c8c68411011d004e03380131f1a010c023912700b214ac5de4059802609b47c68043008e449c003839100b2))) (q (q (ReplayFast.packedGroup 5 0xf945038a0b0ac60d9c5028cb504da0c4c7258a088063005c00f8013004201ec014802f0032173c8039011017e0d9c01880f7156500c665a8313043e00ca017ca130b9e401c01c40198052008403d80170022007c01780311506006401cc0f7159100c6017800b017e004c0c88da50b9e401c8088031006703dc5604031817e139433985c101ee158c09986d30cca09a454b402f8b9e004c00880bf0082284c00c9011140e282c1b38a0504da282414f805f140100a6010807b0b9e007c0118161002205a406480130032404407f803b0089008e03d91fb0041006600c80be8043005c008801f017e00840118a7d141a009e07b80191585008e0098191017e013416a80bf002203240b48289003203fa010c011017e00841b482b302d1008600882b314f9007e00880bf003e0da415a8168803f463400882b514f9005e05f8039002e0da44d54017a31a26c400f8d070b9e004c00b9007131e269c808803b1351005e1598016803f033405f918d136216cc01c801f0026451433d867106ce269400b918d13623e344d4852b134e0acc030898e803f0aa400bc011134100360088023001a463413e8016801b003413e8023002205a4541801f14ee0da48d28a7c803f004c011801100420104140801e804305a41b4803b14fa487c53d400d9a0e0aa400680bf0022005e53e836902d100361548d0704fa00e40118011005d002e006802700a6008400b800b007e44f451680f704fa26f2013c411004300a401380208053005c0068068804f00440134021802e00345a1401780de005c010804f00b2271200bc02100de01b400b82b31325005e010806f0072005c8c689cb1f7619ec33886770e1200c401485c100c200ca018c021009e272489e805c8053014c014806f0062008403a4031804200e400b8993007600f2014d18d004201bc4e54021805200848c68031146e010c07b8052808700a4010918d002e048c0278b79200e39dc2d185a506ce05e40bd8b5306be1c84177818d16cd00c689e8021809e01640088aef00520ad40104029809e016400b8063089619ec3388029146203dc02980430236001c01880168053013c02c8063002200a2031c41100a603dc029852b009e004457982b31469017e0c991ae80670d9c019403d93863e3401e405da31a013c00b80d9146a2de41b38b511f1a01ac5b6402180422dca027c00b04fe00fa018c19d00bd00a61598aee802f008c0148023009e01bc08b80170106002c01f827f054a024a00bc0172012022a00bc00b007e005c1398092802f01bc08b80f700a6018c048803101ea037c08f8551077e221400b4033881a45c40198b4b137e) (ReplayFast.packedGroup 4 0xb4424c8cd50afe16048e9850b00ee1caa013c005003e0c42000c001004b07747804001800a007c60a802503ba0002012c01f1855008e0038c7e803f001c63f801f003a31f200fc01103ba06c431685df03ba143c0618f20803702d405c80968033303c18b8c0c802b03ec632400f800a3052006c1210019001600c800504fa02fc003801f0629001600f8011000a006c0038314800b005400f8005002a0b9400c80070566004400f822b053e06cc18081470032005c0f4800718fe068400783290e9a3c52007c62d0bbe18bc37380110046003c2618cd518ea30fc2958cae8047001c008852d18623c2c63a401f80323c0400e8c628033004444084cf04f2077400e84cf0032217c13381428033007442f8019099e001c01283011d5606ec00f805b045608f4102813f03960f0200fc1dd00260044025801b02ea00dc2e0913d043a198200cc1dd006a007c42f81270032350427d401983ba007c42f8023006a048431c80188047019419883fe80430afc1608048803f077401a801d227e048400cc01119da06e200bc01f002e00640088154803f0aa400c40178032005c154801102d1005e00f80bf00221bec00b801f017e0da4013401f9a0e006601180190052008403d80170026007c0178031017e06446d2867b0ce2173c8a890072022)) (q (ReplayFast.packedGroup 3 0x400b8121017e004400282b305520a7c13382810362004c31986890582069433b86730cc60022001c1350002005c002822b05660aa414f82670026002c101800f0006068c039819e800700046548002801f000400b800510d2169469a8e7d000205da005c1f300163c5400881b50c6617e4315868d000202fc27280170242001474d80210ce6193411c82371c7a006c05c8051003100261d48001019a015402b802b005a065476085eb152a04c44ff4001804607740db86330d120b7c00f800f004a000401381eb03ba007c0db862f0dce18ac13e827700223d0400a8c3d04aa095c0b2833119d6083c630800901b6) (ReplayFast.packedGroup 1 0x7000200740234001800200148764001800600040068016800700444408003000a007487640038006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28517 : (runProg 6 (evenMask 217) (s28517,get4 s28517 0) p28517).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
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
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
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
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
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
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  intro h24 h44 h88 h90 h92 h94 h100 h102 h104 h108
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u89 := (R u94 (R u92 (R u90 Z1315 90) 92) 94)
  have u82 := (R u94 (R u92 (R u90 Z1325 90) 92) 94)
  have u74 := (R u94 (R u92 (R u90 Z1326 90) 92) 94)
  have u122 := (R u94 (R u92 (R u90 Z1327 90) 92) 94)
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6381 u24 24) u44 44) u88 88) u108 108)
  have u95 := (R (R (R (R Z6382 u24 24) u44 44) u88 88) u108 108)
  have u47 := (R (R (R (R Z6383 u24 24) u44 44) u88 88) u108 108)
  have u111 := (R (R (R (R Z6384 u24 24) u44 44) u88 88) u108 108)
  have u10 := (R (R (R (R (R Z7090 u24 24) u44 44) u74 74) u88 88) u108 108)
  have u18 := (R (R (R (R (R Z7210 u24 24) u44 44) u82 82) u88 88) u108 108)
  have u25 := (R (R (R (R (R Z7496 u24 24) u44 44) u88 88) u89 89) u108 108)
  have u40 := (R (R (R (R (R Z7547 u24 24) u44 44) u88 88) u104 104) u108 108)
  have u58 := (R (R (R (R (R Z7560 u24 24) u44 44) u88 88) u108 108) u122 122)
  have u2 := (R u18 (R u10 (R u1 Z43 1) 10) 18)
  have u9 := (R u25 (R u10 (R u1 Z414 1) 10) 25)
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u50 := (R u58 (R u49 (R u18 Z2550 18) 49) 58)
  have u57 := (R u58 (R u49 (R u25 Z2921 25) 49) 58)
  have good : Claims4 f s28517 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4290,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1051,Z5061,Z1051,Z1051⟩,⟨Z2378,Z5865,Z2378,Z2378⟩,Z3395⟩,⟨⟨(R u65 Z227 65),Z4534,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u92 (R u90 Z1436 90) 92),Z5206,(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,⟨(R (R Z2671 u36 36) u50 50),(R (R Z7561 u24 24) u88 88),(R (R Z2671 u36 36) u50 50),(R (R Z2671 u36 36) u50 50)⟩,Z3632⟩,⟨⟨(R (R u10 (R Z485 u2 2) 10) u26 26),Z4740,(R (R u10 (R Z485 u2 2) 10) u26 26),(R (R u10 (R Z485 u2 2) 10) u26 26)⟩,⟨(R u100 Z1848 100),Z5366,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u127 Z2850 127),Z3848⟩,⟨⟨(R u79 Z751 79),Z4890,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2121,Z5633,Z2121,Z2121⟩,(R u58 Z3188 58),Z4060⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4342,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1100 u24 24) u30 30),Z5082,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2454,(R (R Z6874 u44 44) u108 108),Z2454,Z2454⟩,Z3458⟩,⟨⟨(R u102 Z283 102),Z4630,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u94 (R u90 Z1532 90) 94),Z5256,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,(R u113 Z2727 113),Z3689⟩,⟨⟨Z565,Z4765,Z565,Z565⟩,⟨(R u102 Z1905 102),Z5401,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R (R Z2910 u88 88) u104 104),Z3881⟩,⟨⟨(R u79 Z789 79),Z4921,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u58 (R u10 Z2156 10) 58),Z5730,(R u58 (R u10 Z2156 10) 58),(R u58 (R u10 Z2156 10) 58)⟩,(R u127 Z3248 127),Z4120⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4438,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1171,Z5140,Z1171,Z1171⟩,⟨(R u113 Z2532 113),(R (R (R (R Z7315 u24 24) u44 44) u88 88) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3521⟩,⟨⟨(R u15 Z320 15),Z4660,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u31 31),Z5293,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u31 31),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u31 31)⟩,(R (R Z2778 u38 38) u50 50),Z3741⟩,⟨⟨(R u79 Z648 79),Z4792,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R u102 Z1973 102) u104 104),Z5457,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,(R u127 Z3045 127),Z3971⟩,⟨⟨Z926,Z4959,Z926,Z926⟩,⟨(R (R Z2240 u108 108) u111 111),Z5747,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,(R u63 Z3273 63),Z4168⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4488,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R (R Z1393 u89 89) u95 95),Z5183,(R (R Z1393 u89 89) u95 95),(R (R Z1393 u89 89) u95 95)⟩,⟨(R u49 Z2609 49),(R (R Z7523 u24 24) u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3572⟩,⟨⟨Z380,Z4706,Z380,Z380⟩,⟨(R (R (R Z1736 u2 2) u36 36) u50 50),Z5310,(R (R (R Z1736 u2 2) u36 36) u50 50),(R (R (R Z1736 u2 2) u36 36) u50 50)⟩,(R u63 Z2811 63),Z3799⟩,⟨⟨Z712,Z4851,Z712,Z712⟩,⟨(R Z2029 u111 111),Z5494,(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u63 Z3126 63),Z4023⟩,⟨⟨(R u18 Z974 18),Z5011,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R Z2345 u111 111),Z5839,(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3321,Z4230⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4302,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1063,Z5067,Z1063,Z1063⟩,⟨(R u102 Z2382 102),Z5872,(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3418⟩,⟨⟨(R u65 Z238 65),Z4542,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1447,Z5216,Z1447,Z1447⟩,⟨(R u100 Z2687 100),(R (R Z7743 u44 44) u108 108),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3639⟩,⟨⟨(R u15 Z519 15),Z4746,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z5371,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,Z2860,Z3860⟩,⟨⟨(R u15 Z760 15),Z4899,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2130,Z5649,Z2130,Z2130⟩,(R u94 Z3213 94),Z4078⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z4350,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R u94 Z1122 94),Z5086,(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨(R (R Z2503 u108 108) u111 111),Z6942,(R (R Z2503 u108 108) u111 111),(R (R Z2503 u108 108) u111 111)⟩,Z3467⟩,⟨⟨(R u102 Z289 102),Z4638,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u94 (R u90 Z1537 90) 94),Z5263,(R u94 (R u90 Z1537 90) 94),(R u94 (R u90 Z1537 90) 94)⟩,(R u113 Z2739 113),Z3703⟩,⟨⟨(R u92 Z608 92),Z4773,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u102 Z1955 102),Z5405,(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R (R Z2961 u89 89) u122 122),Z3885⟩,⟨⟨(R u79 Z794 79),Z4932,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R (R Z2186 u74 74) u108 108) u122 122),Z5734,(R (R (R Z2186 u74 74) u108 108) u122 122),(R (R (R Z2186 u74 74) u108 108) u122 122)⟩,(R u127 Z3254 127),Z4130⟩⟩,⟨⟨⟨Z139,Z4450,Z139,Z139⟩,⟨(R (R Z1179 u88 88) u95 95),Z5145,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u113 Z2536 113),(R (R Z7357 u44 44) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3528⟩,⟨⟨(R u79 Z335 79),Z4668,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u94 (R u92 Z1645 92) 94),Z5297,(R u94 (R u92 Z1645 92) 94),(R u94 (R u92 Z1645 92) 94)⟩,(R u102 Z2787 102),Z3760⟩,⟨⟨(R u79 Z659 79),Z4797,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1977,Z5482,Z1977,Z1977⟩,(R u127 Z3056 127),Z3982⟩,⟨⟨Z948,Z4964,Z948,Z948⟩,⟨Z2301,Z5751,Z2301,Z2301⟩,(R u127 Z3293 127),Z4176⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4496,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u92 (R u90 Z1424 90) 92),Z5189,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R u113 Z2623 113),(R (R Z7529 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3591⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4716,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5319,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,(R u63 Z2821 63),Z3814⟩,⟨⟨(R u15 Z726 15),Z4855,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u40 Z2050 40),Z5499,(R u40 Z2050 40),(R u40 Z2050 40)⟩,(R u63 Z3140 63),Z4032⟩,⟨⟨(R u92 Z1004 92),Z5037,(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2351,Z5843,Z2351,Z2351⟩,Z3326,Z4243⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4310,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1072,Z5071,Z1072,Z1072⟩,⟨Z2387,(R (R Z6765 u24 24) u88 88),Z2387,Z2387⟩,Z3433⟩,⟨⟨Z249,Z4548,Z249,Z249⟩,⟨(R (R Z1471 u30 30) u31 31),Z5220,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R u100 Z2693 100),(R (R Z7782 u44 44) u108 108),(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3645⟩,⟨⟨(R u79 Z539 79),Z4750,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),Z5393,(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,(R u40 Z2873 40),Z3866⟩,⟨⟨(R u15 Z764 15),Z4905,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2136,Z5690,Z2136,Z2136⟩,(R Z3224 u122 122),Z4094⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4359,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1142,Z5098,Z1142,Z1142⟩,⟨(R (R (R u49 (R Z2524 u17 17) 49) u50 50) u57 57),(R (R (R (R Z6954 u24 24) u44 44) u88 88) u108 108),(R (R (R u49 (R Z2524 u17 17) 49) u50 50) u57 57),(R (R (R u49 (R Z2524 u17 17) 49) u50 50) u57 57)⟩,Z3493⟩,⟨⟨Z294,Z4648,Z294,Z294⟩,⟨(R u94 Z1542 94),Z5267,(R u94 Z1542 94),(R u94 Z1542 94)⟩,Z2750,Z3719⟩,⟨⟨(R u15 Z621 15),Z4779,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u102 Z1959 102),Z5412,(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u58 (R (R (R Z2990 u26 26) u50 50) u57 57) 58),Z3903⟩,⟨⟨(R (R u18 (R (R Z885 u2 2) u17 17) 18) u26 26),Z4936,(R (R u18 (R (R Z885 u2 2) u17 17) 18) u26 26),(R (R u18 (R (R Z885 u2 2) u17 17) 18) u26 26)⟩,⟨(R (R Z2210 u44 44) u47 47),Z5739,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,(R u63 Z3265 63),Z4142⟩⟩,⟨⟨⟨(R Z162 u2 2),Z4460,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨(R (R (R u25 (R (R Z1260 u9 9) u17 17) 25) u26 26) u57 57),Z5169,(R (R (R u25 (R (R Z1260 u9 9) u17 17) 25) u26 26) u57 57),(R (R (R u25 (R (R Z1260 u9 9) u17 17) 25) u26 26) u57 57)⟩,⟨(R u113 Z2568 113),(R (R Z7407 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3539⟩,⟨⟨(R u79 Z344 79),Z4680,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5302,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u102 Z2793 102),Z3765⟩,⟨⟨(R u10 Z676 10),Z4806,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R Z2003 u47 47),Z5486,(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u127 Z3063 127),Z3998⟩,⟨⟨Z961,Z4998,Z961,Z961⟩,⟨(R Z2318 u47 47),Z5819,(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u127 Z3297 127),Z4186⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4506,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u92 Z1428 92),Z5196,(R u92 Z1428 92),(R u92 Z1428 92)⟩,⟨(R u113 Z2634 113),(R (R (R (R Z7541 u24 24) u44 44) u88 88) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3613⟩,⟨⟨(R u65 Z447 65),Z4726,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1788 u36 36),Z5324,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2829,Z3823⟩,⟨⟨(R u15 Z732 15),Z4876,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z2107 u9 9) u57 57),Z5504,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,(R u127 Z3162 127),Z4040⟩,⟨⟨(R (R Z1019 u82 82) u88 88),Z5041,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2358,Z5847,Z2358,Z2358⟩,Z3357,Z4262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4326,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u18 Z1082 18),Z5076,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u102 Z2391 102),(R (R (R (R Z6801 u24 24) u44 44) u88 88) u108 108),(R u102 Z2391 102),(R u102 Z2391 102)⟩,Z3451⟩,⟨⟨(R (R Z273 u2 2) u38 38),Z4623,(R (R Z273 u2 2) u38 38),(R (R Z273 u2 2) u38 38)⟩,⟨(R u94 (R u90 Z1527 90) 94),Z5247,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u49 Z2706 49),(R (R Z7844 u44 44) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3665⟩,⟨⟨(R u79 Z551 79),Z4757,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1897,Z5397,Z1897,Z1897⟩,(R Z2906 u104 104),Z3875⟩,⟨⟨(R u15 Z768 15),Z4917,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u58 (R u10 Z2146 10) 58),Z5726,(R u58 (R u10 Z2146 10) 58),(R u58 (R u10 Z2146 10) 58)⟩,(R u63 Z3237 63),Z4102⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4368,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1153 u24 24) u31 31),Z5120,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R u113 Z2528 113),Z7032,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3506⟩,⟨⟨(R u15 Z314 15),Z4654,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u94 Z1546 94),Z5288,(R u94 Z1546 94),(R u94 Z1546 94)⟩,Z2768,Z3735⟩,⟨⟨(R Z643 u9 9),Z4783,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u102 Z1969 102),Z5416,(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u63 Z3024 63),Z3927⟩,⟨⟨(R (R (R u18 (R (R Z889 u2 2) u17 17) 18) u26 26) u50 50),Z4948,(R (R (R u18 (R (R Z889 u2 2) u17 17) 18) u26 26) u50 50),(R (R (R u18 (R (R Z889 u2 2) u17 17) 18) u26 26) u50 50)⟩,⟨(R Z2215 u47 47),Z5743,(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u63 Z3269 63),Z4158⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4472,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1361,Z5174,Z1361,Z1361⟩,⟨Z2594,(R (R Z7448 u44 44) u108 108),Z2594,Z2594⟩,Z3553⟩,⟨⟨(R u40 Z357 40),Z4694,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5306,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u102 Z2798 102),Z3773⟩,⟨⟨(R u94 Z705 94),Z4811,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R (R Z2024 u104 104) u111 111),Z5490,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,(R u92 Z3106 92),Z4008⟩,⟨⟨Z967,Z5007,Z967,Z967⟩,⟨Z2330,Z5828,Z2330,Z2330⟩,Z3316,Z4202⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4524,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u92 (R u90 Z1432 90) 92),Z5202,(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨Z2647,(R (R Z7553 u24 24) u88 88),Z2647,Z2647⟩,Z3617⟩,⟨⟨(R (R u10 (R (R Z480 u2 2) u9 9) 10) u26 26),Z4734,(R (R u10 (R (R Z480 u2 2) u9 9) 10) u26 26),(R (R u10 (R (R Z480 u2 2) u9 9) 10) u26 26)⟩,⟨(R u100 Z1799 100),Z5348,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u127 Z2841 127),Z3831⟩,⟨⟨(R u79 Z743 79),Z4885,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2113,Z5508,Z2113,Z2113⟩,(R u127 Z3166 127),Z4050⟩,⟨⟨Z1037,Z5055,Z1037,Z1037⟩,⟨Z2367,Z5851,Z2367,Z2367⟩,Z3378,Z4282⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17),Z4294,(R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17),(R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17)⟩,⟨Z1052,Z5062,Z1052,Z1052⟩,⟨(R u102 Z2379 102),Z5867,(R u102 Z2379 102),(R u102 Z2379 102)⟩,Z3397⟩,⟨⟨(R u65 Z232 65),Z4536,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u92 Z1439 92),Z5207,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u100 Z2679 100),(R (R Z7562 u24 24) u88 88),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3633⟩,⟨⟨Z512,Z4743,Z512,Z512⟩,⟨(R u100 Z1854 100),Z5367,(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u127 Z2852 127),Z3849⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z4894,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z2122,Z5634,Z2122,Z2122⟩,(R u58 Z3194 58),Z4062⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4343,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u94 Z1110 94),Z5083,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R (R Z2477 u44 44) u47 47),Z6917,(R (R Z2477 u44 44) u47 47),(R (R Z2477 u44 44) u47 47)⟩,Z3460⟩,⟨⟨Z284,Z4632,Z284,Z284⟩,⟨(R u94 (R u90 Z1533 90) 94),Z5260,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,(R u113 Z2731 113),Z3690⟩,⟨⟨(R u10 Z567 10),Z4767,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u102 Z1906 102),Z5402,(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R (R Z2911 u88 88) u104 104),Z3882⟩,⟨⟨(R u79 Z791 79),Z4926,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R Z2183 u108 108) u122 122),Z5731,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,(R u127 Z3249 127),Z4122⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4440,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1174,Z5141,Z1174,Z1174⟩,⟨(R u113 Z2533 113),(R (R Z7316 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3524⟩,⟨⟨(R u79 Z328 79),Z4662,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u31 31),Z5294,(R (R (R Z1629 u28 28) u30 30) u31 31),(R (R (R Z1629 u28 28) u30 30) u31 31)⟩,(R (R Z2779 u38 38) u50 50),Z3756⟩,⟨⟨(R u79 Z656 79),Z4794,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R u102 Z1974 102) u104 104),Z5460,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,(R u127 Z3049 127),Z3974⟩,⟨⟨Z937,Z4961,Z937,Z937⟩,⟨(R Z2241 u111 111),Z5748,(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u63 Z3274 63),Z4170⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4490,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u92 (R u90 Z1421 90) 92),Z5184,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R u49 Z2610 49),(R (R (R (R Z7526 u24 24) u44 44) u88 88) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3575⟩,⟨⟨Z390,Z4708,Z390,Z390⟩,⟨(R (R (R Z1737 u2 2) u38 38) u50 50),Z5311,(R (R (R Z1737 u2 2) u38 38) u50 50),(R (R (R Z1737 u2 2) u38 38) u50 50)⟩,(R u63 Z2814 63),Z3810⟩,⟨⟨(R u94 Z713 94),Z4852,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u40 Z2038 40),Z5495,(R u40 Z2038 40),(R u40 Z2038 40)⟩,(R u63 Z3127 63),Z4024⟩,⟨⟨Z980,Z5029,Z980,Z980⟩,⟨(R Z2347 u111 111),Z5840,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3323,Z4234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4303,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1064,Z5068,Z1064,Z1064⟩,⟨(R u102 Z2383 102),(R (R Z6717 u24 24) u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3420⟩,⟨⟨(R u65 Z239 65),Z4543,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u25 Z1464 25),Z5217,(R u25 Z1464 25),(R u25 Z1464 25)⟩,⟨(R u100 Z2690 100),Z7746,(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3641⟩,⟨⟨(R u15 Z530 15),Z4747,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5372,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,(R u40 Z2862 40),Z3861⟩,⟨⟨(R u15 Z761 15),Z4900,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2131,Z5660,Z2131,Z2131⟩,(R u94 Z3218 94),Z4080⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4354,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1125 u82 82) u88 88),Z5087,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R (R Z2504 u104 104) u111 111),(R (R Z6949 u24 24) u88 88),(R (R Z2504 u104 104) u111 111),(R (R Z2504 u104 104) u111 111)⟩,Z3488⟩,⟨⟨(R u102 Z291 102),Z4640,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u94 (R u90 Z1538 90) 94),Z5264,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,(R u113 Z2743 113),Z3704⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4776,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u102 Z1956 102),Z5408,(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u58 Z2977 58),Z3886⟩,⟨⟨Z810,Z4933,Z810,Z810⟩,⟨(R (R Z2187 u74 74) u122 122),Z5735,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,(R u127 Z3257 127),Z4132⟩⟩,⟨⟨⟨Z141,Z4454,Z141,Z141⟩,⟨(R (R Z1180 u88 88) u95 95),Z5147,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u113 Z2537 113),(R (R Z7401 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3531⟩,⟨⟨(R u79 Z340 79),Z4670,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1659,Z5298,Z1659,Z1659⟩,(R u102 Z2789 102),Z3762⟩,⟨⟨(R u79 Z660 79),Z4798,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u40 Z1978 40),Z5483,(R u40 Z1978 40),(R u40 Z1978 40)⟩,(R u127 Z3057 127),Z3986⟩,⟨⟨Z949,Z4965,Z949,Z949⟩,⟨Z2314,Z5752,Z2314,Z2314⟩,(R u127 Z3294 127),Z4178⟩⟩,⟨⟨⟨Z188,Z4498,Z188,Z188⟩,⟨(R u92 Z1425 92),Z5191,(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R u113 Z2624 113),(R (R (R (R Z7534 u24 24) u44 44) u88 88) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3593⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4718,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u102 Z1755 102),Z5320,(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u63 Z2823 63),Z3816⟩,⟨⟨(R u15 Z727 15),Z4856,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),Z5500,(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,(R u127 Z3151 127),Z4034⟩,⟨⟨(R u92 Z1005 92),Z5038,(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2352,Z5844,Z2352,Z2352⟩,Z3327,Z4246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4312,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1074,Z5072,Z1074,Z1074⟩,⟨(R u102 Z2388 102),(R (R Z6779 u24 24) u88 88),(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3434⟩,⟨⟨Z261,Z4550,Z261,Z261⟩,⟨(R u94 Z1481 94),Z5221,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2695,(R (R Z7787 u44 44) u108 108),Z2695,Z2695⟩,Z3647⟩,⟨⟨(R u79 Z543 79),Z4751,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1871,Z5394,Z1871,Z1871⟩,(R Z2881 u24 24),Z3868⟩,⟨⟨(R u15 Z765 15),Z4906,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u10 Z2143 10),Z5692,(R u10 Z2143 10),(R u10 Z2143 10)⟩,(R u63 Z3232 63),Z4096⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4360,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1148,Z5099,Z1148,Z1148⟩,⟨(R u113 Z2525 113),(R (R Z6955 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3495⟩,⟨⟨Z300,Z4650,Z300,Z300⟩,⟨(R u94 (R u90 Z1543 90) 94),Z5285,(R u94 (R u90 Z1543 90) 94),(R u94 (R u90 Z1543 90) 94)⟩,Z2753,Z3722⟩,⟨⟨(R u15 Z622 15),Z4780,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u102 Z1960 102),Z5413,(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u58 (R (R Z2991 u26 26) u50 50) 58),Z3907⟩,⟨⟨(R (R (R u18 (R Z886 u17 17) 18) u26 26) u50 50),Z4937,(R (R (R u18 (R Z886 u17 17) 18) u26 26) u50 50),(R (R (R u18 (R Z886 u17 17) 18) u26 26) u50 50)⟩,⟨(R (R Z2211 u44 44) u47 47),Z5740,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,(R u63 Z3266 63),Z4144⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u36 36),Z4466,(R (R Z164 u2 2) u36 36),(R (R Z164 u2 2) u36 36)⟩,⟨Z1341,Z5171,Z1341,Z1341⟩,⟨(R u113 Z2570 113),(R (R Z7408 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3540⟩,⟨⟨(R u79 Z346 79),Z4684,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5303,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2794,Z3767⟩,⟨⟨(R u10 Z678 10),Z4808,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z2015,Z5487,Z2015,Z2015⟩,Z3068,Z4002⟩,⟨⟨Z964,Z5004,Z964,Z964⟩,⟨(R Z2319 u47 47),Z5820,(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R u127 Z3298 127),Z4188⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4510,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u92 Z1429 92),Z5197,(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R u113 Z2635 113),(R (R Z7542 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3614⟩,⟨⟨(R u65 Z450 65),Z4728,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u100 Z1796 100),Z5325,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u127 Z2834 127),Z3827⟩,⟨⟨(R u15 Z735 15),Z4882,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5505,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,(R u127 Z3163 127),Z4042⟩,⟨⟨Z1023,Z5048,Z1023,Z1023⟩,⟨Z2360,Z5848,Z2360,Z2360⟩,Z3372,Z4266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4328,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u18 Z1083 18),Z5077,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u102 Z2392 102),(R (R Z6802 u24 24) u88 88),(R u102 Z2392 102),(R u102 Z2392 102)⟩,Z3452⟩,⟨⟨Z275,Z4624,Z275,Z275⟩,⟨(R u94 Z1529 94),Z5251,(R u94 Z1529 94),(R u94 Z1529 94)⟩,(R u49 Z2707 49),Z3668⟩,⟨⟨(R u79 Z555 79),Z4760,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u102 Z1899 102),Z5398,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R Z2907 u88 88),Z3878⟩,⟨⟨(R u79 Z785 79),Z4918,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u58 Z2153 58),Z5727,(R u58 Z2153 58),(R u58 Z2153 58)⟩,(R u63 Z3238 63),Z4106⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4422,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1154 u24 24) u31 31),Z5131,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R u113 Z2529 113),(R (R Z7293 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3508⟩,⟨⟨(R u15 Z315 15),Z4656,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u94 Z1550 94),Z5289,(R u94 Z1550 94),(R u94 Z1550 94)⟩,(R (R Z2774 u38 38) u50 50),Z3737⟩,⟨⟨(R u79 Z645 79),Z4784,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u102 Z1970 102),Z5436,(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R u63 Z3025 63),Z3931⟩,⟨⟨Z917,Z4949,Z917,Z917⟩,⟨(R (R Z2236 u108 108) u111 111),Z5744,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,(R u63 Z3270 63),Z4160⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4482,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R (R Z1366 u28 28) u31 31),Z5175,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u49 Z2595 49),Z7449,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3559⟩,⟨⟨(R u40 Z360 40),Z4696,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5307,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u102 Z2799 102),Z3774⟩,⟨⟨Z706,Z4812,Z706,Z706⟩,⟨(R (R Z2025 u104 104) u111 111),Z5491,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,(R u92 Z3115 92),Z4018⟩,⟨⟨Z969,Z5008,Z969,Z969⟩,⟨(R Z2342 u111 111),Z5834,(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3317,Z4206⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4526,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u92 (R u90 Z1433 90) 92),Z5203,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨Z2665,(R (R (R (R Z7557 u24 24) u44 44) u88 88) u108 108),Z2665,Z2665⟩,Z3618⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z4735,(R u10 (R (R Z481 u2 2) u9 9) 10),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨(R u100 Z1800 100),Z5349,(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u127 Z2846 127),Z3832⟩,⟨⟨(R u79 Z744 79),Z4886,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2115,Z5600,Z2115,Z2115⟩,Z3175,Z4052⟩,⟨⟨Z1038,Z5057,Z1038,Z1038⟩,⟨Z2375,Z5852,Z2375,Z2375⟩,Z3380,Z4284⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4298,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1053,Z5065,Z1053,Z1053⟩,⟨Z2380,Z5869,Z2380,Z2380⟩,Z3412⟩,⟨⟨(R u65 Z233 65),Z4538,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u92 Z1440 92),Z5214,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u100 Z2681 100),(R (R Z7564 u24 24) u88 88),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3635⟩,⟨⟨(R u15 Z517 15),Z4744,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u100 Z1860 100),Z5369,(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z2855,Z3854⟩,⟨⟨Z758,Z4897,Z758,Z758⟩,⟨Z2125,Z5635,Z2125,Z2125⟩,(R Z3201 u30 30),Z4074⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4344,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u94 Z1111 94),Z5084,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u111 111),(R (R Z6918 u24 24) u88 88),(R (R (R Z2501 u104 104) u108 108) u111 111),(R (R (R Z2501 u104 104) u108 108) u111 111)⟩,Z3462⟩,⟨⟨(R u102 Z286 102),Z4634,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u94 Z1535 94),Z5261,(R u94 Z1535 94),(R u94 Z1535 94)⟩,(R u113 Z2732 113),Z3691⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4768,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u102 Z1907 102),Z5403,(R u102 Z1907 102),(R u102 Z1907 102)⟩,(R u113 Z2952 113),Z3883⟩,⟨⟨(R u79 Z792 79),Z4929,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z2184 u74 74) u108 108),Z5732,(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,(R u127 Z3250 127),Z4126⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4442,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1176 u88 88) u95 95),Z5143,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u113 Z2534 113),(R (R Z7317 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3525⟩,⟨⟨(R u79 Z331 79),Z4663,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R (R Z1630 u24 24) u30 30) u31 31),Z5295,(R (R (R Z1630 u24 24) u30 30) u31 31),(R (R (R Z1630 u24 24) u30 30) u31 31)⟩,Z2781,Z3758⟩,⟨⟨(R u79 Z657 79),Z4795,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u102 Z1975 102),Z5461,(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R u127 Z3050 127),Z3978⟩,⟨⟨(R Z940 u17 17),Z4962,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2295,Z5749,Z2295,Z2295⟩,(R u127 Z3291 127),Z4172⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4492,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u92 (R u90 Z1422 90) 92),Z5186,(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R u113 Z2621 113),(R (R Z7527 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3578⟩,⟨⟨(R Z400 u88 88),Z4710,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u102 (R u100 Z1749 100) 102),Z5312,(R u102 (R u100 Z1749 100) 102),(R u102 (R u100 Z1749 100) 102)⟩,(R u63 Z2815 63),Z3811⟩,⟨⟨(R u94 Z717 94),Z4853,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u40 Z2039 40),Z5496,(R u40 Z2039 40),(R u40 Z2039 40)⟩,(R u63 Z3128 63),Z4028⟩,⟨⟨(R u18 Z986 18),Z5032,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2348,Z5841,Z2348,Z2348⟩,Z3324,Z4238⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4306,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1070,Z5069,Z1070,Z1070⟩,⟨(R u102 Z2385 102),Z6723,(R u102 Z2385 102),(R u102 Z2385 102)⟩,Z3425⟩,⟨⟨Z244,Z4544,Z244,Z244⟩,⟨(R u25 Z1465 25),Z5218,(R u25 Z1465 25),(R u25 Z1465 25)⟩,⟨Z2691,(R (R Z7754 u44 44) u108 108),Z2691,Z2691⟩,Z3642⟩,⟨⟨(R u15 Z531 15),Z4748,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R u100 Z1868 100) u108 108),Z5390,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,(R u40 Z2865 40),Z3863⟩,⟨⟨(R u15 Z762 15),Z4902,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2133,Z5688,Z2133,Z2133⟩,(R u94 Z3219 94),Z4090⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4356,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1129,Z5091,Z1129,Z1129⟩,⟨(R (R (R Z2505 u104 104) u108 108) u111 111),(R (R Z6950 u24 24) u88 88),(R (R (R Z2505 u104 104) u108 108) u111 111),(R (R (R Z2505 u104 104) u108 108) u111 111)⟩,Z3489⟩,⟨⟨(R u102 Z292 102),Z4642,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u94 (R u90 Z1539 90) 94),Z5265,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,(R u113 Z2744 113),Z3716⟩,⟨⟨Z618,Z4777,Z618,Z618⟩,⟨(R u102 Z1957 102),Z5409,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u58 (R (R (R Z2987 u26 26) u50 50) u57 57) 58),Z3895⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4934,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R (R Z2188 u74 74) u108 108) u122 122),Z5736,(R (R (R Z2188 u74 74) u108 108) u122 122),(R (R (R Z2188 u74 74) u108 108) u122 122)⟩,(R u127 (R (R Z3263 u95 95) u111 111) 127),Z4138⟩⟩,⟨⟨⟨Z146,Z4456,Z146,Z146⟩,⟨(R Z1181 u95 95),Z5165,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u113 Z2538 113),(R (R Z7403 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3536⟩,⟨⟨(R u79 Z341 79),Z4672,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5300,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2790,Z3763⟩,⟨⟨Z669,Z4802,Z669,Z669⟩,⟨(R u40 Z1980 40),Z5484,(R u40 Z1980 40),(R u40 Z1980 40)⟩,(R u127 Z3061 127),Z3988⟩,⟨⟨Z950,Z4984,Z950,Z950⟩,⟨(R Z2316 u47 47),Z5817,(R Z2316 u47 47),(R Z2316 u47 47)⟩,(R u127 Z3295 127),Z4180⟩⟩,⟨⟨⟨Z194,Z4500,Z194,Z194⟩,⟨(R u92 Z1426 92),Z5193,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u113 Z2632 113),(R (R Z7535 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3594⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4720,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u102 Z1756 102),Z5321,(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R u63 Z2824 63),Z3817⟩,⟨⟨(R u15 Z728 15),Z4857,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2083,Z5501,Z2083,Z2083⟩,(R u127 Z3152 127),Z4036⟩,⟨⟨Z1006,Z5039,Z1006,Z1006⟩,⟨Z2354,Z5845,Z2354,Z2354⟩,Z3328,Z4250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4318,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1075,Z5073,Z1075,Z1075⟩,⟨(R u102 Z2389 102),(R (R Z6796 u24 24) u88 88),(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3437⟩,⟨⟨(R (R Z269 u2 2) u38 38),Z4552,(R (R Z269 u2 2) u38 38),(R (R Z269 u2 2) u38 38)⟩,⟨(R u94 Z1482 94),Z5235,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2700,(R (R Z7803 u44 44) u108 108),Z2700,Z2700⟩,Z3661⟩,⟨⟨(R u79 Z545 79),Z4752,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1892 u38 38),Z5395,(R Z1892 u38 38),(R Z1892 u38 38)⟩,Z2886,Z3873⟩,⟨⟨(R u15 Z766 15),Z4910,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u58 Z2144 58),Z5699,(R u58 Z2144 58),(R u58 Z2144 58)⟩,(R u63 Z3233 63),Z4098⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4362,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1150 u24 24) u31 31),Z5100,(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨(R u113 Z2526 113),(R (R Z6956 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3496⟩,⟨⟨(R u15 Z308 15),Z4651,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u94 (R u90 Z1544 90) 94),Z5286,(R u94 (R u90 Z1544 90) 94),(R u94 (R u90 Z1544 90) 94)⟩,Z2755,Z3724⟩,⟨⟨(R u15 Z632 15),Z4781,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u102 Z1967 102),Z5414,(R u102 Z1967 102),(R u102 Z1967 102)⟩,Z3018,Z3911⟩,⟨⟨(R (R u18 (R (R Z887 u2 2) u17 17) 18) u50 50),Z4941,(R (R u18 (R (R Z887 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z887 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z2212 u44 44) u47 47),Z5741,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,(R u63 Z3267 63),Z4146⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u36 36),Z4468,(R (R Z165 u2 2) u36 36),(R (R Z165 u2 2) u36 36)⟩,⟨(R u25 Z1355 25),Z5172,(R u25 Z1355 25),(R u25 Z1355 25)⟩,⟨(R u113 Z2573 113),(R (R Z7409 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3542⟩,⟨⟨Z349,Z4690,Z349,Z349⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5304,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u102 Z2795 102),Z3769⟩,⟨⟨(R u10 Z689 10),Z4809,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z2016,Z5488,Z2016,Z2016⟩,Z3071,Z4006⟩,⟨⟨Z965,Z5005,Z965,Z965⟩,⟨Z2326,Z5821,Z2326,Z2326⟩,(R u127 Z3299 127),Z4190⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4512,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u92 Z1430 92),Z5200,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R u113 Z2636 113),(R (R Z7543 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3615⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4730,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u100 Z1797 100),Z5341,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u127 Z2837 127),Z3829⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),Z4883,(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨Z2110,Z5506,Z2110,Z2110⟩,(R u127 Z3164 127),Z4046⟩,⟨⟨Z1025,Z5051,Z1025,Z1025⟩,⟨Z2361,Z5849,Z2361,Z2361⟩,Z3375,Z4270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4338,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1086,Z5080,Z1086,Z1086⟩,⟨(R u102 Z2394 102),(R (R Z6803 u24 24) u88 88),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3455⟩,⟨⟨(R u102 Z277 102),Z4626,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u94 Z1530 94),Z5254,(R u94 Z1530 94),(R u94 Z1530 94)⟩,(R u49 Z2713 49),Z3670⟩,⟨⟨(R u79 Z556 79),Z4761,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u102 Z1900 102),Z5399,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R (R Z2908 u88 88) u104 104),Z3879⟩,⟨⟨(R u79 Z786 79),Z4919,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u10 Z2154 10),Z5728,(R u10 Z2154 10),(R u10 Z2154 10)⟩,(R u63 Z3241 63),Z4108⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4426,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1167,Z5134,Z1167,Z1167⟩,⟨(R u113 Z2530 113),(R (R Z7310 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3510⟩,⟨⟨(R u15 Z317 15),Z4658,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1606,Z5290,Z1606,Z1606⟩,(R Z2775 u50 50),Z3738⟩,⟨⟨(R u79 Z646 79),Z4788,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R u102 Z1971 102) u104 104),Z5440,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,(R u63 Z3036 63),Z3955⟩,⟨⟨Z922,Z4955,Z922,Z922⟩,⟨(R (R Z2237 u108 108) u111 111),Z5745,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,(R u63 Z3271 63),Z4162⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4484,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u92 Z1375 92),Z5176,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u49 Z2597 49),Z7484,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3560⟩,⟨⟨(R u40 Z366 40),Z4698,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R (R (R Z1734 u2 2) u36 36) u38 38),Z5308,(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R (R Z1734 u2 2) u36 36) u38 38)⟩,Z2801,Z3793⟩,⟨⟨(R u94 Z707 94),Z4827,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R (R Z2027 u104 104) u111 111),Z5492,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,(R (R Z3118 u108 108) u122 122),Z4020⟩,⟨⟨Z970,Z5009,Z970,Z970⟩,⟨(R Z2343 u111 111),Z5836,(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3318,Z4210⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4528,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u92 (R u90 Z1434 90) 92),Z5204,(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,⟨(R (R Z2668 u36 36) u50 50),(R (R (R (R Z7558 u24 24) u44 44) u88 88) u108 108),(R (R Z2668 u36 36) u50 50),(R (R Z2668 u36 36) u50 50)⟩,Z3619⟩,⟨⟨(R (R u10 (R (R Z483 u2 2) u9 9) 10) u26 26),Z4736,(R (R u10 (R (R Z483 u2 2) u9 9) 10) u26 26),(R (R u10 (R (R Z483 u2 2) u9 9) 10) u26 26)⟩,⟨Z1817,Z5360,Z1817,Z1817⟩,(R u127 Z2847 127),Z3842⟩,⟨⟨(R u79 Z747 79),Z4887,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2116,Z5601,Z2116,Z2116⟩,Z3177,Z4054⟩,⟨⟨(R Z1046 u17 17),Z5058,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u102 Z2376 102),Z5859,(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3392,Z4286⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4300,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1058,Z5066,Z1058,Z1058⟩,⟨Z2381,Z5870,Z2381,Z2381⟩,Z3417⟩,⟨⟨(R u65 Z237 65),Z4540,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u92 Z1445 92),Z5215,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u100 Z2685 100),(R (R Z7736 u44 44) u108 108),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3637⟩,⟨⟨(R u15 Z518 15),Z4745,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),Z5370,(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,Z2859,Z3858⟩,⟨⟨(R u15 Z759 15),Z4898,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2128,Z5637,Z2128,Z2128⟩,(R u94 Z3212 94),Z4076⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4346,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1112,Z5085,Z1112,Z1112⟩,⟨(R (R (R Z2502 u104 104) u108 108) u111 111),(R (R Z6932 u24 24) u88 88),(R (R (R Z2502 u104 104) u108 108) u111 111),(R (R (R Z2502 u104 104) u108 108) u111 111)⟩,Z3465⟩,⟨⟨(R u102 Z288 102),Z4636,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u94 Z1536 94),Z5262,(R u94 Z1536 94),(R u94 Z1536 94)⟩,(R u113 Z2733 113),Z3697⟩,⟨⟨(R u92 Z599 92),Z4769,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1923,Z5404,Z1923,Z1923⟩,(R u113 Z2955 113),Z3884⟩,⟨⟨(R u79 Z793 79),Z4930,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R (R Z2185 u74 74) u108 108) u122 122),Z5733,(R (R (R Z2185 u74 74) u108 108) u122 122),(R (R (R Z2185 u74 74) u108 108) u122 122)⟩,(R u127 Z3253 127),Z4127⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4444,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1177 u88 88) u95 95),Z5144,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u113 Z2535 113),(R (R Z7318 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3527⟩,⟨⟨(R u79 Z334 79),Z4664,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u94 (R u92 Z1644 92) 94),Z5296,(R u94 (R u92 Z1644 92) 94),(R u94 (R u92 Z1644 92) 94)⟩,(R u102 Z2782 102),Z3759⟩,⟨⟨(R u79 Z658 79),Z4796,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R u102 Z1976 102) u104 104),Z5481,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,(R u127 Z3051 127),Z3980⟩,⟨⟨(R Z941 u17 17),Z4963,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2300,Z5750,Z2300,Z2300⟩,(R u127 Z3292 127),Z4174⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4494,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u92 (R u90 Z1423 90) 92),Z5187,(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨(R u113 Z2622 113),(R (R Z7528 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3589⟩,⟨⟨(R Z401 u104 104),Z4712,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5316,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,(R u63 Z2820 63),Z3813⟩,⟨⟨(R Z719 u74 74),Z4854,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u40 Z2040 40),Z5498,(R u40 Z2040 40),(R u40 Z2040 40)⟩,(R u63 Z3139 63),Z4030⟩,⟨⟨(R (R Z995 u24 24) u28 28),Z5033,(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨Z2349,Z5842,Z2349,Z2349⟩,Z3325,Z4242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4308,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1071,Z5070,Z1071,Z1071⟩,⟨Z2386,Z6729,Z2386,Z2386⟩,Z3432⟩,⟨⟨Z247,Z4546,Z247,Z247⟩,⟨Z1467,Z5219,Z1467,Z1467⟩,⟨(R u100 Z2692 100),(R (R Z7759 u44 44) u108 108),(R u100 Z2692 100),(R u100 Z2692 100)⟩,Z3644⟩,⟨⟨(R Z536 u9 9),Z4749,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),Z5392,(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,(R u40 Z2871 40),Z3864⟩,⟨⟨(R u15 Z763 15),Z4904,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2135,Z5689,Z2135,Z2135⟩,(R u94 Z3223 94),Z4092⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4358,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1141,Z5095,Z1141,Z1141⟩,⟨(R u49 Z2514 49),(R (R Z6951 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3491⟩,⟨⟨(R u102 Z293 102),Z4646,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u94 Z1541 94),Z5266,(R u94 Z1541 94),(R u94 Z1541 94)⟩,(R u113 Z2745 113),Z3718⟩,⟨⟨(R u15 Z620 15),Z4778,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u102 Z1958 102),Z5411,(R u102 Z1958 102),(R u102 Z1958 102)⟩,(R u58 (R (R (R Z2989 u26 26) u50 50) u57 57) 58),Z3899⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4935,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2204,Z5737,Z2204,Z2204⟩,Z3264,Z4140⟩⟩,⟨⟨⟨Z158,Z4458,Z158,Z158⟩,⟨(R (R (R u25 (R (R Z1259 u9 9) u17 17) 25) u26 26) u57 57),Z5168,(R (R (R u25 (R (R Z1259 u9 9) u17 17) 25) u26 26) u57 57),(R (R (R u25 (R (R Z1259 u9 9) u17 17) 25) u26 26) u57 57)⟩,⟨(R u113 Z2540 113),(R (R (R (R Z7406 u24 24) u44 44) u88 88) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3538⟩,⟨⟨(R u79 Z343 79),Z4678,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5301,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u102 Z2791 102),Z3764⟩,⟨⟨Z671,Z4805,Z671,Z671⟩,⟨(R u40 Z1984 40),Z5485,(R u40 Z1984 40),(R u40 Z1984 40)⟩,(R u127 Z3062 127),Z3990⟩,⟨⟨Z960,Z4995,Z960,Z960⟩,⟨(R Z2317 u47 47),Z5818,(R Z2317 u47 47),(R Z2317 u47 47)⟩,(R u127 Z3296 127),Z4182⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4502,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u92 Z1427 92),Z5195,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u113 Z2633 113),(R (R Z7536 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3595⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4724,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1765,Z5323,Z1765,Z1765⟩,(R u63 Z2826 63),Z3820⟩,⟨⟨(R u15 Z731 15),Z4858,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2084,Z5503,Z2084,Z2084⟩,(R u127 Z3153 127),Z4038⟩,⟨⟨(R u92 Z1016 92),Z5040,(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z2355,Z5846,Z2355,Z2355⟩,Z3352,Z4254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4322,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1076,Z5075,Z1076,Z1076⟩,⟨Z2390,(R (R Z6798 u24 24) u88 88),Z2390,Z2390⟩,Z3445⟩,⟨⟨(R (R Z270 u2 2) u38 38),Z4622,(R (R Z270 u2 2) u38 38),(R (R Z270 u2 2) u38 38)⟩,⟨(R (R Z1499 u89 89) u95 95),Z5240,(R (R Z1499 u89 89) u95 95),(R (R Z1499 u89 89) u95 95)⟩,⟨(R u49 Z2701 49),(R (R Z7833 u44 44) u108 108),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3663⟩,⟨⟨(R u79 Z550 79),Z4753,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1894 u38 38),Z5396,(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z2896,Z3874⟩,⟨⟨(R u15 Z767 15),Z4914,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u10 Z2145 10),Z5725,(R u10 Z2145 10),(R u10 Z2145 10)⟩,(R u63 Z3234 63),Z4100⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4366,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1151 u24 24) u31 31),Z5101,(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨(R u113 Z2527 113),(R (R Z6957 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3498⟩,⟨⟨(R u15 Z309 15),Z4652,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z5287,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,Z2757,Z3733⟩,⟨⟨(R u15 Z634 15),Z4782,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u102 Z1968 102),Z5415,(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u63 Z3023 63),Z3915⟩,⟨⟨(R (R (R u18 (R (R Z888 u2 2) u17 17) 18) u26 26) u50 50),Z4945,(R (R (R u18 (R (R Z888 u2 2) u17 17) 18) u26 26) u50 50),(R (R (R u18 (R (R Z888 u2 2) u17 17) 18) u26 26) u50 50)⟩,⟨(R (R Z2214 u44 44) u47 47),Z5742,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,(R u63 Z3268 63),Z4148⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u36 36),Z4470,(R (R Z167 u2 2) u36 36),(R (R Z167 u2 2) u36 36)⟩,⟨(R u25 Z1356 25),Z5173,(R u25 Z1356 25),(R u25 Z1356 25)⟩,⟨(R (R Z2593 u82 82) u122 122),Z7445,(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,Z3543⟩,⟨⟨Z353,Z4692,Z353,Z353⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5305,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u102 Z2796 102),Z3771⟩,⟨⟨(R Z695 u30 30),Z4810,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z2022,Z5489,Z2022,Z2022⟩,(R (R Z3096 u28 28) u44 44),Z4007⟩,⟨⟨Z966,Z5006,Z966,Z966⟩,⟨Z2328,Z5822,Z2328,Z2328⟩,(R u127 Z3300 127),Z4194⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4522,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u92 (R u90 Z1431 90) 92),Z5201,(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨Z2645,(R (R (R (R Z7552 u24 24) u44 44) u88 88) u108 108),Z2645,Z2645⟩,Z3616⟩,⟨⟨(R u10 Z472 10),Z4733,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u100 Z1798 100),Z5345,(R u100 Z1798 100),(R u100 Z1798 100)⟩,(R u127 Z2840 127),Z3830⟩,⟨⟨(R u79 Z742 79),Z4884,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2112,Z5507,Z2112,Z2112⟩,(R u127 Z3165 127),Z4048⟩,⟨⟨Z1027,Z5053,Z1027,Z1027⟩,⟨Z2364,Z5850,Z2364,Z2364⟩,Z3376,Z4272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4340,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u18 Z1095 18),Z5081,(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2397,(R (R Z6804 u24 24) u88 88),Z2397,Z2397⟩,Z3456⟩,⟨⟨(R u102 Z282 102),Z4628,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u94 (R u90 Z1531 90) 94),Z5255,(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩,(R u49 Z2719 49),Z3684⟩,⟨⟨(R u79 Z557 79),Z4764,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u102 Z1901 102),Z5400,(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R (R Z2909 u88 88) u104 104),Z3880⟩,⟨⟨(R u79 Z788 79),Z4920,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u58 (R u10 Z2155 10) 58),Z5729,(R u58 (R u10 Z2155 10) 58),(R u58 (R u10 Z2155 10) 58)⟩,(R u63 (R (R Z3247 u31 31) u47 47) 63),Z4118⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4428,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1168,Z5135,Z1168,Z1168⟩,⟨(R u113 Z2531 113),(R (R Z7312 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3517⟩,⟨⟨(R u15 Z318 15),Z4659,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R (R (R Z1627 u24 24) u28 28) u30 30) u31 31),Z5291,(R (R (R (R Z1627 u24 24) u28 28) u30 30) u31 31),(R (R (R (R Z1627 u24 24) u28 28) u30 30) u31 31)⟩,(R (R Z2776 u38 38) u50 50),Z3739⟩,⟨⟨(R u79 Z647 79),Z4791,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R u102 Z1972 102) u104 104),Z5447,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,(R u63 Z3037 63),Z3959⟩,⟨⟨Z924,Z4958,Z924,Z924⟩,⟨(R (R Z2238 u108 108) u111 111),Z5746,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,(R u63 Z3272 63),Z4164⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4486,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u92 Z1376 92),Z5177,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u49 Z2598 49),(R (R Z7522 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3561⟩,⟨⟨(R Z374 u24 24),Z4700,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R (R (R (R Z1735 u2 2) u36 36) u38 38) u50 50),Z5309,(R (R (R (R Z1735 u2 2) u36 36) u38 38) u50 50),(R (R (R (R Z1735 u2 2) u36 36) u38 38) u50 50)⟩,Z2806,Z3794⟩,⟨⟨(R u94 Z711 94),Z4838,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R (R Z2028 u104 104) u111 111),Z5493,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,Z3124,Z4022⟩,⟨⟨(R u18 Z973 18),Z5010,(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R Z2344 u111 111),Z5838,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3320,Z4226⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4532,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u92 (R u90 Z1435 90) 92),Z5205,(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R (R Z2670 u36 36) u50 50),(R (R (R (R Z7559 u24 24) u44 44) u88 88) u108 108),(R (R Z2670 u36 36) u50 50),(R (R Z2670 u36 36) u50 50)⟩,Z3620⟩,⟨⟨(R (R u10 (R (R Z484 u2 2) u9 9) 10) u26 26),Z4739,(R (R u10 (R (R Z484 u2 2) u9 9) 10) u26 26),(R (R u10 (R (R Z484 u2 2) u9 9) 10) u26 26)⟩,⟨(R u100 Z1847 100),Z5365,(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u127 Z2849 127),Z3847⟩,⟨⟨(R u79 Z748 79),Z4888,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2119,Z5604,Z2119,Z2119⟩,(R u58 Z3182 58),Z4058⟩,⟨⟨(R Z1048 u17 17),Z5060,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2377,Z5863,Z2377,Z2377⟩,Z3393,Z4288⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28517 ok28517)
