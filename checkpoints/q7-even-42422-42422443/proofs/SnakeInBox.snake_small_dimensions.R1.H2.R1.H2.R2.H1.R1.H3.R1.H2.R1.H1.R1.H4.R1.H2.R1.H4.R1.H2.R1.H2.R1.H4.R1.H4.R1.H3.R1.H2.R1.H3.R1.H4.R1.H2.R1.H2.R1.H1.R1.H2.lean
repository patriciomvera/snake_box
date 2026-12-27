import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s15313 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1004413780731969604) (lf 57349) (lf 57349)) (lf 32439015923739) (lf 70926084186217) (lf 117657945423896)) (node (node (lf 11745222791) (lf 990868890009927692) (lf 11745222791) (lf 11745222791)) (lf 1663051) (lf 16980599027) (lf 136353267253326)) (node (node (lf 14698111115) (lf 1098976173398310950) (lf 14698111115) (lf 14698111115)) (lf 8120885273) (lf 17249050849) (lf 12818571300)) (node (lf 19596091396) (lf 7315726437) (lf 3342663) (lf 107758515421220))) (node (node (node (lf 4630814725) (lf 1004413780866187334) (lf 4630814725) (lf 4630814725)) (lf 12953559227) (lf 7718199347) (lf 102265050841116)) (node (node (lf 12013707411) (lf 909804097522712588) (lf 12013707411) (lf 12013707411)) (lf 7315628101) (lf 139105067180253) (lf 138553498501216)) (node (node (lf 121508719730843) (lf 945863679390810168) (lf 121508719730843) (lf 121508719730843)) (lf 9224371956933029675210) (lf 3408145) (lf 1004410478438940684)) (node (lf 129205167022219) (lf 7986798631) (lf 3211609) (lf 134153237332004))) (node (node (node (lf 1646727) (lf 1098989367538212938) (lf 1646727) (lf 1646727)) (lf 1564847) (lf 1675407239156768868) (lf 1425454)) (node (node (lf 10537312403) (lf 1062930883168108564) (lf 10537312403) (lf 10537312403)) (lf 131956429406408) (lf 9445872510601273245884) (lf 8265069196502723313736)) (node (node (lf 778273) (lf 8707773033276978577468) (lf 778273) (lf 778273)) (lf 139103053766813) (lf 3178789) (lf 81370236092436)) (node (lf 16107700398) (lf 15906726091) (lf 3342697) (lf 134153237332006))) (node (node (node (lf 13624500363) (lf 134153237332072) (lf 13624500363) (lf 13624500363)) (lf 12027736550504854511622) (lf 16577781943) (lf 113262583201856)) (node (node (lf 7896026202252887867526) (lf 120952453529636) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1089990970954113170) (lf 2023647) (lf 9298140911126400680014)) (node (node (lf 2214830105) (lf 990902975675990090) (lf 2214830105) (lf 2214830105)) (lf 12987084341976450695200) (lf 3359035) (lf 990873288258060308)) (node (lf 16376103060) (lf 138554573168874) (lf 3219847) (lf 1062972119552196658)))) (node (node (node (node (lf 1106053) (lf 990899676537126980) (lf 1106053) (lf 1106053)) (lf 103916399583387) (lf 16175194349) (lf 100065759117336)) (node (node (lf 18253725708) (lf 7231970430594467725324) (lf 18253725708) (lf 18253725708)) (lf 120410416439435) (lf 16846315739) (lf 1835104)) (node (node (lf 18143888187405) (lf 107759119400998) (lf 18143888187405) (lf 18143888187405)) (lf 8120770585) (lf 17249018049) (lf 1004384090159480844)) (node (lf 160535408844804) (lf 7852630117) (lf 3342667) (lf 122608834625572))) (node (node (node (lf 10000375941) (lf 108858631249990) (lf 10000375941) (lf 10000375941)) (lf 12953559197) (lf 16443662515) (lf 7896107269240841109532)) (node (node (lf 12013756563) (lf 8707854071681992327180) (lf 12013756563) (lf 12013756563)) (lf 12322920488879339945998) (lf 141304224719069) (lf 102266795671606)) (node (node (lf 121506840682637) (lf 1098986069003108408) (lf 121506840682637) (lf 121506840682637)) (lf 9224371956382669815962) (lf 3178773) (lf 1004413776973873164)) (node (lf 128655344099466) (lf 135255904018630) (lf 3408225) (lf 14965735462))) (node (node (node (lf 109961364422788) (lf 115455701016658) (lf 109961364422788) (lf 109961364422788)) (lf 12953559201) (lf 139104933028069) (lf 109963377180726)) (node (node (lf 10537312389) (lf 909808495569223700) (lf 10537312389) (lf 10537312389)) (lf 131956429406408) (lf 909407) (lf 131954818023496)) (node (node (lf 1319063) (lf 1098981670956892220) (lf 1319063) (lf 1319063)) (lf 1135030266232520860) (lf 3326245) (lf 860280997248581652)) (node (lf 1378164162030886930) (lf 16846250187) (lf 3408241) (lf 882810541734133802))) (node (node (node (lf 85771370446980) (lf 1099008066416705644) (lf 85771370446980) (lf 85771370446980)) (lf 963883583378350214) (lf 66528306077753) (lf 136352327729216)) (node (node (lf 10268893333) (lf 882808885621522468) (lf 10268893333) (lf 10268893333)) (lf 118211661586583) (lf 9445859000902036996286) (lf 138552827412566)) (node (lf 270361) (lf 843877) (lf 3522881) (lf 122605479460884)) (node (lf 135801968418967) (lf 7584210991) (lf 3359103) (lf 108858027065400)))) (node (node (node (node (lf 1204359) (lf 122608700686404) (lf 1204359) (lf 1204359)) (lf 9224227824150620029082) (lf 17248952557) (lf 117657945423896)) (node (node (lf 1204243) (lf 7305793435686459179020) (lf 1204243) (lf 1204243)) (lf 128657491845258) (lf 2072701) (lf 123159664394326)) (node (node (lf 85835946946058649289785356) (lf 1098976173398360114) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 51133398278219) (lf 3162371) (lf 860280996711710732)) (node (lf 1324114369164140550) (lf 7852564517) (lf 3490127) (lf 115461539381284))) (node (node (node (lf 2617434119) (lf 1004418179181199434) (lf 2617434119) (lf 2617434119)) (lf 1135012671898730652) (lf 16846315699) (lf 136349911810076)) (node (node (lf 1220629) (lf 81367618846740) (lf 1220629) (lf 1220629)) (lf 13893197967) (lf 139104664527037) (lf 136351925076026)) (node (node (lf 121508719730829) (lf 1062970465587003448) (lf 121508719730829) (lf 121508719730829)) (lf 53332555816989) (lf 3375389) (lf 76972794044428)) (node (lf 61026049810471) (lf 13282160193960349040712) (lf 3162467) (lf 108864469516326))) (node (node (node (lf 9597722763) (lf 1098993770618060882) (lf 9597722763) (lf 9597722763)) (lf 15302459589) (lf 1135043461982863588) (lf 138550679928886)) (node (node (lf 10268893319) (lf 97860293378084) (lf 10268893319) (lf 10268893319)) (lf 1522266157846519826) (lf 2105583) (lf 8265105225299742343240)) (node (node (lf 1269911) (lf 8707773037675025088580) (lf 1269911) (lf 1269911)) (lf 794719) (lf 3260715) (lf 882786897200971796)) (node (lf 12685041813) (lf 1941613) (lf 3178869) (lf 1062972119015325738))) (node (node (node (lf 85771370446980) (lf 801717702841630732) (lf 85771370446980) (lf 85771370446980)) (lf 4899528773) (lf 140754200477940) (lf 119860189937736)) (node (node (lf 6107389979) (lf 107759119400996) (lf 6107389979) (lf 6107389979)) (lf 999917328870719638) (lf 8658034801) (lf 131956428636256)) (node (lf 6510092321) (lf 1594336947366314084) (lf 3260741) (lf 12818104356)) (node (lf 135252682399894) (lf 16175194319) (lf 3539327) (lf 882810542942093372)))) (node (node (node (node (lf 2483134469) (lf 1098986074036666436) (lf 2483134469) (lf 2483134469)) (lf 35738222026781) (lf 7852679219) (lf 109961632350236)) (node (node (lf 3422773267) (lf 8707745985290935238668) (lf 3422773267) (lf 3422773267)) (lf 5033730061) (lf 114852675792889672658288700) (lf 131956025983066)) (node (node (lf 103914386186389) (lf 882808885621522488) (lf 103914386186389) (lf 103914386186389)) (lf 121510733439131) (lf 3293443) (lf 76972189745164)) (node (lf 1342130966965346314) (lf 16443547845) (lf 3277139) (lf 6980100132))) (node (node (node (lf 1630343) (lf 111057654505546) (lf 1630343) (lf 1630343)) (lf 516143) (lf 13724936103172250681444) (lf 102266258800686)) (node (node (lf 1243008891726479364) (lf 882786895388786708) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 15101190345) (lf 9445872513900345131196) (lf 138551351017536)) (node (node (lf 8117414157133615939724) (lf 882808888037507132) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 68725987057693) (lf 3359007) (lf 1062972117002059788)) (node (lf 1071961176664260750) (lf 7315742763) (lf 3342691) (lf 122610311200806))) (node (node (node (lf 11476787339) (lf 1062972122370768988) (lf 11476787339) (lf 11476787339)) (lf 15302434948) (lf 16712130743) (lf 123157785346106)) (node (node (lf 14429642899) (lf 1062947375842476068) (lf 14429642899) (lf 14429642899)) (lf 133055538446547) (lf 2056431) (lf 136353267253326)) (node (node (lf 1237135) (lf 1062957271447568452) (lf 1237135) (lf 1237135)) (lf 1843423) (lf 3277107) (lf 909808494965243924)) (node (lf 12617924756) (lf 139104396091621) (lf 3309941) (lf 1004410480989077554))) (node (node (node (lf 3154239495) (lf 76972793561100) (lf 3154239495) (lf 3154239495)) (lf 13490512069) (lf 17181909236) (lf 1687630)) (node (node (lf 14698127515) (lf 1062960569982205988) (lf 14698127515) (lf 14698127515)) (lf 8120967255) (lf 8657969217) (lf 8855446079352376918102)) (node (lf 12953329817) (lf 1925351) (lf 3211591) (lf 12818251812)) (node (lf 66524816023577) (lf 16040911055) (lf 105563317338136) (lf 891820484734795844))))) (node (node (node (node (node (lf 155653) (lf 945863686705791044) (lf 155653) (lf 155653)) (lf 94905178124558541550665754) (lf 13577380161132323242088) (lf 123155503644696)) (node (node (lf 13892706439) (lf 76972793724940) (lf 13892706439) (lf 13892706439)) (lf 6107553867) (lf 16980599019) (lf 138552290541646)) (node (node (lf 14698373275) (lf 107756703383590) (lf 14698373275) (lf 14698373275)) (lf 8120967241) (lf 17249050817) (lf 107764958093380)) (node (lf 19596607525) (lf 7852597349) (lf 3162443) (lf 122608700391460))) (node (node (node (lf 1155205) (lf 945864779774967878) (lf 1155205) (lf 1155205)) (lf 12685107357) (lf 16577896691) (lf 7379562406379015110684)) (node (node (lf 14161191059) (lf 8707773006888699510796) (lf 14161191059) (lf 14161191059)) (lf 6241689613) (lf 139105067180221) (lf 136355548954736)) (node (node (lf 88521223348365) (lf 990899676335603768) (lf 88521223348365) (lf 88521223348365)) (lf 8191345281055680184474) (lf 3457297) (lf 891789698409218060)) (node (lf 102266259726474) (lf 6912794663) (lf 3277145) (lf 134148203995172))) (node (node (node (lf 1253509) (lf 1099000918181838922) (lf 1253509) (lf 1253509)) (lf 1581121) (lf 139104933028083) (lf 123156980039726)) (node (node (lf 86321931657349) (lf 7231970434992514236436) (lf 86321931657349) (lf 86321931657349)) (lf 15034073288) (lf 1056863) (lf 117661166649416)) (node (node (lf 778255) (lf 945859282820808764) (lf 778255) (lf 778255)) (lf 139103322218653) (lf 3195173) (lf 122605478903828)) (node (lf 1466419) (lf 15906726059) (lf 3244397) (lf 134148203995174))) (node (node (node (lf 7453250302387237781643) (lf 134148204068959) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 118211393167559) (lf 16577650871) (lf 1572928)) (node (node (lf 1253401) (lf 6979780644) (lf 1253401) (lf 1253401)) (lf 1761367) (lf 2023615) (lf 119861129461846)) (node (node (lf 270365) (lf 8707854105766852788298) (lf 270365) (lf 270365)) (lf 17248821469) (lf 3350935) (lf 1004423673115541524)) (node (lf 1499191) (lf 138554371817700) (lf 3391869) (lf 107764957872184)))) (node (node (node (node (lf 1138821) (lf 1004423676336767044) (lf 1138821) (lf 1138821)) (lf 138001394393259) (lf 16175194349) (lf 8265006119719660945432)) (node (node (lf 149535728975884) (lf 7453331359479384997900) (lf 149535728975884) (lf 149535728975884)) (lf 128657491869899) (lf 16846250203) (lf 1966192)) (node (node (lf 33537050976269) (lf 882798990016839722) (lf 33537050976269) (lf 33537050976269)) (lf 1549304248956272712) (lf 17248952545) (lf 105012755988492)) (node (lf 30239724199943) (lf 7315693637) (lf 3359055) (lf 111063492804644))) (node (node (node (lf 13221601413) (lf 122608834904134) (lf 13221601413) (lf 13221601413)) (lf 16980123837) (lf 16577880275) (lf 7896134290838605381660)) (node (node (lf 14161240211) (lf 1062926485121990668) (lf 14161240211) (lf 14161240211)) (lf 12322920488879339913230) (lf 141304224653533) (lf 105565330604086)) (node (node (lf 103914386137229) (lf 108858631045176) (lf 103914386137229) (lf 103914386137229)) (lf 1810525) (lf 3277077) (lf 945832893937762316)) (node (lf 1053944579064422538) (lf 66528037642313) (lf 3473761) (lf 107764957872166))) (node (node (node (lf 2885787659) (lf 122609640210514) (lf 2885787659) (lf 2885787659)) (lf 1153027620231151776) (lf 16980582645) (lf 1490998)) (node (node (lf 702645114753925252) (lf 3758407716) (lf 702645114753925252) (lf 702645114753925252)) (lf 16107962568) (lf 115457138689183988937637950) (lf 136352864600136)) (node (node (lf 1319055) (lf 891820485338775620) (lf 1319055) (lf 1319055)) (lf 138553297944732) (lf 3162407) (lf 1004396185324437524)) (node (lf 12550856883) (lf 16846250155) (lf 3482023) (lf 882798991828877354))) (node (node (node (lf 85771370446980) (lf 666609713080860684) (lf 85771370446980) (lf 85771370446980)) (lf 1035941177416278150) (lf 8121131065) (lf 138551351017536)) (node (node (lf 10805780629) (lf 103361072824356) (lf 10805780629) (lf 10805780629)) (lf 135804116164759) (lf 8658067569) (lf 123159932829786)) (node (lf 4362346521) (lf 942181) (lf 3547567) (lf 1062930883168428052)) (node (lf 104465887019158) (lf 7449731119) (lf 3383707) (lf 122609103093816)))) (node (node (node (node (lf 1204363) (lf 1062957277017636932) (lf 1204363) (lf 1204363)) (lf 9224227824150619963546) (lf 1974509) (lf 136349643374616)) (node (node (lf 3422724115) (lf 7453367388276404027404) (lf 3422724115) (lf 3422724115)) (lf 1053962173398212746) (lf 68727329366109) (lf 136353804124246)) (node (node (lf 85837127663781805736280084) (lf 882803390479368242) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 104576584825608357357895706) (lf 3187075) (lf 765688908842614796)) (node (lf 32438747488267) (lf 6778560549) (lf 3162451) (lf 120959097602084))) (node (node (node (lf 4765048839) (lf 990902975072010314) (lf 4765048839) (lf 4765048839)) (lf 1564735) (lf 16309182643) (lf 138548935098396)) (node (node (lf 10182728842672787832836) (lf 846758097832935444) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 16040714439) (lf 139104664395965) (lf 138550948364346)) (node (node (lf 6936696433977169445004) (lf 129749620686904) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 6241869853) (lf 3473693) (lf 122604942589964)) (node (lf 11142328850567594819598) (lf 13282196222757368004680) (lf 3195235) (lf 122609103093798))) (node (node (node (lf 10403029131) (lf 120953259155548) (lf 10403029131) (lf 10403029131)) (lf 13423386756) (lf 16712130803) (lf 105565599039546)) (node (node (lf 12282175639) (lf 882803388063301668) (lf 12282175639) (lf 12282175639)) (lf 1522279351986053138) (lf 2105567) (lf 8265123239698251857992)) (node (node (lf 1269903) (lf 945863680867319876) (lf 1269903) (lf 1269903)) (lf 778331) (lf 3326251) (lf 1004410478975811604)) (node (lf 16443220147) (lf 8389533805) (lf 3195253) (lf 1098971775352168490))) (node (node (node (lf 10470137988) (lf 76969572335628) (lf 10470137988) (lf 10470137988)) (lf 57729259987013) (lf 140754200477940) (lf 123158724870216)) (node (node (lf 10537361555) (lf 1062957271447273508) (lf 10537361555) (lf 10537361555)) (lf 1108007568553951382) (lf 8658034785) (lf 136354475212896)) (node (lf 10805813401) (lf 1892581) (lf 3293509) (lf 14965588004)) (node (lf 35737953558553) (lf 16175194287) (lf 95667712540696) (lf 882808887433527356)))) (node (node (node (node (lf 4630618117) (lf 1098986069003329604) (lf 4630618117) (lf 4630618117)) (lf 68723839311931) (lf 7986896979) (lf 1277980)) (node (node (lf 5570453523) (lf 8117459182130410602508) (lf 5570453523) (lf 5570453523)) (lf 7315628107) (lf 114852675792889672121417788) (lf 138553095848026)) (node (node (lf 121506572230805) (lf 103361072824376) (lf 121506572230805) (lf 121506572230805)) (lf 138003542139083) (lf 3318163) (lf 860290892316508172)) (node (lf 102816082649227) (lf 134156258156740) (lf 3293523) (lf 129755190755364))) (node (node (node (lf 13355835527) (lf 122609103339594) (lf 13355835527) (lf 13355835527)) (lf 1581247) (lf 1675407239156768882) (lf 105564793733166)) (node (node (lf 1243008891927830532) (lf 882786895388934164) (lf 1243008891927830532) (lf 1243008891927830532)) (lf 16174932169) (lf 9445872513900345000124) (lf 8265105220901695832128)) (node (node (lf 8117414155484147122316) (lf 8707746011679214305340) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 8389369885) (lf 3473695) (lf 1098983321835044876)) (node (lf 1581231) (lf 7181262891) (lf 3178857) (lf 12818645030))) (node (node (node (lf 13624270987) (lf 129755190755432) (lf 13624270987) (lf 13624270987)) (lf 12027736550504854519879) (lf 16577880279) (lf 136351925076026)) (node (node (lf 12282159239) (lf 1098976173398310948) (lf 12282159239) (lf 12282159239)) (lf 119861130453138) (lf 2056415) (lf 8043744299713359953998)) (node (node (lf 1564823) (lf 1098986069003403332) (lf 1564823) (lf 1564823)) (lf 1827035) (lf 3309875) (lf 1004413777510744084)) (node (lf 16376103090) (lf 1135039063399416036) (lf 3342709) (lf 105015306682418))) (node (node (node (lf 5301985295) (lf 1062926485121433612) (lf 5301985295) (lf 5301985295)) (lf 13490512069) (lf 8389615675) (lf 117661569302606)) (node (node (lf 12550627475) (lf 129749620686884) (lf 12550627475) (lf 12550627475)) (lf 6510272537) (lf 8657838145) (lf 9298167937122211463254)) (node (lf 15100813465) (lf 1990887) (lf 3227975) (lf 6375800868)) (node (lf 1405189058262908952) (lf 16040911023) (lf 109961363914776) (lf 1004411581708681284))))) (node (node (node (node (node (lf 155655) (lf 945863680263340100) (lf 155655) (lf 155655)) (lf 94905178124558541550600218) (lf 1657395039200723052) (lf 136349643374616)) (node (node (lf 13892968591) (lf 1062926485121597452) (lf 13892968591) (lf 13892968591)) (lf 12175328519692063694858) (lf 16980599003) (lf 1753174)) (node (node (lf 8043618171440365453450) (lf 891816085010481190) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 6510157849) (lf 17249018097) (lf 860268902083624972)) (node (lf 160535408844804) (lf 7047258181) (lf 3195211) (lf 108864469516324))) (node (node (node (lf 1220741) (lf 990900776048754758) (lf 1220741) (lf 1220741)) (lf 16980091067) (lf 16846332147) (lf 105563585773596)) (node (node (lf 12013723795) (lf 8117513225325939146764) (lf 12013723795) (lf 12013723795)) (lf 7315431437) (lf 139105067049149) (lf 138555109113976)) (node (node (lf 103914654638229) (lf 107759119401016) (lf 103914654638229) (lf 103914654638229)) (lf 9224371956933029675162) (lf 3490065) (lf 909832137485139980)) (node (lf 128655344124075) (lf 16040911047) (lf 3391835) (lf 105015306240038))) (node (node (node (lf 1646725) (lf 1004423677276291154) (lf 1646725) (lf 1646725)) (lf 11806492703664705601568) (lf 16712114419) (lf 136351119769646)) (node (node (lf 10537345173) (lf 846758100785922068) (lf 10537345173) (lf 10537345173)) (lf 16107815112) (lf 1007735) (lf 119860189937736)) (node (node (lf 86441664369572614215221262) (lf 990895279094595644) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 138553499295962) (lf 3260709) (lf 105013292875796)) (node (lf 32439284424723) (lf 16040943819) (lf 3285391) (lf 134155384815654))) (node (node (node (lf 1155085) (lf 134155384815720) (lf 1155085) (lf 1155085)) (lf 127008023109831) (lf 2039929) (lf 123158187999296)) (node (node (lf 31338296188949) (lf 129749620293668) (lf 31338296188949) (lf 31338296188949)) (lf 5839151175) (lf 1958111) (lf 123159664394326)) (node (node (lf 4362346525) (lf 1062960569982451786) (lf 4362346525) (lf 4362346525)) (lf 15101304993) (lf 3473729) (lf 105013293416468)) (node (lf 31339772796967) (lf 138554573168868) (lf 3416479) (lf 107758515421240)))) (node (node (node (node (lf 1204357) (lf 107764958167108) (lf 1204357) (lf 1204357)) (lf 138001260109995) (lf 1974511) (lf 109961363914776)) (node (node (lf 18253873166) (lf 846753702739410956) (lf 18253873166) (lf 18253873166)) (lf 119860593516682) (lf 16846119099) (lf 2031736)) (node (node (lf 51129237020685) (lf 882798992432857130) (lf 51129237020685) (lf 51129237020685)) (lf 1549291054145536024) (lf 17248952513) (lf 76972189581324)) (node (lf 56628540203047) (lf 7315693605) (lf 3408207) (lf 111057050353700))) (node (node (node (lf 13221666949) (lf 1062958370959122502) (lf 13221666949) (lf 13221666949)) (lf 139101174472861) (lf 16577880243) (lf 119857237147676)) (node (node (lf 14161436819) (lf 1098955282677825548) (lf 14161436819) (lf 14161436819)) (lf 13893198023) (lf 141304224653501) (lf 136351656640566)) (node (node (lf 121506572181645) (lf 990902974870536248) (lf 121506572181645) (lf 121506572181645)) (lf 6510321755) (lf 3293461) (lf 990868890211549196)) (node (lf 1433647) (lf 108807751488355205487820872) (lf 3490145) (lf 107758515421222))) (node (node (node (lf 5033271307) (lf 1062964968028889170) (lf 5033271307) (lf 5033271307)) (lf 1613893) (lf 16712114405) (lf 123157516910646)) (node (node (lf 1677910023) (lf 103358119854116) (lf 1677910023) (lf 1677910023)) (lf 63228026216531) (lf 2105595) (lf 138551887888456)) (node (node (lf 1564833) (lf 8117477227315245695044) (lf 1564833) (lf 1564833)) (lf 138553499295900) (lf 3326247) (lf 1004400583371014164)) (node (lf 12282388627) (lf 15772246187) (lf 3506545) (lf 1004410480452206634))) (node (node (node (lf 9463480452) (lf 666609714423037964) (lf 9463480452) (lf 9463480452)) (lf 1035945575462789254) (lf 8121032761) (lf 113263120072776)) (node (node (lf 87971199107220) (lf 891820483057057828) (lf 87971199107220) (lf 87971199107220)) (lf 135804116066455) (lf 8658067553) (lf 131956025983066)) (node (lf 532513) (lf 942183) (lf 3178821) (lf 1062972117538930708)) (node (lf 135252682399922) (lf 16175194347) (lf 3473791) (lf 129755190755384)))) (node (node (node (node (lf 80273610948740) (lf 1062957271447494724) (lf 80273610948740) (lf 80273610948740)) (lf 9224227823600260169882) (lf 1990771) (lf 100066027552796)) (node (node (lf 5570207763) (lf 8117450174931155845132) (lf 5570207763) (lf 5570207763)) (lf 6241738821) (lf 68727329366077) (lf 138552827412566)) (node (node (lf 85837127663781805736280076) (lf 9002893911361545863218) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 121510733439179) (lf 3219847) (lf 860285394758287372)) (node (lf 58827831894059) (lf 16443613413) (lf 3195219) (lf 122610311200804))) (node (node (node (lf 1171591) (lf 1004423676739420234) (lf 1171591) (lf 1171591)) (lf 532543) (lf 2007157) (lf 8265105201110486532124)) (node (node (lf 1243008891927830546) (lf 882786895388770324) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 13893165199) (lf 139104127525053) (lf 117660629778496)) (node (node (lf 8117288054694580748428) (lf 7305793462074738245692) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 8389402717) (lf 3490077) (lf 1062954524816015372)) (node (lf 11745452175) (lf 1925227) (lf 3260771) (lf 115461539381286))) (node (node (node (lf 11476770955) (lf 122610311299164) (lf 11476770955) (lf 11476770955)) (lf 125357748953220) (lf 16712130791) (lf 109963645616186)) (node (node (lf 14429659287) (lf 990889780730806308) (lf 14429659287) (lf 14429659287)) (lf 1522279352254488594) (lf 2105535) (lf 117661569302606)) (node (node (lf 1564827) (lf 990899677141106756) (lf 1564827) (lf 1564827)) (lf 778327) (lf 3359023) (lf 891794096455729172)) (node (lf 16443138197) (lf 13429788193594314408036) (lf 3228021) (lf 882810542271004722))) (node (node (node (lf 385039) (lf 882782497342259212) (lf 385039) (lf 385039)) (lf 7047028807) (lf 16712122612) (lf 136352864600136)) (node (node (lf 10537361547) (lf 108858631045156) (lf 10537361547) (lf 10537361547)) (lf 1108007568553853078) (lf 8658034753) (lf 138553498501216)) (node (lf 12953329821) (lf 1925349) (lf 3342661) (lf 105014769303588)) (node (lf 66524816023607) (lf 16040943823) (lf 100065759117336) (lf 1004413780195098684)))) (node (node (node (node (lf 2483200005) (lf 1099000917779185732) (lf 2483200005) (lf 2483200005)) (lf 68723570860061) (lf 7986896947) (lf 123155772080156)) (node (node (lf 10134659219) (lf 891789699013197836) (lf 10134659219) (lf 10134659219)) (lf 6241738765) (lf 139105067245805) (lf 131956428636256)) (node (node (lf 103914386186381) (lf 891820483057057848) (lf 103914386186381) (lf 103914386186381)) (lf 121510733373595) (lf 3350935) (lf 882810539720867852)) (node (lf 129205167055019) (lf 7047274567) (lf 3342675) (lf 129749620613156))) (node (node (node (lf 13355901063) (lf 1062960569982378058) (lf 13355901063) (lf 13355901063)) (lf 1564859) (lf 1675405039932162148) (lf 109962840309806)) (node (node (lf 86321931657363) (lf 909808493555810324) (lf 86321931657363) (lf 86321931657363)) (lf 16175079631) (lf 9445872513899808129212) (lf 113263120072776)) (node (node (lf 8117414157133615890572) (lf 891816087292264508) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139103322218715) (lf 3490079) (lf 1098955282677751820)) (node (lf 1974447) (lf 16040960235) (lf 3211625) (lf 6980100134))) (node (node (node (lf 11476885643) (lf 129749620686943) (lf 11476885643) (lf 11476885643)) (lf 12027664488512367419398) (lf 16577880247) (lf 138550948364346)) (node (node (lf 14429642887) (lf 107756703383588) (lf 14429642887) (lf 14429642887)) (lf 133055269986450) (lf 2056383) (lf 8265105228598277226574)) (node (node (lf 1826967) (lf 9003074065242245660740) (lf 1826967) (lf 1826967)) (lf 1827031) (lf 3326259) (lf 945837291984273428)) (node (lf 134153036513428) (lf 1135039063399416036) (lf 3252619) (lf 122607492726834))) (node (node (node (lf 11745222795) (lf 882782497342423052) (lf 11745222795) (lf 11745222795)) (lf 1646791) (lf 8255332411) (lf 119860592590926)) (node (node (lf 14698111123) (lf 134148204068900) (lf 14698111123) (lf 14698111123)) (lf 8120885321) (lf 17249050873) (lf 8855446081551400173658)) (node (lf 15101075617) (lf 1990891) (lf 3260743) (lf 105015977410596)) (node (lf 1531963) (lf 16040714415) (lf 113259898847256) (lf 909834889686761540))))) (node (node (node (node (node (lf 1161938600137375748) (lf 1004418178778546244) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 103916399648939) (lf 1657395039200723048) (lf 138548666662936)) (node (node (lf 927837190347636870) (lf 1098955282677432332) (lf 927837190347636870) (lf 927837190347636870)) (lf 129207314800843) (lf 16980598971) (lf 1785946)) (node (node (lf 1286173) (lf 891820483057057830) (lf 1286173) (lf 1286173)) (lf 8120967193) (lf 17249018081) (lf 666609717040283660)) (node (lf 160535408844804) (lf 7047258149) (lf 3244363) (lf 108858027065380))) (node (node (node (lf 1613957) (lf 1004423676470984774) (lf 1613957) (lf 1613957)) (lf 139100906021021) (lf 16443662547) (lf 8265006121918684200988)) (node (node (lf 14161207443) (lf 990868890815528972) (lf 14161207443) (lf 14161207443)) (lf 7315628045) (lf 141304224719085) (lf 100067235512366)) (node (node (lf 121506840682645) (lf 1062957271447273528) (lf 121506840682645) (lf 121506840682645)) (lf 9224371956933029609626) (lf 3522833) (lf 909804096918732812)) (node (lf 128654538793098) (lf 16577781959) (lf 3318163) (lf 12818251814))) (node (node (node (lf 1646745) (lf 115461539561554) (lf 1646745) (lf 1646745)) (lf 11806492703664705568800) (lf 16980549875) (lf 105565330604086)) (node (node (lf 10268876933) (lf 882786897804951572) (lf 10268876933) (lf 10268876933)) (lf 16107962574) (lf 1007711) (lf 123158724870216)) (node (node (lf 1319067) (lf 1062952873401057340) (lf 1319067) (lf 1319067)) (lf 123160135155868) (lf 3309861) (lf 122605478920212)) (node (lf 1378164161762451474) (lf 16040943787) (lf 3375473) (lf 860285396771553322))) (node (node (node (lf 237581) (lf 1099008059235991647) (lf 237581) (lf 237581)) (lf 1035945575865450695) (lf 8121131113) (lf 131954281152576)) (node (node (lf 3825410069) (lf 134148203675684) (lf 3825410069) (lf 3825410069)) (lf 135804116164807) (lf 1958079) (lf 136353804124246)) (node (node (lf 6509830173) (lf 1099008059235991656) (lf 6509830173) (lf 6509830173)) (lf 1153045214564941984) (lf 3506497) (lf 81370840555540)) (node (lf 65424633258023) (lf 7584211023) (lf 3539325) (lf 122608700391480)))) (node (node (node (node (lf 1138823) (lf 107759119622212) (lf 1138823) (lf 1138823)) (lf 9224227824150620029098) (lf 17248952557) (lf 113259898847256)) (node (node (lf 18253873164) (lf 8707709956493916209164) (lf 18253873164) (lf 18253873164)) (lf 128656686538890) (lf 9298289549712696230074) (lf 2064508)) (node (node (lf 51131384569877) (lf 882803388063350834) (lf 51131384569877) (lf 51131384569877)) (lf 1794139) (lf 17248821441) (lf 122604942049292)) (node (lf 1324114368627269638) (lf 7852564549) (lf 3457359) (lf 122609103093796))) (node (node (node (lf 1105927) (lf 1098987168514957382) (lf 1105927) (lf 1105927)) (lf 16980091037) (lf 16846315731) (lf 123155772080156)) (node (node (lf 7748434236364146507923) (lf 801722100888141844) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040714443) (lf 139104664527069) (lf 138550679928886)) (node (node (lf 121508719730837) (lf 1062960569982206008) (lf 121508719730837) (lf 121508719730837)) (lf 68725987057755) (lf 3326229) (lf 105012756545548)) (node (lf 25841409253391) (lf 13282196226605860044900) (lf 3514795) (lf 122608700391462))) (node (node (node (lf 5033517067) (lf 1062972121699680338) (lf 5033517067) (lf 5033517067)) (lf 1459221259681832964) (lf 16980549861) (lf 136351656640566)) (node (node (lf 10268893331) (lf 129749620146212) (lf 10268893331) (lf 10268893331)) (lf 1522279352254513235) (lf 2105591) (lf 8043744296414825070664)) (node (node (lf 1826977) (lf 909834883848290372) (lf 1826977) (lf 1826977)) (lf 1826911) (lf 3162411) (lf 882810540257738772)) (node (lf 1089973376620322962) (lf 9224444023324234301610) (lf 3539313) (lf 105014769811498))) (node (node (node (lf 10470137994) (lf 7231790286609372577804) (lf 10470137994) (lf 10470137994)) (lf 1646665) (lf 140754200477940) (lf 1638472)) (node (node (lf 3959660571) (lf 909834881834975268) (lf 3959660571) (lf 3959660571)) (lf 1108007568553951430) (lf 8658067521) (lf 136354072559706)) (node (lf 794657) (lf 942187) (lf 3195205) (lf 1099000914557960212)) (node (lf 1107989974220161174) (lf 16175194343) (lf 3506559) (lf 129757338239032)))) (node (node (node (node (lf 1409392645) (lf 1062972120760156228) (lf 1409392645) (lf 1409392645)) (lf 1548349) (lf 7852679251) (lf 105563585773596)) (node (node (lf 3422740499) (lf 882782499758440460) (lf 3422740499) (lf 3422740499)) (lf 7315480645) (lf 114852675792889672658419804) (lf 123159932829786)) (node (node (lf 86322065875085) (lf 1098976173398753330) (lf 86322065875085) (lf 86322065875085)) (lf 138003542139091) (lf 3285391) (lf 105012756152332)) (node (lf 1342130966160039946) (lf 15906676933) (lf 3227987) (lf 12818645028))) (node (node (node (lf 1237127) (lf 111063493050442) (lf 1237127) (lf 1237127)) (lf 516155) (lf 13724936103172250681444) (lf 100067235512366)) (node (node (lf 1243006692703223812) (lf 1062930883167944724) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 8781650092016033906830) (lf 9445872513900345131228) (lf 136352327729216)) (node (node (lf 8117414157133615939732) (lf 7453367414664683094076) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 6510321693) (lf 3522845) (lf 1062926485121916940)) (node (lf 16040452267) (lf 7315742795) (lf 3309923) (lf 122609640030246))) (node (node (node (lf 13624254603) (lf 1062970465587028060) (lf 13624254603) (lf 13624254603)) (lf 125357748953220) (lf 16712130775) (lf 1523770)) (node (node (lf 12282159251) (lf 97863514603556) (lf 12282159251) (lf 12282159251)) (lf 12470512453668972421138) (lf 2056439) (lf 123159127523406)) (node (node (lf 1826971) (lf 8707854102468317904964) (lf 1826971) (lf 1826971)) (lf 778319) (lf 3162419) (lf 1004411578487455764)) (node (lf 16443220117) (lf 139104396091627) (lf 3277173) (lf 882803389875388466))) (node (node (node (lf 647183) (lf 909804095509135372) (lf 647183) (lf 647183)) (lf 7047028805) (lf 17181909238) (lf 138551887888456)) (node (node (lf 12550643867) (lf 111057654333476) (lf 12550643867) (lf 12550643867)) (lf 6510272585) (lf 8657969249) (lf 8265123247394833252438)) (node (lf 15100813469) (lf 1990885) (lf 3162439) (lf 105015306240036)) (node (lf 66524279136281) (lf 16040943791) (lf 102264782405656) (lf 105015977771068)))) (node (node (node (node (lf 4630683653) (lf 909835982755938374) (lf 4630683653) (lf 4630683653)) (lf 68723839311901) (lf 8255332435) (lf 100066027552796)) (node (node (lf 10403094675) (lf 8117477196528920117260) (lf 10403094675) (lf 10403094675)) (lf 7315480589) (lf 139105067245789) (lf 136354475212896)) (node (node (lf 121506572230797) (lf 909834881834975288) (lf 121506572230797) (lf 121506572230797)) (lf 138003407855819) (lf 3375377) (lf 882782499154460684)) (node (lf 129204361715851) (lf 7047274535) (lf 3178841) (lf 129757338239012))) (node (node (node (lf 1253511) (lf 1062972121162809418) (lf 1253511) (lf 1253511)) (lf 1564855) (lf 1675407238955417700) (lf 113261375242286)) (node (node (lf 10268876947) (lf 990873288056438804) (lf 10268876947) (lf 10268876947)) (lf 16175079625) (lf 9335178535360133824700) (lf 8043708267617806041160)) (node (node (lf 270351) (lf 909830485801779260) (lf 270351) (lf 270351)) (lf 123709890977949) (lf 3522847) (lf 105013292859412)) (node (lf 1974465) (lf 16846266603) (lf 3309929) (lf 129757338239014))) (node (node (node (lf 13624369291) (lf 129757338239080) (lf 13624369291) (lf 13624369291)) (lf 12027736550504451858438) (lf 16577781975) (lf 109964048269376)) (node (node (lf 14429905047) (lf 108856349229092) (lf 14429905047) (lf 14429905047)) (lf 133055538421906) (lf 2023663) (lf 8855419053356566134862)) (node (node (lf 8191210140627507527822) (lf 1062958370959196230) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 1827023) (lf 3277113) (lf 1004418175557320724)) (node (lf 16376021140) (lf 131957302051044) (lf 3187075) (lf 1062947375842844722))) (node (node (node (lf 13892706443) (lf 909804095509299212) (lf 13892706443) (lf 13892706443)) (lf 1646789) (lf 8255135803) (lf 123159127523406)) (node (node (lf 12550627467) (lf 1099008059235991588) (lf 12550627467) (lf 12550627467)) (lf 5839069209) (lf 17249050865) (lf 122605479125012)) (node (lf 1008911880453062808) (lf 133056612319460) (lf 3293511) (lf 107764957872164)) (node (lf 33539064487979) (lf 1974385) (lf 1245208) (lf 909834883244310596))))))
set_option maxRecDepth 524288 in
private def p15313 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x224c2d3894d054a258a053c0ab014e057a504c3d30d49281e18286ca940b0c0c3064a0384fe009a07bc0f7044604ca500c23d01ee057a4ffc0f7042527f60ba851c93f701544fcc3c3034d278611389e093ef03dc2dc49f582c613ac03389d48673019c0b183390a47148c045453b8a76022a034c02300d127ce1e581a893e3009402445a981be0bd2276c0d505e9126e27685a8822b03bc23d849b022927be28a856e92eb00ac4ba49ed804a16d400a4027804e094a4f5c3a704d927a606980ec82e3173c0b849e780ee022a23fc47f049d27561e989d493cb03cc07a80148b4b109c4db453b87ca14ea2c6c5a50b19278e287836693c303dc4da44ef899e135c25e424589de086c12249df88b613a24eec28313b70fac154442d885a13a24ecc485067a12f24ebc5111309275603a83e90bc117c610f85f086730ce427683608b5b087c2d649a3878606922ccc35d0b31265606180bd002911fe2a48574862711fc1418312855701ec15545ad82ca0ce42d64991891a0ca22f3c075048914de014806a848b09142e7808a8937126c29b85e68a670454299808a92d7034c0f845a98b520d824abc39704a117c627782448bdf03e419345ed82ca17ae27c82448b9f14942b345ad89f609142d683608ad315a42e745e98a4e02322f2c58b0a3d14ce1f285328bc7145c2b845a98936175c2d444f789ee148c04645b5806a00dc0af4145828a16d22f0c08b080a149e29385ce8bbf098c17a45dd80ee023224cc4990712126a2e5c389132116be1c889888b4f0a7c4ab45918776268a123c01f132908d611a82468ad705b44b5436186a20d820d9c23903650c4e1a9831285530d5c15445398ad614e22b4c56b0ad1149e2b58526828b16bc0a245358b5e14d22b1c5af0b2114962d785248a93158c2a4455d8ac61572003c5a7000d166e2d3859a8b1f172c2c745d78bca178a2d2c5e50b4916ce2f585b28a3317ac28c458b8bd6162a2b0c5eb0ac117162e285d68b4717142d1455f8b8a157a2c3c5dd0b0d16862f085a08a7f177c29f45118bbe14422c9c5df0b25132e2f684ca8b6f17c426545b58bde132a2d9c5e909950dc62da83708b6316cc1b8453f8b620dc229ec5b706e1051629e81448a7714ec0a245398a7e051228cc5390289001e28c80068a2314440034189871206224e9c02d04b1080e11b8202840b08dc10242ab86ae0aaa2c1c35b0b05147611d851c937f0d644df45b9847a16e227bc16f09ed05c627d8170935f0eec4d7499f8866267a4e8c38d131d06e612081b8856f0d7c15b432186b60c820f6c23f03d907c611f81f0842b08f410a420f847a083a17ac35d05e90bce1ae82f283d708fc0f541ef847e07ba177c35d05dd0bc61ae82f0849708ec125436786b20d9a194c35b06510c961ad832486470d6c191432786b60c9a4bdc35d12f5261e11f898692e300b44b849a5838e269405c49cf803e093a4e6c24f0ae617624e5c52d0bb127261eb83d906fd160e08085828903121c24081ce8103020403e8014822703bc08945378ad614da1f7c02704ad0fb61f783ed06fd271e11f80d303d5271626784d7096d26b600f80b7135a093a4e1c433015a0b724e0c35902f614041b34211847a08424dfc17b06cd154e2b18552937b028c16f49bb839e00540cd80ff042526e61ad835d05b11ac631886b104321ada4dbc0a305b916e624382108a3b140c12543a1847605e4115824a83cf0e8420e81e706e2064428e85b8842708f410949b5847a121c10948a9879a01840d4489f86860b2a44cc38507650fee1fd83f706fd225602581989127224c44c8895052e22a244cc893113e0a5444c48a3870a093a44fc29b1127228c44f82a1112526ce26b84cd08ed26c6275849892af0a7414c8956935f013c0cc45738b4e15ca296c5a70a5926b62ba852f8ac614ba247c37906f6123a4d5c23b0a1e05f412549a98bc617942e444f786a213dc1b049a7871a0ee4025898f032e153c2a049a58aae14a24d1c04f032d155e2ef855693430f4c350499f815a0b820b8c23502e1267602b828c8aab03e407a828c890717ac2aa4073890612041bf406f80de002c039499b80ae0a3a4ccc485068212f24cbc057052116b62b385af0b5905c60b8824684ab00a404e8014827b00b412a413b8276051c09e4995812602e20c3c387030d11e61d1803304bd11d623c84cf08e9264e289856c9323124c21f498f803206224c6c02300d9262e0b980ec8b8717742e14989892a10fa28dc5730a36151c0c2498788c6037c0f749858a8206124c1c01b072606124c0c0eb01d2057a4bfc095017125f61c8818892f7118c06f82f292f31514295c5c50a5525de01582548b071214192454d879a0184147409d813e02740af44c186be0ff415b44bf897e1334260451d8a3a15322bfc5a70afd15de2ef85828a27144c2bb454f8bbe153a4bac39704b116fe2bf83b30a3616fa2dec5790b09166606a815e8a2f145c2cc45158a2a16f22acc5170ab115e628a857892e7161c2ee859692e30e6412c454b8bbe152a291c5ab07cb172c29140dd81b2037400a43e187ca0dd41f0496f81b6035c00a496d81a2033c00a496b80ea0232122c235048904e60a48151027124b64b58923053224b24b5c29d0546247a497c96b125e0a9448f496b853e0a644934937854a24da4b4c02b04b1) (q (ReplayFast.packedGroup 6 0x5363a2823d047e05340ff86a903ca1c5a0a6c7110e4a0a5c12240b9817205320aac391083206140e385570a81053603887d50e9e1d140ad814d047e05543f140b9813201c43a2815b029a08fc05c87150e0a1c5c0aac1e501da039c30440b9945a0e4c01081930f8e1d2404981c50f82061407185470a5a15cc05c824f020e05520e2ca2d0f9d064e0c98a530fb5064e1b88745047a090432b8641038a064c1c980210316275a1b8c23f0c950c3e1c9802103090b4e02b8068848b268c39a41fb83ca07ea0d5c39507820f8a04cc0710efe1de43bb874503ca1c2c04c836b07160e3c3cd87a114de1dd411e823b016e07fc3be84b10462075c083873f0126007c4d240b7847a08fc35440998eee1d140f2870b047a08fc11d80b70e7e026407186ab0d5207e435681ab03ae112c3be821b0d5d06ae3bb874503ca00a43d081db083210f409585d10196155c04881c681331d140f287010356026404b8233047e090411d86a70d5601d40b6853a83571cfc3a281e5047a08fc120823b03561e8420c81c70aae174421f86a70d561aa403a816d048906ae11e823f04761aac30486a903ae03143be82190c3d02de3bb874503ca1c2c0588093003e06ac3c880e7016e14a42ab81c7082a1ec43cd82a1052e1e4c3c5831505be1e9c09881d88357007c049874503ca10840e3855b0a5a15cc05c80b7049e041c071815584de1ed2038c23d047e0b4c38580710f4210a453a81ce80e30b4c3858071145a1dd2038c2d3146a1e4420b87650e161dfc0aa8a5f0e7e08f411f81cf001a0244009801f06e206ac3cd87bb061e0b542ce852f00e106ae1698a350f22105c3b2870b0efe055452f873f047a08fc0e7800d0122004c0d5843f092208ec3fb85cb108d0dc63c884170f160eec1b8801f0a5601c21b8c7450f2e0dc20d5c01f0bb214b4038c0b9020e01c20aaca350f22105c1be81ab0eea0f543cd815509ba10fc2e8859305aa0c3c4cb878b0776124a0aac3d50f3628d4533873f06fa1e4420b8155087e13762488a5a82ab174401481ab0eea13740aa849307761e2c02b87bb064a04b403844938e8a1e5c29f43d586fa06ac3ba8a350f22105c3a283b90926000c533873f03a21df424a843f0a7a17442ea85730a7e170c12783a307aa0a5c137878507fe1e2c15682c489270df451a8791082e166c2ec843f0922124a2cdc4170b35124e11e823b092a124c423c77d14861e4a29ec7450a7a1e5e1cf87968b37166c16a830f052e265c3c547ab8a96063a3b2c2d30efe0e143cb42d385a60e4c1c8881903aa1f8c3a7801d10a228842a3852d14790b4e4c487ab14da28d43b2884710c200841694861946a211c04a8021047a08fc4308429039e003400881850a8e14b42b980b7049e038c13780489447003c03647b580461ed22d7c5af1446062253ac013001a01b2428c09110a12626536880c85a7061420b80950a82151c2a285930a5a171416980b7060210f23fbc41713111eae53687ab101906360c681950a7d1eae01087f70f56176a3fbc1d114be075443087f7082a10fc24885af10b6296e1bb8a5a835708f412081aa94e711a421e4a6d94a229b2538c00d00220122536c1830e3a090411d85470a8614b428a8a6d07fe0702536ca3510061d141cf823d047e0ec41d7826f14da20640ea84290e9e073c00e801300220254011804901c602cc083806894df08f412083c3035529b623487e294d711b41d947258e22291c3924a69884e0b72428c095047a08fc51a81cf08522142533c093012a1ddc51a879094cb012c02687c9148e1ff20fbc1f703f2191a531c37907c529861bc83da8f4b1e942e04a5f847a08fc52ec0a1039d266e1e0899a94b70df41f14a59854a1cba0d5c055035529360108a4c94af15040c34a47847a09041e68061035528ae1bc828e8f83024c51547bb8782265a3dac049001e01aa3d8c2410476104c0e047ab8a9206123d2c54903051d163a287ba8ee300841c98271049d1d1652387b50f4a1d143b8815b09aa138c1798a530f5600b44b882530f8211bc13c84670f62295617286e694a70e1c5284a4d88fe0612523c771070e1e943a28a4713a62932528c021030a151c2b98a48949f0e7412d4a478f4a1d143b8838706ee26dc5238a4d8f5600840c285470ae61dc4525c021070e292613b824e948f056c271802d04a609e417a4a45862a265a520c03904d91e9e006801300d51e963b8801d0f4a29042a3852d016e039c3d346b38432087c3594a43826208c2520ca210ee128fe1cc83ef84fe0fba51ec0e7016d28ee233843c92d30e644b44a39843a194a51bc52501191e9604a80930f6a1e9451ac23d047e28ce0568433039d28c62a285c5087d28b611e82411459193e33481f30c9d268e11e8241134528be0ff83b9112928b602a81a2945702dc4bc818694530e641f74a27848208ec0e04a2589aa138c23b4a238b8a15122d9c427137910c61f48404846f08dc23d85b2885b10c42164a21803a060250fc17b01aa0d9c26782f4943b01ec4ed4a1b820612341924a198a0e11ca50bc5070675173e2e78234942b03bc23d8202867705dc1b3411586760452509c393049d045610e8114942325bc00a81cd03dd283e1f3840484ab015412a469d93421a72506c3010dc9282e34f86730612180a502ca050c25258e0798132929b) (ReplayFast.packedGroup 6 0x1f1414985d10bb6164c2a4818500060b541888705025a0d1a170c39904ae1a9c166c0470c2505760a7861f0311053e0ae814f016203b41cf87a901ce1384269847708da184a149c36906da29ca0cbc35d06be170a0c4c12f048e1c240c4876d032e09bc1988753072e25da0cbc2470e860e1c0cb8a4d0ea5065e0978709031225d43b64189848e0b343a18293032e1dbc0c482470dde0e1c2d88515048e1d0c1c386ef06b20d7c163846707fe0eb20cbc12f032e1c22149c3b707721d6c149874a832f25a43a9835b06be267414b875a83130d741ad841708321d7c4cf874c82af104c1f0412f825e18240c48157025e1c2c152878283131e7c0abc12f048e055c0c4876d05c2065c30f884e85c30e7c3df419786b60d7c1c382e1032e0ed414542e18032295a0cbc53f0842105c3f081d510d106260c4812f048e0cbc1708197059b0cc45018752832f0a0437f86ef0ebe1d1c1dc804b00320e1c1ae834f06b60d7c0c285410a86153c29f8515032e107c20d83b1035e06c420084cb0b1e276c33e82cd0cf50b86170812e8663172c1398756865f0624097824706b60d7c170828b06ea0a944e98019070e1cfc4038985077214fc21084170fb2075440e4189825e0a4c0ab874b0fa20a4c1ad835f05160dd44e982a50f99055e304812f8662055c28d8349053e17541a4878f031204bc152832f10010626123835906b6210c0c487250fe9062630f8831082e0e0424a8a310311175600c801b14061e0a1a4c61f109e091c3f7834903aa1e7c3f086e3013610842a08557038e07943df43498fde091c26984e110d211c4234868c825f04bc1ac835b0691146e0ab851b0eca1ba228dc61f0032091c1c385d50a361cd22eac2470baa1d9440387d90136108437185410aae071c3d781e50fcd1cd61ac835f049e1cce13782c28e370e7c3b945d58eca1754374c78305321e3a2eac1d50eca091c1c38019030a15142e287010dd20a6441887eb0baa210a374c387103a201c3f385d5882e29ca141c35906b60a0c197415786621d6c0a7815700ca1c6c09985d5053e1db2198c065029e055c37487330ec604d419846ef873e1d1a198c76f048e134c1ac84e108de119c37786f3066218c2399c6e90e661cd414e824710861dd423387688eeb134c270846e8ed3091c30f88310ed21b2c13a827b10411da61ae827914aa20823a4c39f0f651cfe1cf87ae8e6b1ccc374824709a6138423787351002207423386ef0622187c40346ef86b61bba39ac2a30e6720d439987650e691cce14f88588e0b0e7c3dc46e98dd225c438287330e6b0a644054733853a1c1641a82a310011ba63ad829d0ec51b8e1c3898e8dab07fc4d746c986b60d7c4ce46a78d4e0d641ae86d50dcd1a9e1ac835d0d510cbe4b48359029e055c1ad89710d4d0a0e2598344848f1384269824706b20d741418a0d08ee1bca123c28306b20d741ad82fb0dc6091c374832f068a2152123c28305f60d7418386e70896091a355c6c305f61b1a123c35906ba0d6c432873510221aac1c787051076217c14a829910aa1ccc1a38345020e04b42488769003e1b24425899f13721f7420a82468d93105c364897e8e6b0d6c1af873f0e66267441d874910be0a6c39a88548e931cfc4ba87328e7f1c2c41d829f10be0fbe1cb83ee8dab0bec37946af8db20c0436a46a9860e2832141c6af10761aa4141829710211cd626d84d306b20d6c1a28347026212e2141c7350506212a39ac35d06b60b6c4dc800d06ee09fc12b428385060b94415827b86ba0d7c13d471186e6298a354c7350e66217c1ae835b0e22212c4cf861f05b626e435487dd0ed2003420a837710ca091c42a86af1076096439f424786b20d6c4ba8345068e20442488107071e10fc4e582468e231cd4399885f06b20d6c3888865082e1d2442a8975068a0d1c4088491020e04b41c78769003e1b2405d47498e221abc41d828306221d22388c85f0d5e20ec141835906b61c4442a831105ca1bac41582f70d8a09e439fc295102109ee01c827b04d11c4625787108e6b1abc41d885f0e6a215439f8765053220423b2c39713a51d261ac835b0dd6134c270846f05f21bba39fc06506b2053c0ab835b068e175409947358d5e0a7441d42e186ba0d6c1af828d0516004c1be82e08d5f0d6c1af86ae8e4b04bc1a3429386b60d7c03083cd05250d2625983488e370d641ad83468b970d741af85ca8e230d641ad83448e170d6c1af828d0516002c1ba82588e0b1aac14b883a8e030d741ad899e8d93272c21f42838506280c408428385061aac41d428386b60d74371835f05061b522d0c30d0b4215ba357c28b051a1aac1ba800b04b22042356c12d00dd1aae1ad835f133a182439982a510bd187e1ae835b0c3d1aa621389b88d4f04cc1a3461f81460b6a304c35b06be17661e0828a8bab0d641ad84b50689172e13785c3807209a21a1c50106860cea246c48d0206084a2cdc369049d156e11285b88ab3141423b455184ee0e14535453d870628ea0c7c033031d10de23384368a770f0c1ef452f88260f7a295c3c1051d14a623383ac89bb0f3414844938a9227421eac1fd039d0dc61e986c8848b135c267844f097107161ba8373055a09ac007828e832700740ff8093033215442a785590a8207241b58184829b1c540a681d70e35056e21383151379))) (q (q (ReplayFast.packedGroup 6 0x1f5405b87450e0608cc0e38511065e0dac1b6847d083a01e401888190fc6203408487c903fe03943f881d70e9d042611e88a913461ff414f881281cb150c28a85450abe08040d8810903f60ebc07284f90289042627a81f70b6e1d240848538831b062c3ea874503ca1f8a0c5c0b70efe1d1411e8241047601c400c818b0e9e074452f81d50fc61fc420a837d103206941c881810f9215042a285c504320b040c6863a8583086c0fa8438843308fc11d86470432086c30a8439018a07dc2fa418b847e08f451988030efe01c400c81810a8e14b40a787e2816f1dfc3a2823d047e090405b82c10e9e02e400e8a650c72062c0c085410a22024c04a87d51466200a160c745016e08f411d865309aa138c3f181e503ea1f5432d81d508e5090e121860484f7015c4c6425f873e07941d985bb0a96155c0c88005038d065e025851080031e541ac835f00020b040cb827f1015000641083ff0e66091c0cb880b025e0ec42dd85c10a2615240c28001003a1d8c13d861f104e2114172825e8e670d641af8732832f0e4c0108247025e06142a18515032e0ec41ff882b86b20d7c163419784de09cc0cb882690430e1c123481180aa263239ac73503091fde22b82ee81fb040407e47cd80461f32147c05b051d1fae4c380ad12f5146e1ca83da891312241bf8287064d109621284270a35092e0bc824a8d9b0e543f5437186e21b3207ec0fd00290ca60a983288207040c4c844898912122c1bf47d1871e1f423b4c00b0ed11fd61e988148fdf0d5c1a886d68fd70f041bf47e7881613a21ddc35706a6013c1dd82848fc30d541a8869080230044065406d80ae01b23eec12d0a6d1f6e2f1824e8fa3093c2f187cf86a60d5420b82ce8f9b015c00a47c78b4615f2276c35706aa293a22dc35306aa025416843198146005216dc31905be0b6c22d84ec8f8b08fc22c84e889bb018426e442f845e12fa105c20b13e510ae217842b09d11f06212842309d11efe22a845306fd173e0b685cf01191ee611483308f6f0a2415b47b388ae0bd23d7c22313fd1eae1d384e88f5322a40dc45eb82da17aa01dc03b04d11c1627887048eef173c0454749803a06144bc80b28d970f9c2f546a98852073a129c37314c100b6016825281770f2414540b58176000c05a455b87261dda1f5c12d0ab5084e243821285570fac15545ef890a17ba06fc46301bd107e11389f685670acc20f46138d52184c37946c38bfe1d2433742f98d8e1b2c17c86c285f717fc34482fb0d091e8601c841e8b1f098c2c7433386660cdc375479f871e007c4e684408ad315a411a47938bfe0bfc34246598cb219922f5c5eb0ad315a43c945838cc6186c10c86568a57160c295447f861e0e4c010847e8f2f02544d640a183c202840ed477787160e1447d4709870e0e341c98958887f106421f455b80521df2219c1030ab502b621980ac8ddf076425981de8c9f193c2fc46058c9e1bbc3024213844a084a0b5c16b03f208d2382c3ab080d1836308860d0eee1b2a373c7050bf50c4e1898a0a846b13e411a40a18142032a32cc6590c39184e37382fb0c25196610c86588d531aa4384479389f210123c8c3c5055e0a2a2d3c893129a169c15382a312a11e3e0a483668a47148c1b040ad815a0b7a3c5c0b103bd1cfe019873e8f0b008c02447839266220c15289248efb028c065449b87a6126a3bcc0db14211dde18086c28c23184417f83090dcd1846308861284cf0e94133477580a601440af4773846207621e3c3c7034d1dbe02e815e8edb05cc0628137008600fc4f247698026032a3afc3c7034918fe01b80e0842b01d431f41ef842a07ba349c6930d1108560a8821487bb0ef41ee43f9877a0f7a1d6c3f9075918264a08609127519460f986508eb7111450c47578d1a17fc184866e8ea7134426f844508e11d1e32f81f30c91193e0fb864e8d271d1c2ff42fd85fa1a7c17b869285fb0c0c17e86908e930c14344458d866e0d8206ec0dd05e903c617a874905dd01ee078858d00f517be1a085ee8e9b019c30c474b80f619c23a4c0d905bd1d1e183868c8e8724bc442887d052e21fa2f9c63b03f217ca39fc3a304c1037e06f81f08e6b1eac2a0418f8746063a392c96511560a644ac471b840e08c2308c2fd0c211c3e479887b053223e2189c31314091c2630182f90c010aa614f82a88bcf002c2f347058cea07e432f46ff8d1a07e433146ef83ea17d2374c4d109be113423846c9826201ba353c88b052e222233dc67b11de0a7c43a467b854a0a5c43b46098532223a2f8c05500d9179e007804881e700e413540af81e602ba0a6c0710299176e0b685e686230e141884551873e1542189c307140d01ee03d89dc81e303c418940db81b607c22eac21d1429172e11489fc8b6305942f843a18a060e822d4c3150521163e23185a88aff004c006812900d5146e07c8324899705440a48134883f0e94135441b8076057a0a6c14d0e3910061e6806106820a421d6c3f506fd0e5e0be89e2863b017c18e829086d301540d4434f89a2136425b434989fa11ba198c17504950cbe20c81c6862309cc4e742e185ca1b0a16ac001049d0a4e2bf8546831309f40cb415d803a06120a7c095147904be1cf815d0f6e1ea40a7871b031204bc387802908da1384269847706d20db41ac835b14a21cfc364874905c2) (ReplayFast.packedGroup 6 0x12ea219c1cb0865188600d878885df006400e886e81b30bd417780d903f5086e3108633043618923b7c395094e0e4c1ef418b86fa062a1fac14902650ca61fa83288d5700845094375862a0dd4148801306ee0b7a16dc04500820052055c0ab05b511be237815e815302a40af40bf817e03b2348c3ed0edd192633a865f03ea1922301c6030d3e07e433241af835e0a0a30cc5ef0d2d0c1627f84bc85ff1aac1828603060a0bfc348460189b212f2064c0c10192005210fc677043e1862182c6ab05ee0c1430040c7818e02fc00a46ab8d5617ea3bac9e50ee9155633783038d1a0c0c34441218aaa04820a6c14d01711bce1ca845088df03f4379445188de11423c4c01f10d51dd607f823086f70dcc1bd8450879725b400a809d01d906961e581a48d4f1dd4353477f834612b40b24775853e24da3adc3d707b201cc3ad40e188ae0382173c2e705051dbe1e7837e88e7137c26884728ec7135c1e7845c895b003c25642dd88560b723adc45d0505048609085a6835f06bc22f837e8d971b2c4488275112d1b2e13b86ca8e9f1d3c476827511e11d3e13b827111e91d2605382dc88c3119c441426b874a09aa22ec46108ba0dfa104c241033608244b6815e87930f24141473987860dfa256c01301c10bb625184ad050500f601e82ec8e6705cc09947298e5224e413a89348e5309c413b893c846711a41c18232899b0e4c20183e288e3135c26684708e4304a408f815e8b830e542e0471d873e241238dc4a708dd1c3e4f2815e8e1725b44c547098e36077a381c0fd06491a563e3830a80bf168c185405b80be016c1af45b58d2a19dc17b86a085f30bf417c40ff81fe03ee07d801485db0bb44f5406b805203a407584d30b6a01ac08b83588de7017c14846d9847e034c0af448d891a02b22e9c0bf018e0202194c28709160ca415b45b589a600a44ca806a89ef05ec20e4221844226aa274c0810371139606f89c280bb01740af44e188ae11da20dc38d03050006000841a874b00041d24411800210421c9c0010725100e000840282cb00040b2418d80020632269c0010ee910ae000842a88df00043e0443d80021f121afc00113010d760008a0084ab000412a40a78002029a1adc00113d90d6600085b4813b000404e4283800213a20afc00102bd091e0b984cb01d9062625a83e080030a0c000824704ee06243c4847f00010a0e1ac835d0506184c141800104e20d641ae870a825f0314076400180020d641af87088003000440e84e506b6134c1ac84e106be091c237838308ce1c0c21e86f30db2174c28a812f00ee13da1d1c3a30a7d0006000835906ba091c38182830c261c2e02382f88507134c2708476839310840e4400186b60a0c000470384de09dc381452981ce26b2097c12f0a511c0e13a835d06be170c3fd42e585ca11e221fc22b03810e461c8843e89b70df41bb83de86b720ac1ac835b06be136c1458703082620fc387870984fe0b0a381c70306be0d64161470388260a6c14a827f102d136e20984da8e03002451144e5882e106440387010fb1136e27284db0e060f3c384870b0e1e20fc14a88168e1f0a8414d88008e1700ac2f847098e121ce414e883e8e130a9c14d87288e070d6c1af899d0e161c0c40b82a70e411c0e15082a30e71104620887e6888b1134222837e886313ac1e984308d9709c444e441b807a106a041c083002913de0b784f68d4705a42f4c5e90e090e961d287aa8cf7115c2ac465389d62752102c01912f9035e1c3815c812f035c04b41c584f20712101c4530eb5079e28089d8832b080c102819503cd193e0bc851c8c8f03543d945cf80ee173a11ac16d046918e60ac81b88c6f05b4365462d890a12ea30fc3f70371185627a85ce8c0b0ef44b5452388aa0ea20b3c167066e019c29145f5871e093a2e0c4af07c515ae15585e50ad516de26c84ba8abf11640f8455b925a220229cc4d70975143628687b882270874089453182a203b228dc27108fd144622c81ec85af0d541a982d68303072c0f681eb09ae0602271c4590ab113564c9824e8983135c25c449781aa0bc209bc151029204da23ec50b0675112604284c0888719ec387443986061ada216c39507bd107606a80ec880712ac25084e8877f113423a43bd874e118c52043b194b2216a196c32d066e18b21cdc3a708ae29021c9c3bd077e13a21b6c44d07350cbe21382de8637137c268847686331c242ad88f3070223c2160c44308920dfa12fc5090255095e471846711cd092e257851a84870f0c1b4423b892e26a420142338832097a10cc39f14d5069e03083cd034d080602d82b1051902ee18d80ba838b071415682570012002c515826a83f7109c0fbc31505bd06c6284824a80f301e451741af86ba277a0c6c42d039d062e1bb83da811f009418c4089811204fc047418182a208420b2c1a300b21dba0a2c44b08e904ae22c847682230e1c0c141098486193a072c393070e249205bca090d45025e0e681ea80f3153c2a089d0806302dc3bf87030e8a08cc11f82410476062c3ea818d0c6e191c018871d017228b405887c903fe08040d787f103ae04ac40c8615072210640b281830222150429885570a32025c0e340318efe00640c085410a9600c4002818d0e8a06441cf880c806315042ab877f0032299411d823f031a191c12086370316)) (q (ReplayFast.packedGroup 6 0x280c4784317868202b205ac0b511420f44501848a816b280c4a782a112c2117c4a786ad1192038c47b80b500dd0b9e30c87a7065e29a418b863902960d9416582c307e20b9c15b463981aa134c034461986c612a41a640b5820e02d2300c40d0595117e501894f0542258447b883708fe09bc26b43bd810a0ef2035c4c100d50956260825481e709f407940af819e02ba176c4df05d90bd622f82f48b53093430043f780fe1eda03ec3f700f9090612085a88a6f130429b461589fe1c6a2dbc4590ef115fe113853a8a671e5429943cf83c20df606389f0863726cc18d83ce85bf291418a837d04020b7c2bf80a681e70ab4079458f80ae008c16984d712da1c82281c2ad1335139e31c874c89af1e143da8035006e1c82133c13b0c3500ee21d803b04cd130625b84bb808e289c51282bf0d2512de4c6806f018a179a256c3430c31128e0b980c513661ebc40880f680b3016404340fd81fa0b7a054ca4700c202a20f7c41f0336072c26f84d903dd0916122845c88e30dfc1fd807c88df12b402e42f785ee19ba21fc14b02b203b220fc0130016066c27441119406245448b81110a86145420f89008223044448b441f8aa22442088c11111b50d26121806f083e0f82187c459069102d61878979016902f63f58612815f02f40574403899e13021dec26708910dde23884b6864f137c27385b70ede13920b5c3e702d508b61a084850a0608b425d42ed82b2135a113c41307c20c9c17682270a020d9c0bd839508ea1d5a193c41305da1acc0e08a27044e0e541bb818906ca0f84162858f03b6078425083fd08060b140428327004a00e41de85a885db104c11382ca85d70094076422785d60ae4319839508ea104c05086b3044e0f44112861485d70e5423a822708260bb412081570a660b1c050842b064e011c020804505d609240bf43278892137421d425784ae11b423588fc85db104c1f0839508ea104c21f80a085d7128c1bb80fd0e060c9c15882af08de1d2417582ec844f104c11385cb07c1089e0ab839508ea104c1a182cb0142089c163842b0d4f11040e042f185e2184a310c4af0de510ae13e82ca877f10ac1df87be81c310f40704569837619022b1c26f0eae1b0c0cf8792885b173403a8a3685530d9c28582c482d701dc0b481f902d6022e2b485670a4a158c154808a84170f0421640c1841603020ccc3b903311806177862089cb134430041fb814e07ea19dc33f06751236272848c810f00d404342f584ca0bd2342c3430c65193603786398d6a0b2a304c59305a112e64ca80ec85ef1a1417b8688817f033c05f4497890e140425c40ab943e02ac24b426d874a09b20efc9c303bd04f61cc813c8917193414f894e84cf06e421d8266886f1a9c3044321870610da0d4ca1b115206a424583208c1705a40b6816f0c1518de15c86148c670afc1f045d387fa0b1a299c4b50141136e1a8835506ae1b72262c14b02b2174c076442b8a0e11da1c3c3870f4a0eca11fc7690f52032a090c23f02410f1e13e8632833f141c270407d80fa067a0cac4c50329084e0b18532824313fc3ad411d823a0482107c0df0c2506de31c81f0818306dc14140a1808e02844d580a107c206ec0f080c10ed227e410982c709b610ac3d940c187c2172c050c0c101420782060c3e10686078406080a1804a0282060c2c703c2030410782db038211241fe8061078d18b653a806f13c2073a30ac6790cc61a2c2c186368b1f140419e862c841f083c309442b8b1e184a092c1ed03d6133c3c740a582f6029208cc12502320d62159c03904fa0aca202c0750c290f762788404866710ac1994253823600420c5c18b04a60e5436683dd056d1f660a9814b02651f060198196810701fc04145b789a216da2ecc0a5031914e626785388a5714ac2ec4127863a1f0208dc1270236057a199c9bd062e0b9c199410b8216229a199c42b136d0cb619683328fab019c044448d891a28ca237c3c1056211ba326c299054a259230ec0670c390b76235846d115907d6332869f03ea193211ec45d12d5040e11e82dd02051f26325868d03ea198a02ec05900b914de26985368f8f18e42af446181be1832226c475089a11823e0c2b102bd194630386510cd51c761ce871c842b177410a808c8e8f1d1c2fd446188aa118238dc71b093a0e944e446ff8f821bfc15182a512611bfe44282a11101185e033861688af1bfc2ff42ff8ab2115c17f47c592460a6c48f47c1924e248c153887c8f67076c52e81e08f53021c04e4795895e0f823b1c4950d1d1ace35989aa8d7301bc35ac34307c11ace1cb841303111a46364839689af00f415b446189ae114c348419f833e06e2220c3fd089202143d4443b87fa0f1e04281b8842714740a3821280230024008405f8ae2119c02f426388820dac21d421188c2221a107c263058d06de0db83c681f7083c108819b01f5086e359821b14721ae2247c48f04d91ace359821a86670ccc31743018d6a1adc18085fe8b5302944dd448f891e0e921fac15107e9156e26f876281530054052c0a5015104ae283812a878b24b42ad8795052a21fa145c3c5051507de2d4837d03ed0a461e282908793149c50743c5878a0f223d5c2a50fd91e56496887c8f131e24492827112551e2613a827712390bbe01082ee843f087c32f4633855a28ac079462589fa) (ReplayFast.packedGroup 6 0x1cb2116c71f053a2022106c07b0186255c1118227030e0834121822d0e3e098413a880e84c309843e583bb0b0a15e4276880e84c30f0c3a6814307c508b61218227071e0a641388261077608b4389426186ae0d542c285770af215b416a825c84871fe414c8722841b09841138259044608344ab80c300f6098c1998243100a1f3c2cb8587077608b43e5424384c2089c12c807b0186255c106822304c60ccc1ba83a705321cac3e782430b2e12442c38a5b07761ce438942638ea20a643834261881e12ac1f0425988120fe2121c07b0186105c3e785930ba20c84398422392ae061c061807b0e4e1ffc00d805f107108364ab8187018601ec1068223002e090c3ff805f86aa0d4402f424380f6030c0c3895704460a6412c854504850966111820d009a0d5c1a985c504b21624142836f0a79096614c8549048708143c0422d882614ea111c20d0e3e007c1c182230ae22922111c4130b8a0f84248846704c5083639888390532203a103c35706a60d4433e82bd0d2d07764c984ec80bf09dc02f85f482870d4c1a884ac8187104c061806507a201bc1f084c906a605040a184c306a20d0c2f785e10df9030e20980c313361eec1f0806f045a10ec0e041c584e613b2061c9fb037a0714121806f0c9a0d241f080c3040e083412c41c58d7206f44fd418588261932097c2c301760d8c135411b882615fa03dc07b02361cf203dc07b10ce04bc0c2803903ba104c215411b80f6219c0e2811b108107763c2800900dd07163d1818500f6219c1f7881b0a06218c39e86e30a8e15cc52541858f46218c417807b10ce0fbc40d815184e613b4289856d0d5504be03d8867025e061c420412f90c604bc39e826f04fa204441787d309da16f41dd412f80f6219c08dc29907de206a06ac35706a20afc15d867e81870d4c1a8869680f71e8c03d873d01860a9440d40c380f61cf400c838d10c6030c42081c5105e1f0c1ce835706aa00cc0c2829304c1030e03d829f0e7901ee03d8a03103501ee14b827b108100f622e8358807705b43bb4009808e05cc0048159025d002601d82eb004e05cc00480c301da034c01e85c300f604c401184510be226ac162840d082619bc3c487c908ea148c068c31b088901ee01e82c5007600f419f832b037a034432086870cae01ec33c40d180760024061817301da05441118732807b010c01d800902e6030c07680cf002a0af406983630f7200f40e083fd0372066c0c6403d80760d8c3dc8009057a05cc06180ed05d60cfc1a181d9007a088c353403d807a0e94520847704460dec0ee40098012003c068811b0e1500ee01f8173055212341b384d108fa0e5c06a80c301da091c06780230f9a005415b80550075030e06180e9034912360b98159006a01fc25c4485808600fc0d242b5856a00e40d242eb818a13da06ac0d502e60bac0d241f38c9607cc2ff428b85061214145411589d604521d4c0df021100c627783a9006100ee01d81c0891706dc0e0446f82c6186a059c9bf0bcd00c601880b2829f00c40a742df80620b7a1adc03106b5117e018846e88a300c42c7441b8062135a02dc03100b50466018811880bb00c402e441180621882060c031018109b6018826c83f700c40fd43f380621bca1f3c0310efd08fe018823e84a700c4129433380620cca08dc03102350f2e01885d8824f00c409343b3806218521d8c0310e410e96018848e852300c4148428b80620a2a0d7c031035d0e4e018845086ff00c41e5426b806209aa1bac03109990006018800086bf00c41d24359806210420c6c03103190cbe01884d2862f00c42cc42e780620d7a053c031014d0b960188358813b00c404e428380620a0a0afc03102bd09661a08625014108d601881170192048c00041ff82d20232045c16d07ce01dc045823483ef00c402e83ca834b00c40b9870e833300c402183ca805700ac03641938326280c4614193916611fc13b88c4830f089c0aa414d88260f84037864d10220d0c4f0827d058e172c353411f844e0f7a087c0670c35029601880a514e103fe01f804301fd02e61a585a681330fcc2e94031806212ec0134071807e010c00a403180e200c405c84c10e5d00c63d8803100ca0ec4038c071032601c401887b10f5501c63d8807100621d140878199130501c63a2839f006201c40a68099017200840c384c10a821cec38a854b03ca047a0ccc5430a2a15420c9c0b909821c5a0a6c14d098202e20b2c3c10495043e152879a821b06e421d87a08217042c087810d1119042e085894482ab0f04297414f834e05940d2875f05da0a0a08fc155000a064205ac39d04ea0eca059c37f00e60e4c25e404f86ea0964005800d03ed007605a8297053e00745018896803b008c05a8297065e280c18b895b0062117c1c683b70be2243402786c91272053c083812d023e04a44638359003a064c0ff81851226038c2a085470852153c2968199016607f404881cf002a014436c414f871a17c4486804f006207fc03588c7124a00740c285470a5a053c4a9804705cd07fe36489390be2243401884d704de09f4484894b083615042a7851303320b940ff8953091a244a18bc0b5052e280c22f832f0916231c2d784170832254c489806f02620c5c3b189388b5f007403781310b5e24e2245c6ad08bf02d414b829b14062552197c0b5052e)))) (q (q (q (ReplayFast.packedGroup 6 0x82c08e412f80f601341ab812f10a609dc0ee8825055a1af2097c04d054602d2061c0c300ce02d2061c0c306a218ba061c0c3023a0364061813b00420e5425883e3078204d2061c02101861fbc3f08795095e0e5420783f10cf60e4a061c7ef0186013405a835105320a9441e82ad105a09c436340c386a60d4437587ef057604bc1a087ef057609bc1958351055a1a7406c804d004210d426484c709860d443b5882d01861bc411d86f482b725cc1214135809a02d414c82a3106504be02680b500420a6415282a3107a1e5441940d981b201ee02680b505320a94151883d00f620ca06cc0d9023a00841e08135072a04bc21389b70b660c7c0d783ed07f104be01083c1025e04d61ca84a7081e0f6a097c02101b204d4157812f0fc20f041ca815b093a06ba0adc1ab004104d61e083950a560f8a097c021057a082a06cc02102ea036415e813502ca04ba09ac0b5054a0132097c175055a01343ce851b105903661aa83510dca05d415682af0042056c097804d016a03643fb84cf08220a9409a417586ae19e209ac0b5009a006c42687df10ba090c2f1822c825f0754010411d809a02d415282a310ad035601c89f0809b0354026826f04c50356407804d04ea1fe4159826f0042035408e83b3081e04ba06ac0d5101209cc05a411d809a09d43fc80d5023a02d2097c3f3073611da08ec80904de081416240d58042035440a84af07c20354209881481ab02d43c0804d01aa27442a0851304de03e43fc82230f5903e61568039025d035614f87fe809b008402f818b01aa0aec0268795102a02d40c5810f01f2035415d804d06a60d4437586f106822682026c05f023a062c06a80b5009a043c01088090996177c17a8423053a1ffc366827281ab03e40c580d5058d03e605a804d00be062c087835706a60ae415f83430c66205407c86df07a61b8208ec18b016a0d541a8811d026a019c31a413586ae0d5415c80670c5504760c5805f06ae0d4c1aa811d026a0ae419f86da826b0d4c1aa83510dee136c1a082bb0df60f843fa86f8823b062c02f804d101205d409d82bf05720d0c0bb83e1023a04d20c5c04d016a0d4c1aa835103161b3c36880670c5203e619f80f902ee04d20c5c18b0e9a02d20c5c35103161b1c1a9833f0d89062e02f80b506ae0d44404818b04d60814360426b80be202402680b506ae0d4c0bb813501f21afc102c2ad053a1ffa0c5c05f1012013405a802106ae0d4c102834302ee04d40a980f90d7e0af40c58272840b017c3fc804d099602d4010835706a60d4436986c1084a03e41358395040909ae17a848882eb0cac09d8217016a13241a9835506a21bdc26d80f9054e0aec09a86f902ea17ac35d426394520082026c0b504c60a14010804d027a0d5c1a9835104d6205433886730cda0cf415e8370850b098c01080b5009a04f4404826b04e70a9c40a426b86ae0d44339866d057a139a131c0b504fa013209ec27902790136010804d04c325c43fc404d84c20134102c20510290136130880f09da00841ca804d02aa1ffa026c0210af6161c1ab8353009a0a1414e83b50b822022102c80f09da16042a48381040909864b88020816b008405a870704c225c438f42618e1a11fc13b87308487108404d82d6845b09dc451420d84ee0e143ed845a816b02d4396835700be1c7c398827701861c8c13e86bd052a0ab439340b580be1c7c05a87230e62077613980c383ba0c4205ac71f05660d5c1a8807b0e6e0a5c39380f3055a0e9c36b80ad81760d8c141407b804212bc0ab405f947e0082027c27f00590086501805f009e030c010871f102a202414d827b0ffd008605680210186017c42b829704f620ca010c0c300f60a843ce8021016902b602f804f01861cdc150872c80bf017c03780ac8263015c02a822c80bf01ec061805f102a02b409887f3092a08341a1868e841b0d4c1a8869706821a8202fc0ad00be09bc08f82771072030c14b885c823f106c169845100120ac4161405f815a1ab402f80c30ed6047c14b8758823f01ec0568057078e1d54106876680bf01ec05680c3003e1f4402f885d10920a5c16f8838815b013c38f804f0e1a013c03d802100be1cc2027c11f054a013c12187ff023e01ec3c082a710120984402831504c602b43eb426380f61e0408f82430ffe098440282a7101227442a285c5062a0d4c1c883d30dda0c5410342618f9e124c2ce4243853e047a111c35706aa1cfa106c35506a209d4121411f8186047c40a804f809e009a08fc0c300f6006c05ac05f10b9013e08f826f018601ec027881504f220b442e84ed0706119c28985bb0169013e08f804f04fe203a102c98f0f01013e027827900f6047c233826f06ae0d4c1aa83510616167c2c9829f0f9e1ffc40282ad054e202418a867c809f01ec08f846704de0d541a882050ff20c2c2cf8593053e1f3c40f8823009e0a9c412420588ce0e2413784ed073a16fa08fc0c3023e0a9442e411f80f6006c02f40c380f6030c106811f082609bc38c835506a2089c2bf83df0e2611ac1e0830b0e4e167c2bb83ba823f083410283c101aa047a102c07b07de088c106826f0532006c2fa85750a9208143c6424388ce1a54276422d8f960eec3ff4223841a01ec1ab880f08ce088c15c84750d01088e1a884750d3d08361118957018608341168299052a) (ReplayFast.packedGroup 6 0x33e38481e0817729a40ef406382f202ec1cb850f037e06ec1108047058a030c172843f0332002407680cf029e018c14482af031a1bbc1a540a782be029c07e413b940623fc4ae847f04ee259a09cc249038104de34583d30d1d04560b18067022904d60628246814311d4050413388aa11da098c011047d038607082828253072c0f5411982320042091c3350935048611589aa823f040c1a5411587a6045201ec385007902c6303867706121a92002c0e90009005e08f85a90162005a08fc5a904fe005e1778875002e22d206dc413058a037416340d989ea13c4333407b807e0dfa01ec277043227bc1164037806e012425a84af08260b2c4d58475021100de250803707b20f5c01e403780f612d425780d90142179c1e7803703c1036625584a1095e11cc21e407b81b6036403d811f096a193c29d81c108760b1203dc11f096a193c25783d9007e25ac26f89c701a60f3c0f081cd01d6017403d411f81b612d4257830f01420366205812080930364024866e81b3104c06c411d82de058c313404984de04741a18957082609bc326810f00910476209826f059502b615c80ac822f149c0ff40f58be61912079c0610352137206ec227082615fc31982590a02037425a839706ce07040a581b881bb18cc20986850afe0f4406c850106ce051c4da89ab0c6d036606c879508e9036629983e081af01d404685e5143900860108a031175008601080d911810086152886d00420a5c45e80d7023d00ae13e80f8804322fc010886d14060a8c45d4021805622ec45f80dd08260f8403780650041037615088c0805700ac45e88bf12ea0a6c46040d987de036445d40db86e60de411e40d9844e05340aa886d053222f206bc27f117609bc23f88b081a31a042fe81f90cc102f60b681690bf100360a2822f068602f42e580d101ae070420980d9085e00340f640d781b2036c0de832701ad036627780650a71035e0f881b70292056409c8255026d02f606883410179035624f84a9050503462e581088187051c29840bb82f227a201bc035006e094a05ac4130ab21154408847504f60342058ca2908e902ae1cd8558809321f413b88828017002c007805b0091028e07581f680f7070402184e880d3137c4b5400d889e112c00681d507ea1f641a184850d2500360068069060a01ec53a848080f701a40ea813709de07c2034c429001a0fb427f849f02520a0c03481e9039a0ec4197803500460052034c8110c59003600684a900d1003600681d502750036006881113c10036277842903aa04dc03d85f1001a07c40e7407b89ca13bc21485cb091618b2034c065133201a42258343093e0a0c2e581c1014601ec0b98692814710a424f806514ea1c0405180231375028e12281e900fa0ec40da8085051a156a03dc1d50266258c07a82db113d01a621484d107da0fec19881c080cb12bc258844b06861db43494001800208da02fc0010a31014e27082fa809b111c22783ac804308bc0f0401b89fa0dda002c03713e1000e06981a480030084002801b016a038c3cc80010006007c1aa835104ee16841164029816a09f401180288043006c002802100ae0f1a010c0050036000c13e80b501c601ec13b8839052e061442e401b8036008400182771051008600d800100061e1c03d80e70fd1000e00d80050042000c4b487f8805325b40348009056a0b0a001c003000a02d4011800101621e0440780d70a8215dc098870b00d1000e00280290041000600d80050042000c00087510eaa00a61cc827912ed00060028001024601ba000c00300be001402680530052045c00089948053000c02680050052014c4b6853680a70014010805100a60c5c0ea85a512d204c4402815b0fad0136002806500420d4c0a080a300ae014c02a8769025a0134191897102621ffc3e585890aa6081c0a1869b0d32194c2c840a380be0084051813d00420014014877d100a07543eb87e501361084121859d0aba071c0f287ac8147017c11a800480bf006c1308020809b008421389b70036001419782e904c1000e0028003009a00a402f80bb0186001401480210176109c4db80a3002a03541ad80390155035601480bb07d61df41b38235099e0372061c0050042109c4db801b00a2015c029832f062e0ba41f58825052a207a05dc17b02ee1df202fc3510d1101363b38277000a006c3aa80b501c601ec3a04003803600141a9835506a201343ae8755016a038c3b3827700be0c3400186090b3d02d613e80390f090136026801b105209f425b800480f70d541a885a10d55017e1aa8351061a0d4c1aa859f0b46164c2b882cf06d6093a026c00514a601ac00d878704fa035200dc07b009a01ec3cc805f003501ee00d81c50afa168c138807b06aa0d443bd846d061501ee0a8801a80bf144c2b68770809b088c3de401b80be203c13a84ed000a15ec2c381311319001603d80bb026a02d4026801b06ae0d4c1aa827101860b44167800506d6135412e40c3809a02ec09a8271016a006c1ab83550b2a145c2bc85710b36096a03dc0bb026a008403d811d01860d9409780d9009a1d740ee88488177030c03d82ad023a02ec1b1835f01e504d6010807b023a030c1b2812f01b202d4026801b0eaa208c1068828825f0c5410081fa823b02d402680d9023a0a8c3b0411d825e01ec0618021057e)) (q (ReplayFast.packedGroup 6 0x24c00a890b000f012c1538006802b09ec43e8019034e018448181ad0e6a063c017891d002a09f41568a71037a019203cc55704f621f404781ad034e242c1dc80791232075c09e8928811f00644d3890b1152018448181fd0e6a026c017808f1241029e02480a7124d03ae501890f11ba039448f80e910fa20444858183140621f42a0806f1406021c2a785910daa06b448c8229038103a65018049125d029e4e888dc800f248c015891d000e00cc481409f873e240a041c7c5124d01ae03582c4809305340ab804902d101ae00b82c2805b0c74093828f02bd002e0bd8025002e002c17380bf01060b12005c03f0016005c16280e9004a05ec07581c08017002c4df8153001201ec08083a10695002e04f815309a2045c01682b7001601c2016c025007205ec0748117055a0d8c28084cf02a601ac01685a70e22296c52080a705e5045e00b82c48037112c00d40898d1617b42b38525021e0222085c1bf022d0256023809481b30ffc06c410388260c12006c00d11b103d60b6811c81bb045c33140d781ba02d2062c11913e1030e00889f081730b7410840b588260b2c20983e1028a011c349408b940623a2018c4e5006100a6309860d00520ae405a83010d16022c357860e816b02d4309860d01ba18444d5850f0d22056c3dc810f08fe21f205ac27f0c1902860128130807b007c01e406584d213dc164405781aa0a2c2d340298c260afc306401d923601b40c98a0312720194152888d003a015c15089450716039c16f894300521ca43cb4065940624e403689470826019444680a1053224fc1e0824b03c1028603681930216099a036c06d00de0282036c025014204b403689448143280c49c888d01420a8c4a2406d940624e41518295111a01b449f40a18d5a23ac44680a10eca24e423f829904de24fc07c8728814322344a382a5140624e2032c9470826028403289488143104c21a80a1030901fe002807e815706f4237861b015602d4334864509f601d40b340b5866e13cc059c3610b560f943ea40ab83ea199432184050d3d025605580170aa9021e00b80870a1a025405180470aa9028e00b869f0cca13d402c86030576066204ac087002e155415d8047010e005c10780870a1a042404a80a3015f05bc0b885dc8147062c2fc40958d020c1c2fe4087802e141404384e1008e0bea043c01700b203140b9841d05ed016600b8059062501fe01280a280b7280c02d8059002e141430082c30ab211d422c839b00fe10fc15b8095094605cc1e5812f015e051400b834507ee01c203fc4750cf603142d2808680b7016400b8601058615641cd80b3007e016c15b807f018d02ce2ac839b002e141430082c300b210fc15b80c3016a04d44d9813308ea19ec05980b9050e111205cc55908ea108c33d82d881670c94196810f0d962294170889a812b0d1c18a80878a0a04cc23a834706520b041a6405985fe005e5018059017206f400b82bf01fa069415e81bf012901660de801701660afc07e81a5057a06fc28584e308ee19ec1cd808703520afc2858477057a06f400b80b309c619ec0438453026611d420681bf00b102e60de801701660afc07e840d034a0af40df850b031a138c23b867b08ea04cc229808701720166021817b02a2016401f807b03ee004c07480d7039e05143b940d780260684160811e8173063420985e714e2068c22581030171021e00481770bce0f9c538863f010e0d72059c1a5057e06fc285841301ae02cc0c640d7837e0af415f81a501fa104c28580950167113423b40958826061c23682750c8a1a042b58668802f0afc07e8413063206f415e850b07fe0a042a680b301ea119423a81ab0016179c00b817b00120544097846f01ae1b2c3a7898f0a82150c28a81af0312252c4848953121a025446341af882609dc13882a512bd035e33680d70c7906ae271850b057e02cc15e80fd034a06fc043828d00f60cec0d4c747021e1b2a07ac50b057e02cc15e828101fa06f40d281bf031a1b2c0d48087051a0cec237807b01ea035c068407b808605ec03d41a98bce002408741a5857e0af40df850b037a03f40d48789034a02ce07c80b3078d06a620987430502197c336863d02da035a0d2c4130e85066633285cf0cfd06360c6819905f106360c681bd0c79063620982bd0dce197c336867509ea197c004818d0e9a279c2ed851f042e087c2c581e70e95066606f8648831b058c0b6862283130ebc088c39d073e241a006c00d11ad025604a87c0801b06340c48871082623441f083ef00ca01bc24888d302220034234879f115d062620983ef11a60a8c46a87950312076a0c6c27707de234a0c5c3070cd1030622f80c081b313e406c8668830f0074392400d818a003204dc09b039105e61b883ab016d05d61b282ca82d31bfc0c383c481d702140fb843a80b703ac012805b05620dfa0b2c3cd0c3d056e46e88e5054a21ca0acc9ab0c25054628589be829f0fa42788406824709bc23f4117822e048c029414b87921772029c50900a5045e090868f0d16048c2ff81bb0c8201d408b84308247052c09180090c35048e34581b1042e053c25185cb0d1e195c344847b02de048a0a7c61b0297052c1d0868e82971a2c0dd89f50c81050e37483fa80cb01941f04141807209b209ec4190a7d0196032806e81fb01bc38080090f09) (ReplayFast.packedGroup 6 0x30c0bb835d006601aa00ac01500a61a4a00ac0230082009c015827d002a02640428033083e0b6c064817f0139009e01d827f004d00ee0138047004e17fc00f826f04fa11fc026846d0075017e019819d0875013607388c6804f009c026405d821204a4019404d8046017402680fd00c50136011805d02f60024008802b008601ac042843b019e003c0ec8429014a013202ec0230022015c02e89ab037608a432080490c3627d4058405d8046015c008815701fa0174084800314a61e0a02ec46100af29c407e801102ae042c283819f06da00ac05d812b00ae05dc07b801900d610ec019839b0181015e085802b01fa00440ab806b00ae10ec07985a680af01ac0cf850700220d2c4d9847702820ca43df404b82c6012a026c1d9007e010c0158071009a00644dd84d9083d013601580d300d20174274404b809219bc2f4868c807704441c3400180ea0fa411c84eb043a023428f852109061584000805f0bae06cc0668499032900de02385fe806311ec03b84351361002e0058022800f07cc003402980120044110865b00921a9408a861a803300640f0401b809219ac352816b0d05006635481d8802f1d4c0a14011805201340148343018600a400b801b06ca07541a180110d5a12cc4d58971093e006422580370572009404380a101f610dc0c3846d0d61005e5018029009a00ec018801b094a140400b8365067a0804014809d00960d0c3b48011051a041415c815f01c21d5a018c0370052006c19e8501068600c4201800b0ed20a4201dc029068600ec3b4804d808e002a01dc121006e00a400d87dd0076051422b8742809700dc1128496807700fc06340378052006c06b800b006d00a601481e1003600a40908343042e1b240878145017218c403086b68053280c02580470076112c09080290212006c09086ef03960d0c00d84af003212cc0378583086d00ee090801b067a0d0c27b803b0fd6112c084403b803212bc01d404b8036006422584af02420d941a1806b009a035417680ed0c1a118c3e4803b80de1d0a018c01b0032005c20180ac803714044df8031028a1834018806b003600ec25f844f0a0212f4039844709de079c13280f0806300c400d803b097e140427784e506860ae403780568063006c01d84bf089e14042238a2904f200c201dc1451382035c3ab401b8036051411381550a020d9c03c80d702360e5c0258251068601bc06d83bd075205a200dc501137e280c044834304560894037801b0212023c4e2834f0b4e22a401d408f83a60492044c34300de280c0b440218042095c23a868c8043007c137802104fe11ac236847f12b5008613f802104de022423f88c6811309bc52988b9073e0e1a010c01f01ce11d4166401f8112000c0438021003e035c13788e50716093c2b6856f0a26145402388cb11c60e7c44c846504fa237c23c82e30051021e001808701120a9443982a10d5a2382044c1230005021e00180d704de11fc4724083812614a203cc0b5096a270203bc5d50226070c3c54065835a00aa003c00701b90186003808880b7001c0ba4059800e05e2028c007026d012e00381388093001c345403b800e122a019c0070d4d00be00380b68057001c0e04023800e0b2a00cc4b3003226ac003801700320cf410084dd0372070200cc00700320b1c15882ad0596005c2598023038211040dc85b90802011c022804102fe02a2011c007096614740a484a90662193c16382ad08960d1c18a82f08033001c2598147058e0c741588165000e14740e04017800e0abc3c8833d058d005600382c6802725bc0f5400f841208c2003c1bf001e001c33782bf008e021c30d80130c1606f410a83e50b5615942d88015028a138c34186a10ca202ba00ac60b014613ec2c640138cc2199403b833902ce19ac27981450cd1001e00781bd037e001c1378017010e016404a80f50c360054330863b0026199200ac26f042a0f942b285b10606051432385b4802705bc2ee851f0b1609d4155400f837e0aec15e866f001e004c3358665028a10e2009c013010e186a009c163002613ec19b80b28027003c15e86a1057a051400984f50d3d004e0df8145057a041c30e81bd0026085c32c8643090e01d4081803b068e10cc0fa4013857a041c30e81bd0bb61902007c2bb0cde0af40df8015001e021c04a806f00261b2a007c2bb001d005615d80268027186c30e85ad0c2d003e2b1866e800f021c037800704de09fc087889708fe21e2003c0170cde06fc02d80870156037c17e4003940623740728049124e001c00a891f003221f40078021000605740d685410a9e1644408890a801f1ab40414003924a027c1db80e5004205742a0854f0a7e1054037808703822634011800f0026014402a890b135e07f40e780df0006097c1148158803303a400ac007140600544858049124e0ee413d887d11ba03944928169005624741ce8019131e240c2a080330746153c2a581970322105444a809103c60f5200aca0311ba09ec43e801901ca24940d38903035a0e7c39a80330029001e5018049124e2374075827b10fa27442a0854b000e242c0d38903035a063c00ac91d04fa03e40b4400791ba09ec43e8049124e243c00a8025004227442a380930032001a00ac27b10fa243c024892711ba039449280a70a82151c04f854b04f621f400c80790042))) (q (q (ReplayFast.packedGroup 4 0x3c0108018800b000c02380228007000c00280070022007c00d85fe800f00140098002800b01940018045003e035c0068475000a001c00f4005828a005c2db85110abe00e40c0805503aa0fd410d800a80071d5c2f38a7100ca000c012800506fa009c01180cb04a6285a001c6c30256001c001824d00ad002e0c9801d002a00f400540398f8e190200bc0170c81003e0078640806b04343204033883e1902017c4c50c8100b621d864080570904320402781021902010c19b0c81002e00588cc802b002c045400d801a11d40e9827f04de007c0eb8319002a0514028400d808e00ac13f800d0027007c1078108801b002c00f826f0022004c0e881d704ae00bc00588fb0276003411988ce8027002c022801f0042074c0848097002607b404081ef00fa137c0dc83691152110a00ac00b001a23cc04188b680170054023802700160056013804f002a009c012802d006606ec0be89ab04520ae40984033806617fc016801f002a004400dc2b90092034400d80d9017a0f4c0a54033805a035c020826f002a0044013802508ca11d41df810b06da26cc10181d703aa0de401580fb08e209f4064821b00da1c741c3402d802a009c4f884b7000a00e4019802d018a26aa016c02b00d6017402f844902d2016c016403393e200e401a80050216) (ReplayFast.packedGroup 3 0x240244001800615a402483e9000a26ac114861b072e042c0088001000e002c0a7805907b9002e02483e9085a04fc02540078006042c0144001800601241f489ab0452186c19582170442058c00580010e0a17342e385c90a6a15842eb8031000e17da000c163009217ec32a847b01de0002005c0030092042c004c1150cb5001e03a86a2800b008c01b80e30d26000c011803701c6014a001c003008e000c002817b017e00fc004801100ca00bc021807b000e002c173877501fe086c3378a030e51002e0bd80bf005e27a400581e103b20064214802b09b200ca005c00902f60044007802d00d5001e302803500fe)) (q (ReplayFast.packedGroup 1 0x26ac2b48229042e0884008861b0002197403a80ef00ce084a000c003000a26ac114861b0ad208840858001006e0584003804907d210b41e983dc800f) (ReplayFast.packedGroup 0 0xc00283970656)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15313 : (runProg 6 (evenMask 217) (s15313,get4 s15313 0) p15313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h42 h44 h68 h84 h86 h88 h90 h102 h104 h106
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u104 (R u88 (R u68 Z398 68) 88) 104)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u68 Z1002 68) 84) 88)
  have u82 := (R u88 (R u84 (R u68 Z1008 68) 84) 88)
  have u92 := (R u88 (R u84 (R u68 Z1013 68) 84) 88)
  have u116 := (R u88 (R u84 (R u68 Z1015 68) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4285 u22 22) u42 42) u86 86) u106 106)
  have u81 := (R (R (R (R Z4286 u22 22) u42 42) u86 86) u106 106)
  have u33 := (R (R (R (R Z4287 u22 22) u42 42) u86 86) u106 106)
  have u97 := (R (R (R (R Z4288 u22 22) u42 42) u86 86) u106 106)
  have u8 := (R (R (R (R (R Z4792 u22 22) u42 42) u72 72) u86 86) u106 106)
  have u38 := (R (R (R (R (R Z5383 u22 22) u42 42) u86 86) u102 102) u106 106)
  have good : Claims4 f s15313 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6540,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1464,Z2870,(R (R Z4946 u22 22) u86 86)⟩,⟨⟨(R u79 Z343 79),(R Z6978 u92 92),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1871,(R u127 Z3151 127),(R (R Z5395 u22 22) u86 86)⟩,⟨⟨(R u79 Z659 79),(R Z7331 u83 83),(R u79 Z659 79),(R u79 Z659 79)⟩,(R u44 Z2252 44),(R u127 Z3293 127),(R Z5887 u82 82)⟩,⟨(R (R (R (R Z885 u17 17) u20 20) u22 22) u26 26),(R u49 Z2542 49),Z3651,(R Z6195 u82 82)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6572,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u90 Z1527 90),(R u49 Z2932 49),(R (R Z5131 u42 42) u106 106)⟩,⟨⟨(R u65 Z440 65),(R Z7013 u116 116),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u38 Z1941 38),Z3211,(R (R Z5414 u22 22) u86 86)⟩,⟨⟨Z707,(R Z7646 u92 92),Z707,Z707⟩,Z2342,Z3393,Z6064⟩,⟨Z1069,(R u49 Z2609 49),Z3726,(R Z6230 u82 82)⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z6627,(R u84 (R u68 Z177 68) 84),(R u84 (R u68 Z177 68) 84)⟩,(R u127 (R u79 Z1599 79) 127),(R (R Z2991 u26 26) u42 42),(R (R (R (R Z5320 u22 22) u42 42) u86 86) u106 106)⟩,⟨⟨(R u90 Z491 90),(R Z7116 u92 92),(R u90 Z491 90),(R u90 Z491 90)⟩,(R u104 (R Z2077 u102 102) 104),Z3229,Z5764⟩,⟨⟨(R u15 Z730 15),Z7710,(R u15 Z730 15),(R u15 Z730 15)⟩,Z2384,Z3488,(R Z6103 u82 82)⟩,⟨(R u88 (R (R Z1232 u72 72) u86 86) 88),(R u113 Z2732 113),Z3800,(R Z6290 u83 83)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z6706 u116 116),(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1791 u33 33),(R u127 Z3062 127),(R (R Z5365 u22 22) u86 86)⟩,⟨⟨Z562,(R (R Z7234 u82 82) u92 92),Z562,Z562⟩,(R Z2135 u97 97),(R u127 Z3258 127),Z5831⟩,⟨⟨(R u15 Z759 15),(R Z7812 u116 116),(R u15 Z759 15),(R u15 Z759 15)⟩,(R Z2478 u40 40),Z3589,Z6155⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R Z2803 u86 86) u102 102),Z3868,Z6444⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6555,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1481,(R u104 Z2888 104),(R (R Z4984 u42 42) u106 106)⟩,⟨⟨(R (R (R u8 (R Z376 u4 4) 8) u24 24) u40 40),Z6982,(R (R (R u8 (R Z376 u4 4) 8) u24 24) u40 40),(R (R (R u8 (R Z376 u4 4) 8) u24 24) u40 40)⟩,Z1912,(R u127 Z3162 127),(R (R (R (R Z5399 u22 22) u42 42) u86 86) u106 106)⟩,⟨⟨Z682,(R (R Z7359 u83 83) u116 116),Z682,Z682⟩,(R u44 Z2262 44),(R u127 Z3297 127),Z6032⟩,⟨(R (R (R Z889 u17 17) u22 22) u26 26),(R u49 Z2546 49),Z3670,(R Z6200 u82 82)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6591 u116 116),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u90 Z1538 90),(R u113 Z2947 113),Z5151⟩,⟨⟨(R u65 Z449 65),Z7032,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z2001 u40 40),Z3215,(R (R Z5591 u42 42) u106 106)⟩,⟨⟨Z712,(R Z7651 u92 92),Z712,Z712⟩,Z2347,Z3412,Z6072⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z2645 u83 83) u116 116),Z3759,(R (R Z6248 u83 83) u92 92)⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),(R Z6663 u116 116),(R (R u68 Z189 68) u72 72),(R (R u68 Z189 68) u72 72)⟩,(R u88 Z1646 88),Z3002,(R (R Z5342 u22 22) u86 86)⟩,⟨⟨(R u90 Z502 90),(R Z7149 u116 116),(R u90 Z502 90),(R u90 Z502 90)⟩,(R u104 (R Z2081 u72 72) 104),(R u63 Z3244 63),(R (R Z5771 u42 42) u106 106)⟩,⟨⟨(R u79 Z743 79),(R Z7731 u116 116),(R u79 Z743 79),(R u79 Z743 79)⟩,(R Z2397 u106 106),Z3496,Z6110⟩,⟨(R (R Z1260 u17 17) u26 26),(R u113 Z2743 113),Z3827,Z6310⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u86 86),Z6712,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,(R Z1813 u97 97),Z3086,(R (R Z5371 u22 22) u86 86)⟩,⟨⟨(R u68 Z593 68),(R Z7238 u82 82),(R u68 Z593 68),(R u68 Z593 68)⟩,Z2230,(R u127 Z3263 127),(R (R Z5842 u42 42) u106 106)⟩,⟨(R u15 (R u8 Z763 8) 15),(R u49 Z2509 49),Z3619,(R Z6160 u116 116)⟩,⟨Z1383,(R u63 Z2815 63),Z3880,(R Z6459 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6560 u116 116),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1496,(R u88 Z2900 88),(R (R Z5036 u42 42) u106 106)⟩,⟨⟨Z406,Z6992,Z406,Z406⟩,(R (R Z1922 u97 97) u102 102),Z3177,(R (R Z5404 u22 22) u86 86)⟩,⟨⟨Z692,(R Z7577 u92 92),Z692,Z692⟩,Z2300,Z3317,Z6042⟩,⟨(R (R Z941 u17 17) u20 20),(R u49 Z2550 49),Z3686,(R Z6210 u82 82)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6608,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1550 u86 86),(R u113 Z2956 113),(R (R Z5176 u42 42) u106 106)⟩,⟨⟨Z459,(R (R Z7041 u82 82) u92 92),Z459,Z459⟩,(R u104 Z2007 104),Z3221,(R (R Z5691 u42 42) u106 106)⟩,⟨⟨Z717,(R Z7683 u92 92),Z717,Z717⟩,Z2352,Z3451,(R Z6091 u116 116)⟩,⟨Z1142,(R Z2670 u20 20),Z3765,(R Z6258 u83 83)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6670,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R (R Z1759 u97 97) u102 102) u106 106),(R Z3012 u106 106),(R (R Z5351 u22 22) u86 86)⟩,⟨⟨(R u79 Z543 79),(R (R Z7215 u82 82) u92 92),(R u79 Z543 79),(R u79 Z543 79)⟩,(R (R Z2105 u33 33) u42 42),(R u127 Z3250 127),Z5775⟩,⟨⟨(R u79 Z747 79),Z7746,(R u79 Z747 79),(R u79 Z747 79)⟩,(R u63 (R u15 Z2411 15) 63),Z3522,Z6131⟩,⟨(R u90 Z1320 90),Z2753,Z3842,Z6344⟩⟩,⟨⟨⟨(R (R Z298 u86 86) u102 102),(R Z6904 u82 82),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,(R u44 Z1820 44),(R (R Z3119 u92 92) u116 116),(R (R Z5377 u22 22) u86 86)⟩,⟨⟨(R u15 Z634 15),(R (R Z7254 u82 82) u116 116),(R u15 Z634 15),(R u15 Z634 15)⟩,(R Z2237 u108 108),(R u63 Z3269 63),(R (R Z5847 u42 42) u106 106)⟩,⟨(R u15 Z768 15),(R u49 (R (R Z2524 u17 17) u33 33) 49),Z3637,(R (R Z6170 u82 82) u83 83)⟩,⟨(R (R Z1392 u83 83) u92 92),(R u127 Z2840 127),Z3886,Z6494⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z6566,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1503,(R u49 Z2921 49),(R (R Z5078 u22 22) u86 86)⟩,⟨⟨(R u1 Z423 1),Z6999,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u38 Z1931 38),Z3200,(R (R Z5409 u22 22) u86 86)⟩,⟨⟨Z703,(R Z7633 u92 92),Z703,Z703⟩,Z2328,Z3325,(R Z6055 u92 92)⟩,⟨(R (R Z1048 u17 17) u22 22),(R u113 Z2575 113),Z3703,(R (R Z6223 u82 82) u116 116)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z6619 u116 116),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R u63 (R u15 Z1573 15) 63),(R Z2987 u26 26),(R (R Z5315 u22 22) u86 86)⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z7058 u83 83),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,(R u104 Z2061 104),Z3225,(R (R Z5737 u42 42) u106 106)⟩,⟨⟨Z721,(R Z7694 u116 116),Z721,Z721⟩,Z2364,Z3460,Z6096⟩,⟨(R Z1181 u83 83),(R u49 Z2707 49),Z3774,(R Z6280 u83 83)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6696,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R (R Z1763 u97 97) u102 102) u106 106),(R u127 Z3051 127),(R (R Z5359 u22 22) u86 86)⟩,⟨⟨(R u79 Z551 79),(R Z7225 u82 82),(R u79 Z551 79),(R u79 Z551 79)⟩,(R (R Z2130 u97 97) u106 106),(R u127 Z3254 127),(R (R Z5821 u42 42) u106 106)⟩,⟨⟨(R u79 Z751 79),(R Z7766 u116 116),(R u79 Z751 79),(R u79 Z751 79)⟩,(R u127 (R u79 Z2437 79) 127),Z3559,Z6139⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),Z2790,Z3848,Z6412⟩⟩,⟨⟨⟨(R u15 Z317 15),(R (R Z6914 u82 82) u116 116),(R u15 Z317 15),(R u15 Z317 15)⟩,(R u104 Z1845 104),(R (R (R Z3123 u92 92) u108 108) u116 116),(R (R (R (R Z5390 u22 22) u42 42) u86 86) u106 106)⟩,⟨⟨(R u79 Z648 79),(R Z7270 u82 82),(R u79 Z648 79),(R u79 Z648 79)⟩,(R u44 Z2248 44),(R u63 Z3273 63),Z5857⟩,⟨(R u79 Z790 79),(R u113 Z2530 113),Z3644,(R (R Z6186 u82 82) u92 92)⟩,⟨Z1413,(R u127 Z2849 127),(R (R Z4941 u22 22) u86 86),Z6535⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6546,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1470,(R Z2881 u24 24),(R (R Z4948 u22 22) u86 86)⟩,⟨⟨(R u79 Z344 79),(R (R Z6979 u92 92) u116 116),(R u79 Z344 79),(R u79 Z344 79)⟩,(R u38 Z1873 38),(R u127 Z3152 127),(R (R Z5396 u22 22) u86 86)⟩,⟨⟨(R u79 Z660 79),(R (R Z7333 u83 83) u92 92),(R u79 Z660 79),(R u79 Z660 79)⟩,(R u44 Z2259 44),(R u127 Z3294 127),Z5915⟩,⟨(R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26),(R u49 Z2543 49),Z3661,(R Z6196 u82 82)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z6579,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,(R u90 Z1532 90),(R u113 Z2940 113),Z5138⟩,⟨⟨(R u65 Z441 65),Z7014,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u38 Z1942 38),Z3212,(R (R Z5415 u22 22) u86 86)⟩,⟨⟨Z708,(R Z7648 u92 92),Z708,Z708⟩,Z2343,Z3395,Z6067⟩,⟨(R (R Z1070 u81 81) u86 86),(R u49 Z2610 49),Z3729,(R Z6231 u82 82)⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),Z6628,(R u84 (R u68 Z181 68) 84),(R u84 (R u68 Z181 68) 84)⟩,Z1606,Z2992,(R (R Z5323 u22 22) u86 86)⟩,⟨⟨Z496,Z7118,Z496,Z496⟩,(R u104 (R (R Z2078 u72 72) u102 102) 104),(R u63 Z3235 63),(R (R Z5768 u42 42) u106 106)⟩,⟨⟨(R u15 Z739 15),(R Z7720 u116 116),(R u15 Z739 15),(R u15 Z739 15)⟩,Z2390,Z3489,(R Z6104 u82 82)⟩,⟨Z1235,(R u113 Z2733 113),Z3813,(R Z6291 u83 83)⟩⟩,⟨⟨⟨Z244,(R Z6707 u116 116),Z244,Z244⟩,Z1796,(R u127 Z3063 127),(R (R (R (R Z5366 u22 22) u42 42) u86 86) u106 106)⟩,⟨⟨Z565,(R (R (R Z7235 u82 82) u92 92) u116 116),Z565,Z565⟩,Z2189,(R u127 Z3259 127),(R (R Z5838 u42 42) u106 106)⟩,⟨⟨(R u15 (R u8 Z760 8) 15),Z7813,(R u15 (R u8 Z760 8) 15),(R u15 (R u8 Z760 8) 15)⟩,(R u104 Z2494 104),Z3613,Z6156⟩,⟨Z1341,(R (R Z2804 u86 86) u102 102),Z3874,(R Z6454 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6556,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1482,(R u88 Z2889 88),Z5008⟩,⟨⟨(R (R (R u8 Z377 8) u24 24) u40 40),Z6984,(R (R (R u8 Z377 8) u24 24) u40 40),(R (R (R u8 Z377 8) u24 24) u40 40)⟩,(R (R Z1918 u97 97) u102 102),(R u127 Z3164 127),(R (R (R (R Z5400 u22 22) u42 42) u86 86) u106 106)⟩,⟨⟨Z688,(R Z7424 u92 92),Z688,Z688⟩,(R u44 (R Z2263 u42 42) 44),(R u127 Z3298 127),(R Z6034 u82 82)⟩,⟨Z934,(R u49 Z2547 49),Z3680,(R Z6202 u82 82)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6592 u116 116),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u90 Z1539 90),(R u113 Z2952 113),Z5166⟩,⟨⟨(R u65 Z450 65),(R Z7034 u116 116),(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z2002 u40 40),Z3217,(R (R Z5601 u42 42) u106 106)⟩,⟨⟨Z714,(R (R Z7657 u92 92) u116 116),Z714,Z714⟩,Z2348,Z3417,Z6079⟩,⟨(R Z1075 u81 81),Z2664,Z3761,(R Z6254 u83 83)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z6664 u116 116),(R u1 Z200 1),(R u1 Z200 1)⟩,(R Z1655 u92 92),(R u90 Z3004 90),(R (R (R (R Z5345 u22 22) u42 42) u86 86) u106 106)⟩,⟨⟨(R Z507 u106 106),(R (R (R Z7176 u82 82) u83 83) u92 92),(R Z507 u106 106),(R Z507 u106 106)⟩,(R u104 (R (R Z2082 u72 72) u102 102) 104),(R u63 Z3247 63),(R (R Z5772 u42 42) u106 106)⟩,⟨⟨(R u79 Z744 79),(R Z7738 u116 116),(R u79 Z744 79),(R u79 Z744 79)⟩,(R (R Z2399 u102 102) u106 106),Z3498,Z6112⟩,⟨(R u90 Z1262 90),(R u113 Z2744 113),Z3830,Z6311⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u102 102),(R Z6884 u82 82),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,(R Z1814 u97 97),(R u44 Z3087 44),(R (R Z5372 u22 22) u86 86)⟩,⟨⟨(R u68 Z602 68),(R (R Z7245 u82 82) u116 116),(R u68 Z602 68),(R u68 Z602 68)⟩,Z2231,(R u63 Z3266 63),(R (R Z5843 u42 42) u106 106)⟩,⟨(R u15 Z764 15),(R u49 Z2511 49),Z3620,Z6163⟩,⟨(R (R Z1388 u83 83) u92 92),(R u63 Z2826 63),Z3881,(R Z6464 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6562,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1497,(R u104 (R u88 Z2901 88) 104),(R (R Z5040 u42 42) u106 106)⟩,⟨⟨(R u1 Z414 1),Z6993,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1923 u97 97),Z3194,(R (R Z5406 u22 22) u86 86)⟩,⟨⟨Z694,(R Z7594 u116 116),Z694,Z694⟩,Z2319,Z3318,Z6043⟩,⟨Z1037,(R u49 Z2551 49),Z3697,(R Z6218 u82 82)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6615,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1553,(R u113 Z2958 113),(R (R Z5177 u42 42) u106 106)⟩,⟨⟨(R Z480 u26 26),(R Z7042 u82 82),(R Z480 u26 26),(R Z480 u26 26)⟩,(R u104 Z2009 104),Z3222,(R (R Z5692 u42 42) u106 106)⟩,⟨⟨Z718,(R (R Z7685 u92 92) u116 116),Z718,Z718⟩,(R u38 Z2357 38),Z3455,(R Z6092 u116 116)⟩,⟨(R Z1154 u24 24),(R Z2671 u20 20),Z3767,(R Z6264 u83 83)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z6691 u116 116),(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R (R Z1760 u97 97) u102 102) u106 106),(R u127 Z3045 127),(R (R Z5352 u22 22) u86 86)⟩,⟨⟨(R u79 Z544 79),(R Z7217 u82 82),(R u79 Z544 79),(R u79 Z544 79)⟩,(R (R Z2107 u33 33) u42 42),(R u127 Z3251 127),Z5779⟩,⟨⟨(R u79 Z748 79),(R Z7756 u116 116),(R u79 Z748 79),(R u79 Z748 79)⟩,(R u63 (R u15 Z2417 15) 63),Z3525,Z6132⟩,⟨(R u90 Z1321 90),(R u38 Z2767 38),Z3843,Z6347⟩⟩,⟨⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),(R (R Z6905 u82 82) u92 92),(R (R (R Z299 u72 72) u86 86) u102 102),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,Z1821,(R (R Z3120 u92 92) u108 108),(R (R Z5378 u22 22) u86 86)⟩,⟨⟨(R u79 Z645 79),(R Z7255 u82 82),(R u79 Z645 79),(R u79 Z645 79)⟩,(R Z2238 u108 108),(R u63 Z3270 63),(R (R Z5848 u42 42) u106 106)⟩,⟨(R u79 Z785 79),(R u113 Z2525 113),Z3639,(R (R Z6172 u82 82) u83 83)⟩,⟨Z1400,(R u127 Z2841 127),(R (R Z4937 u22 22) u86 86),Z6495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z6567,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1504,(R u49 Z2926 49),(R (R (R (R Z5081 u22 22) u42 42) u86 86) u106 106)⟩,⟨⟨(R u1 Z426 1),Z7005,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u38 Z1932 38),Z3201,(R (R Z5411 u22 22) u86 86)⟩,⟨⟨Z704,(R (R Z7640 u92 92) u116 116),Z704,Z704⟩,Z2329,Z3326,Z6058⟩,⟨Z1063,(R (R Z2593 u82 82) u116 116),Z3704,(R Z6226 u82 82)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6620 u116 116),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u127 (R u79 Z1589 79) 127),(R (R Z2988 u26 26) u42 42),(R (R Z5316 u22 22) u86 86)⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z7108 u92 92),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,(R u104 Z2062 104),Z3226,Z5739⟩,⟨⟨Z722,Z7695,Z722,Z722⟩,(R u38 Z2368 38),Z3464,Z6098⟩,⟨(R u88 (R u84 Z1213 84) 88),(R u49 Z2719 49),Z3793,(R (R Z6282 u83 83) u116 116)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6702 u116 116),(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1786 u33 33),(R u127 Z3056 127),(R (R Z5361 u22 22) u86 86)⟩,⟨⟨(R u79 Z555 79),(R Z7226 u82 82),(R u79 Z555 79),(R u79 Z555 79)⟩,(R (R Z2131 u97 97) u106 106),(R u127 Z3255 127),Z5823⟩,⟨⟨(R u79 Z752 79),(R Z7767 u116 116),(R u79 Z752 79),(R u79 Z752 79)⟩,(R u127 (R u79 Z2443 79) 127),Z3560,Z6140⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),(R Z2800 u102 102),Z3849,(R Z6438 u116 116)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z6915 u82 82),(R u15 Z320 15),(R u15 Z320 15)⟩,(R u68 Z1848 68),(R u63 Z3128 63),(R (R Z5391 u22 22) u86 86)⟩,⟨⟨(R u79 Z656 79),(R (R Z7290 u82 82) u116 116),(R u79 Z656 79),(R u79 Z656 79)⟩,(R u44 Z2249 44),(R u63 Z3274 63),Z5859⟩,⟨(R u79 Z791 79),(R u113 Z2531 113),Z3645,(R (R Z6187 u82 82) u92 92)⟩,⟨(R (R Z1418 u20 20) u26 26),(R u127 Z2850 127),(R (R Z4942 u22 22) u86 86),Z6536⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z6547,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1471,(R (R Z2883 u24 24) u40 40),(R (R Z4950 u22 22) u86 86)⟩,⟨⟨(R u79 Z346 79),(R Z6980 u92 92),(R u79 Z346 79),(R u79 Z346 79)⟩,(R Z1897 u33 33),(R u127 Z3153 127),(R (R (R (R Z5397 u22 22) u42 42) u86 86) u106 106)⟩,⟨⟨Z669,(R Z7344 u83 83),Z669,Z669⟩,(R u44 Z2260 44),(R u127 Z3295 127),Z6030⟩,⟨(R (R (R Z887 u17 17) u20 20) u22 22),(R u49 Z2544 49),Z3663,(R Z6198 u82 82)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z6587,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,(R u90 Z1533 90),(R u113 Z2943 113),(R (R Z5141 u42 42) u106 106)⟩,⟨⟨(R u65 Z446 65),Z7023,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u38 Z1943 38),Z3213,(R (R Z5417 u22 22) u86 86)⟩,⟨⟨Z709,(R (R Z7649 u92 92) u116 116),Z709,Z709⟩,Z2344,Z3397,Z6070⟩,⟨(R (R Z1071 u81 81) u86 86),(R u113 Z2632 113),Z3735,(R Z6242 u83 83)⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z6660,(R u84 (R u68 Z183 68) 84),(R u84 (R u68 Z183 68) 84)⟩,(R Z1630 u24 24),(R u90 Z2995 90),(R (R Z5325 u22 22) u86 86)⟩,⟨⟨(R u90 Z497 90),(R Z7125 u116 116),(R u90 Z497 90),(R u90 Z497 90)⟩,(R u104 (R (R Z2079 u72 72) u102 102) 104),(R u63 Z3237 63),(R (R Z5769 u42 42) u106 106)⟩,⟨⟨(R u15 Z741 15),(R Z7727 u116 116),(R u15 Z741 15),(R u15 Z741 15)⟩,(R (R Z2395 u102 102) u106 106),Z3493,(R Z6106 u83 83)⟩,⟨Z1247,(R u113 Z2738 113),Z3823,(R Z6292 u83 83)⟩⟩,⟨⟨⟨Z247,(R Z6708 u116 116),Z247,Z247⟩,Z1808,Z3071,(R (R Z5369 u22 22) u86 86)⟩,⟨⟨Z577,(R (R Z7236 u82 82) u92 92),Z577,Z577⟩,(R u44 Z2191 44),(R u127 Z3260 127),(R (R Z5839 u42 42) u106 106)⟩,⟨⟨(R u15 Z761 15),(R Z7815 u116 116),(R u15 Z761 15),(R u15 Z761 15)⟩,(R u104 Z2495 104),Z3617,(R Z6158 u116 116)⟩,⟨Z1343,(R (R Z2805 u86 86) u102 102),Z3875,(R Z6455 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6558 u116 116),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1491,(R u104 (R u88 Z2895 88) 104),(R (R Z5014 u42 42) u106 106)⟩,⟨⟨(R (R (R u8 (R Z378 u4 4) 8) u24 24) u40 40),(R Z6989 u116 116),(R (R (R u8 (R Z378 u4 4) 8) u24 24) u40 40),(R (R (R u8 (R Z378 u4 4) 8) u24 24) u40 40)⟩,(R (R Z1919 u97 97) u102 102),(R u127 Z3166 127),(R (R (R (R Z5401 u22 22) u42 42) u86 86) u106 106)⟩,⟨⟨Z689,(R Z7450 u116 116),Z689,Z689⟩,(R u44 (R Z2264 u42 42) 44),(R u127 Z3299 127),(R Z6035 u82 82)⟩,⟨Z935,(R u49 Z2548 49),Z3682,(R Z6203 u82 82)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6595,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1542,(R u113 Z2953 113),(R (R Z5173 u42 42) u106 106)⟩,⟨⟨(R u65 Z452 65),(R Z7035 u116 116),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u104 Z2004 104),Z3218,(R (R Z5636 u42 42) u106 106)⟩,⟨⟨Z715,(R Z7663 u92 92),Z715,Z715⟩,(R u38 Z2350 38),Z3418,Z6087⟩,⟨Z1129,Z2668,Z3762,(R Z6255 u83 83)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6667,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1712,(R u90 Z3006 90),(R (R Z5348 u22 22) u86 86)⟩,⟨⟨(R u15 Z517 15),(R (R Z7177 u82 82) u83 83),(R u15 Z517 15),(R u15 Z517 15)⟩,Z2095,(R u127 Z3248 127),(R (R Z5773 u42 42) u106 106)⟩,⟨⟨(R u79 Z745 79),Z7744,(R u79 Z745 79),(R u79 Z745 79)⟩,(R (R Z2400 u102 102) u106 106),Z3506,Z6120⟩,⟨(R u90 Z1264 90),(R u113 Z2745 113),Z3831,Z6312⟩⟩,⟨⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),(R Z6889 u92 92),(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,(R Z1815 u97 97),(R u44 Z3091 44),(R (R Z5374 u22 22) u86 86)⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R Z7248 u82 82),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,Z2235,(R u63 Z3267 63),(R (R Z5844 u42 42) u106 106)⟩,⟨(R u15 (R u8 Z766 8) 15),(R u49 Z2515 49),Z3632,Z6164⟩,⟨(R (R Z1389 u83 83) u92 92),(R u127 Z2834 127),Z3884,(R Z6486 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z6563,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,Z1499,Z2912,(R (R Z5075 u22 22) u86 86)⟩,⟨⟨(R u1 Z415 1),Z6997,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u38 Z1929 38),Z3195,(R (R Z5407 u22 22) u86 86)⟩,⟨⟨Z695,Z7596,Z695,Z695⟩,Z2326,Z3320,Z6050⟩,⟨Z1038,(R u113 Z2572 113),Z3699,(R Z6220 u82 82)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z6616,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R u63 (R u15 Z1563 15) 63),Z2965,Z5179⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z7043 u82 82),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,(R u104 Z2010 104),Z3223,(R (R Z5732 u42 42) u106 106)⟩,⟨⟨Z719,Z7688,Z719,Z719⟩,(R u38 Z2362 38),Z3456,Z6094⟩,⟨(R u88 Z1158 88),Z2700,Z3771,(R Z6270 u83 83)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z6692 u116 116),(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1761 u97 97) u102 102),(R u127 Z3049 127),(R (R Z5353 u22 22) u86 86)⟩,⟨⟨(R u79 Z545 79),(R Z7223 u82 82),(R u79 Z545 79),(R u79 Z545 79)⟩,(R (R Z2108 u33 33) u42 42),(R u127 Z3252 127),(R (R Z5817 u42 42) u106 106)⟩,⟨⟨(R u79 Z749 79),(R Z7763 u116 116),(R u79 Z749 79),(R u79 Z749 79)⟩,(R u63 (R u15 Z2420 15) 63),Z3536,Z6135⟩,⟨(R u90 Z1324 90),(R Z2775 u22 22),Z3845,Z6410⟩⟩,⟨⟨⟨(R u15 (R u8 Z308 8) 15),(R Z6907 u82 82),(R u15 (R u8 Z308 8) 15),(R u15 (R u8 Z308 8) 15)⟩,(R u44 Z1826 44),(R (R (R Z3121 u92 92) u108 108) u116 116),(R (R Z5380 u22 22) u86 86)⟩,⟨⟨(R u79 Z646 79),(R (R Z7262 u82 82) u116 116),(R u79 Z646 79),(R u79 Z646 79)⟩,(R Z2240 u108 108),(R u63 Z3271 63),(R (R Z5849 u42 42) u106 106)⟩,⟨(R u79 Z787 79),(R u113 Z2526 113),Z3641,(R Z6174 u82 82)⟩,⟨Z1401,(R u127 Z2846 127),(R (R Z4939 u22 22) u86 86),Z6504⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z6568,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1510,(R u49 Z2927 49),(R (R Z5084 u22 22) u86 86)⟩,⟨⟨(R u65 Z434 65),(R Z7006 u116 116),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u38 Z1933 38),Z3208,(R (R Z5412 u22 22) u86 86)⟩,⟨⟨Z705,(R Z7643 u92 92),Z705,Z705⟩,Z2330,Z3328,Z6062⟩,⟨Z1064,(R u49 Z2597 49),Z3706,(R Z6227 u82 82)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6623,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u127 (R u79 Z1595 79) 127),(R (R Z2989 u26 26) u42 42),(R (R Z5317 u22 22) u86 86)⟩,⟨⟨Z486,(R Z7110 u92 92),Z486,Z486⟩,(R u104 Z2064 104),Z3227,(R (R Z5761 u42 42) u106 106)⟩,⟨⟨Z723,(R Z7702 u116 116),Z723,Z723⟩,Z2377,Z3465,Z6099⟩,⟨(R u88 (R u84 Z1215 84) 88),(R u113 Z2727 113),Z3794,(R (R Z6283 u83 83) u116 116)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z6703 u116 116),(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1787 u33 33),(R u127 Z3057 127),(R (R Z5362 u22 22) u86 86)⟩,⟨⟨(R u79 Z556 79),(R (R Z7228 u82 82) u92 92),(R u79 Z556 79),(R u79 Z556 79)⟩,(R (R Z2133 u97 97) u106 106),(R u127 Z3256 127),Z5824⟩,⟨⟨(R u79 Z753 79),Z7768,(R u79 Z753 79),(R u79 Z753 79)⟩,(R u127 (R u79 Z2446 79) 127),Z3561,Z6147⟩,⟨(R (R u90 Z1337 90) u92 92),(R Z2801 u86 86),Z3854,(R Z6440 u116 116)⟩⟩,⟨⟨⟨(R u79 Z340 79),(R Z6972 u92 92),(R u79 Z340 79),(R u79 Z340 79)⟩,(R u104 (R u68 Z1851 68) 104),(R u63 Z3137 63),(R (R Z5392 u22 22) u86 86)⟩,⟨⟨(R u79 Z657 79),(R (R Z7291 u82 82) u116 116),(R u79 Z657 79),(R u79 Z657 79)⟩,(R u44 Z2250 44),(R u127 Z3291 127),Z5863⟩,⟨(R u79 Z794 79),(R u113 Z2534 113),Z3647,(R Z6190 u82 82)⟩,⟨Z1447,(R u127 Z2852 127),(R (R Z4944 u22 22) u86 86),Z6538⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z6548,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,Z1478,(R (R Z2884 u24 24) u40 40),(R (R Z4951 u22 22) u86 86)⟩,⟨⟨(R Z349 u72 72),(R Z6981 u92 92),(R Z349 u72 72),(R Z349 u72 72)⟩,Z1911,(R u127 Z3154 127),(R (R (R (R Z5398 u22 22) u42 42) u86 86) u106 106)⟩,⟨⟨Z671,(R Z7353 u83 83),Z671,Z671⟩,(R u44 Z2261 44),(R u127 Z3296 127),Z6031⟩,⟨(R (R (R Z888 u17 17) u20 20) u26 26),(R u49 Z2545 49),Z3665,(R Z6199 u82 82)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z6588,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,Z1536,(R u113 Z2946 113),Z5144⟩,⟨⟨(R u65 Z447 65),(R Z7031 u116 116),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u38 Z1944 38),Z3214,(R (R Z5436 u42 42) u106 106)⟩,⟨⟨Z710,(R Z7650 u92 92),Z710,Z710⟩,Z2345,Z3399,Z6071⟩,⟨(R (R Z1072 u81 81) u86 86),(R u113 Z2634 113),Z3756,(R (R Z6246 u83 83) u92 92)⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),(R Z6662 u116 116),(R u84 (R u68 Z187 68) 84),(R u84 (R u68 Z187 68) 84)⟩,(R Z1631 u24 24),(R u90 Z2998 90),(R (R Z5341 u22 22) u86 86)⟩,⟨⟨(R u90 Z499 90),(R Z7134 u116 116),(R u90 Z499 90),(R u90 Z499 90)⟩,(R u104 (R (R Z2080 u72 72) u102 102) 104),(R u63 Z3239 63),(R (R Z5770 u42 42) u106 106)⟩,⟨⟨(R u79 Z742 79),(R Z7730 u116 116),(R u79 Z742 79),(R u79 Z742 79)⟩,(R (R Z2396 u102 102) u106 106),Z3495,(R Z6108 u83 83)⟩,⟨(R (R Z1259 u17 17) u26 26),(R u113 Z2739 113),Z3826,Z6298⟩⟩,⟨⟨⟨(R u38 (R u8 Z262 8) 38),Z6711,(R u38 (R u8 Z262 8) 38),(R u38 (R u8 Z262 8) 38)⟩,(R Z1812 u97 97),(R u44 Z3085 44),(R (R Z5370 u22 22) u86 86)⟩,⟨⟨(R u44 Z581 44),(R (R Z7237 u82 82) u92 92),(R u44 Z581 44),(R u44 Z581 44)⟩,Z2229,(R u127 Z3261 127),(R (R Z5841 u42 42) u106 106)⟩,⟨⟨(R u15 Z762 15),(R Z7852 u116 116),(R u15 Z762 15),(R u15 Z762 15)⟩,(R Z2503 u108 108),Z3618,(R Z6159 u116 116)⟩,⟨Z1356,(R u63 Z2814 63),Z3879,(R Z6456 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6559 u116 116),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1495,(R u104 Z2899 104),(R (R Z5029 u42 42) u106 106)⟩,⟨⟨(R (R (R u8 (R Z379 u4 4) 8) u24 24) u40 40),Z6990,(R (R (R u8 (R Z379 u4 4) 8) u24 24) u40 40),(R (R (R u8 (R Z379 u4 4) 8) u24 24) u40 40)⟩,(R (R Z1920 u97 97) u102 102),Z3175,(R (R (R (R Z5402 u22 22) u42 42) u86 86) u106 106)⟩,⟨⟨Z690,(R Z7568 u92 92),Z690,Z690⟩,Z2295,(R u127 Z3300 127),(R Z6040 u83 83)⟩,⟨(R (R Z940 u17 17) u20 20),(R u49 Z2549 49),Z3684,(R Z6204 u82 82)⟩⟩,⟨⟨⟨Z88,Z6599,Z88,Z88⟩,(R u90 Z1545 90),(R u113 Z2955 113),(R (R Z5174 u42 42) u106 106)⟩,⟨⟨Z455,(R Z7040 u82 82),Z455,Z455⟩,(R u104 Z2006 104),Z3220,(R (R Z5637 u42 42) u106 106)⟩,⟨⟨Z716,(R Z7665 u92 92),Z716,Z716⟩,Z2351,Z3420,(R Z6090 u116 116)⟩,⟨Z1141,(R Z2669 u20 20),Z3763,(R Z6256 u83 83)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z6668,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1736 u33 33) u42 42),(R u90 Z3009 90),(R (R Z5350 u22 22) u86 86)⟩,⟨⟨(R u79 Z539 79),(R (R Z7186 u82 82) u83 83),(R u79 Z539 79),(R u79 Z539 79)⟩,(R (R Z2104 u33 33) u42 42),(R u127 Z3249 127),Z5774⟩,⟨⟨(R u79 Z746 79),(R Z7745 u116 116),(R u79 Z746 79),(R u79 Z746 79)⟩,Z2401,Z3517,Z6130⟩,⟨(R Z1287 u81 81),Z2750,Z3832,(R Z6338 u116 116)⟩⟩,⟨⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),Z6891,(R (R (R Z297 u72 72) u86 86) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,Z1818,(R (R Z3118 u108 108) u116 116),(R (R (R (R Z5375 u22 22) u42 42) u86 86) u106 106)⟩,⟨⟨(R u15 Z621 15),(R Z7249 u82 82),(R u15 Z621 15),(R u15 Z621 15)⟩,(R Z2236 u108 108),(R u63 Z3268 63),(R (R Z5845 u42 42) u106 106)⟩,⟨(R u15 (R u8 Z767 8) 15),(R u49 Z2518 49),Z3633,Z6168⟩,⟨(R Z1390 u92 92),(R u127 Z2837 127),Z3885,(R Z6488 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6564,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1500,(R u49 Z2920 49),(R (R Z5077 u22 22) u86 86)⟩,⟨⟨(R u1 Z420 1),(R Z6998 u116 116),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u38 Z1930 38),Z3198,(R (R Z5408 u22 22) u86 86)⟩,⟨⟨Z702,(R Z7631 u116 116),Z702,Z702⟩,Z2327,Z3324,(R Z6054 u92 92)⟩,⟨(R (R Z1046 u17 17) u22 22),(R u113 Z2573 113),Z3701,(R (R Z6222 u82 82) u116 116)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z6618 u116 116),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R u63 (R u15 Z1569 15) 63),(R Z2986 u42 42),(R (R Z5314 u22 22) u86 86)⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z7051 u82 82),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,Z2029,Z3224,(R (R Z5736 u42 42) u106 106)⟩,⟨⟨Z720,Z7689,Z720,Z720⟩,(R u38 Z2363 38),Z3458,Z6095⟩,⟨(R u88 Z1159 88),(R u49 Z2706 49),Z3773,(R Z6272 u83 83)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6695,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1762 u97 97) u106 106),(R u127 Z3050 127),(R (R (R (R Z5356 u22 22) u42 42) u86 86) u106 106)⟩,⟨⟨(R u79 Z550 79),(R (R Z7224 u82 82) u116 116),(R u79 Z550 79),(R u79 Z550 79)⟩,(R Z2109 u33 33),(R u127 Z3253 127),(R (R Z5819 u42 42) u106 106)⟩,⟨⟨(R u79 Z750 79),Z7764,(R u79 Z750 79),(R u79 Z750 79)⟩,(R u63 (R u15 Z2421 15) 63),Z3553,Z6136⟩,⟨(R u90 Z1333 90),Z2781,Z3847,Z6411⟩⟩,⟨⟨⟨(R u15 (R u8 Z309 8) 15),(R Z6909 u82 82),(R u15 (R u8 Z309 8) 15),(R u15 (R u8 Z309 8) 15)⟩,(R u44 Z1832 44),(R (R (R Z3122 u92 92) u108 108) u116 116),(R (R Z5381 u22 22) u86 86)⟩,⟨⟨(R u79 Z647 79),(R (R Z7269 u82 82) u116 116),(R u79 Z647 79),(R u79 Z647 79)⟩,(R u44 Z2247 44),(R u63 Z3272 63),Z5853⟩,⟨(R u79 Z788 79),(R u113 Z2527 113),Z3642,(R Z6182 u82 82)⟩,⟨Z1404,(R u127 Z2847 127),(R (R Z4940 u22 22) u86 86),(R Z6522 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z6571,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1516,(R u49 Z2929 49),(R (R Z5120 u42 42) u106 106)⟩,⟨⟨(R u65 Z437 65),Z7012,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u38 Z1934 38),Z3209,(R (R Z5413 u22 22) u86 86)⟩,⟨⟨Z706,(R Z7644 u92 92),Z706,Z706⟩,Z2338,Z3392,Z6063⟩,⟨Z1065,(R u49 Z2598 49),Z3725,(R Z6228 u82 82)⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),Z6624,(R u84 (R u68 Z175 68) 84),(R u84 (R u68 Z175 68) 84)⟩,(R u127 (R u79 Z1598 79) 127),(R (R Z2990 u26 26) u42 42),(R (R Z5319 u22 22) u86 86)⟩,⟨⟨(R u90 Z488 90),(R Z7114 u92 92),(R u90 Z488 90),(R u90 Z488 90)⟩,(R u104 Z2073 104),Z3228,Z5763⟩,⟨⟨(R u15 Z728 15),(R Z7709 u116 116),(R u15 Z728 15),(R u15 Z728 15)⟩,Z2378,Z3467,(R Z6102 u82 82)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R u113 Z2731 113),Z3799,(R Z6288 u83 83)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z6704 u116 116),(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1789 u33 33),(R u127 Z3061 127),(R (R Z5363 u22 22) u86 86)⟩,⟨⟨(R u79 Z557 79),(R (R Z7229 u82 82) u92 92),(R u79 Z557 79),(R u79 Z557 79)⟩,(R (R Z2134 u97 97) u106 106),(R u127 Z3257 127),Z5829⟩,⟨⟨(R u79 Z757 79),(R Z7794 u116 116),(R u79 Z757 79),(R u79 Z757 79)⟩,(R u127 (R u79 Z2447 79) 127),Z3585,Z6148⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R Z2802 u86 86) u102 102),Z3866,Z6443⟩⟩,⟨⟨⟨(R u79 Z341 79),(R Z6974 u92 92),(R u79 Z341 79),(R u79 Z341 79)⟩,(R u104 (R u68 Z1857 68) 104),(R u63 Z3140 63),(R (R Z5393 u22 22) u86 86)⟩,⟨⟨(R u79 Z658 79),(R Z7292 u82 82),(R u79 Z658 79),(R u79 Z658 79)⟩,(R u44 Z2251 44),(R u127 Z3292 127),Z5882⟩,⟨(R Z810 u72 72),(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3649,(R Z6194 u82 82)⟩,⟨Z1452,Z2859,(R (R (R (R Z4945 u22 22) u42 42) u86 86) u106 106),Z6539⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15313 ok15313)
