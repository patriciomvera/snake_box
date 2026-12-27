import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1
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
private def s32913 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408225) (lf 101158828195876) (lf 57349)) (node (lf 1035923583015338118) (lf 1135020368882270286) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695889) (lf 9150449850652492824628) (lf 1695889) (lf 1695889)) (node (lf 136905641320629) (lf 1004423675128807474) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 9740205152082650513412) (lf 819744752043212816) (lf 828753598149492774) (lf 9740205152082650513412)) (node (lf 64324987412501) (lf 7084387473004291375120) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133398278219) (lf 8043708263219759530048) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732084845) (lf 1098999263142862940) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 29139004465171) (lf 119857706909736) (lf 8117513249515194957880) (lf 29139004465171)) (node (lf 11585104751532957909018) (lf 8855301932278463594524) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 876647) (lf 14965792804) (lf 876647) (lf 876647)) (node (lf 3293443) (lf 2416082956) (lf 3293443) (lf 3293443))) (node (node (lf 778267) (lf 927843788759089210) (lf 778267) (lf 778267)) (node (lf 47834057990151) (lf 1008916274136809512) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315742763) (lf 14965997588) (lf 7315742763) (lf 7315742763)) (node (lf 3424567) (lf 91262283989012) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1204359) (lf 3309933) (lf 882806686598234148) (lf 1204359)) (node (lf 10994736874783047434250) (lf 1080987066810892384) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 63228026216531) (lf 8265123228703135580212) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986798647) (lf 945863686705791044) (lf 7986798647) (lf 7986798647))) (node (node (lf 13624369291) (lf 1080971122617221136) (lf 945857082320945194) (lf 13624369291)) (node (lf 31339772796951) (lf 9298059812248247402512) (lf 31339772796951) (lf 31339772796951)) (node (lf 8191345281055680184474) (lf 9298167925027583557696) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056879) (lf 828737101985120264) (lf 1056879) (lf 1056879))) (node (node (lf 12282159251) (lf 900827139535339566) (lf 1098986069003272260) (lf 12282159251)) (node (lf 1581213) (lf 9298122869240100470812) (lf 1581213) (lf 1581213)) (node (lf 1925283) (lf 1098983321566609416) (lf 1925283) (lf 1925283)) (node (lf 3375377) (lf 108856349065228) (lf 3375377) (lf 3375377))) (node (node (lf 1826967) (lf 963877535526600768) (lf 1826967) (lf 1826967)) (node (lf 4899528773) (lf 1080983764853276712) (lf 4899528773) (lf 4899528773)) (node (lf 7449927727) (lf 122608834625572) (lf 7449927727) (lf 7449927727)) (node (lf 3506497) (lf 134148203560980) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483200005) (lf 3449251) (lf 990900775847247908) (lf 2483200005)) (node (lf 1581201) (lf 8264843985735028801552) (lf 1581201) (lf 1581201)) (node (lf 16443482309) (lf 9150449851752004452406) (lf 16443482309) (lf 16443482309)) (node (lf 8658034777) (lf 122608834773062) (lf 8658034777) (lf 8658034777))) (node (node (lf 5301723143) (lf 878307490923020316) (lf 7748461271151486107698) (lf 5301723143)) (node (lf 100617327796375) (lf 837755296490520604) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853149) (lf 8855419050058031251528) (lf 14832853149) (lf 14832853149)) (node (lf 2023663) (lf 747672307753074696) (lf 2023663) (lf 2023663))) (node (node (lf 6107144219) (lf 963869287243235380) (lf 6107144219) (lf 6107144219)) (node (lf 1441187619047669792) (lf 927840484519739432) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16443547845) (lf 111057050353676) (lf 16443547845) (lf 16443547845)) (node (lf 3408159) (lf 882803388063301644) (lf 3408159) (lf 3408159))) (node (node (lf 1843361) (lf 1116999922857476160) (lf 1843361) (lf 1843361)) (node (lf 58829979639883) (lf 9150404811357684154414) (lf 58829979639883) (lf 58829979639883)) (node (lf 2105585) (lf 1004400584578973734) (lf 2105585) (lf 2105585)) (node (lf 3162443) (lf 1098979471933243412) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9597689991) (lf 3539327) (lf 801731996492840998) (lf 9597689991)) (node (lf 92487031319406406267060242) (lf 6715425569931664982032) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 103367511432038939215151126) (lf 8265006138411358617658) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8255332443) (lf 115455969452114) (lf 8255332443) (lf 8255332443))) (node (node (lf 1224996691971768328) (lf 98966985670696) (lf 1098976173398786098) (lf 1224996691971768328)) (node (lf 66524279119913) (lf 7600869292068403839004) (lf 66524279119913) (lf 66524279119913)) (node (lf 1843423) (lf 9150566962934502342742) (lf 1843423) (lf 1843423)) (node (lf 8657838145) (lf 9002839845076273135624) (lf 8657838145) (lf 8657838145))) (node (node (lf 15944730714125) (lf 900827140072210486) (lf 15944730714125) (lf 15944730714125)) (node (lf 1663171) (lf 927843783054671912) (lf 1663171) (lf 1663171)) (node (lf 8121016361) (lf 105014500835348) (lf 8121016361) (lf 8121016361)) (node (lf 3260715) (lf 1098986069003108364) (lf 3260715) (lf 3260715))) (node (node (lf 10773348927598900822020) (lf 1080973874818842696) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1810629) (lf 9298122879135705120814) (lf 1810629) (lf 1810629)) (node (lf 16577880243) (lf 107764957872170) (lf 16577880243) (lf 16577880243)) (node (lf 3359063) (lf 7248478228) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 90119) (lf 3514795) (lf 115454224187428) (lf 90119)) (node (lf 22542605918217) (lf 1008923977362178134) (lf 22542605918217) (lf 22542605918217)) (node (lf 15101190289) (lf 8265042163909842763828) (lf 15101190289) (lf 15101190289)) (node (lf 16712114405) (lf 882810542673657912) (lf 16712114405) (lf 16712114405))) (node (node (lf 9731907717) (lf 864780748316999696) (lf 9002893904764476096550) (lf 9731907717)) (node (lf 64324987297813) (lf 7600923328666862616592) (lf 64324987297813) (lf 64324987297813)) (node (lf 50033349713947) (lf 9298086860234290741312) (lf 50033349713947) (lf 50033349713947)) (node (lf 14020102025499227619436) (lf 74769206706184) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1243022085866012676) (lf 131954482479144) (lf 990893080339775544) (lf 1243022085866012676)) (node (lf 16845856923) (lf 7896107269240841109532) (lf 16845856923) (lf 16845856923)) (node (lf 942115) (lf 122609640030271) (lf 942115) (lf 942115)) (node (lf 3408135) (lf 107756703088652) (lf 3408135) (lf 3408135))) (node (node (lf 86441664369572614215221262) (lf 1008913531397734458) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 98531217821732469624815622) (lf 963883575726948392) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16846250187) (lf 14966161428) (lf 16846250187) (lf 16846250187)) (node (lf 3277113) (lf 945847186716147732) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1335435) (lf 3457393) (lf 101160975794212) (lf 1335435)) (node (lf 25841409253391) (lf 1135030262339436640) (lf 25841409253391) (lf 25841409253391)) (node (lf 12470404365078690807826) (lf 8855446060660679245876) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712130775) (lf 107758515585092) (lf 16712130775) (lf 16712130775))) (node (node (lf 9887580933094851559428) (lf 1135014318145765392) (lf 1098979471933243434) (lf 9887580933094851559428)) (node (lf 65424767508503) (lf 8265123208911926280208) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810525) (lf 7896134315027861192776) (lf 1810525) (lf 1810525)) (node (lf 974959) (lf 74774038609928) (lf 974959) (lf 974959))) (node (node (lf 14429905047) (lf 981880387217866798) (lf 108858899628102) (lf 14429905047)) (node (lf 2072733) (lf 9298167905236374257692) (lf 2072733) (lf 2072733)) (node (lf 8929278100447367282850) (lf 14965440524) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490065) (lf 120952453365772) (lf 3490065) (lf 3490065))) (node (node (lf 1318945) (lf 981891934036115520) (lf 1318945) (lf 1318945)) (node (lf 4899528713) (lf 1117015860944044072) (lf 4899528713) (lf 4899528713)) (node (lf 16175194287) (lf 12818513956) (lf 16175194287) (lf 16175194287)) (node (lf 3195205) (lf 909824986230177812) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13154451589) (lf 3375485) (lf 111056580591652) (lf 13154451589)) (node (lf 131954281660560) (lf 810727101253877776) (lf 131954281660560) (lf 131954281660560)) (node (lf 16376283332) (lf 8855337975369133785142) (lf 16376283332) (lf 16376283332)) (node (lf 141303956283577) (lf 1099000917913403462) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 11745222795) (lf 963877533110681628) (lf 7748515314347014651954) (lf 11745222795)) (node (lf 9076653869361651925142) (lf 963856087935942684) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843421) (lf 9150593976835685220424) (lf 1843421) (lf 1843421)) (node (lf 1958079) (lf 8117315064743311228936) (lf 1958079) (lf 1958079))) (node (node (lf 6107389979) (lf 1008905283517022260) (lf 6107389979) (lf 6107389979)) (node (lf 1581241) (lf 1080962874132037672) (lf 1581241) (lf 1581241)) (node (lf 843815) (lf 5906096140) (lf 843815) (lf 843815)) (node (lf 3178789) (lf 882806686598234124) (lf 3178789) (lf 3178789))) (node (node (lf 303139) (lf 927851487487967304) (lf 303139) (lf 303139)) (node (lf 12175328513094792527882) (lf 8265006131814288850990) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7852679251) (lf 1004411579695415334) (lf 7852679251) (lf 7852679251)) (node (lf 3293515) (lf 107759387836436) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11208351879) (lf 100066497421366) (lf 6789203551122010554406) (lf 11208351879)) (node (lf 133603213631667) (lf 7896017190651223769104) (lf 133603213631667) (lf 133603213631667)) (node (lf 1108007568553951382) (lf 8265042167208377647162) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8255135803) (lf 120959097602136) (lf 8255135803) (lf 8255135803))) (node (node (lf 1543675923) (lf 105557411561507) (lf 882806687940509752) (lf 1543675923)) (node (lf 12416639157) (lf 8855247889082935050268) (lf 12416639157) (lf 12416639157)) (node (lf 1843297) (lf 9150666042126304673878) (lf 1843297) (lf 1843297)) (node (lf 17249018097) (lf 9002893888271801679880) (lf 17249018097) (lf 17249018097))) (node (node (lf 51129505521685) (lf 981884785264377910) (lf 51129505521685) (lf 51129505521685)) (node (lf 1459205866317692932) (lf 1116994970222805032) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 8121098313) (lf 122607492284436) (lf 8121098313) (lf 8121098313)) (node (lf 3408175) (lf 91262015537172) (lf 3408175) (lf 3408175))) (node (node (lf 30239724199943) (lf 1135017065582231587) (lf 30239724199943) (lf 30239724199943)) (node (lf 43435743043599) (lf 8264961099116549947444) (lf 43435743043599) (lf 43435743043599)) (node (lf 2007157) (lf 111057050353706) (lf 2007157) (lf 2007157)) (node (lf 3178841) (lf 134148204101652) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 548883) (lf 3342691) (lf 828760191729549348) (lf 548883)) (node (lf 2751782921) (lf 1135024764781297750) (lf 2751782921) (lf 2751782921)) (node (lf 1974497) (lf 8043708256622689763380) (lf 1974497) (lf 1974497)) (node (lf 16980549813) (lf 105015709204536) (lf 16980549813) (lf 16980549813))) (node (node (lf 1138699) (lf 927831143100301328) (lf 1098969576329019430) (lf 1138699)) (node (lf 11363716797751741415444) (lf 8855301925681393827856) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 104576584825607806998102042) (lf 9150548936441364922432) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14020102025498824900700) (lf 882780298318807048) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 3691175955) (lf 138546787147816) (lf 891820484265033796) (lf 3691175955)) (node (lf 12953542813) (lf 9150485866255372320796) (lf 12953542813) (lf 12953542813)) (node (lf 1990885) (lf 122604673597448) (lf 1990885) (lf 1990885)) (node (lf 3293449) (lf 5905743884) (lf 3293449) (lf 3293449))) (node (node (lf 1564833) (lf 900825483422728227) (lf 1564833) (lf 1564833)) (node (lf 127008023109831) (lf 1117005965339246632) (lf 127008023109831) (lf 127008023109831)) (node (lf 13429788193594314408036) (lf 12818137124) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3473723) (lf 1098969576328445972) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1089541) (lf 3178869) (lf 891820483057057828) (lf 1089541)) (node (lf 11142328850567594819598) (lf 1135039058432458864) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16309215443) (lf 9298239976024551850036) (lf 16309215443) (lf 16309215443)) (node (lf 16577781975) (lf 107764958199876) (lf 16577781975) (lf 16577781975))) (node (node (lf 1206980094371930116) (lf 107212853018652) (lf 1098986069003108394) (lf 1206980094371930116)) (node (lf 93696104730989123407855654) (lf 8855446040869469945872) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725987057693) (lf 9150512912042392404040) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105591) (lf 801715503818375176) (lf 2105591) (lf 2105591))) (node (node (lf 12349341846) (lf 1116988376039227438) (lf 120953527566424) (lf 12349341846)) (node (lf 516155) (lf 810743593928343592) (lf 516155) (lf 516155)) (node (lf 827461) (lf 6375686156) (lf 827461) (lf 827461)) (node (lf 3277077) (lf 828753594659684364) (lf 3277077) (lf 3277077))) (node (node (lf 4362346513) (lf 1008913531800387648) (lf 4362346513) (lf 4362346513)) (node (lf 5973286921) (lf 1135043453861691432) (lf 5973286921) (lf 5973286921)) (node (lf 16040911023) (lf 12818677796) (lf 16040911023) (lf 16040911023)) (node (lf 3342661) (lf 97863783038996) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617319431) (lf 3506557) (lf 115454627168292) (lf 2617319431)) (node (lf 32439150206995) (lf 900799095143464976) (lf 32439150206995) (lf 32439150206995)) (node (lf 48934106587207) (lf 8265105215404137693238) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905708437688) (lf 990902975072010314) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 13892968591) (lf 1008913529384468508) (lf 7748524321546269409330) (lf 13892968591)) (node (lf 35737953558581) (lf 1116978477548240924) (lf 35737953558581) (lf 35737953558581)) (node (lf 2072797) (lf 9298276015816687157320) (lf 2072797) (lf 2072797)) (node (lf 8658067569) (lf 909801896485928968) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698127515) (lf 1080962874132160564) (lf 14698127515) (lf 14698127515)) (node (lf 12953526433) (lf 864791188308672552) (lf 12953526433) (lf 12953526433)) (node (lf 16040911047) (lf 120952655151116) (lf 16040911047) (lf 16040911047)) (node (lf 3309861) (lf 101160975794188) (lf 3309861) (lf 3309861))) (node (node (lf 1368227) (lf 981894683016511560) (lf 1368227) (lf 1368227)) (node (lf 15772278987) (lf 7896107279136445759534) (lf 15772278987) (lf 15772278987)) (node (lf 8255332435) (lf 122606687289382) (lf 8255332435) (lf 8255332435)) (node (lf 3440975) (lf 990900775847247892) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13356032135) (lf 131952334995523) (lf 8117369124431514189862) (lf 13356032135)) (node (lf 8929061900174174208146) (lf 9150395787665754980368) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 66526963769431) (lf 7600959383852160712768) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980598971) (lf 12818677848) (lf 16980598971) (lf 16980598971))) (node (node (lf 3422740499) (lf 109955994943523) (lf 7453376419664914595896) (lf 3422740499)) (node (lf 12953526453) (lf 7379517370382741323804) (lf 12953526453) (lf 12953526453)) (node (lf 12987084341976450662432) (lf 9150666044325327929434) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 17248821441) (lf 909801897425715208) (lf 17248821441) (lf 17248821441))) (node (node (lf 14832345243) (lf 1080963977066709046) (lf 14832345243) (lf 14832345243)) (node (lf 1646789) (lf 981890277923356712) (lf 1646789) (lf 1646789)) (node (lf 13282196226605658701896) (lf 108858027065364) (lf 13282196226605658701896) (lf 13282196226605658701896)) (node (lf 3522863) (lf 107756703219732) (lf 3522863) (lf 3522863))) (node (node (lf 88859811120685952419553314) (lf 981897979403911246) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12322920488879339913230) (lf 8855274923874838855732) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727597867061) (lf 122610311200810) (lf 68727597867061) (lf 68727597867061)) (node (lf 3359067) (lf 882796790993436708) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204357) (lf 3178861) (lf 97862440861732) (lf 1204357)) (node (lf 10920724715757726105608) (lf 1080983768276009050) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 15101141137) (lf 8265105214304626065460) (lf 15101141137) (lf 15101141137)) (node (lf 8121147479) (lf 891820484734795844) (lf 8121147479) (lf 8121147479))) (node (node (lf 2885804043) (lf 981891930814890000) (lf 97862440861738) (lf 2885804043)) (node (lf 16443187381) (lf 8043681215233716191248) (lf 16443187381) (lf 16443187381)) (node (lf 138003407855819) (lf 9150566950839874437184) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249050845) (lf 74769206771720) (lf 17249050845) (lf 17249050845))) (node (node (lf 1237139) (lf 837765199141748782) (lf 945863679793578052) (lf 1237139)) (node (lf 16980074653) (lf 8265069172313467502620) (lf 16980074653) (lf 16980074653)) (node (lf 1990887) (lf 1004413776705437704) (lf 1990887) (lf 1990887)) (node (lf 3244301) (lf 91262015537164) (lf 3244301) (lf 3244301))) (node (node (lf 1564827) (lf 927847087293972544) (lf 1564827) (lf 1564827)) (node (lf 8486466154191170060422) (lf 1080981565829988392) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1639378441600868452) (lf 107764957872164) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3375425) (lf 108856349114388) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630585349) (lf 3342709) (lf 107759387836452) (lf 4630585349)) (node (lf 1071961176664227982) (lf 6641530507245635469328) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8929206034056095482002) (lf 7600923349557583544374) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147509) (lf 1098986069003329604) (lf 8121147509) (lf 8121147509))) (node (node (lf 3154255887) (lf 819744752848519196) (lf 120952453791786) (lf 3154255887)) (node (lf 101717107957911) (lf 9298275985030361579536) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101305051) (lf 8855401035659521736776) (lf 15101305051) (lf 15101305051)) (node (lf 2056439) (lf 74772696563720) (lf 2056439) (lf 2056439))) (node (node (lf 1269787) (lf 864790095440904244) (lf 1269787) (lf 1269787)) (node (lf 1564859) (lf 1135002771930857512) (lf 1564859) (lf 1564859)) (node (lf 7315693605) (lf 107764957872140) (lf 7315693605) (lf 7315693605)) (node (lf 3473693) (lf 97859890659340) (lf 3473693) (lf 3473693))) (node (node (lf 10805813393) (lf 1080971125838446656) (lf 10805813393) (lf 10805813393)) (node (lf 13490512009) (lf 8264952088618760306734) (lf 13490512009) (lf 13490512009)) (node (lf 7584211053) (lf 134155384815652) (lf 7584211053) (lf 7584211053)) (node (lf 3260743) (lf 909828284765110292) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2617434119) (lf 3408255) (lf 134148203937828) (lf 2617434119)) (node (lf 63225878470707) (lf 1080943082922639376) (lf 63225878470707) (lf 63225878470707)) (node (lf 48934106488855) (lf 7379562422871689527354) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389615731) (lf 115461539430482) (lf 8389615731) (lf 8389615731))) (node (node (lf 10035172900632860393480) (lf 1134996726765027356) (lf 990889780731117618) (lf 10035172900632860393480)) (node (lf 66524816023607) (lf 7600842270470639566876) (lf 66524816023607) (lf 66524816023607)) (node (lf 794719) (lf 9150593980134220103758) (lf 794719) (lf 794719)) (node (lf 8658034785) (lf 7231925392399170682888) (lf 8658034785) (lf 8658034785))) (node (node (lf 14698111115) (lf 837769597188259894) (lf 14698111115) (lf 14698111115)) (node (lf 614467) (lf 1116992771199516712) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 134148203995148) (lf 15503777959) (lf 15503777959)) (node (lf 3326247) (lf 891820483057057804) (lf 3326247) (lf 3326247))) (node (node (lf 10773132748219717271556) (lf 1008916280780783688) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 129207314800843) (lf 9298059828740921819182) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846332147) (lf 1098983323579875366) (lf 16846332147) (lf 16846332147)) (node (lf 3162451) (lf 111056580591636) (lf 3162451) (lf 3162451)))) (node (node (node (lf 40133315338247) (lf 89619861667856) (lf 7305739406784581795878) (lf 40133315338247)) (node (lf 31339638579221) (lf 7896026197850478526480) (lf 31339638579221) (lf 31339638579221)) (node (lf 1549291054346977352) (lf 8855337980866691924032) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 16846250171) (lf 134148203995224) (lf 16846250171) (lf 16846250171))) (node (node (lf 12013756563) (lf 113260637044776) (lf 7748542339243313807416) (lf 12013756563)) (node (lf 1531963) (lf 7600923335263932383260) (lf 1531963) (lf 1531963)) (node (lf 1153045214564941984) (lf 9298240000213807661152) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3195139) (lf 74774039166984) (lf 3195139) (lf 3195139))) (node (node (lf 270359) (lf 1135014320695902262) (lf 270359) (lf 270359)) (node (lf 1613957) (lf 1135012667535654952) (lf 1613957) (lf 1613957)) (node (lf 1925227) (lf 115455096930324) (lf 1925227) (lf 1925227)) (node (lf 3375413) (lf 5905874964) (lf 3375413) (lf 3375413))) (node (node (lf 100617059360903) (lf 1080977173353726030) (lf 100617059360903) (lf 100617059360903)) (node (lf 8781650092016033906830) (lf 7896071253637961613364) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724918087124272316468) (lf 1004413779524010034) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 3244381) (lf 990883183660941348) (lf 3244381) (lf 3244381)))))) (node (node (node (node (node (lf 90117) (lf 3440993) (lf 107756703268900) (lf 90117)) (node (lf 1035927981061849222) (lf 981902377450422358) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15101190345) (lf 9298023803242437673012) (lf 15101190345) (lf 15101190345)) (node (lf 16980549875) (lf 122607492759602) (lf 16980549875) (lf 16980549875))) (node (node (lf 9740205152083120300036) (lf 878301992559493136) (lf 9002839861568947552294) (lf 9740205152083120300036)) (node (lf 31339638464533) (lf 7379535378184181071888) (lf 31339638464533) (lf 31339638464533)) (node (lf 67626206978123) (lf 8265069192104676802624) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727732019293) (lf 1099000919389798492) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 29139004465157) (lf 123156241842216) (lf 945857084065988664) (lf 29139004465157)) (node (lf 11585104751532957843482) (lf 9150449837458353291292) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 942183) (lf 122606687084582) (lf 942183) (lf 942183)) (node (lf 3318163) (lf 91262015406092) (lf 3318163) (lf 3318163))) (node (node (lf 188431) (lf 963877535123947578) (lf 188431) (lf 188431)) (node (lf 56630687883271) (lf 1080973869248479272) (lf 56630687883271) (lf 56630687883271)) (node (lf 8255266859) (lf 120952655151124) (lf 8255266859) (lf 8255266859)) (node (lf 3473719) (lf 801731996492808212) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1335431) (lf 3342701) (lf 891813885987192868) (lf 1335431)) (node (lf 10994736881380117200906) (lf 1080987068958376032) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 50033618214931) (lf 8855419039062914973748) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986667575) (lf 945863680263340100) (lf 7986667575) (lf 7986667575))) (node (node (lf 111061010333835) (lf 1116982327450206224) (lf 101160975794218) (lf 111061010333835)) (node (lf 65424767508531) (lf 8043744265628499492880) (lf 65424767508531) (lf 65424767508531)) (node (lf 9224371956933029675162) (lf 9150666030031676768320) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007735) (lf 882780298318872584) (lf 1007735) (lf 1007735))) (node (node (lf 14429642899) (lf 927837191689322542) (lf 1098986069003436100) (lf 14429642899)) (node (lf 2072769) (lf 8855419025868775440412) (lf 2072769) (lf 2072769)) (node (lf 1990851) (lf 1098953083654496264) (lf 1990851) (lf 1990851)) (node (lf 3408145) (lf 111055640756236) (lf 3408145) (lf 3408145))) (node (node (lf 1564815) (lf 981890277923356707) (lf 1564815) (lf 1564815)) (node (lf 40136939708425) (lf 1117012562409111592) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449731119) (lf 111057050353700) (lf 7449731119) (lf 7449731119)) (node (lf 3522881) (lf 828760191729549332) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630683653) (lf 3539321) (lf 108858899480612) (lf 4630683653)) (node (lf 1974465) (lf 8855139796094808195088) (lf 1974465) (lf 1974465)) (node (lf 134155184259268) (lf 9298023804341949300790) (lf 134155184259268) (lf 134155184259268)) (node (lf 8120901689) (lf 1004423676470984774) (lf 8120901689) (lf 8120901689))) (node (node (lf 5301985295) (lf 900827138327379996) (lf 828760193877082162) (lf 5301985295)) (node (lf 135801968418983) (lf 864776894657396764) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980353243) (lf 9150566955237920948296) (lf 16980353243) (lf 16980353243)) (node (lf 2023647) (lf 6789149491433807593480) (lf 2023647) (lf 2023647))) (node (node (lf 3959644179) (lf 963877534721294388) (lf 3959644179) (lf 3959644179)) (node (lf 1441222253865320504) (lf 963869282075574312) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 16376438980) (lf 115461539381260) (lf 16376438980) (lf 16376438980)) (node (lf 3473695) (lf 990889780730806284) (lf 3473695) (lf 3473695))) (node (node (lf 15100813457) (lf 1135012667535654947) (lf 15100813457) (lf 15100813457)) (node (lf 50033081278475) (lf 7379535394676855488558) (lf 50033081278475) (lf 50033081278475)) (node (lf 1990771) (lf 1004403883113906214) (lf 1990771) (lf 1990771)) (node (lf 3195211) (lf 891820483057057812) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10134560903) (lf 89620667195420) (lf 828753594659717158) (lf 10134560903)) (node (lf 102816619602099) (lf 7084360451406527102992) (lf 102816619602099) (lf 102816619602099)) (node (lf 103367511432038939215052822) (lf 8855301948771138011194) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8255332411) (lf 122609640243282) (lf 8255332411) (lf 8255332411))) (node (node (lf 9731956873) (lf 98960543219752) (lf 7305793459875714990136) (lf 9731956873)) (node (lf 66524816023593) (lf 7896017197248293535772) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827035) (lf 9298140915524447191126) (lf 1827035) (lf 1827035)) (node (lf 17249050873) (lf 7305793433487435923464) (lf 17249050873) (lf 17249050873))) (node (node (lf 51129237069845) (lf 927841589735833654) (lf 51129237069845) (lf 51129237069845)) (node (lf 1728707) (lf 963872580610506792) (lf 1728707) (lf 1728707)) (node (lf 8121098341) (lf 122606686879764) (lf 8121098341) (lf 8121098341)) (node (lf 3309867) (lf 108857557303308) (lf 3309867) (lf 3309867))) (node (node (lf 1368103) (lf 1117002669690388552) (lf 1368103) (lf 1368103)) (node (lf 14765605060) (lf 9298167915131978907694) (lf 14765605060) (lf 14765605060)) (node (lf 16846315731) (lf 107758515421226) (lf 16846315731) (lf 16846315731)) (node (lf 3424599) (lf 134148203937812) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 155655) (lf 3539297) (lf 5905924132) (lf 155655)) (node (lf 2751782949) (lf 1080981569252753494) (lf 2751782949) (lf 2751782949)) (node (lf 1843401) (lf 8855337974269622157364) (lf 1843401) (lf 1843401)) (node (lf 136905641205941) (lf 1004410481391730744) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 13490004101) (lf 864770297789153296) (lf 891803992932794406) (lf 13490004101)) (node (lf 11363446580124630417428) (lf 7896071233846752313360) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 104575551798932480008470554) (lf 8043744292016778559552) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 14020102025499227619420) (lf 747672307484426248) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10182836931262867980292) (lf 136350381572136) (lf 9003002001051137835064) (lf 10182836931262867980292)) (node (lf 138001260109979) (lf 8043681221830785957916) (lf 138001260109979) (lf 138001260109979)) (node (lf 106994141370981130044981282) (lf 12818571352) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490055) (lf 108856348934156) (lf 3490055) (lf 3490055))) (node (node (lf 1319067) (lf 1080966176089964602) (lf 1319067) (lf 1319067)) (node (lf 118211393167559) (lf 981897974504865832) (lf 118211393167559) (lf 118211393167559)) (node (lf 137454927306954) (lf 134155384815636) (lf 137454927306954) (lf 137454927306954)) (node (lf 3359035) (lf 91265370996756) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335443) (lf 3482023) (lf 990893079265738788) (lf 1335443)) (node (lf 61026049810471) (lf 1135030264486920288) (lf 61026049810471) (lf 61026049810471)) (node (lf 12470512451469747699730) (lf 9150593965840568942644) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130743) (lf 122608700555332) (lf 16712130743) (lf 16712130743))) (node (node (lf 1206973497100812292) (lf 85764591607836) (lf 891820483057057834) (lf 1206973497100812292)) (node (lf 65424633258023) (lf 8855419019271705673744) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725987057755) (lf 8043708267617806041160) (lf 68725987057755) (lf 68725987057755)) (node (lf 909375) (lf 1098953083653881864) (lf 909375) (lf 909375))) (node (node (lf 12416376969) (lf 1008901984982138926) (lf 1098987168514900038) (lf 12416376969)) (node (lf 1135012671697354908) (lf 9150666010240467468316) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 1876069) (lf 12818087948) (lf 1876069) (lf 1876069)) (node (lf 3522833) (lf 7248052236) (lf 3522833) (lf 3522833))) (node (node (lf 2214830097) (lf 1008911876090232867) (lf 2214830097) (lf 2214830097)) (node (lf 5973286981) (lf 1135030259721961512) (lf 5973286981) (lf 5973286981)) (node (lf 16040943823) (lf 14965997604) (lf 16040943823) (lf 16040943823)) (node (lf 3227973) (lf 945853783786012692) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1105927) (lf 3391869) (lf 990902974870536228) (lf 1105927)) (node (lf 1466419) (lf 819734300642836496) (lf 1466419) (lf 1466419)) (node (lf 134155184259268) (lf 9150485880549023481910) (lf 134155184259268) (lf 134155184259268)) (node (lf 140754200477940) (lf 945866978798223434) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 13892706443) (lf 981874339434151964) (lf 882803389405626418) (lf 13892706443)) (node (lf 9076653869361651826838) (lf 981870486713860124) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980386013) (lf 9298167929425630068808) (lf 16980386013) (lf 16980386013)) (node (lf 9445859000902036996286) (lf 747672312182259720) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10537361555) (lf 1008913530995081268) (lf 10537361555) (lf 10537361555)) (node (lf 17248559289) (lf 1116991671687872552) (lf 17248559289) (lf 17248559289)) (node (lf 7986798663) (lf 12818513932) (lf 7986798663) (lf 7986798663)) (node (lf 3195173) (lf 891813885987192844) (lf 3195173) (lf 3195173))) (node (node (lf 319523) (lf 963880277192015907) (lf 319523) (lf 319523)) (node (lf 12175328519691862294538) (lf 8855301942174068244526) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7852679219) (lf 1004413778718703654) (lf 7852679219) (lf 7852679219)) (node (lf 3342667) (lf 1098986069003108372) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13355835527) (lf 105564055560256) (lf 7231925408891845099558) (lf 13355835527)) (node (lf 6863008549520194945170) (lf 8043591143241168617488) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1108007568553853078) (lf 8855337977568157040698) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599027) (lf 120952655151192) (lf 16980599027) (lf 16980599027))) (node (node (lf 1812111379) (lf 105564055535656) (lf 8117450199120411656248) (lf 1812111379)) (node (lf 12953526455) (lf 9150395794262824747036) (lf 12953526455) (lf 12953526455)) (node (lf 12987084341976450695256) (lf 9298276023513268551766) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 17249018081) (lf 891787498916200456) (lf 17249018081) (lf 17249018081))) (node (node (lf 51129237020685) (lf 981891933365026870) (lf 51129237020685) (lf 51129237020685)) (node (lf 11953940559313576148996) (lf 900825483422728232) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8121098281) (lf 107764957872148) (lf 8121098281) (lf 8121098281)) (node (lf 3440943) (lf 2818867220) (lf 3440943) (lf 3440943))) (node (node (lf 56628540203047) (lf 1135017065582231619) (lf 56628540203047) (lf 56628540203047)) (node (lf 12322920488879339946054) (lf 9150404814656219037748) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 68727597867123) (lf 12818513962) (lf 68727597867123) (lf 68727597867123)) (node (lf 3211609) (lf 91262283989028) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211625) (lf 882803388063301668) (lf 77978150488493595035746308)) (node (lf 3825541157) (lf 1135024766928781398) (lf 3825541157) (lf 3825541157)) (node (lf 1843345) (lf 8265069185507607035956) (lf 1843345) (lf 1843345)) (node (lf 9298276040563618513076) (lf 122607895248952) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1006739467) (lf 927848735286345744) (lf 828760191729549354) (lf 1006739467)) (node (lf 12416622771) (lf 9150449830861283524624) (lf 12416622771) (lf 12416622771)) (node (lf 121510733439131) (lf 9298122889031309770816) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599029) (lf 74772696367112) (lf 16980599029) (lf 16980599029))) (node (node (lf 5838659603) (lf 138551552344104) (lf 9002902928456405270596) (lf 5838659603)) (node (lf 1532085) (lf 9298059818845317169180) (lf 1532085) (lf 1532085)) (node (lf 1876163) (lf 1004393985495842824) (lf 1876163) (lf 1876163)) (node (lf 3326217) (lf 120952453234700) (lf 3326217) (lf 3326217))) (node (node (lf 1826977) (lf 900825483422752832) (lf 1826977) (lf 1826977)) (node (lf 8486466157489772093634) (lf 1135020364117164072) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1639371844329750628) (lf 14965620772) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3506491) (lf 97859890659348) (lf 3506491) (lf 3506491)))) (node (node (node (lf 872488965) (lf 3195253) (lf 945863679390810148) (lf 872488965)) (node (lf 11745419407) (lf 1135039060579942512) (lf 11745419407) (lf 11745419407)) (node (lf 14430134419) (lf 9298276004821570879540) (lf 14430134419) (lf 14430134419)) (node (lf 16577781943) (lf 107759388057668) (lf 16577781943) (lf 16577781943))) (node (node (lf 1171471) (lf 783715955829489692) (lf 111056580591658) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 9150593946049359642640) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1567320846489067610) (lf 9298086864632337252424) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 2105583) (lf 828737101985251336) (lf 2105583) (lf 2105583))) (node (node (lf 12349259912) (lf 1135002774548742190) (lf 134148204101720) (lf 12349259912)) (node (lf 516151) (lf 837765192095219752) (lf 516151) (lf 516151)) (node (lf 827429) (lf 105015306240012) (lf 827429) (lf 827429)) (node (lf 3293461) (lf 882796790993436684) (lf 3293461) (lf 3293461))) (node (node (lf 6509830161) (lf 1080969471201902627) (lf 6509830161) (lf 6509830161)) (node (lf 12101460469257547055112) (lf 6862999539014284247086) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16040714415) (lf 14966161444) (lf 16040714415) (lf 16040714415)) (node (lf 3162439) (lf 1098976173398310932) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4764803079) (lf 3539325) (lf 990907372917112868) (lf 4764803079)) (node (lf 63225878454323) (lf 963849490866176016) (lf 63225878454323) (lf 63225878454323)) (node (lf 65426915254355) (lf 9150548930943806783542) (lf 65426915254355) (lf 65426915254355)) (node (lf 140754200477880) (lf 1004423676739420234) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 7600842263877932630150) (lf 1080953531236483100) (lf 9002902918560800620594) (lf 7600842263877932630150)) (node (lf 31339772813353) (lf 1134992876326158364) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810589) (lf 8043744299713359953998) (lf 1810589) (lf 1810589)) (node (lf 8658067553) (lf 74772696612872) (lf 8658067553) (lf 8658067553))) (node (node (lf 12550627475) (lf 1080971125033140276) (lf 12550627475) (lf 12550627475)) (node (lf 1597507) (lf 900819985864507432) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 122610311200780) (lf 16040911015) (lf 16040911015)) (node (lf 3326245) (lf 990893079265738764) (lf 3326245) (lf 3326245))) (node (node (lf 1466531) (lf 1008916274136809507) (lf 1466531) (lf 1466531)) (node (lf 13893197963) (lf 8043681231726390607918) (lf 13893197963) (lf 13893197963)) (node (lf 8255332403) (lf 1004423674323501094) (lf 8255332403) (lf 8255332403)) (node (lf 3457359) (lf 108858899480596) (lf 3457359) (lf 3457359)))) (node (node (node (lf 7305658333200028598407) (lf 136350381572163) (lf 801732000385220646) (lf 7305658333200028598407)) (node (lf 8929061901273685835922) (lf 9297969740255699828752) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526426882121) (lf 7896107289032050409536) (lf 66526426882121) (lf 66526426882121)) (node (lf 16846315739) (lf 7248535640) (lf 16846315739) (lf 16846315739))) (node (node (lf 5570453523) (lf 109962102112296) (lf 891813887195267128) (lf 5570453523)) (node (lf 16711622837) (lf 9150404801462079504412) (lf 16711622837) (lf 16711622837)) (node (lf 17248821469) (lf 9298239996915272777818) (lf 17248821469) (lf 17248821469)) (node (lf 9482761497348356702400) (lf 909801898767892488) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 14832378013) (lf 1080971125167358006) (lf 14832378013) (lf 14832378013)) (node (lf 15369576645) (lf 1008911876090232872) (lf 15369576645) (lf 15369576645)) (node (lf 13282196226605658701864) (lf 122608834625556) (lf 13282196226605658701864) (lf 13282196226605658701864)) (node (lf 3162419) (lf 108856349065236) (lf 3162419) (lf 3162419))) (node (node (lf 88859811084653856798556166) (lf 1008919577168183374) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893198023) (lf 9150422829054728552500) (lf 13893198023) (lf 13893198023)) (node (lf 68727329300533) (lf 882810542271004722) (lf 68727329300533) (lf 68727329300533)) (node (lf 3391835) (lf 891803990382395428) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335429) (lf 3195245) (lf 990889780730806308) (lf 1335429)) (node (lf 58827831894059) (lf 1080983770423492698) (lf 58827831894059) (lf 58827831894059)) (node (lf 16175079569) (lf 8855401024664405458996) (lf 16175079569) (lf 16175079569)) (node (lf 8121147447) (lf 1004411581708681284) (lf 8121147447) (lf 8121147447))) (node (node (lf 2885902347) (lf 1008895936393117712) (lf 1098976173398310954) (lf 2885902347)) (node (lf 134152768102578) (lf 8265042144118633463824) (lf 134152768102578) (lf 134152768102578)) (node (lf 120410684874907) (lf 9298140903429819285568) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980549853) (lf 747672307484491784) (lf 16980549853) (lf 16980549853))) (node (node (lf 1237127) (lf 864786796906020910) (lf 9002956971651933814852) (lf 1237127)) (node (lf 1581237) (lf 9150512887853136592924) (lf 1581237) (lf 1581237)) (node (lf 1892547) (lf 1004418174752014344) (lf 1892547) (lf 1892547)) (node (lf 3260685) (lf 97859890610188) (lf 3260685) (lf 3260685))) (node (node (lf 1826971) (lf 927847081589628992) (lf 1826971) (lf 1826971)) (node (lf 8486466157489704943750) (lf 1117010363385823272) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1957999) (lf 107758515421220) (lf 1957999) (lf 1957999)) (node (lf 3408193) (lf 111055640805396) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409392645) (lf 3252619) (lf 1098986069003108388) (lf 1409392645)) (node (lf 1581231) (lf 7084252365015470014480) (lf 1581231) (lf 1581231)) (node (lf 14832787653) (lf 7896071254737473241142) (lf 14832787653) (lf 14832787653)) (node (lf 8121147481) (lf 1099000917779185732) (lf 8121147481) (lf 8121147481))) (node (node (lf 5301739535) (lf 878301993364799516) (lf 7248478250) (lf 5301739535)) (node (lf 135802102669491) (lf 783712100156768284) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101305051) (lf 9150548940839411433544) (lf 15101305051) (lf 15101305051)) (node (lf 2056431) (lf 990866690986508296) (lf 2056431) (lf 2056431))) (node (node (lf 1946378259) (lf 878307492533633076) (lf 1946378259) (lf 1946378259)) (node (lf 1564855) (lf 819754091852234792) (lf 1564855) (lf 1564855)) (node (lf 7852564549) (lf 107758515421196) (lf 7852564549) (lf 7852564549)) (node (lf 3490077) (lf 101158828195852) (lf 3490077) (lf 3490077))) (node (node (lf 15100813469) (lf 1116998268757737507) (lf 15100813469) (lf 15100813469)) (node (lf 13490495625) (lf 9150395804158429397038) (lf 13490495625) (lf 13490495625)) (node (lf 8657969261) (lf 122606686912550) (lf 8657969261) (lf 8657969261)) (node (lf 3293511) (lf 101160975794196) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4764917767) (lf 3441023) (lf 120953527566372) (lf 4764917767)) (node (lf 63225878437907) (lf 1116971880478474256) (lf 63225878437907) (lf 63225878437907)) (node (lf 65426915254295) (lf 7600923351756606799930) (lf 65426915254295) (lf 65426915254295)) (node (lf 8389615723) (lf 122609640079442) (lf 8389615723) (lf 8389615723))) (node (node (lf 1224988445433233416) (lf 1135014318951071772) (lf 1098976173398622258) (lf 1224988445433233416)) (node (lf 66524279136297) (lf 6715425576528734748700) (lf 66524279136297) (lf 66524279136297)) (node (lf 778331) (lf 9298167932724164952142) (lf 778331) (lf 778331)) (node (lf 8658034753) (lf 801715506368626696) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698373275) (lf 864791194952532022) (lf 14698373275) (lf 14698373275)) (node (lf 680003) (lf 1135007169977434152) (lf 680003) (lf 680003)) (node (lf 1108016365720617126) (lf 12818087956) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424553) (lf 945863679390810124) (lf 3424553) (lf 3424553))) (node (node (lf 10773348927599102173218) (lf 1080973869248479267) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 8634058124478159274122) (lf 8265069182209072152622) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662547) (lf 1098969576328912934) (lf 16443662547) (lf 16443662547)) (node (lf 3195219) (lf 111057922768916) (lf 3195219) (lf 3195219)))) (node (node (node (lf 22541129293829) (lf 107212047712272) (lf 7453313359374526644262) (lf 22541129293829)) (node (lf 64325255864371) (lf 8043600150440423374864) (lf 64325255864371) (lf 64325255864371)) (node (lf 1549304248486510664) (lf 9150485886046581620800) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 16846119099) (lf 134155384815704) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161240211) (lf 113262784528424) (lf 909828285704781880) (lf 14161240211)) (node (lf 32439015923739) (lf 7896071240443822080028) (lf 32439015923739) (lf 32439015923739)) (node (lf 843877) (lf 9298276029010826690656) (lf 843877) (lf 843877)) (node (lf 3219847) (lf 1098953083654438920) (lf 3219847) (lf 3219847))) (node (node (lf 270351) (lf 864793393975787578) (lf 270351) (lf 270351)) (node (lf 1630279) (lf 927851479636181032) (lf 1630279) (lf 1630279)) (node (lf 7449976939) (lf 122609640030228) (lf 7449976939) (lf 7449976939)) (node (lf 3424565) (lf 120952453365780) (lf 3424565) (lf 3424565))) (node (node (lf 127005875364007) (lf 1117005968225271886) (lf 127005875364007) (lf 127005875364007)) (node (lf 1695945) (lf 8043645206227906461748) (lf 1695945) (lf 1695945)) (node (lf 13724936101522781798452) (lf 1004418177570586674) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 3277149) (lf 91266713174052) (lf 3277149) (lf 3277149)))))) (node (node (node (node (node (lf 155653) (lf 3473761) (lf 108856349114404) (lf 155653)) (node (lf 8486322024707295297670) (lf 981902379597906006) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893181585) (lf 7896107282434980642868) (lf 13893181585) (lf 13893181585)) (node (lf 16980582645) (lf 1099000916571226162) (lf 16980582645) (lf 16980582645))) (node (node (lf 9731907719) (lf 837759150552727568) (lf 882796792335859750) (lf 9731907719)) (node (lf 64325255864357) (lf 8264979093723850162192) (lf 64325255864357) (lf 64325255864357)) (node (lf 51133398212635) (lf 8855365002464456196160) (lf 51133398212635) (lf 51133398212635)) (node (lf 70926889558125) (lf 134148204101727) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1243008891726479364) (lf 123158389325864) (lf 990893079266000952) (lf 1243008891726479364)) (node (lf 12550824091) (lf 9298023790048298139676) (lf 12550824091) (lf 12550824091)) (node (lf 942187) (lf 122607492390962) (lf 942187) (lf 942187)) (node (lf 3326211) (lf 97859890479116) (lf 3326211) (lf 3326211))) (node (node (lf 778263) (lf 981886984287633466) (lf 778263) (lf 778263)) (node (lf 98531217821735768226848834) (lf 1117002666804314152) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7181262891) (lf 122610311200788) (lf 7181262891) (lf 7181262891)) (node (lf 3506487) (lf 828753594659684372) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1597575) (lf 3285391) (lf 909828284765110308) (lf 1597575)) (node (lf 90068884532267569981440010) (lf 1117015863829921888) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 63227757748243) (lf 9150566944242804670516) (lf 63227757748243) (lf 63227757748243)) (node (lf 16712130803) (lf 1004418178778546244) (lf 16712130803) (lf 16712130803))) (node (node (lf 15944059559947) (lf 1116999919636250640) (lf 990893079265738794) (lf 15944059559947)) (node (lf 31339772698647) (lf 8265105194513416765456) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956933029609626) (lf 9298239982621621616704) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007727) (lf 891787497707831304) (lf 1007727) (lf 1007727))) (node (node (lf 12282159239) (lf 927848737299611694) (lf 909835982286176326) (lf 12282159239)) (node (lf 1482909) (lf 9150566931048665137180) (lf 1482909) (lf 1482909)) (node (lf 1990819) (lf 12817956876) (lf 1990819) (lf 1990819)) (node (lf 3440913) (lf 115454224138252) (lf 3440913) (lf 3440913))) (node (node (lf 1826959) (lf 981890282822516800) (lf 1826959) (lf 1826959)) (node (lf 5973286983) (lf 1135026961187029032) (lf 5973286983) (lf 5973286983)) (node (lf 16175194347) (lf 122609103093796) (lf 16175194347) (lf 16175194347)) (node (lf 3547567) (lf 882803388063301652) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 1098987168514752548) (lf 4630814725)) (node (lf 1974417) (lf 9150287701274697891856) (lf 1974417) (lf 1974417)) (node (lf 14765670596) (lf 8043681236124437119030) (lf 14765670596) (lf 14765670596)) (node (lf 113643749955258445950812216) (lf 122608834936902) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 9731956875) (lf 927831143905607708) (lf 828760195219259442) (lf 9731956875)) (node (lf 7010591510958326464662) (lf 900805692213231644) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853149) (lf 9298140907827865796680) (lf 14832853149) (lf 14832853149)) (node (lf 2023615) (lf 7231871349203642138632) (lf 2023615) (lf 2023615))) (node (node (lf 6107127827) (lf 981883685752750132) (lf 6107127827) (lf 6107127827)) (node (lf 11806492703664705568800) (lf 981883680853491752) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892455) (lf 115455096930316) (lf 1892455) (lf 1892455)) (node (lf 3490079) (lf 97863783038988) (lf 3490079) (lf 3490079))) (node (node (lf 15101075617) (lf 1135012670153392192) (lf 15101075617) (lf 15101075617)) (node (lf 12175328519692063694914) (lf 7379562416274619760686) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7986913395) (lf 882796792805621798) (lf 7986913395) (lf 7986913395)) (node (lf 3244363) (lf 945863679390810132) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11208302727) (lf 10939293736) (lf 882796790993469478) (lf 11208302727)) (node (lf 133602945179827) (lf 7379508356586416799760) (lf 133602945179827) (lf 133602945179827)) (node (lf 1108007568553951430) (lf 9150449853951027707962) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8255266907) (lf 1098993770618060882) (lf 8255266907) (lf 8255266907))) (node (node (lf 1187977) (lf 100066497314856) (lf 7453367412465659838520) (lf 1187977)) (node (lf 11511056563710617616424) (lf 8043591149838238384156) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1827031) (lf 8855446079352376918102) (lf 1827031) (lf 1827031)) (node (lf 17249050865) (lf 882780299661443080) (lf 17249050865) (lf 17249050865))) (node (node (lf 51129237069837) (lf 963870386754863158) (lf 51129237069837) (lf 51129237069837)) (node (lf 1613893) (lf 1008908577555300392) (lf 1613893) (lf 1613893)) (node (lf 7584129065) (lf 14965620756) (lf 7584129065) (lf 7584129065)) (node (lf 3326251) (lf 108858899480588) (lf 3326251) (lf 3326251))) (node (node (lf 30239724216359) (lf 1117002666804314179) (lf 30239724216359) (lf 30239724216359)) (node (lf 1695823) (lf 9150666020136072118318) (lf 1695823) (lf 1695823)) (node (lf 16846315699) (lf 122608700391466) (lf 16846315699) (lf 16846315699)) (node (lf 3473751) (lf 120953527566356) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 548871) (lf 3162467) (lf 7248101412) (lf 548871)) (node (lf 31338833174537) (lf 1117010366271782998) (lf 31338833174537) (lf 31338833174537)) (node (lf 1974473) (lf 9150485879449511854132) (lf 1974473) (lf 1974473)) (node (lf 16712114357) (lf 1004411580903374904) (lf 16712114357) (lf 16712114357))) (node (node (lf 13490069641) (lf 878307490117713936) (lf 9002902911963730853926) (lf 13490069641)) (node (lf 11363716797751741530148) (lf 8043645186436697161744) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 104576584825608357357961242) (lf 8265105220901695832128) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020102025499227553884) (lf 74769609359368) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1243022086335799300) (lf 138546786926627) (lf 1098979471933669432) (lf 1243022086335799300)) (node (lf 1126004372998078618) (lf 8265042150715703230492) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892581) (lf 122604673466376) (lf 1892581) (lf 1892581)) (node (lf 3178761) (lf 111055640625164) (lf 3178761) (lf 3178761))) (node (node (lf 1319063) (lf 1116994973108994106) (lf 1319063) (lf 1319063)) (node (lf 127008023060679) (lf 1008919572671741992) (lf 127008023060679) (lf 127008023060679)) (node (lf 68727060930667) (lf 105014500835364) (lf 68727060930667) (lf 68727060930667)) (node (lf 3391803) (lf 990883183660941332) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597587) (lf 3506545) (lf 101162317971492) (lf 1597587)) (node (lf 61026049810447) (lf 1117024659922944112) (lf 61026049810447) (lf 61026049810447)) (node (lf 12470512453668770955282) (lf 9298167918430513791028) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577880279) (lf 990899676537126980) (lf 16577880279) (lf 16577880279))) (node (node (lf 1206980094371930122) (lf 89620666974236) (lf 945863679390810154) (lf 1206980094371930122)) (node (lf 65424633258007) (lf 9150566924451595370512) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332555816989) (lf 8265069196502723313736) (lf 53332555816989) (lf 53332555816989)) (node (lf 115457138689183988937637950) (lf 747672307484622856) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12416458889) (lf 1008913530592428078) (lf 990900776921169990) (lf 12416458889)) (node (lf 1564735) (lf 9298239962830412316700) (lf 1564735) (lf 1564735)) (node (lf 893029) (lf 14965571596) (lf 893029) (lf 893029)) (node (lf 3178773) (lf 134148203511820) (lf 3178773) (lf 3178773))) (node (node (lf 4362346525) (lf 1008911880586788928) (lf 4362346525) (lf 4362346525)) (node (lf 48933166948361) (lf 1117024657037197352) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943791) (lf 120952655151140) (lf 16040943791) (lf 16040943791)) (node (lf 3260741) (lf 97862440861716) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1006706695) (lf 3416479) (lf 111057922768932) (lf 1006706695)) (node (lf 32439284441139) (lf 837748699420753936) (lf 32439284441139) (lf 32439284441139)) (node (lf 16376365252) (lf 9298059833138968330294) (lf 16376365252) (lf 16376365252)) (node (lf 1153058410315284664) (lf 1004418179181199434) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 11745222791) (lf 981891931620196380) (lf 882803390747803698) (lf 11745222791)) (node (lf 9076653868811560468630) (lf 1008892084880736284) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101304989) (lf 9150666034429723279432) (lf 15101304989) (lf 15101304989)) (node (lf 2105473) (lf 9002758780282980319240) (lf 2105473) (lf 2105473))) (node (node (lf 10537361547) (lf 1080962874132037667) (lf 10537361547) (lf 10537361547)) (node (lf 1581217) (lf 1135006070465789992) (lf 1581217) (lf 1581217)) (node (lf 7986798631) (lf 6376062988) (lf 7986798631) (lf 7986798631)) (node (lf 3227941) (lf 909828284765110284) (lf 3227941) (lf 3227941))) (node (node (lf 352291) (lf 963880282359513160) (lf 352291) (lf 352291)) (node (lf 99740291233317385788735498) (lf 9150449847353957941294) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986896979) (lf 945860936248999974) (lf 7986896979) (lf 7986896979)) (node (lf 3359055) (lf 909835981346619412) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11208417415) (lf 109964249595939) (lf 7748434242956652068902) (lf 11208417415)) (node (lf 8929061901273753084066) (lf 8264952072126085890064) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9076798001593970114710) (lf 9150485882748046737466) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599019) (lf 122610311200856) (lf 16980599019) (lf 16980599019))) (node (node (lf 3422724115) (lf 105557613084712) (lf 882806689282687032) (lf 3422724115)) (node (lf 136902151184567) (lf 9297969746852769595420) (lf 136902151184567) (lf 136902151184567)) (node (lf 106390194929471084095537184) (lf 8855446081551400173658) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17249018049) (lf 8117459179931387346952) (lf 17249018049) (lf 17249018049))) (node (node (lf 10478164982626875818004) (lf 1008906383028650038) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 11953940559313576148996) (lf 927847081589604392) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7583899689) (lf 107758515421204) (lf 7583899689) (lf 7583899689)) (node (lf 3457327) (lf 97859890610196) (lf 3457327) (lf 3457327))) (node (node (lf 56628003266567) (lf 1135017070347386952) (lf 56628003266567) (lf 56628003266567)) (node (lf 12322848423038629232654) (lf 9297978767246163886132) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 66528306159669) (lf 14965997610) (lf 66528306159669) (lf 66528306159669)) (node (lf 3277145) (lf 801731996492808228) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1106053) (lf 3309929) (lf 891810587452260388) (lf 1106053)) (node (lf 2751766537) (lf 1008926174237950042) (lf 2751766537) (lf 2751766537)) (node (lf 1974417) (lf 9150512901047276126260) (lf 1974417) (lf 1974417)) (node (lf 2023543) (lf 990893079265796152) (lf 2023543) (lf 2023543))) (node (node (lf 2885787659) (lf 963859940119330832) (lf 882803388063301674) (lf 2885787659)) (node (lf 134702591025331) (lf 9298023783451228373008) (lf 134702591025331) (lf 134702591025331)) (node (lf 138003542139083) (lf 8265123235300205346880) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599005) (lf 74774038544392) (lf 16980599005) (lf 16980599005))) (node (node (lf 5838659591) (lf 810743601377476654) (lf 7748542345840383574084) (lf 5838659591)) (node (lf 1532061) (lf 7896134290838605381660) (lf 1532061) (lf 1532061)) (node (lf 1876131) (lf 1004410478170505224) (lf 1876131) (lf 1876131)) (node (lf 3178765) (lf 7247921164) (lf 3178765) (lf 3178765))) (node (node (lf 1269911) (lf 900827140743299136) (lf 1269911) (lf 1269911)) (node (lf 7896134315035445444742) (lf 981902372551442472) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1639378441600868458) (lf 122607492284452) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3522875) (lf 101158828195860) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409359877) (lf 3277173) (lf 107758045659172) (lf 1409359877)) (node (lf 16040452263) (lf 1135043456478969976) (lf 16040452263) (lf 16040452263)) (node (lf 16309248211) (lf 9150422830154240180278) (lf 16309248211) (lf 16309248211)) (node (lf 16577650871) (lf 122608700719172) (lf 16577650871) (lf 16577650871))) (node (node (lf 1140973579) (lf 810737553593761820) (lf 990902974870536234) (lf 1140973579)) (node (lf 93696104730989123407757334) (lf 9298167898639304491024) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1567305453124927516) (lf 8043744296414825070664) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 2105567) (lf 882780298319003656) (lf 2105567) (lf 2105567))) (node (node (lf 101165808402568) (lf 819754099167117364) (lf 101165808402568) (lf 101165808402568)) (node (lf 516143) (lf 864786790262095912) (lf 516143) (lf 516143)) (node (lf 7852630117) (lf 122607492284428) (lf 7852630117) (lf 7852630117)) (node (lf 3326229) (lf 990883183660941324) (lf 3326229) (lf 3326229))) (node (node (lf 6510092321) (lf 1080969474624847936) (lf 6510092321) (lf 6510092321)) (node (lf 13490512069) (lf 7084360467899201519662) (lf 13490512069) (lf 13490512069)) (node (lf 8855513644349823500462) (lf 134153237332004) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3211591) (lf 882806686598234132) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2617368583) (lf 3359103) (lf 120952453791780) (lf 2617368583)) (node (lf 63225475784723) (lf 981863889644093456) (lf 63225475784723) (lf 63225475784723)) (node (lf 48934106587159) (lf 9150593966940080570422) (lf 48934106587159) (lf 48934106587159)) (node (lf 140754200461496) (lf 111057922941002) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1187857) (lf 1080971123422527516) (lf 909824988512075826) (lf 1187857)) (node (lf 66524279136309) (lf 6641611578635998052380) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980353181) (lf 8265105228598277226574) (lf 16980353181) (lf 16980353181)) (node (lf 8658067521) (lf 990866690986557448) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698111123) (lf 1135006073083625524) (lf 14698111123) (lf 14698111123)) (node (lf 565315) (lf 1008906378532012072) (lf 565315) (lf 565315)) (node (lf 16577781959) (lf 7248535564) (lf 16577781959) (lf 16577781959)) (node (lf 3162407) (lf 101162317971468) (lf 3162407) (lf 3162407))) (node (node (lf 29139809902597) (lf 1008916278633300040) (lf 29139809902597) (lf 29139809902597)) (node (lf 15772377291) (lf 8265042160611307880494) (lf 15772377291) (lf 15772377291)) (node (lf 7718199347) (lf 105014501408806) (lf 7718199347) (lf 7718199347)) (node (lf 3490127) (lf 1098987168514752532) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1122313) (lf 734172510832263184) (lf 9002812839971183280166) (lf 1122313)) (node (lf 1482805) (lf 7084369458605781860368) (lf 1482805) (lf 1482805)) (node (lf 66526963769417) (lf 8043681241621995257920) (lf 66526963769417) (lf 66526963769417)) (node (lf 16846315707) (lf 14966161496) (lf 16846315707) (lf 16846315707))) (node (node (lf 12013723795) (lf 109955995164712) (lf 8117459206319666413624) (lf 12013723795)) (node (lf 16711688377) (lf 7379535384781250838556) (lf 16711688377) (lf 16711688377)) (node (lf 15101304993) (lf 9298276025712291807322) (lf 15101304993) (lf 15101304993)) (node (lf 3162371) (lf 945830694444744712) (lf 3162371) (lf 3162371))) (node (node (lf 120957017759898) (lf 1116992774085738550) (lf 120957017759898) (lf 120957017759898)) (node (lf 13490495621) (lf 1080969471201902632) (lf 13490495621) (lf 13490495621)) (node (lf 13282160192310947151912) (lf 111057050353684) (lf 13282160192310947151912) (lf 13282160192310947151912)) (node (lf 3227955) (lf 111055640756244) (lf 3227955) (lf 3227955))) (node (node (lf 88859811120682653817520134) (lf 1008919579315667022) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16040714443) (lf 7379562419573154644020) (lf 16040714443) (lf 16040714443)) (node (lf 13724936103172250681444) (lf 1004410480989077554) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3490139) (lf 945847186716147748) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1597573) (lf 3244397) (lf 97863783039012) (lf 1597573)) (node (lf 10994520702000933650442) (lf 1135026963804553306) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1080987069697294480) (lf 9150548929844295155764) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 7986896983) (lf 909834883244310596) (lf 7986896983) (lf 7986896983))) (node (node (lf 5033517067) (lf 1008913528579162128) (lf 882806686598234154) (lf 5033517067)) (node (lf 1499191) (lf 8855337954478412857360) (lf 1499191) (lf 1499191)) (node (lf 138003407790235) (lf 8855446067257749012544) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153060609606975708) (lf 74769609424904) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1499287) (lf 878307492130979886) (lf 990899676335767620) (lf 1499287)) (node (lf 12953493661) (lf 8043744272225569259548) (lf 12953493661) (lf 12953493661)) (node (lf 1892515) (lf 122604674023432) (lf 1892515) (lf 1892515)) (node (lf 3293453) (lf 101158828146700) (lf 3293453) (lf 3293453))) (node (node (lf 1237135) (lf 927848738507571264) (lf 1237135) (lf 1237135)) (node (lf 1646665) (lf 1135024762163740712) (lf 1646665) (lf 1646665)) (node (lf 7584211023) (lf 122608700391460) (lf 7584211023) (lf 7584211023)) (node (lf 3440961) (lf 115454224187412) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483134469) (lf 3375481) (lf 909835981346619428) (lf 2483134469)) (node (lf 1433745) (lf 7379400270195359711248) (lf 1433745) (lf 1433745)) (node (lf 16443482323) (lf 8265006136212335362102) (lf 16443482323) (lf 16443482323)) (node (lf 8121131097) (lf 1004413780866187334) (lf 8121131097) (lf 8121131097))) (node (node (lf 5301723147) (lf 837759151358033948) (lf 7231952437086679138354) (lf 5301723147)) (node (lf 101717107859607) (lf 810733698323644444) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709890977949) (lf 9298122893429356281928) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056415) (lf 74774038741000) (lf 2056415) (lf 2056415))) (node (node (lf 1946378251) (lf 900827139937992756) (lf 1946378251) (lf 1946378251)) (node (lf 1564847) (lf 864790088797028392) (lf 1564847) (lf 1564847)) (node (lf 7852564517) (lf 122608700391436) (lf 7852564517) (lf 7852564517)) (node (lf 3522845) (lf 111055640805388) (lf 3522845) (lf 3522845))) (node (node (lf 1319057) (lf 1116998271643877440) (lf 1319057) (lf 1319057)) (node (lf 110514207752328) (lf 9297969756748374245422) (lf 110514207752328) (lf 110514207752328)) (node (lf 1657395039200723052) (lf 860285396503117862) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3342663) (lf 990893079265738772) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4765048839) (lf 3473791) (lf 1098999263142838308) (lf 4765048839)) (node (lf 92487031301390908245950482) (lf 1134986279256391696) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 65426781003847) (lf 7896071256936496496698) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615707) (lf 990907373118521426) (lf 8389615707) (lf 8389615707))) (node (node (lf 1224996691971784716) (lf 95668450738216) (lf 990889781804892210) (lf 1224996691971784716)) (node (lf 35737953542185) (lf 7084360458003596869660) (lf 35737953542185) (lf 35737953542185)) (node (lf 778327) (lf 9298276019115222040654) (lf 778327) (lf 778327)) (node (lf 8657969249) (lf 9002812823478508863496) (lf 8657969249) (lf 8657969249))) (node (node (lf 8043618171440365453450) (lf 878307492667850806) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1614019) (lf 864793387331960872) (lf 1614019) (lf 1614019)) (node (lf 8121098343) (lf 6375637012) (lf 8121098343) (lf 8121098343)) (node (lf 3162411) (lf 107758045659148) (lf 3162411) (lf 3162411))) (node (node (lf 10773348921001831055364) (lf 1080973872671359048) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1663173) (lf 9298086850338686091310) (lf 1663173) (lf 1663173)) (node (lf 16443662515) (lf 1099000915765919782) (lf 16443662515) (lf 16443662515)) (node (lf 3227987) (lf 1098989367538040852) (lf 3227987) (lf 3227987)))) (node (node (node (lf 40133315338245) (lf 783715955024183312) (lf 828753596807315494) (lf 40133315338245)) (node (lf 29140480991253) (lf 8264961079325340647440) (lf 29140480991253) (lf 29140480991253)) (node (lf 1549304248956297288) (lf 9298059838636526469184) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 9298289549712696230074) (lf 120953527591004) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14161436819) (lf 117658683621416) (lf 8117477220718175928376) (lf 14161436819)) (node (lf 67623924949035) (lf 8043645193033766928412) (lf 67623924949035) (lf 67623924949035)) (node (lf 876645) (lf 9298276037806919712880) (lf 876645) (lf 876645)) (node (lf 3227907) (lf 990866692060708872) (lf 3227907) (lf 3227907))) (node (node (lf 221207) (lf 878307492936286266) (lf 221207) (lf 221207)) (node (lf 47834058006599) (lf 963880277192015912) (lf 47834058006599) (lf 47834058006599)) (node (lf 8255283307) (lf 12818513940) (lf 8255283307) (lf 8255283307)) (node (lf 3359031) (lf 7248052244) (lf 3359031) (lf 3359031))) (node (node (lf 819750800901554310) (lf 1117005965339246659) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1843407) (lf 8265006135112823734324) (lf 1843407) (lf 1843407)) (node (lf 13724936103172250566708) (lf 105015306551346) (lf 13724936103172250566708) (lf 13724936103172250566708)) (node (lf 3318163) (lf 1098969576328445988) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286725) (lf 3490145) (lf 111055640805412) (lf 286725)) (node (lf 31338833174565) (lf 1008923975214694486) (lf 31338833174565) (lf 31338833174565)) (node (lf 16175079631) (lf 8043681235024925491252) (lf 16175079631) (lf 16175079631)) (node (lf 139104933028021) (lf 882806686598291512) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 13490004103) (lf 864770297587589136) (lf 882796793678037030) (lf 13490004103)) (node (lf 64325255864341) (lf 7379562399781945344016) (lf 64325255864341) (lf 64325255864341)) (node (lf 67626072694859) (lf 9150512907644345892928) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727329366109) (lf 74768132964360) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1243022086335799314) (lf 131952334995496) (lf 101162318233656) (lf 1243022086335799314)) (node (lf 16845856947) (lf 7600959364060951412764) (lf 16845856947) (lf 16845856947)) (node (lf 942147) (lf 107764958093380) (lf 942147) (lf 942147)) (node (lf 3350935) (lf 101158828015628) (lf 3350935) (lf 3350935))) (node (node (lf 516111) (lf 1008908582051905594) (lf 516111) (lf 516111)) (node (lf 98531217785703672605851654) (lf 1135017065582231592) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943819) (lf 7248535572) (lf 16040943819) (lf 16040943819)) (node (lf 3522871) (lf 882796790993436692) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1204363) (lf 3375473) (lf 945857082320945188) (lf 1204363)) (node (lf 1433647) (lf 1117015865977405536) (lf 1433647) (lf 1433647)) (node (lf 12470512453668972421186) (lf 9298140896832749518900) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712130791) (lf 107758045659199) (lf 16712130791) (lf 16712130791))) (node (node (lf 15944059559941) (lf 1134996725959720976) (lf 101162317971498) (lf 15944059559941)) (node (lf 65424767508519) (lf 9298122862643030704144) (lf 65424767508519) (lf 65424767508519)) (node (lf 9224371956382669815962) (lf 9298276011418640646208) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007679) (lf 74772696432648) (lf 1007679) (lf 1007679))) (node (node (lf 14429642887) (lf 963865988708352046) (lf 990900775847395398) (lf 14429642887)) (node (lf 2072757) (lf 9150593952646429409308) (lf 2072757) (lf 2072757)) (node (lf 1597603) (lf 6375505932) (lf 1597603) (lf 1597603)) (node (lf 3457297) (lf 5905874956) (lf 3457297) (lf 3457297))) (node (node (lf 8191210140627507527822) (lf 981890277923381312) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 48933166964745) (lf 1080987063388209192) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175194343) (lf 122609640030244) (lf 16175194343) (lf 16175194343)) (node (lf 3178821) (lf 891810587452260372) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221568645) (lf 3219847) (lf 945866977925742628) (lf 13221568645)) (node (lf 16174817425) (lf 9297861653864642740240) (lf 16174817425) (lf 16174817425)) (node (lf 16376365266) (lf 8265042165009354391606) (lf 16376365266) (lf 16376365266)) (node (lf 136905775554745) (lf 1098987173548294214) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 11745239183) (lf 927848736091652124) (lf 7305793456577180106802) (lf 11745239183)) (node (lf 9076653869361651925158) (lf 927827290380107804) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103053766813) (lf 8855446071655795523656) (lf 139103053766813) (lf 139103053766813)) (node (lf 1958111) (lf 747672310840082440) (lf 1958111) (lf 1958111))) (node (node (lf 6107127819) (lf 981891933230809140) (lf 6107127819) (lf 6107127819)) (node (lf 1441222253865320480) (lf 1008905279020367912) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 843847) (lf 122609640030220) (lf 843847) (lf 843847)) (node (lf 3522847) (lf 1098976173398310924) (lf 3522847) (lf 3522847))) (node (node (lf 1335331) (lf 1135014321366990912) (lf 1335331) (lf 1335331)) (node (lf 12175256455500754599946) (lf 7896071250339426730030) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8255348851) (lf 1004410480183771174) (lf 8255348851) (lf 8255348851)) (node (lf 3260747) (lf 107758045659156) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13355786375) (lf 107214463729699) (lf 91265371029542) (lf 13355786375)) (node (lf 102816619585683) (lf 7600869285471334072336) (lf 102816619585683) (lf 102816619585683)) (node (lf 999917328870719638) (lf 8043681238323460374586) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8255266875) (lf 1099000918718709842) (lf 8255266875) (lf 8255266875))) (node (node (lf 1204243) (lf 102265520603176) (lf 7748515317645549535288) (lf 1204243)) (node (lf 94300641436780481776877608) (lf 8264952078723155656732) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1827023) (lf 9298167937122211463254) (lf 1827023) (lf 1827023)) (node (lf 17249050849) (lf 882780301003620360) (lf 17249050849) (lf 17249050849))) (node (node (lf 18143888187405) (lf 963877534855512118) (lf 18143888187405) (lf 18143888187405)) (node (lf 1459221259681833026) (lf 1080966172666970152) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 6778593321) (lf 97862910623764) (lf 6778593321) (lf 6778593321)) (node (lf 3359023) (lf 120952453791756) (lf 3359023) (lf 3359023))) (node (node (lf 25841275035655) (lf 1117002671837872200) (lf 25841275035655) (lf 25841275035655)) (node (lf 61028197556295) (lf 7084369478396991160372) (lf 61028197556295) (lf 61028197556295)) (node (lf 16309182643) (lf 122608834625578) (lf 16309182643) (lf 16309182643)) (node (lf 3539287) (lf 1098999263142838292) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 155659) (lf 3309923) (lf 134148203560996) (lf 155659)) (node (lf 3825541159) (lf 1117010368419266646) (lf 3825541159) (lf 3825541159)) (node (lf 1646737) (lf 9298059832039456702516) (lf 1646737) (lf 1646737)) (node (lf 16980549861) (lf 1004418177973239864) (lf 16980549861) (lf 16980549861))) (node (node (lf 900799099506311300) (lf 900827137522073616) (lf 990883184735125542) (lf 900799099506311300)) (node (lf 11363716797751741530132) (lf 8265006115321614434320) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 104576584825608357357895706) (lf 8855401031261475225664) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14020088513050675347548) (lf 828737101985054728) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1237015) (lf 138549404860456) (lf 7453376426261984362564) (lf 1237015)) (node (lf 1581243) (lf 8855337961075482624028) (lf 1581243) (lf 1581243)) (node (lf 1925349) (lf 105012487553032) (lf 1925349) (lf 1925349)) (node (lf 3211529) (lf 115454224007180) (lf 3211529) (lf 3211529))) (node (node (lf 1319055) (lf 1135009371618508858) (lf 1319055) (lf 1319055)) (node (lf 118210990497927) (lf 1080977167783411752) (lf 118210990497927) (lf 118210990497927)) (node (lf 68727060930661) (lf 122606686879780) (lf 68727060930661) (lf 68727060930661)) (node (lf 3440955) (lf 91266713174036) (lf 3440955) (lf 3440955)))) (node (node (node (lf 7158066364012550996100) (lf 3539313) (lf 1098979471933243428) (lf 7158066364012550996100)) (node (lf 11142328850567594852366) (lf 1117024662070427760) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14698602707) (lf 9150666023434607001652) (lf 14698602707) (lf 14698602707)) (node (lf 16577880247) (lf 1004423676336767044) (lf 16577880247) (lf 16577880247))) (node (node (lf 1206980094170578948) (lf 85766403588124) (lf 107758045659178) (lf 1206980094170578948)) (node (lf 65424633159703) (lf 9298140877041540218896) (lf 65424633159703) (lf 65424633159703)) (node (lf 68725718605853) (lf 8855365006862502707272) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105595) (lf 74769609555976) (lf 2105595) (lf 2105595))) (node (node (lf 10738647176) (lf 1080959579020197934) (lf 111057922883658) (lf 10738647176)) (node (lf 532543) (lf 9298275991627431346204) (lf 532543) (lf 532543)) (node (lf 958565) (lf 122606686879756) (lf 958565) (lf 958565)) (node (lf 3227925) (lf 801731996492808204) (lf 3227925) (lf 3227925))) (node (node (lf 6509830173) (lf 1008911876090257472) (lf 6509830173) (lf 6509830173)) (node (lf 4899512329) (lf 1135039055815114792) (lf 4899512329) (lf 4899512329)) (node (lf 16040911055) (lf 122610311200804) (lf 16040911055) (lf 16040911055)) (node (lf 3293509) (lf 990889780730806292) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1543577607) (lf 3441021) (lf 1098989367538040868) (lf 1543577607)) (node (lf 63225610018867) (lf 864770297587630096) (lf 63225610018867) (lf 63225610018867)) (node (lf 1761367) (lf 9150512902146787754038) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284664) (lf 122609103208522) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 13892706439) (lf 1008895937198424092) (lf 9002893911361545863218) (lf 13892706439)) (node (lf 1515577) (lf 1080949679992406044) (lf 1515577) (lf 1515577)) (node (lf 15101304989) (lf 9298239987019668127816) (lf 15101304989) (lf 15101304989)) (node (lf 8658067577) (lf 882780298319052808) (lf 8658067577) (lf 8658067577))) (node (node (lf 12550643867) (lf 1080962877555081268) (lf 12550643867) (lf 12550643867)) (node (lf 2105537) (lf 837769590141796392) (lf 2105537) (lf 2105537)) (node (lf 6912794663) (lf 14965997580) (lf 6912794663) (lf 6912794663)) (node (lf 3260709) (lf 945857082320945164) (lf 3260709) (lf 3260709))) (node (node (lf 417827) (lf 963880284506996808) (lf 417827) (lf 417827)) (node (lf 14698537163) (lf 9298023799943902789678) (lf 14698537163) (lf 14698537163)) (node (lf 7986896947) (lf 1004418176765280294) (lf 7986896947) (lf 7986896947)) (node (lf 3408207) (lf 108857557303316) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13355901063) (lf 113260637044803) (lf 801731999043043366) (lf 13355901063)) (node (lf 8929043885775664726162) (lf 8855247882485865283600) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53332287348809) (lf 9298059835337991585850) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980599003) (lf 7248478271) (lf 16980599003) (lf 16980599003))) (node (node (lf 5570207763) (lf 107215269134376) (lf 9002893914660080746552) (lf 5570207763)) (node (lf 16711622839) (lf 7084369465202851627036) (lf 16711622839) (lf 16711622839)) (node (lf 12987084341976450695200) (lf 9150593986731289870426) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17248952545) (lf 9002902895471056437256) (lf 17248952545) (lf 17248952545))) (node (node (lf 10478164982626875817996) (lf 1008913531129298998) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1459221259480481796) (lf 963875879145439272) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8120770601) (lf 122608700391444) (lf 8120770601) (lf 8120770601)) (node (lf 3506479) (lf 101158828146708) (lf 3506479) (lf 3506479))) (node (node (lf 56628540137479) (lf 963883580894396494) (lf 56628540137479) (lf 56628540137479)) (node (lf 12322920488879339945998) (lf 8264979113515059462196) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68727329415221) (lf 120952655151146) (lf 68727329415221) (lf 68727329415221)) (node (lf 3293529) (lf 828753594659684388) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1138821) (lf 3342697) (lf 945853783786012708) (lf 1138821)) (node (lf 3825541129) (lf 1008926176385433690) (lf 3825541129) (lf 3825541129)) (node (lf 16175079625) (lf 9298086853637220974644) (lf 16175079625) (lf 16175079625)) (node (lf 8121147507) (lf 1099000916973879352) (lf 8121147507) (lf 8121147507))) (node (node (lf 5033271307) (lf 981874338628845584) (lf 909824986230177834) (lf 5033271307)) (node (lf 16443154611) (lf 7896107262643771342864) (lf 16443154611) (lf 16443154611)) (node (lf 121510733373595) (lf 8855419045659984740416) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249050869) (lf 1098953083653816328) (lf 17249050869) (lf 17249050869))) (node (node (lf 5838921751) (lf 819750800632234030) (lf 909834882774548548) (lf 5838921751)) (node (lf 2072763) (lf 8043708243428550230044) (lf 2072763) (lf 2072763)) (node (lf 1925351) (lf 1004411577682149384) (lf 1925351) (lf 1925351)) (node (lf 3195149) (lf 134148203380748) (lf 3195149) (lf 3195149))) (node (node (lf 1269903) (lf 927847081589604387) (lf 1269903) (lf 1269903)) (node (lf 8486430125394151096454) (lf 1008923970718318632) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1639378441399517284) (lf 101159298072612) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3350935) (lf 107756703268884) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3309941) (lf 990899676335603748) (lf 2483101701)) (node (lf 16040452239) (lf 702640709391581200) (lf 16040452239) (lf 16040452239)) (node (lf 14698569875) (lf 7379562420672666271798) (lf 14698569875) (lf 14698569875)) (node (lf 2039929) (lf 1098986074036666436) (lf 2039929) (lf 2039929))) (node (node (lf 1140973575) (lf 878300893853155356) (lf 1098989367538040874) (lf 1140973575)) (node (lf 101717107957927) (lf 9150666003643397701648) (lf 101717107957927) (lf 101717107957927)) (node (lf 1567320846287716380) (lf 8265105225299742343240) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 2105535) (lf 891787497707962376) (lf 2105535) (lf 2105535))) (node (node (lf 12349341832) (lf 864790088797028387) (lf 12349341832) (lf 12349341832)) (node (lf 1581247) (lf 1008901980485435432) (lf 1581247) (lf 1581247)) (node (lf 7315693637) (lf 105015708942348) (lf 7315693637) (lf 7315693637)) (node (lf 3391773) (lf 1098969576328445964) (lf 3391773) (lf 3391773))) (node (node (lf 1319069) (lf 1080969471201927232) (lf 1319069) (lf 1319069)) (node (lf 110514274869385) (lf 7600869301964008489006) (lf 110514274869385) (lf 110514274869385)) (node (lf 1974385) (lf 134148203995172) (lf 1974385) (lf 1974385)) (node (lf 3227975) (lf 891813885987192852) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4764852231) (lf 3383707) (lf 7248478244) (lf 4764852231)) (node (lf 32439284424723) (lf 1008885487810969616) (lf 32439284424723) (lf 32439284424723)) (node (lf 65426915254343) (lf 9298167919530025418806) (lf 65426915254343) (lf 65426915254343)) (node (lf 2056315) (lf 1098989367538212938) (lf 2056315) (lf 2056315))) (node (node (lf 9346855575561) (lf 1116982328255512604) (lf 9002920932959310135346) (lf 9346855575561)) (node (lf 35737953558569) (lf 7379481341585722294300) (lf 35737953558569) (lf 35737953558569)) (node (lf 1826911) (lf 8265123242996786741326) (lf 1826911) (lf 1826911)) (node (lf 8658034801) (lf 1098953083654062088) (lf 8658034801) (lf 8658034801))) (node (node (lf 12550627467) (lf 1135014320561684532) (lf 12550627467) (lf 12550627467)) (node (lf 581699) (lf 1080963973643681832) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 134153237331980) (lf 16577781927) (lf 16577781927)) (node (lf 3309863) (lf 1098979471933243404) (lf 3309863) (lf 3309863))) (node (node (lf 55528894308389) (lf 1008916274136809539) (lf 55528894308389) (lf 55528894308389)) (node (lf 14698504331) (lf 9150485876150976970798) (lf 14698504331) (lf 14698504331)) (node (lf 16577896691) (lf 122606687453222) (lf 16577896691) (lf 16577896691)) (node (lf 3539279) (lf 945866977925742612) (lf 3539279) (lf 3539279)))) (node (node (node (lf 22541129293831) (lf 878287698908119056) (lf 7231952430489609371686) (lf 22541129293831)) (node (lf 31339638579237) (lf 7379517363785671557136) (lf 31339638579237) (lf 31339638579237)) (node (lf 12691900407449987498056) (lf 8265042170506912530496) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16846250203) (lf 134153237332056) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161207443) (lf 109964249595944) (lf 891813888537444408) (lf 14161207443)) (node (lf 1116998273120780468) (lf 7379562406379015110684) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 17248821409) (lf 9150666047623862812768) (lf 17248821409) (lf 17248821409)) (node (lf 3187075) (lf 990866690986934280) (lf 3187075) (lf 3187075))) (node (node (lf 270363) (lf 1135007172595253302) (lf 270363) (lf 270363)) (node (lf 1876165) (lf 1116998268757737512) (lf 1876165) (lf 1876165)) (node (lf 13282196221107966115880) (lf 122609103093780) (lf 13282196221107966115880) (lf 13282196221107966115880)) (node (lf 3309875) (lf 115454224138260) (lf 3309875) (lf 3309875))) (node (node (lf 88859811120685952352403462) (lf 1080977171206242382) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13893197967) (lf 7600923348458071916596) (lf 13893197967) (lf 13893197967)) (node (lf 13724936103172250681396) (lf 1004411580500721714) (lf 13724936103172250681396) (lf 13724936103172250681396)) (node (lf 3178845) (lf 91265370996772) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1138823) (lf 3260781) (lf 1098976173398310948) (lf 1138823)) (node (lf 10994736881380318601250) (lf 1135026965952036954) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1728595) (lf 9298122882434240004148) (lf 1728595) (lf 1728595)) (node (lf 7986896951) (lf 1004413780731969604) (lf 7986896951) (lf 7986896951))) (node (node (lf 13624270987) (lf 1080953530431176720) (lf 891813885987192874) (lf 13624270987)) (node (lf 31339772796967) (lf 9150485859658302554128) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675210) (lf 9150593972437638709312) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056891) (lf 801715503818244104) (lf 1056891) (lf 1056891))) (node (node (lf 1761431) (lf 900815593925050414) (lf 107759388000324) (lf 1761431)) (node (lf 16980123829) (lf 9150548916650155622428) (lf 16980123829) (lf 16980123829)) (node (lf 1990891) (lf 1004423672310235144) (lf 1990891) (lf 1990891)) (node (lf 3326221) (lf 107756703219724) (lf 3326221) (lf 3326221))) (node (node (lf 1564823) (lf 963875884313002048) (lf 1564823) (lf 1564823)) (node (lf 48933166964805) (lf 1008926169741606952) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584210991) (lf 108864469516324) (lf 7584210991) (lf 7584210991)) (node (lf 3473729) (lf 5905924116) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630618117) (lf 3424633) (lf 108857557303332) (lf 4630618117)) (node (lf 1974447) (lf 8043483056850111528976) (lf 1974447) (lf 1974447)) (node (lf 16443400389) (lf 8855301946572114755638) (lf 16443400389) (lf 16443400389)) (node (lf 8121131065) (lf 1004418178912763974) (lf 8121131065) (lf 8121131065))) (node (node (lf 3154239495) (lf 864780749122306076) (lf 7305739413381651562546) (lf 3154239495)) (node (lf 135802102669479) (lf 819740897712603164) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810651) (lf 8265123239698251857992) (lf 1810651) (lf 1810651)) (node (lf 2056383) (lf 1098953083654012936) (lf 2056383) (lf 2056383))) (node (node (lf 3959660571) (lf 927840490224205876) (lf 3959660571) (lf 3959660571)) (node (lf 1581121) (lf 900818886352863272) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 122608834625548) (lf 6778560549) (lf 6778560549)) (node (lf 3359007) (lf 828760191729549324) (lf 3359007) (lf 3359007))) (node (node (lf 1581217) (lf 1116998268757762112) (lf 1581217) (lf 1581217)) (node (lf 1663051) (lf 7379517380278345973806) (lf 1663051) (lf 1663051)) (node (lf 1974511) (lf 801731999512805414) (lf 1974511) (lf 1974511)) (node (lf 3424585) (lf 101162317971476) (lf 3424585) (lf 3424585)))) (node (node (node (lf 79187223900077411688054791) (lf 3506559) (lf 134148204101668) (lf 79187223900077411688054791)) (node (lf 92487031319405306755432466) (lf 6641611572038928285712) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 47834326425623) (lf 8043645209526441345082) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389615675) (lf 1004423677276291154) (lf 8389615675) (lf 8389615675))) (node (node (lf 1224996691971784712) (lf 98959536488483) (lf 9003001997752602951730) (lf 1224996691971784712)) (node (lf 66524816023605) (lf 7379508363183486566428) (lf 66524816023605) (lf 66524816023605)) (node (lf 778319) (lf 8855419057754612645974) (lf 778319) (lf 778319)) (node (lf 8657969217) (lf 828737104132898824) (lf 8657969217) (lf 8657969217))) (node (node (lf 1286173) (lf 900819991971561526) (lf 1286173) (lf 1286173)) (node (lf 1630403) (lf 900822184887795752) (lf 1630403) (lf 1630403)) (node (lf 7584145449) (lf 14965571604) (lf 7584145449) (lf 7584145449)) (node (lf 3244331) (lf 107759387836428) (lf 3244331) (lf 3244331))) (node (node (lf 88255274414891845003001860) (lf 1080973869248479299) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1810635) (lf 8265105211006091182126) (lf 1810635) (lf 1810635)) (node (lf 16577880275) (lf 101159298072618) (lf 16577880275) (lf 16577880275)) (node (lf 3277139) (lf 120952453791764) (lf 3277139) (lf 3277139)))) (node (node (node (lf 40134926016521) (lf 810737552788455440) (lf 8117396146029278461990) (lf 40134926016521)) (node (lf 64324987412517) (lf 9150404794865009737744) (lf 64324987412517) (lf 64324987412517)) (node (lf 1794139) (lf 7896134310629814681664) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 122610311331932) (lf 2072701) (lf 2072701))) (node (node (lf 945853788618670227) (lf 117660831105064) (lf 909828287046959160) (lf 945853788618670227)) (node (lf 11585104751532957909034) (lf 8265006121918684200988) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 942181) (lf 14965792788) (lf 942181) (lf 942181)) (node (lf 3285391) (lf 1098953083654602760) (lf 3285391) (lf 3285391))) (node (node (lf 221199) (lf 900827140340645946) (lf 221199) (lf 221199)) (node (lf 56630687948871) (lf 981894675969933352) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315742795) (lf 6376062996) (lf 7315742795) (lf 7315742795)) (node (lf 3408183) (lf 134148203511828) (lf 3408183) (lf 3408183))) (node (node (lf 1035927981531652258) (lf 1135020366734786638) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1974479) (lf 8855301945472603127860) (lf 1974479) (lf 1974479)) (node (lf 16712114419) (lf 122607492595762) (lf 16712114419) (lf 16712114419)) (node (lf 3375457) (lf 97859890659364) (lf 3375457) (lf 3375457)))))))
set_option maxRecDepth 524288 in
private def p32913 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x213439b813f02da212c32f868b0ffe215c3c582810601491e1f983da86030cc4180430386620c0a248c4db0921123626d848c88c31374230446389ba118a1f6c4df07d90fae26f83ea87e3137c1f843c786b20f1a1e5c35907950f161ac83c4885b0d6c21644ed89b213b2275c4d909d5488e0da92228b33138c2cc520189c248028fdc1d123f5477627291dca36315648d852458366470a89ac6e12269475e2c291d6a367179c8d9516d86aa45b2915c539230546660dd9198a2d7074c8b5519d866246728c8c357232110d6271843484730cf411c43f989ce0fe224fc4e3093d0f6e1b083da858f0cec16342cb86760b2a166c33b05990c3619c830c8407074410141ff83a207fa135c1d304d509be0e9826e88730d8c21c41fd83a207f21ccc35f073111b6272846c88d71394235446989ca11a2162c33b05890b2619d82c884e7074c139426d83a609b2138c1d304e10e6e1af839a872f0d7c1cb439386be0e4a1cac35f07291196272846488cf139423344f989c213e2253c4e3094d128e27184a28943138c25044a589c61292912c35f2455480e17792248a4f149c901516789ca459a8cac1d3232945de19d9176a48731041de5241895e12c46128c2b09c6480291fc11d025d48f6021836ca47747341b6523981de484291bc5190c251d6e420875aa46b047c905812e8f0321043c052338bf248c61b687af106d48be0769210a45b1ccc41b522b80e215641cd5229819a0324017436d86aa0db2913c51b004a0802912c33b0c560474164522389b21b842765221899613e290fc11f2419487609f816c818b056406281a6a43706bc405816d0e7b1e9439e44f189b213c290cc5a70b4a14a290bc33b023a0b1290ac803107f210441f520591de481448252138d621ae434e521186aa010c08491cd06d9483e1b1835d089148362728631071a11aa905c4e5188247ec318846aa41307040985207877a0fcc1cd520589b21b8427691a1068d480e28d8025040548060e084f8a3ff160404a850b044220443b2c7970ec947f68fc91fb80ca080a8fcc5570aa61b2a12ec1cf04b9455e2a380530aee020440ac8150e231ff43884767a2ae1d9a8fbc0b9046147d62a685cf0556142c0fa8707102147ce36785f10d1547c604a8581015247be8f191e8a3db16c42d68528a3d7114423d51e9839a025411151e7875e0ea488851e5a2760ef28a3c095228d0fd61fa83daa3c7454c38a51e18d721abc32951df8da21a2a8eec11f08d1451e1ac8585228e475a8edc03f06dd47660c58195025d475e0e6809d04450dbe29b836e8def14dc2c08355039a025401f86f68f5f1ff43d751d58316065409a51d381de0104144916923a3457c08447338ffa1cca8e7c1d3023603d4101851904dd464e1aa816b22da464c8e6c7b10e6b1e5c39a51cb8a2e146433e51c98a1e144433e4c418ab231028e3c59f066a02e411751c58daa0d128e1c4d90dba13ba8e0c5390b02073404a9183044246fe8a98748a37b172c076810904ba46ee3b9872ca37319b437186caa36f0d7c27384e5073546d604e82208ee721143b94137826e14f429c9122826f40e429a903a826704cc0c68136a36703f421c42b386660aca89ac32f22690dae01c836aa3630adc62051af8f3246b642b8766a35720048d4c84d0e6d19b6336866b0a5108060e882009883074462051a78282123a8d2c59f03ca08c221ac673086a128a8d1c4d9036a44d427791a18f42201e4048806a33f04740df82eb0269467633481490601466e19c86790b4a1b2a8ccc4e1099a13e28cbc4e3067219ec36551958bce03f413751878a16461c2cb5193850203b408551918a9e01741c4470f8e9619c6423870e8cab19c436546518caa1ac4328518f903a1d328c6c21503b9462e3438596a3131ecc3d3436786aa0d9a8c3c819108a20328c2c6870bf5076e0e481daa307072401e81e0a30315fc2c9517f86aa0dba8bec5810b2545ee0db8130a2f30dac2cb91738f56207641d881c8ebb45cc3ae46f784461d7437b87a706dd45de31a8129059145d6072808e8f831f048b9c8450f4d45c60778108a2df1f044228748a2db14ec021836ea2d7179433d8270a2d314f414481e0a2cf18d40948468a2cb06bc0c484ed0e7e215c3ff516386b61724077842c8e471a2c06f884b109a1c8a8b0c10b22bf1d3c398c8250e611d060c487f3109a1d028aec0af22b71f0442287148b3319bc25145958b3213f42ca51598afe165a3acc4e70b660fe2383c7070eb11eee3fe87baa2af215c4135155908a1f023d9c6f70f65001e00380010a9207ca8a9c8450eb945463da87c2a29316048a4514f800e000c2c082208fbf047c0d346ff8dfe1f7a8a6c547070d204e2bb86fb8df6204a3dac6fb0f69452e3e2883b0fb9452640c8596a28f0f2438187628f93165c3bac7c1108a2062381c7030f911d5642287548ebf1dd441d875ea28b15242bb514381c24506402872790561c9a092c123024e00ba090c125024200ba89fc11b023200ba89ec0b901bd31060388202868f0cbc1a34b5998820b7c16882dd16b1310689e8c4105a62dda89ec2d505c22d4289dc39907f60e6a102c1d1004a146c102513987420ebc1d58eea83bb07240ee436986aa0da289bd137227200cc01b8f00a27344dc74c803d1d0d44de01a803b00823a2289ac1b50689) (ReplayFast.packedGroup 6 0x1cf639e885288373054194841b252e30ac5a58aeb035e1034606824514e201fc94e8c0125021e843948bba984b180c34e4c159696106c94b8c2b253a30040da92810f421ca46128c1514e130969569297185630cc94e8c01036a49342558c2502a212a49434c15881a0ffc6068c1500fe473a956d29718564a7460081b518662bac955c4b124994aa61b88442a54f052424752a5831e067409752a3823a0b2a93ec0650401494e92984ee985f1b541a3441ba53a4a5c20d8c2f06521bca93bc151094930be94b8c2b08361b346178b4b253a1bcc34c927d24ed4a86217849ea4fb2bac0d7837124f94a7e2ce83eea4fb103c1fd8a7124fa305294ec34f08354a6e03f80dea52f106c3668b4b0de23004205929718194a662ac8398a52f104c1fe8a71182a06c403f91fca52b050425792938cba123a948c0bb042a037a947c3cf09494a3629c928ba4564a268c78596a50f06e40ba43d387a6028a942c3cf2507056c33d84a4a4ff06bc2775279835a49be36f8346a3fb02ec1a38bf381be132e39487a08837106c194841b16962bac2658c2b035e49bc254927914e249fc2068c0d00fe47f406f80bb17e547f60d787270f3e47f4940c6e1068d49fe5a58c2b035e30bc36e927706e249fc1fd8c14a4ff30bc538927d8b3a02ec1918c01068e1e843ea83ef24f70efc1f15279848a2d2c617840f24ef15b460652758c1e1a72939c3bf06f60faa937caeb099630ac0d7926f083549c6403876ea4df47f4926c6e1249949b6099811d05ed49ae05d83eea4bf16741be83f08997070427c84cb083520be3d1882ea3fb0c8c600441b9866106c8fe84a924be30ac2558c2524cf0544932c1b702e9498693384f0a4bf47f4254841b249f06ec27c51fd883649946008c330daa46649278c2a97d7474c047441b98662bac8fe8aeb17d630cc5a5926518021b540d683470f42201c39484ef1856497c20d8a7101be02ec1fe8c14a4bf01fc9308a708837106c92f526989de499e403882ca4cb2d2c5f5824324bd498e3e68720a4c3091492fc56d185d2eee3fe823f177549762d182308e731c9c39c525b8cba123292cc0bb0e11495e085800f015d495627692538d1a494641a8800a4834914905d14101bd2fae6068c3317d6300492081b7081630ac9058c330daa493e0da924ca4832fac6009241181949361a387a1100e13ba925c7af0e8549263b28744a48330cc57591fd0daa06b41a387a1100e102c2778c2a97d70c845f551d380c2018c0d34c1d8e021d0a5f9c3ff18292fae8e981bf18663034575840b18561b4c0d7813309b202345388131021e047408f8beb183a0ccc3118bf2a287450c9224bf3861e08ec1218bf3177630bc09f865f0172167c91ac189101d488606e85bd0e5620ba903c53b246547de254844ca3eb06dc09751d3981a0d2460082cf18661b541a187a10e520bdc8fb81b7240e01d40468a710362474c61591f5241712a42558c2502a205d28fac6d5233247d2903c1b7247d47de6068c0118662bac8fe91f6a3ff0e2c23551fd895249028fbc2cf18661b5420591f590b630aa8e9c403182a473e05d80dea38b04a431a916708620b3407e8270a37b1b4c25884eca36b1e5440551a781fa179c13851a38d1614d4346519386c2481a8c5c1cd23fd0fd61b083f4a2cb13648b2517986aa45e28c2c1d1246945a60e591f4a2af0ea48ab514d83a247f289ec1cf237944ee0e8920a90c300d4084485f8a6a461242ec5352315216e19791a290b3138491040c589c6031242bc33523ed213608e91ce90970cbc8e248478392474a1b7c35506dd0dae1aa836a908b010c8c948418b0a46d241dc4db234d20ae1ab914c901301048b441d983920762117c335045d087e0e6821e844707341114225839a0892110c1cd04410f361ac83cc8ffb06c489e44ef89b213ba1c2c35707090e261ab8388856b0ccc15a41f5839607d20f8c1cb03e107ce0e581f283ef072c0fb4231866a08c21e4c35907910ac619982b085ff0cc417f41df8392077a10ec1cd043907860e481e084c3073c130425f839e097a1a2c32f06890d0e197834286830cbc1a047f586be44ea3d2c04306d110ae1ad842a870f0d5c1c3442786b6109a214c35b0851122e26d848a891f136c24743ef89be0fba385c7a50e151e8e3d287a28f2b1e943ca47878f4a1e1a3b8c7a50ee11cae3d2872a831320240c4405f9012017a39dc8090e751f5640487d48f2f20243fa472990121ca2009c79700251d4e3cb87528e3f1e5c38f47138f2e1c4a380c7fd0e011fbe3fe87ee8e3b1ff438e4829905620a23e9c82b0fa51db6415876c8ef721043bd47e390821f8a3dfc8410f7d20d6426884a8fe721343f9478d909a1e323a3c8570e8d1c2642b87088fe3215c3f847e190ae1f823e6c8570f991e2e42b878a8efb215c3be4825904a20d23fdc8250ff51fb641287ec8f1320943c447f990761fe23e2c83b0f891c6641d87188fd7211c3f5450b908a142a37ac8450de91f6642287d88d5b2174356485590c21ab2408c8590d59203e42f86ac901b216c356474790aa1ab2285c80d0a151d16408850a8e87203c28541898e8a062239fc74303111c2e3a381888e131cfc0c4405f8e16017a382c70900bd004e38280128e031c0400946fd8dfa004a37cc6f900251bd637a80128e6f06bc26c84ef1002)) (q (ReplayFast.packedGroup 6 0xce419d85dd052a09b2a1bc0ef23a150d68b88d429b7b07746de8750a8572074a15485d8b022172a19c481079550c60b593daa85f463c2c9542d8752503aa15c3cb015e12bc8ac5429867a0cdc1245427812e0f22a12c5470ae9508e05792e722b150863b1871d27b53996077833906764f9c13985dd1cc9507e04a8de0a83b1eec3a1541b8b0a49248eb54198eba0db2a0bd1530445505637d85728ecf4ecc3b38856a827147c30953c786760cdc9e3541183b64b742b952f5808a4bd40ef540f80a60202a06c339067638dc9ef8df2a817025405554098752014ca03c03727ed50163a894038e220202a00d2dd0ae94ffe2c0850aa7fb16141e44d619ac24edc9dd53fb81da0a049f88861a45a21829f8c52f05024fc23dcc6ff0f714fe626f80c303114fde04093f58ce21d2c0ee53f381da09f48af53f18b9637326c6c7010ea135866c68d60a78345fc9e087b0a7df025c3a8871d015d4fb62a38384a7d7019c1cc53e9813a16141e54dd9812e02ba6eac04123a136f63d7917e9b1b36f46c680411bb209d46ea85392795373631e85f89b7b03bc0768dcd1b7a4f9e19c833b27cb03f42f38272a7c71dc442a53e1821248b42fc53df8bba09b29eed2e7015d4f6e04a80aea7b316048f453d78e321d329eac63d0835457e084915f03b14f4e1d4854700a60e229e8c0410212457c0ef537d808a4df29e7c5d501e610aa89ec04122794f363998108a78f1adc17b4dd99b1a14cc6b093c71b1a01046ec93cb82121cc43a781e0a793172c2fc53c786720cec07380ed04d636f29e2c53d0b964f0e2fc883927831d4c0f052f781aa4bda9dfc19f032204c235bc6b70d8a192a9dec605065537666ec8dbd1ac209f46c64dd986720cec6ec53bb833e06440974dd984da17746b08dd9051236329dcc2f302614ede19d833d276b01940fe53b38b3e16f29d8c3310cbe1d1a9d7c1170c46093416882b310961df43cc53ad8dbe4eae0d88b4aa75301149d3c367256607722f0c5e50bc14e9630d824d05aa0ac29d1c65f0d194e86301860f23d94e7e358846aa63b4c741de52e181864b829a4c11f025d4cde403879709de05dc24752cb8956197436981af266e4b2a3f2c1b301764d2427847e181761f943f087d30ffe0fc43509386a73b056c33d84a2a7371b8c302864ea6731b4c99c5399899a1bac927539781120214017539589960d129c9c13f2723197c180538f8c660b329c6c6d3095613ba9c5c6eb2713132427c52f983664be29c3c1b309e14e16311811705694e0e258816ea7031e043c7537f8f1a20429bec53f06d94dee9288690a6f316742de53778c360ad29bac63d0c8644329b9c569174d4dc62b48bb0a6df4dbc9b88471198612ac6685371961212c465e536f88ea11bc67084ab19d511b6094846ca6db1974929536b8c32191207bc0fb01ee069a9b4c42f08c94d9e19c814f034d4d960db932b025d4d8e269817487a7032c1e95327822e4c9a9b0c30326bf1e343cd535da35e08ba940c1b525014a9e33492a6a577130c95d52eb8e8e4baa9adc0bb03564b2c9acd14101b94d5e08b862303121e141595355a5da03729a9c42f08d14d2e9a5815504d54d4602881f4a69f10dc222534ba32a4d2c136534d835e4b2a98cd31902d94d2e2f284a2a6930fbc9a3c7d310094d160a58174a68705fc1805341849a467299fc24d06014cd608b9334a67b04a4235533b823e11aa99cc4ed266f4944345533589ba0cc4311824d26670acc998c78710a94cbe21c844aa4a71b4c929532d86c60d84250532b89a64ca60ca9264a64f188c15953258ffe13ba991c3d702b21292977c59d0e421f3497752bda57a1f42990c1170c4648d298fc155034d4c7603a80dea4c7498c06f473981be1ce40b6531b897e4a1298cc73b0f254c5e3c687688e6f12c439b52d987e20fbc2a392d907954c563998762a62710bc8b3531182860c02987c0ab261b1c7c3d8530b84460144984c7010ec54a76080929ca60f1bec3d45305a4a213b2981c41f08914a3e337928ea6031e5c0a0865d0312115424652ff8fe6200297ec4cb22694bee1a3816f0e761e8297cc0bb01b94bde2db8248a5eb4acc1b652c5827e4b12979c7670b794bc60a5814d005d4bbe1d283f0a5db1c9c39f52eb904e16f2974c6f109f14b9e38f8822a5cb4b1c92252e38c5a1b2a970c5a307dd17862f086caa5bf168c11752dd8df61d2a923d24707c54b6e3d0880709e14b663818742a5af00fc05752d5885e128c35c8468a5a7047409852d18dea1d240f052218172167c91052cf8356188496552cd8d8208e2965c4b125931b4c27752c7900a1c9c3ff91ad0172167c42b821101bd4b1632f83028fbf13943ef52c38daa4b061a3868d257f20d43cd52bd8fc6118a38bc0af0aee1bec38b52bb8cde4ae60a8928ea56f06d49265261a4c216f295ac42f23b92bae36f8aeaa54319bc95052b38ea61ec2958d14109e14abe8d68720a55b030c1f852ab835a4aaa253c67b094d4a7609d816ca52f11bc935c37d1867188c08b84628c43197c09f833109621b4c0d784d90ffe20043c591a9106a0c0c180816d02de1a3434591a3012a16042e580ed0b2620648a987730a16088412e86210b421d1a615c11d059130561df8c0d8b3a49aa600c0bb07520fc25ddc0b916970d1c26580dc95d749e4538c82f0b79) (ReplayFast.packedGroup 6 0x34a4a61c041021152f627d94b7075648e4a6052ed808a4bb29eacdf7244a370268bc4e509ce373c9128e3e9a2713942738d17244a344a706c5e90a8e152435a86c30c964f54a594dc389ca139c70692251b8551c627284e728e1501601b9404a7ef01449fb53ff84160854689530d89ca139c98651b789ca139ca374d29818234a28a1c3a5074238aa6c4c1b3228533ce0e6852d27fd2cb66798b2c818303046af4d738d0e17d26b2c2f90ded358e1aa8581039a492c8ed4d0d8066455a060cd891aca0304a5e83df1af60d6ca6085810a660724686850b1ac617546b44d0d9b0a160401e853309c2138c38a874910324f6c0ee918d0b26165c25784b11a1a15b465f83bb0889358e1ad94c10b02025401e85330392138c27391530a164f6411085c30b920be41138d8b052e09c4073802700421bd41ed8517236e35cc02e82011ac552f66b280c106c2139427191b31ad252f41ee8d6ea97b530401e853306aa52f41b694c9074235caa5ec58103921e9c3d891530a161d4c9ec8253245552ee3d8871f281533ce67984ad19f152aea55917e8e7306ac39c54b1a93a36821b5c3af06d507ce2a48051042207ca8c6c533231950ae29981dca61b15242a38d8f244a3682976c3ab2465488e1d5836c9aef06d437083452342488a67fd30d06d90306a158d77018252c46b7803f0a620e841b687a706b253046c4857f297a35a4a468d7b007e14c41d0836d0f4e455404b8d890afe0f2c24494c10f621c7ca2c835919fe02ac97694bb0392357a976c03f0a620e841b687a722aa51641f487b10e3e1ecc04b84d70712014c02d80af03564bb406f54bd839e142c2ea85cb1af610f46c554b18d6a1b0ca5e84411b163604325863d087652c42288d7aa97b0e946c040c1a85603041f08d6e818335dca5e8d891aee530c27384e51ae648946b181cb298200fc298917f0f5e0d643a186610182532627284e7073a0ebc1ca80671a19030627384e51ae648946b181cb298200fc298917f0f5e0d643a187a722aa025c1e4943309ce13946b992251ac6530467f84d70b7216ec060820b1abd03063d486fb0f4e1d542bb8617101e1f541f880c1018607caa63d49d28f9530e6b981a10326530c6b794c5a93a04baa61cd81012e14c401f83ab06da1e9c8aa83cb297b15fc6c4542b8326066ca158d8502ea52f422654c189ca139c2a485471ac648946b954bd9b161ad427086c31b02192c31e94bd29820dc4a5f54c187620e94686949d1ae552fe58884ad199152f627084e509c633bc670846f06e2330a68dcd1b293a38fa68ccd19293a38f2a31c5050a02518aa5dc42307021bd2a5cc0bb03664ac695880dea96f139427385490a8e371c9128e1aa96b12142419234a96713942738dd1244a3902724c4e509ce37749128e48a96313941b88cbaa95f374c9128e42a857064c0cd8d851aee05d4a158d88a30714cc8c154ad8902510aa15c0970a5a15fca568d7b087e35bc01f917f0f4e1ec43d591550e3e50aaa56c57f06b2120421687cb0f8e45543b286ff0f4e2064a2191db1ad235bc2a08d650bba14b435a86c327b2456417c867f052e09b4309832b05da194aa55c7b10e3e02baa54d3db261a0dbaa53c05d0a9e0e1a58ec5d508552c5e2408b17163a0df458554a58dfa1f14a2c54a380ce46da8aed15d0795528639a8104a93f15fc24083c4a93b13942738067076e0e52a4dc51904dd526628f8438a92f51343d8549585f20caaa49c5dd04e1524622f845d07d20f9c91a40bd817a030437a548fa57e1a22a46c4e509c651caa45c0451b7948b691685faa9130c5413854878342064c09852df81864b7aa42d1cd0209520e23c94818fd61ea29aec0c30b464d72a3fc3bb025d51f60d08193025d0236046812ea8f71c6437e537f8cd24dfc9a054798dbe0d0aa3bc1b50dc21974255884b27eb4afc3454083a7ea020aa3ac47308ea2e5aa39c363236551c669f92251a5d51be0338394a5831b5432e92c0a86715fc6abc5371aad4a660389298a3771ba432946558dca195212fc0ed0b960a0408491bb04bd4c1e9838574a33b14bc6e6470580ba07ca216c09728650e0e2858095039a454c8f4822106b61f6437a842d0856045405f81ed070646743c68704a8db1e34180475f84be1d7c9ec4e9f9d3e09fc1408e989d3f3a7c1448eb0a8d70be49ec546981de4f2aa33c50508595196398871aa8c710ac0058388a8c319bc24f545fa2c20782a2ed2dd03b9516e04b80aaa8b3025ca2a54578a8e0ea40298386a8ab15fc1e45453856e080a9a8c54926a151462a383a90aed513e15b826ea89b1cd408451d1a3a248aaa25c39f06d911b631a846ca893025c2bf87c90791511e01e80371d21511627f81e09a671b842774d2b8a7e01140f04d259a5634e429f80451a6e34cc69280ed04fa4f2a97dc1ad25f5510e07985d5085951069fc880ea78314fc02293c090871e8c421543f904a207aa1ec8430f460d12a1dc6db068950de240842ca86b1c1c3d8515f8eaa07ca732c5f9245a042a69bcd2b0496358469b853f0a7a503471b8275052a38246b58207008239948af4d57a2fe45cc2c94d379a4a34dc6ab8d389ccb039c7324d579ac20114103828303be1d4439993e7286934de69b8d389a8750dc0ef4d379a4a358402293e70396350c69b94391aae0a24a1b8808a873))) (q (q (ReplayFast.packedGroup 6 0x15c23e8637290e32ec3538da71bf603b413e92108d4f32ec21e8dcf01ce484413a8d2f04fa38040b58d0280af0e146e380430592450c298836d0f621cd4228854508b211c402b4545821a041413a80e701da373c6fd8da70bba09bc14182b71c1d015e6e382c9228614c4021836d0f521bec27d85710dba51f43d387b309c606bc2a2817f00ae20ac1f480bb0d4e12c42568aaf0c0a2ab2353c4ef16961ffc3f8848a8a8b06bc03a84d70a8a13bc3ff88050fe21c9c06f8b4b028212343538708969706840c984e3155a04c417a82cf10b62a322a2c1af09ca135c27184a902d612c4256844506c646cc6e780e71696484455685451a0209f46824b4b8d6a1b0c27186530c0a2abc17a8b4b193529e616484fb09ca138c1c4847b08f2002c02d80570c8218ec3218105035e29e4256840d172a15ac66f4a79834213940c9885b09de200c40287810e4e0ad406f8a791516374617581309b9f13942718dcb8bb610e26e3c1a1032604bc69484e509c6371c71285db087236740738533008237949e54dc79a5236746f280410a6651a26e0c5dd0c2536ee020916103bd34be696816b1b5d340e6f38d3499770a546f34385870a37424e5c2970c251ed62409467085912261b88b06870b0e142448dc7197634a2244cd29091214c41c282c9074a340c1ab84fb09c2139426b84e706da1e9c3d887ad0f661f6439a88250fda1ed46e98d2f1b76373c2288429139632a465b8389017a016c1d2810523d619040a081af0e124c926ddc4e509c60d8c8d9843d1c1934be27284e301de03b46e794731b811f6e21e864a8f6b122416483a50a620db43d887350f4e1ecc1c284fb09c2139427187b5196a32dc1c484ad001604123dac48905920e94298836d0f621cd427284e308a2373c1b191b30f6a37021c2c2c9074a13942718e0b1b8e14c41c2836323663704244836d0f621eb439a88251a524fc46ee843d1ba61ed60768d2f02d60412244c0451b1d0e167058dc70a620b241d284fb1b9e11441c287db0dfe1ed43d6838900020db21c2c2c91b9e11447058dc70a6236ec6e583a51a0613ec26b8d2f018200ec04b922301de1e9c3d887a9085610a43d9871f0df61734330848907120e1402d805707ce375c05781670312203c32085bb0ae138366e093f11bb936ee1ef8d2f0182374c6dd82c9074a382c6e3853100860db43d88d2f0e3e50c2705c1a1032651fa65dc2c9074a1ad427084e50326066c36184e31976374c697817502d62c245868b0b08e212aca5f8b130c0a192a65dc2c9074a1ad427286c30882192c7058cbb087611446e74e0b9bba18f46e84de7856e379a6f2c6b50d8609d4144828304fa37946ee8e171c0a0adc3258de786920bda6f2c27d050609d416484e309ce379c1d28e0d1b8e382c6fa8065056e514ca4685dd04de09b40fe85171c4a009c17c822707b6379470f809d0b0a0d2411282f70ec618dc3f791ea9c1b06840c9813105920e9413e8275087e110470684e50326066c7008dfb08a205d469a816b07762c22706c441087e0b241d28e0d056e373c2288dd309ca064c0cd81751a5e05ac71ec371161138362ee8441008e010427184e704de09b4013802105f238341ed83710a2e023ca2980d51ba636ec6978dd702d647c2706c441087e0b241d284e509c638346e78dd31b96114424083bb196938362ee826f004207f4023823d0776023a6f3c27d050609d427184e71c56384c6e88dff00ca52342ee82b728a607f472d826f04da145c113802705f20f6c6f68e4f0b0a027411287630e061104736842d1a9d37363dd87509b9300d4a074dc3806e46326a1c2b705ed0b26164947c9a270ed420e4545835605ac0b193548593138c27382c90a2e14642a287771b9201946d081c90a66344c1ce83bb1c360114694836d0f4e1ec48a987531a86084c6e1829903c209f470682b703fa09bc11380271bce0f6c4208e3c9a871ddc6d08d130776386c68bc045073a14cc9d34d1381ca1ddc6e480650592145c27084e309ce10742db808f1c8a005c018804707b6386ca198e3c907350040ef4777877246da2a2c2c90a3613942738e490a5e1ddc2a29225293a46dca598dc7073a18f4724877709ca138c6948449008646cc91982811c191dde27284e30b92172c68b91b31c1915166948e491b420a2429794b31b9a20e43a981c9101234a2164d4a31b42528c6e482c925da34a2164cd2905923834a468d17261a370c02082130a66350a164d4a31b9201940d086c30496151416482028a8b528c6e491fb24fa3684694853304fa089c6e48de728e2010404a81e10e92454c3b982210a0a1dda27dc5450a92151c9ea8d13294613ec694530da94652f227dc5490a8e4f5468984fb0a8a372498692ed84fa0a0c70692ed1b8552de21c8448a7ab01d4a3e4e0d89ca139c9ea44fb8a8e152427d94b28eef0a7415b8df701da097227dc5470a921ddc7248e0d296e13ec9864e0d8a8e15243bb8e491c1a521c2a281a1032604bc174949d23f63722a5ecdc925db0194a2944fb8c7a13ec28192ec8eef151c2a484fb09ca138c3bb8d17087e176ca6094b708720eac07392108eef52f43bb930d0a92151c68983b109f600dc10a81df0ea21ccc3888081001653223bbd4870a8e15242818545293a37248fd806528a60a746fb930d01e609743bb87332993) (ReplayFast.packedGroup 6 0x12ac603555995ca2b9c2558aecaaaf15441c95555960a12b464d554fa24e0ea477b551baa4e546aa92c5dd2a49279e4f38a27aa9e555423889ce93cf279c513555588ea553aaa9c6db0dbe3332aa8c46f163d279e507846f13cd553e504847313b1553623a847118e5552e3078dd6aa9303e4182826aaa8f130c6eb5545849a4c9a5cdcba908de2e6aa31d41b28c533a6aa28ce908de3332aa2c47508e232e2aa1c36306ba110aa92d525089155061d78e92aa7f074c4d294cd12f554f625f849eaa1305040c45165895a05048b25383896254249c1553b8faa1e82a9cc37d09e24d1c956426585d20992a9bd3b10f3154c635d86c104d254c416655358f260c02322c6cf035e1912a99c371089954c60ca830c8c8b12c42f8864509d954be9d8865f2a5b21243455319a72604fc98c4e0b8b5e382aa95c5e9089154a6294952786c60d7c232552583a60d8c2f3852884cb0994615552385024062a90c66902921232a8fc53903b954762f38448aa370494235443188624772a8cc1af1475545e26184a4aa2b079412690708c8b200c400883f106a1914982c6a323e549de061811724ed1cf632e81410d161cf40b652bda60a4e8a93bc37d0c464af2263c4c724ed51eea3d80aea6ff136c9bf55138db213c2a88c26322ed543e09482cca6f71b642f8937aaa1b38f41d494c888c3045c230537b89624dec9a6550b8d661b04325537f86664dfa90dd21b09dd54268d584ecaa0f1b645d654c99d3e5322a82c27305354cc6199862326624e12a69c18b09454af695e83f09f9f12c46bb46f99f8e0e847e746718ce21be28f3c6dd09e138f671e94d2a273479c89c5503808a45fa041c0370105540607c81a6a9ff454c8f454fd8d021d1aa7dc129059553e62a38572a9ef01140ef515fa2be1d227afcf5f07423d928dfd1bf263d453e40c882322a61d4c8a781dc8e0b153c38254f59f0609fc7c854f381f252caa78c1ad109553be3f9879aa9db134c93254eb87ba0f8425254e7807a539ca0554e9807a02b4a73d3d703b93a7e74f8eab04fa3b72a72d16f0795538e02081dca9c30a249e054df8992379239bc6d30e6d537626983e2a9b70b6c61f54d996ea0b645ab54d780da080aa6ac2811ed5534e8228f7305024052a68d1a70599533e261869ca99b056c18654cb80e20802a64ce9f1d7d53065ff92db185144e689c8ee4a97b3bbc1d08ee8a9670c14138547f897e10bc22154718d9e17c4322546984960a32a33d043074240e23abc2811fd90eb63ab87bb23210e8e1d183ad1d6a0e7c75b43ad874e0eb48185463825611aa96dc1b525b50e8e75c9035074640faa25d31f0eba476a231c37d08c5511e0da847525b71b8496d9134a86f18fc89940b181ee10e2056c0b1000602b290ad21509e150c607a826ea837019c1cb5307a60e0db20a5c14b01fd474601e91d0a6af0d64a0d458789ba4d5a1fac58707e945e629b91789c9306c47244d738a6a35ca6b1c5371ac55006021917ea7f300fca25536d89564db29f9c04127e51d9e2cf8766a70706bc9c153b785d24b4a5ddc1b1177545369db914ca7ab14dc1b34ded836637b2680c4ad1a014e9e01e81dc8a8b14c42a24655867219529cbc03f22fd4d4619a93f8a4eb134493a524d836649328d2c33523494cf61089350a64b0114a234c2f835a30ba947c4c3251d4ae626292b8a3b70d548ed4841839a2102404c1c910110dae298836aa63f0254986c58104414bb631a933ca447130491152e98c360aca919c4ef268e0fc2911c42f2423054425149078ade15a448351f180de0e528d9c551072d463603581a6a30702ec1f64e49868246bc42b4e3d9c7a09fc13e8fd49c7b3e9c14490d29c2f17841384cdf88e2337a707c7f90fb93836126828e9803167405d87a10e521f5460080de9c1716ac2944ded81724d64922485b8dc2216a6f3c0bb0b3a0fc26f2c1c525d137762db841c9baf1acc35d869c9ba71b8c32540c5837a03149cb84e3263d371e30686509a0305046804d05835e05b2681c1b3271934060d7816e817b02ec05e87150155337e36c936a9977172c12e4b9589c2138c65f8b0b0962331258bc289050236522a2c3a12479015e16481930336015c21f85451a9e396c2208175018239b40b584e509c6139c1b883dd162e393a2a2c057087e15145ca84411cbd2e5602b8d2901de110469480570a8a0d946a9947d1b5e379401d91d11cfd151616483a500ae151422884a909ca064c0cd8b9502ea38f25cac45109c213942718371196a12b465b4545a8fa015c21f8d47018205ac01d8365070a1514398874f1b4e37948c14a7981de50da02bcd2900ae29e25a5c29504dd29e66e385310592450c53c8dff01da484458ec27d1b5529e61c2947d00ca371c16491430a62010c1b687a722a6138c273948d0bba396c6d580ef0392484413a82831c260adca2981fd04de145c113802707b637b44208e4e80af015c1c2947d00ca371c16491430a62010c1b687ab103a1ea437d87ad0fda1ec439a87a70fb21ecc2f484fb034213840c984e701ca107404781310b6e00642b88dcf0c6e32ec3539211163a29e40824b1d84fa369c2288b1c94f337ec70184510852518c23c92cb0b2d1a9e07780ed1bf5015e1c2947d00ea371c16491430a62010c1b687ad0fda1ec439a87a70f66039453c84510a8a)) (q (ReplayFast.packedGroup 6 0x560c2dc81050e5e20742c9418583ba1d44399810482ef17c432f86cf049a0b54ac088490d121a2c254861b107a14b43bc8e0d28e20a34020817d02ee212c3908275053a18dc3c082b125d2082c2a48183021e061408895830b72547c1238de505ee4822a8fc4b108ea0414a8f8574848f2e9c5b981bf025e091c03a80df14ad05de16a824d02ed56063be878b2b014ce625881af267158fe30485ff0a5158f619e85b10d9558ce261932282b30564b19563b823e47d23fcc7f90969176e34592bf28750f66339852907b212922ecc5d90bb64842b1cc8530f460d1ab1bc81922f9452e8a59622ac6b0bd4124563382aa00bab18c2f3026558be179864eaa7b0f54a9e44a782b6129a339c6730cee14a2b16c03f2c461f041b643cd89be136c04e85850799586e1e2961b2c4958ae37495fca8db011c1db946cac47137c26d9622ac53172426d84dd084d589626d84d92c49589e3a481dcac4b1a1c259447989ba136423c961f0fd31f643f443c589be136c2bf83c4a7db137c26e93ecac47025c1e34e0f82d6587c70784b4ac4305ac25a561f89b613740778428ac3b0f1cb0dd1550fed477631491dcac3309d46955617a2a6026c11181430de958562bf83caac271bac9005249839a4922b08c33b0c561b2ab06c0712c194f0e9e1828904fe3e92b07cf5d07423d8ab06c559072d582e1d28e3cac1318c4235560786c610cc91453c39ee20a04809529b8bc209b22f1c53d2785177e2f185df0d95175e2ec85d70d9549760d8929a9c27030c92e4e119c2638440d356058b46079442b56038c4e189429455fb836257eab00c11d03820bbc09855ff85de4a8aafec6290c9557ee9ca80deabf31b749c3543d8db20b7ca1e8cdeabef1b8c34e55f5823e04c2af9cf0105023c6aa6ad4d51ffd57c66b0820b1b5157be314846aabdb0e4caab95eb8aaa1b2aaf4d1d902e9579e2b48b48abcb074411c55e38036008c0475463836220ba966d2cd0599133eaf184cf03764664a6f939908164d1493286b10d664ca40cb815123b20ff42098131064a0bdc11c806503f6023ca3183791b9711346e58444abc7133c2088de508260922035c06b072957860d88346abbf54049ebd3d727b557760d886df18020d1a9f1c4df066a168c9f18230abb74e5406e55d98b3a20ba231c61908e6118aa36c067011d05de0bc817728d905f63ce87990f021e2c0be82b2abaf1abc35c864ea9a304a49769167296a53429aec6051ba529c69ae9280821b1b7c5388342820f043400281069b1b072410480511b1a0762895c3a92255575607780ed2191574e36e86d31949572e57f8ca1095e3252ab0cbab095e2b329fcc53727f14dae36c936aa9f71b5cab0485983822162956c5a3255909963178264898f19bc26344318c5a10c2a65c63529f552d62ac94caa923136ca5a530189be524205ec4db2601024e04980bca3cb562c8f255adab5a572c16d82e3186d57462688611089951d65cd9474ab9f40a4ae6c20b20f9572e62582d718f557262b5856f2b8f331c66084ad161d5716109820f1fed570e8428207206957068b98366a97752ec1b655bf841e084c7fc55bda106082c81755bba0fe082c81551b380ce46caadcc38b25d9567e032959e8947065425147f98ff21eaa97ac53f25e956de79b820b1e5907de02e81f6ab6b3ccc1058f1ea46314ec02192310bf956a6ad48c5585ae0b8c62a55a3991a11cc64f4ec99d920854ad155b3990e4b845e655b181864692ad7c55303fd49262c29249108149a636e92690b7956b65b58b8505b22d4aad5cb6b10b62e02902cec704163ae28e8c0ed23a13b4e8e08ed29d97481475e820b1d95481610a9204905f20bc93755a9993e0b6c61e55a796e62d5416c8ba8905f20bcac653fd813a4ff2764cec904163aea60ec05d18393a2e1058e8aab4b084478c55a384223fe2902c2111ff534ae69592b326f93b0e9028905036a23ba3b0c8250ec13acead08ec31d5a083c7594ec384263b0aad0c217042a08447f7559f8aa60802761c20b1d8556762e585faab373fc41088eb49d83082c76055998b9217eaa3acb85170211c45be4b9ba8ea2e6aacbc211042a3faa903c043240d565629b8136a5f704fc97d4d05828212b4682559391a612b450c55918dbe0d12ac7c53f2751563636f85bca4c31b7493051a1836a2c7e37084f123424a02579caf3264e2c7aac5c35f06ba0ef2ac4c0fd0891561e32e8141095e12328dad34d236a4b12a94c4312a51485636c8471242a337aac2c195033a028c89f546da8da4ba2ac1c3310c360b5412688550f0e1e54ac0d2e902fb05f41805251a4a247caabfc78d272555f602e81f4a8db51b43bf557b89723792a8fc735102d4dae36d951e97b702ec05c8bda908717c436781b105be212c421936aa71307049c45305a60a51c2abcc65d18bd55de2558afcaaeb06d4278550586265412ab9c6d3246552de25f94b6aae3469c222556f8b0245e2612c6bb0d663092ab6c3a11c793c467bc803d1e21547e3678ca0aa0300f4a8f50f3a1e60e8487454b38d921b1c36082cd034e5404a5952bd89624af2a80c6c90d8e03d4a80556ba926469c2245569808a01047e345b58a3a14842da55678aa20e6aab2cf7d05024072ab1c5dd04dd558636c86db1939557e2568c98aabb09fc7d8555b80420e6a603cc0f1812) (q (ReplayFast.packedGroup 6 0x197425389a89a0702ec0d980df0e4e20149228d03269a12a44d4932d11811f861be929708de1f829cdc35f06c203441fc532d82a24cb29c0d2f9255e4b7a3acc0d10eb14b4e17792d2a6cf06dc9b34dfd827e37f29b0c47505be4b6a987d2ff05953f3e7e78ac4a5ff155431a93eaa5ef0bac90b52e9958a1cdc5af52e396be050c5c3521b835e12b490d5253896206bc92952dd8aaa18a49f544998932112a12ed3c304b94a2e7e78a36a4ef3f8c7bc827f1f59498e315939aa477182c2a1450f8a1e504a8afcdaf01fa459a2ccc4c30b313a0e0918e309cff1b0435986529cef14cc298852d207139c631f905885cb1bb41724e6d8d6211a2734d1db007e4c3a72fc62b0599396631e90889ca718f48174e43949e0b645254e3796e60b645aa40e981d2530a27ec03f012a02ac38a871f22a61ec411084fd06d938c631484689c5f1974710c1410151384605d846f24be4d1cafc4e09866a4c049564e01835e12b42774dfd8cd202a26f9c2db17cd37c60d995129bd70474a6b4de1a476041a6d7c6352a1d097612e903a9b5350849ec4d998cf20c326c2c24d26824e04993442580a60d6c3d986f5084a4f4a103c2072449125e24b815c9afb0dec1de4017803e005c0474d6b8a5a455a6a5c713281d34e61f9960c9a6f007c00b91749a171ccc0834775817606b419784df2b221e84a848774997718acaff47758f3e20a43d087d50e521b7c0d893790b3a02ec29683ef01ba15fc0528597065b1dd4b0a42fb8996036a115c5f10d2107b609f816e815306bc25691c325fe1232006cd4b2be239c46f580951b52003401e822b0ea21c7405480d50e961bec29c81ed1ac2067c0c8833b067a0cdc12485b70a9215cc31b82f7026108ae6d48e712be25402006cd4b001a39a40b58d7c801b057c6a581ed066e0ce4195869b1cee39c429a867f001a00446d4803d1a7207843a788250876566472c41ed9a9636a46be804104ea0cf419b8e71245614e43a8874d0e3a20746f5809522fa4bdc055400d9ce20ce419d8cbb1cee00346fe85dd1b5209b40d1c275278100366f585810a6e0d546b08d4b007e02546d4800d02be4f6c38a871d22a61d449ec931f03da0782006cdeb1a9636a404a803f0b0232ec73b853706aa342c6b0819f0672068c196819103320cdc69b915327b24c7c17d82fd045607b4915928b0ea21d3433f871d0f5e207419580af06da164c14c856d1c220a7c00641ed8396094c128850b03da1bd269bc339066e1d2440c81e1183a09d433f832a997734dc6f541ef8ee6072c2e580ed0a161bd40f78cba9a6f35f469b91db1b0a35ac6fe4d379afa0d9469b8dfd1b1b45b46c2c28101da010ca4b4d6b8b0214dc1b283551ac2072c9f38d371afa396401f809523b603bc2e487a70dea454c28581ed263d34e61448d7c9a0f1394971417b8b9203bc9f040e182aa10dc25040db81b605ec070484781764eb23c4c0bb24c6379a247c4ef25fe123a2c8d279027e4d82283c6a306010e0e0f280b90b3e215c173d2af01bd0b96176862b0ca50aae360959f059509769e190cf04fa3f2a103d167188103c697694b52995003601e81d90e92454c98f82290b0214e43a6881d0ee61d543a981cb29ce45f40d586d101e207d400680591b0a1d12078c5030a9a097440780f10311004619b833b065a358468381cb1b32211c13a8325064e378469c8e31283e00f42c0922b23821d243a8822b22a61dcc11185071c6e0b940088d6b01da32ec15581e903ca1c0445788ed1222059c1a086852a6d00462c0922b0e92454c111874d103a1d3c3c487510e3a1dcc8e08229045614e401e820700210b962838e371b3234e442382751c6248ac3a485391bc2160401e941f1ac2072c19c833b1be64f946d78e2106b617246c683828023160417d82fd0b960a7c12e8011001603c48b482e70b2206b41724591815206c457745079bc238c42c08d39283e3664423827524561d248a982230e9a20743a787890ee635848e08229045614e401e83270396341c196833b066e0a5c14c8df31ad6382417d82fd01da081c14f825d0a0e173c37a805905ce059c6dd42e783121e8440782e7188649bc2c842e78daa1b3c1734847908e35ac6cc8d611b7b082c9f948479b320ce419d8df3281a4f9471088471ad536be19c833b27ca38840778d6a9b0b173c91a4d538a7250bca8045758a9215d268fc5a324ed30762c08596907b4b9c9ed4779839a025437a42ff85fe36ba397c1cb18390bfe6a9803d0e5e20f471782ff07ba394a17fc2ff0a7239fa17fcd53012e1de468f883d1c5e00f40e481dd0182361474182ff05124f426c2c751293a390c1ab8d8505fe1c0402e8056907b354c01e853f1b791de66a9803d0ef23a0c29e883d1ca608540ee87510f5e0f7471783af06d920f63bc8e830a7a354c01e872f012e0d646f8803d039207743a4883d0de91de63bc8df189ca139c0288053295d1de66a98df1012a1de4717843f1cbe0d6c41e803d03921c043a88dc2907b0bfc6c24779807a14fc1d7872f27510bfe07780ed05fd1cbe10580571d061cbc6c282890bc618f4736472f8b96172417fce01291a397a123c04500863db20c0c533042a370c96e945082ef457c0ee414385aa093432f86cf0be256043bc88491c1a0a3434480410a5a05dc3c7939306020bfc0c081430b02) (ReplayFast.packedGroup 6 0x40547d382470a7e50048e6917091ef0d741af83632192405c868839f1a5522de0cd86ca916314fca7b42c78c560b1a28dd1550f4e4e5a22fd1532c6d11760e4803d012e4b42102c53f2915076e0ed839d040a03941028025003a023a14ad3990c25076e22f829503b61172243c2f5017911761ae836108ba13441f1445d86ba0d8c22285230a260d741b1845d0c26112222ec4c9097e148c016835d06c20d8c22e91172232483c2f48fc7090e09f414190cb070243a2243c8b712ae251c4a5848726711176ac7937d27821e9c8a982050a361174458827704fa3eec17791fb04163e2a458c2050a363eb414190c305de47ec105906e88bb148c016836104e209bc17c82ef08ba0a0c7ec91d71f3d117687d91d721450f268b5849e87030bbc1374295a0160d7c81f836320a20d84824835d206a076c291802d06a6073404e8585052a1d8c8eb82f904e2406422e80f306d21e9c8aa87d90dea0f241c093ce88bb0d7481a803f1e4d0a561ae90350f5e11741b341db852a3c9c14a836320a2076c13a803f1ef221ee077949706d1117629b9056852b58640edc35d063640d413a81db052a1d2422e956903c111761ae845d20690a561ae9035052a117629c911e852b0d741b0911711ee40d40e4836322320d7c888835308ba489c84295c30a9e43a428585c90baa448414a90ca88bb454c11383e7908242ba0edc35d06c2445c47b80bd03920d8c88c835f2222389c7148275040a01d41a988b1273608fc11e88fb121221ec1f383e90dbe4cb40d880df11fe151c299872108ba076c3a387490ba2142a47bc57f223d22c647b891d0492105c1938325120a244c45884b11d8524760728204918f00dc29c942f03b9149e3699382840b0d741af91390409110e8a991d6840b562c1028527088623dc436c21512b9110eac5920511ed0816ac588f7088608141098eb888db506498f4205840a0ba476f4443840a0ba4ac5844311ee08548144443842e23da102d58b06ba0814772891d20690a7e224869b08890816ac5893d0a4600b41b08363118e4124828844312c209bc80c824d12fe120482a820520520d2443680bc840b0b4414f8859040a3fda221d58b118e11b449e844312760b7447b493ba33e02f2221c36306ba24ec2f48443132a25f447b4995895221b24bec859244e25761088ff69277416481483630a46144c1ae84450d360bbc309491d842a23da463c46d11830854ac7486d9aee13244ec446dab1624f4291802d1d7211b4137886c88db3ae44638edf0a7e2304ac5893d08da21b676d827d1d4d11b6ac5835f06c611b44e783611de23bd4775886d0a4600b41a982b704e23b1c17c805d12fe108c1b687a70f661bd41e194a6918f562c49e82831d4d230601c80451d71223616781329077231c6178a008f1b153cabe474190761a7c70040bd817a271c26894e6897702e4231c1b301b902f605e88c108bf134ca73417983664d6427740bd932a26c405e81ab0826223205ec1790e82270436791651372216448e8335278626544d8846310221e349c9824b10aa04fca87836106c61c2c08793a91342045c4ae80bd135212ec24f86b9244e0b3205ec859123a0cd43a089c127861b3c8b289b9132a26c4231885502f204fca87870b27522684407879706be12bc24680bd08be132489346b38d664e22231c4df133905e649d8e0902f24a5c3a089c10d9e26e442c891d066a45949e1836306c225f425389a909b620343f189951362118c9f34e09a52e45941b1836112fa129c4d484af02821d044e086cf2786216448e83351372136c4078797091a4a4c3ea88552a1e1c2c9d48e0913414ea60879420a52f26544d8899d87fa26728b2c36106c6197c94b499593721d044e086cf2786216448e833506c20d8c26c81af0962265427687ff100e203c9d892969373216448e859f0b4626e41ff899c932b11c449dd32d13411d06a878859123a0cd4a8489b109b21b4c0d784b11a06268449d89a9028219748b293a9017a26541fd899d0b46203c229845b0e8212328b2cd031342216448e833522ca045c4ae862b244e57faa87c859123a02e4061888d0802267249dd50913620d741b08363094e12fc49d860d088524ee4be873712755426375938890b308f442c54e786ba0d841f154af8afe1cbaa4ec2bf040551460d99268a8430d7c1b1846692ff0d841b1897f094e2742a0fc2152b49216611d8858a8271674930540fa69a1cdc310540d8dde493a9e1c35f2785216611f8858a7530d8c23a846f138247744d0532d86be0d8c477c11f08cd216642c88ee9a0718a4a934859a73626744dc888d10b2271c9968d03275226c29f3c40b13294f8639480daa65b223403f89950816223403f899510b2271c4dc939b133a02ec113835d06be26c40d9932d13524e3440293d18e4e4c72996c35d06c20f8c1b18361094e25f432f81b30da2167426f835309521314277926911821ffc400858f0abe4d6c8da93b1106a462c2e291de90b34cb4446835d06be4f4403f83bd13291b9e3738858a7a326e49cd899d01764f444d889b92753102c2b68994a65b26e4446939b133a02ec012801d00ea023c9d489c7265a4f460d980df0e4e201492284a90ad627043029542a787185430c933b13414ea603a89b927364ea44ce539b8b664e6a9d4cd03265b102c4d8529792fa))))) (q (q (q (ReplayFast.packedGroup 6 0x1048b048678c4e156a42cd48506d921466398c3718ea361462c484f9812216c5fa483b808e023a3f4c6d527ea0d0a3bec6e12bf51d06258885a8e7b1e04aa246ab835e06b40d58a8e8ce319bca8b45db83a619ec1864545885e4772291cc012b21144e29d836c894f55b412e448787423d2a221c0bb256110ae26f81da874719c404043818e521ff21b1c5310a8a151c9254361836a50f21afcf6b1f2609fc7d0435d8366482a1a9d3f5185d0c762d195388623051492d41db8b46510200ec01d03b505be25681af0da61cf200ec01d29cd03ce1779262817b065409840a9a3d6114407985d50fd210aa02fc47d29020da2016c6d52bf5007602f840d005a02a4237805f09921374227801d0496279c90184d109a612fc4b089ed1186274419981170da605040d783ff082a38044e48381111d02a602f84c9005a113c00e824b017a27644f3920309a612fc4b788d1142e045c0a080a909ba0ffc20a89f5113a0df40d580bb0e7e1f4c956823f125902f6206805f899200b400e83a300be02f4054836109ba113c12584a913ce289c90184d109a612fc4b78a2b11a2285c31186d10282197440788110e761e5c41a848d23be05bc2f481ad090e19420b7c6d1234605bc0b691df00760a040bd40bd89920e8c02f835d06be0ef420783fb00ea22744fa8363099200b418e80bb035602f442c8bf3185d02f60d586d101760d8426e892d01be1c8439387cd0f3e4ab46178457017a4ec4187898881530cbc19a88591259017e264802d003a092c254835d06be11bc02f83bd081e0fec03a835303664914402880b0e4e1e8c06f80bb017202a426884d31076216202fc6dd08de137422789e72406134426984bf12c227b446189d10666188c9a681af0cba1ffc188805f0e8d0e8e264802d09ba00741258a2308e211bc51789e109a2134c25f92031466235450d897302820ccc08b81af081e0fec9a688a113f20e0692c87fe86c7134451543618b3a167c4fa939b125902a649283fb1241017e2cf859b0d561a9426e84a906be0d840a080a908aa1c2405983f909a22804492805f10b10d4e237847109ba223c452920309a2134c25f8883115221dc44c83330c46197418883fb11250c4636e859d062100b6996802c863b134c46843118622203a016c4a90a46144c1d18a13005a283c36784c914120d4c46484c1241e28142f486130cba0c7405e88ff036a0b8c2ed4353897e28242548352805b00b4a848a08805b00741d1835d06c6110c1c080bd04960d741b18943005a54ac5028a1328ee480c168896688870d741b184430702250a221c24b2406259c126830f13050e8e1ae83630d3611221a9c35314090e06306844886a71b641ae83630892284c32e85e90d162144188c8071c01017e37081af09de200490788350bd2091a012c8070f2e1d0200ed32d00be09d42918513003a18dc907869b0c25007600e82cf00be09d42918513241e1a6c309802524060c441a480bd005a281450f896b264e1df43cc913529e2285c26688cc8623017c00e920f0bd21a6c13a85230a26184c0129203059e0bd405e83530702284c1889326870312a4a3b8247109e214c3c087a3264e53c450484cd11910d4e254897928ee091c4b78853099a1e8ca7888ba862312a43bf877d106a1e6489a82471456133446d81ad0681091e32e86d50d1500b61b08363094e1304195402584ea483c29185130d36184c0168380803b017c13a8523005a0d841b18311048e09bc13884a7003a283c4648a0524c6284c90792d30bd207049658a08803b148c13a802d04e20be41af8353003a00941d1844310ce3d2c1418f0a88870d7c1b08fcd050643c21d1d09f05063e62012c35d06be438c1418fc2803b00941ae801d06be0d847b99031207a40147908043012e161411187630e3a1ebc055836901aa0e7404783a286a70d741b0836308a20d4c43d90331eee411c804839f08861e9243dc35d06c20d8c1418f0f1f8a3f5c7ce8867812e00f429f858522fe505c3d3444388861e9a1a9c35d06c20d8c87c90271e9e428487380970b0a088c1cf875d26f9091e02f8353048d13d60d59318848f483c34d8a130bd2091a188c05f04ea12a4291851302e6133426084d5241e184c2f484f506a6284c5048a050da64b4c32e89670d1621243c5934113060c4405e82d128ed13d6291802d29110d4e1af836306a613d414190bf08a2430227ac35f06c6405c228901486a70d7c1b18fab08a23e9a123c4d3099212fc4648a092596281202fc05f241d08969af939280bf148c01685130bd21a6c43d8613048e09bc13882ef12ae0d8c1b084a7128e197417c8d031286219c254835306be13d42288455084623dc9e08f211ee640f4802803f012e1bdc2c291710d1e1cb40998cbb10a2454c37a807503c6017c05f822491ef0d741af83611eb240c4855910f1f8600f4084931523ad13d64ab836306c2129c4a3865d05f212a41ae84f5222a42b47ad903323ae0c3c8a992d3017a1d240d4922b258513d64ab865d0c5612a41b184f52376254c8ef8d2b10a23c947bb8797007e0da424687b1028a513227acd03128611bc4a584f525a521ee14b824786ba0d8c47b88fb08a2091c8098f411f4a00f4aea91710e5a1cc43ec874f288a10aa123c8f711f6091c1cf887b1a563db243dc39f10f523ee1ae835f218e) (ReplayFast.packedGroup 6 0x23ac05d88a9083a26d436e859d0a3a01d41dc856b239e26f43908727197623fc3e6880512b6267c94f92450666045c31183bf09521c243a394910272195c25289a491ff047caf7451d826a23240a4816d0e7a22cc454841d136a23ac1b8816d0e7a26642ce86dd017606cc01180290a4214748f283bd023e0dec919856b095226f41f1862926a60f6a46ec6050ca1232609a814911110fae7be82792039052611d816c826b22a40a4816d0e7a22cc20e92810f421f5495b84a90f3204d405995e50d820fac05d88f90ad627ec014852106e24d741f189ff07b64aac93388c487d71aec2cd86c109521b8419f84d902da1cf4014852110f2224446e856b110a228ca858e7f05320dc49ae83e3114e0cac1df83db27620fac911886f88ae225209ac8a9029205b439e88b3083a4a043d087d5256e12a409a8891253e1aa61df817d86e20f8a09ad2810f3e20a43d087d50e521e6437081b5065e13640b6873d2756037c47f85d3026a15ac4fd413580ea4a0495b84a90f4206d4197816d0e7a00a429081d11976258c16b886f0d521a942cd8239031e0674482813511920bcc1ed893f02b605f44c0486f90de20ba482c1d11976258c25484d9032e0674af789ef022e06249328165118921be0b6873d03a232ec4b1886f03a614b42af82150422565cad08fed23160bcc127893e8ba7037c0e981d10b3a379c9bc929f25220d5c296855f0422565c7f692490b9e174c3a348ff82da1cf447c8de706f60dc498e48a9847e05b20a4d2810f421ca495b87990dc206d4197816d0e7a07444fb889f0176473c03a81490b3622a2464c3b507c505260b6873d13ee1f5426c88b303a20fc41f7837b077e23fc11c819702921ae432b933b0e8e115c50541498952074c18684a5131628640a488c891ff0efc1bd84a90d821aec99d8a0b08b2115c0c494910272129450c414980ea13640a4818911f7043c8fa48f7895a4ada46ec15b112e4adc25684ab10ea0c6445348d5865228a2468c0bb2bf505f6126817c919b4204105902c9193564c51048b3882622ca291c1b10a45230e0d89590916705b4205801b0046023c0e886b311534a9411c48a580fe1f6a450c1d10a2b507c7458e88852b149428a829490fb065c932478f8362576239ec0d10b6657922edc59d2b190d4e20b808e82db176c48d873d116606b41a9816d12660c5c37283271232245409f878f06821e743d087990ef61e0441f873b0f16228449584d110fa229434e86570cde0c04494828104fa12b482e48a58bb6237448a878f03a607442f486051262337c4938daf122e0bdc12693a50416404243ec78f03a6074468289290cde22a434e416d86a61cf445985b70bb6246c33f816d06262464450892b0962197c09f86d5035a30bc97d92c30f321e6c3c5883510fa0c0a450c41106a521f68d1845f88be4c7a0b6c9331166176c0b6473d86a621f4495873d0952503243ec73d09520ca446889328e7b0c5448c835306520c9449989150e7a091443e473d8f1e197c2ed891b036223243cd883523e624c49cc885b12550d4e39e8353065222ca1a9c73d064e1cf42ed891b035a24bc36f89150f1e0d143d088070dce24ac8e1873d0dce24ac25484ad12520d4c39e866f0d3a24bc45288dc8e7b176c499873d116622840b6c91502da24a40ad832a82db176c48d81ad11921e6c41a87a10f2e1cec3ce87810f1e07440a084af0cba236c8f9816d091a24c4140841f1976477448b9327124d22861a9892f11860bcc45088dc8e7b1cf43c7832512291e3e2ed878f12351cf649985db123624bc39e887d119a24ac46a924c919b4e6449885690816247a39ec73d0f42201c49985db1236104c49584d3119a22ee0da938c8e7b176c48d9479125d0d4e497873d11760d4c19288b286a71cf449985e90bb6246c1a9892910a6236a1a9c5db123624bc39e88bb126617a436f815b1232197c47b835290a7214c3d18c2e91ef056c48c865f0bb6246c0d686df065e12c449583fd0c1a248c49884df0b3a23dc48b861b05b21d1c3cc884a91ef176c48d832f03a607446d789270c321d1c3cc94f1059e485a45dc9330bd2176c48d852503a614540e889150c2622ec49586eb273222cc0d688c90f321e6c3c5883511b624a40ad84b9123213e49c9824d031a397c48b48db895e091a45dc5db123624cc48a85e9036a22ec45983151232197c464879b106a477c46ac4a911a312ac466d267125123262ed891b03a6074442582cf05a2485c48b48bb8bb6246c95589328f1f0b7446e473d925e237430288a08bb7074c0e885db25ee245a2edc78f0e7a0c3c48c824d0646090c1908933125e22cc32f86d127261e2c42485db0d151e3e18d89148e7b1cf419088b28e7b1cf419189328a0f141c159473d91760c3c48c865f0bd2074465d891705ea1bb41878919027e193c314892711862454126830111ba1e3c169873c9187074c14d48bb8bd2074c49885f1122a0bc414d45db895212c46f2892a82b7056c2ed48a98bd218147068931122e337c6d78926914b1b8c450c56b126122762d682388fb71b6cafd469f8dd61f6cb094691823e06fc17a81308d1f1a4434f868e9133296c529847114ad224e30286b91ba5223e6658b0d095e32fa441d2990b534bfc95142ab8b520aaa43dc5490a66082c2bb48598086216243bc2891012)) (q (ReplayFast.packedGroup 6 0x3fbc0f3825104b20b8c163831b119224d2163c1d303a2485c4ad4259883624144ba4251817e02340e881c31fde079c17088c912e9070e05f808d03a607444b581c303ce41a4128808d03a202fc4b581c303ce420429c90630b023cc40e99069026a089c91587490e9a454c40e93d904b20b1c1a98249063615ac4a7435383a21c6483142c7826a071c20d88a310e60c6c285891b1379079e16982db05ae106c18d89bc8387232405f89750386090c2b58970838704d444080b9017e25d44ad82e3042a1f6a05fc1d303a20b1c0f380bf06a6084c0e1436f863609221a9c245048225c44ad82dd126a0d4c19288b908324aac4b641c3811a04d411381d111021cf44ad824905ba24d41a9832506260dbc0e1895f00fe3ab239ec1d103a602347f6831b126a09e47b446fd8a7200f449a922b064e0c9418d83130ea21d344bb88b912b6256438e881d185e1e643c592c50dfa0354a0546fd826a089c38c8248817f079c0e881d3058e023409a82271fde418c79890810a7202fc06a86fd126a48ac18d874d0492207438cc5b722f91bf604681d103a641a47f7825184fa3e1205fc1d11e62418c04a8fef007a42040e9906910d204d40e38881048a09043b4897112b61c5438e87190b3e51e48a987510f324f6491591ad04a208c405f86fc83cf02340e981d103ce1cf47f7906920c63cc4840803d2816229638a871d22a61d44452476983a23fbc01e940b20c51cf60f382d305ae25ac20bc87f063622220f3c08d03a6008c0e8801b01aa1cf43b4897d1fd63fb47fd81e7011e0eec1dc95c51fe2105c7f9497d84261cf23b4c08d03a2084c78c42ad8b020cd401e853924564a343a487510e9a454c38e881d27b24f6c2c9865f027e167c36891a50ed20ab4abf473d81aa02340e9802303a2006c83490631e6242040f3808f0e7a41f2484c7a70f62454c3a988a5a7b20934915473d87720eec83c9077082f151c1ab93f90f4e454c679825927b1079e0e88eb2811b0234189813503ca02340f38353864e1cf20f3c35303ce023409a81e5048a0c941b7c5b704ea071c482841710d222e44ac8881259e25b21a9c08d026a07941a982f3120a25c42b5897486a704d4113808d063625ac12441e783ce023409a81e5120a08a64af856d12e1079e046813503ca07440e18eb31212259c1678229048a2414179895f12b6229444041c38046006c122808e811b02340f38349038604d41138352838702341b7811d03861df6072812e811b079c1a4808d0efa09144da81d106de32ec2b589bc8efb079c1a4808d135a07440e9836f1b5e267c09a8889017206cc65d89bd0db211c42788211241502360f38135011a07440e9836f1b5e0b3c65d821112f202e43be87db144925e644d88a3112a11c48d0408d848a07440e9836f1b5e047465d81bd12d2023445dc8bb13c6275423889cc92d34684510856b144922ee45d847508de283245dca2508e6281a1b7c13503ca0dbc12289710ada103c4af4419883215b44af436f83ce0d2409a81e512b60bdc1678227110209240d883410f42201c1b7832912ee10444b694ed02a222ec4b4436f92b622e4374938912da1b841b7934d12ed0dbe3748605129638044b441e7841e232409a81e512d62204434893503ce074c01181c703a2006cad08eb3011e25bc45c820b205a40048088f1d012a029c1b8902106de1bdc3d382510de925ce1058f6e92df04d444080b906420ca44ad802d12ed25ae0e880e51d65259e0e88961ab2e3b04757495d8416419a4abc6292375254e10590629263082c79848b7833222da497c1af12611446288892e8a4f06bc2934025895a00924a5c66f299d251e05d925c928711bc68f493f8dc255d249ec6e12ba524ee00e8227026a48a2499d4b7089924c636992bc925f1464a92431d88de0c72496c4dd266124ae29c914e839b07349ab45878666161a494c4ab1349249e2559292924b04d44a4893914e224fa350c1b10e421c9c8d6879f10ae1a841a248a5914a25d2491c62926b924861138248923f0b5c42d42ad8ede1db40c482ad0d59247694091af0461246e2d08e4892330474166422d845a203248bc27f278924562cf86dd25e6471a459c915096222ca48ac8cb0956233a459c4af142922a632b865d0cbe54fa429c6d52bc230bc43a430392ee0c0c42988b8860722e44ac88db02b625a20b6c30102da0c0a43cc1510982499239ec90512ed14760e981d106864a04167851d1205174e20983538822092210dc03f27b505b610d91688293008c00d8352826b05b44598135029208ec4d6451d85ae485c4b64149865e22cc0b6873d026a27cc26f823d113602ec0d8823f14421b7c93787a10f321e7c39487d51052174c481413582da08f428e8879036604d40a48b1f11d5147609a851d122a074448b8eb3059e4b6c44481b302da1cf44cc88a9136a1b744368442922f04d428e891502da1cf40e880752b8a4b6c44489990366110c45486dd136924560e882f512275714ae7451d829204d40e981d10a3a23ac48592db059e0b6490b88e48a3b052409a816d03a2244c75982cf25b626f42b5851c9227052409a88b302da1cf40e880752b8a4b6c4448999137a06cc45494fb088524260e883491d65241617488c983a6074490b451d847e26d209ac4d9116605b439e81d1026a23240d981491332) (q (ReplayFast.packedGroup 6 0x19ce269866d883205d2334d26d23e905be0bf818302dd033e067802e8c5b050492d94ef29e117ee0a081af091d17ae0d992408ba71194976862d04dd002e000800b02110e1ea0e838680e701cc017430986120caa2d0d433209115865da8bf517ee2f9c68f8bf88aa312e427c818d26a50eb61d6878c8a5300d4040451d8aa257aa00ec01d2c7d0f6600e83d88a0f00743394159803a056220cc01d25e1102600e9602880f0074ac24405803a382a062c01d01890c0e00e93a085fb00748f642b1803a4862156c01d23710a5600e866c82430074090422d803a44fa092c01d024900be00e802e84530074294417ba57e1a3a0b7c79d0f321e043c58506829357cc79640bf8d0e1652046c0412795006e0e981d1011a02fc167834900360a740a4829905ee191c0bd860502de3e3c7b48f831e063e04452803d27b505be2f4815f0656056c11689c5134a12bc0b782ad135a4e1434f91dd133d05ee0bd82290c0a057c14c85e9059e0cac0ad822d138a269425782ad12724e1414a899f087a4772156c8a9026a1dfc3c188350eda477c3458e13136a1b4c4cc840713590a560e88f351ff21474847422d8bd200a429081ad06821e743cd8781106a4e1414a88db045a284214ac0290a42280c116c8ff23ba10fc21e924684530a642f482cf03ce08a418a829512f6263c4c3947710f22612114c32b117e23640ad88cb28ee197446787e90952584a0f3c317065222f20bdc29902f6079c30282f9053217a4167832b052a08a412689551292197c3f484a90956499c4a2422983a60744797907320c200ec9ed94a90e3641ac398843f020a03bc83641e78532074c0e88939117e09341948295138a26b42699267125241c20bdc2f902be4ef20a4c01b053a02fc1a4817b05ee09d4167808d026a074c0e381d10292079c7c78f691f063c0c7c085810a6a242491585d30b96476c3a4874f0e9a3e1c8a987d9104a20749ec85fb10ba197c3678f8d087610147c441e7817e0d2400d829d05ee0c4c1938275059e02340e88229045a26f451a898d03ce1e743cc875b0f164e4c2e5841901da0c0a116c22900360a7405f834905ee09d4167808d026a0cd40e981d10c360bf479790731fda36fc83082b102ce160494682ad0f021b3c340822c85fb03b417e8dd510110bf607685cb026a071c0e88feb1e323fec01d875f02d6160429a810905fa3fe439687310e661f643d6883723b617ec7f886cf08763fd4202c35b279e142c2d0892c8453006c14e80bf06920bdc1898325064e09d404681d111ae218c45e88d9080a041c2f582570e5a21dc7f58ffb0ac233ca0a4c1d1029105ee04681d10c6e08a40af817b029305247c8417b83a210142e584191fd63c647fd8f69007614d4334840902f652a47fc8ff508763fc220cc91704be1062202c1d303a23cbc7f690611f0600ec9eb8808845302340e981d1045210147c1863703a2174c7b4466990ba50fc6b945d383a2245c20cc03d1e05101604681d11f2108a600d80bf011a0bcc11443039fee0864430919c8453102431b8349059e074c0e88939116a06b41a0879d0f421e043cb9385128218a408f91dd26a6107c4a2814904523c64797825f8082245a114c141007605ac24686a30cd2097c15841498812074c0e88ffd20ea3cdc8e89090803702fc046801b05de0bcc49a822908120522114c5d3003602fc17982ef069202340e885e9080a3c643028303036e106409780750451101600d82150c0a08a600d80bf0bd20d24177895b05e60b3c046813512ee1b541a18799235a384c4b1830312de091420282288607256c19582f90605174e00d80bf05e60bbc49a808d03a607447fd81c3838641ca28ec03d03a6074413e90611b521bdc0b5906b088241c220cc1d11ed200ec7f5815f26521104a548ff08813074c0e882511ffa09f483a425183a6074414487568293074c0e894f51ed1006e00d897504a2052404681d103a63cbc78c890508360b1e13e8f0284a3006c04681d103a625d47fd9073120a106c0e1c27d1f1d052600d8975038604d404680bf059e0d244de81e70f3246b470989fb03a2074c6d78149048a09442048968829307440e989051b5e0522128c409080a22ea0e1c0bf059e006c1a489bd03ce1e743ad808d03a208640e18ff683cf51e41a08a2d0362091445141c3817e0d240468135044e1e648d68e13076227ec4f18405081a092200dc0bf06920b3c04681d10036256c17b86db068609d414c879d03ce09443ad86fd04323ff431e886c8037070c482801a84a3074c0e88f191e5e3c0c89e8f3683cf074c0e88ffb20e63e3c89e9090803702fc1a48135044e09240e881d31b5e023400d856f0ba607440f3899f135a11c47fb41e783ce1b6c28e87a1100e10344ea88bb1be1079e4bc8888803702340e9802303a2006c163814920e63b2c2b7808f07763e3c12c9086829302fc1a48135044e092404681d303a209440f3906112ce0524492835384fa3e02163c08d03a6008c0e8801b1e5e22842b7808f07763c0cada825984fa34aa0f3c0bf069204d41138249081a00f429c80bf069204d411382490b6e02340e895e30ba645f445d88210e3a1ebc9ed81e707c23b240b58f8a83cf02340e8917f03cd094605f8349026a089c1ff824883cf085476241c3823a03940de812e817f02fc04681d10386) (ReplayFast.packedGroup 6 0x1c7437d93db0aee00042388388875b0f0c0d980b90dba471c9c0876f235a201c39488271c02037c9d980330a5a508a157c37b026a167c19a81d303a21d9c2de92eb105a185422b9351021e0abc166846b12c9079e0d9813501721b7426c859f066a4be49aa872125de11648d68747003608c415783ac82070714011809d04a2303401481350dba079c3b7882d238e4ecc296810283cf04d40f3825193fe0c8c4cc41e7836602e439480dd01be1b7440384ef2bf2136419a8c0d1bce025c1d381e708b206240b284b70fee4554b0a93e91229079e05c859f03ce209c8d691c704624fa48a8919083cf4eccb0a915127a5071604e88a7038a0c8c44441cd885e119a0e2c09d114e224401481350046167c95b9281036a20bc3d087990faa46b497092df0a5a0ca443a84ad02074fa48aa9148813b008c01486dd09b204d42cf8335013a224408192b723424a040da882f09561a0c3d08799112e1d1c3ea8615255a0dec22b93691129040e444832110ea16d420b87371109027601180290dba04d42cf80b90366073404e85bd24c248849b6882d104e1ca43ea91ad01be00cc0e2801b0205071609a89990d1a07144ad41038052008c0e681b30dba04d404e92210172167c2de882d0e52037c0198827235a1f5493484b126da49843b384e909b20c840f382512762379c0e28457074e0eb204ec1b3026a02749a692c7020610ac4cc4103826a02e404e84b10bd6167c9a687ff235a08c4028878b03661b74963880702be163c26c833524660d5c2a588a9101e040c09f816c8a9704d40d9934d258e10ae187831b11c20dbe39b88e6813b094409a80b90b3e06cc1b7876f0462471c2c6858f0dba136404e87d70e56037c06e821100a22194215409d826a02e42cf836f0ede08c48e3858d0b1e1b7426c8335038e30346f38359013a01742a58211075210ac97c8ded0e4212ac341874725b2187c30e83ac8a9704d43b791c7181a02741ac8de70172167c11885490b1a163c0d986dd09b20cd40e384430bd60e94255868300364fa496c880f0f86185c409442b8f2604d419a81c7006608446d493db0cbe1c54407961702d90dbe2c681b3100e1ca43ea938d01be03740198c0d012e4572128c8c5064226620e6c1350046167c01480b90dba136419a92ab28c64eb495b91a1250224742c786830f421e643a38729235a15343fe91c700660ec410880950c761c5a0adc323049100a6014801b29be240a014c023026a16dc4904023804600a41b7842b04a214840f3854b0486040e0d984d9026a02e419a886b133225ec2d1815b062e0c4c4d289c5039a0504256934d0da622a4081936c8a9704d495b9281095212c425687a10faa152c4c0898f130a4b84372866f12960efc1f1843f093d152e0ad83171439079e45e81e702b60c3c46c88bf11664ada081d57325961ffc2fd921b0afe1d1c2f9810284a310ac1b7802310ea226c2da8884820717bc12883c3020604042a5872e8b6b056c44b84ad02820c3c18b83131112229c43f86e110b64b2c143921a88570dbc0148023026a0cd42da88751122226c0d7813f0486137c061888923424a0495b87a1095212c425687d50312229c44b92e1255a116433783bf085516d601482430b6a0dbc34781b3026a02e437091a125024adc5dd87a10f321ca43ea91ad01be006c01988ad11f204fc25692ad1c264d440e283a708b20eb22dac0230a4110ae24f842f11290dbe1908023026a0dbc448889b1112137c2d186e123424a0495b87a10f3212a43ea92e1255a0efc19488a70956225c0a8815b09422214217886f27610dbe1b7842b11aa16d419489fe8b6b04d43708bbb25021e8439487fd00661e648d687d5256e46842d192e1255a4b7c70980970d3e120c0e285b48d3f0e9c029835900ea4a043d187990dc206cc26c813501720cd40e3885508ae46443de87b700261f149f4814511f61c22215c32913890dbe215852106de1a3a346c1d103a636bc4cf88c908e20bbc4de436fa5024adc3d0879909561f548d6836f0b6b04d497092ad25be384c9f487cb0e0e006c3c645218036240a215c135085626b44f986d52bc21e648d69605120510ae09a86d30d1e468494092b717761e843cc84ab0e521f548d687fd006607141b7c87913e1071697092ad25be58141d393e91a961f2a014c0230052234c0e2832113690716510832914624adc2558879143100a609a889f004628844fb802914620c8c4da91a125024adc3d084a90e521f543fe92e1255a0e9c1df817d13b900a625892b7136a0c6c187894f0e6e262a011c029026a089c01180d3099e10442da89f70dce071409a822706dd0716518889f11a606ac26f81350172138419a8525005600a4290894f0d1a0cdc0e286f1061e262c32f813f2af628640ae867d034e1b2c0878615031210ac3c986cf268228b4b0889708d1b253c518889f11a606ac09a85a309be21c419a832b136a056c36a885314322eec3d087990f36197425780a5014e1cec3cb87d5235a20d43a3868b0d1a4a748d19295255a384c2a685c5295d073609a85a309be22d40d58955066a0cac49c82f902b61b5461789450f421e643cd865d095e4b043cb87d5235a1d1c41a868b0a6a4a5495692df0a9617140e6468f803623aa116c22d025d13162628151250d01be037918c8d031b7493f41b98372)))) (q (q (ReplayFast.packedGroup 6 0x10f46d3835b09f6139427394b128de36741ce80430a620db43d3850b096e36ca0bbc3a502ed077e5fd8bfd0956300a0edc281245d00d601a80811b92185a0dcd1550fb21ed20cdc2af096212ac572417788a21d7c3dc93ce8183521c06081e3059203040bb819b095254ca0d2c30d0655066e0d08193025e06e406081e309521af435a84e109c6015c223819b083e180434e8c068337064c254819b02ea030403281a503c612a402b9143074a34a4223883b1cf6523420a828903bd06e606081d103b619fc1b7817706fa0de4a3e8065107606e43ab83a51cf61a1c73a437d818205dc8fb436f8182078c254837100ae11320edc4a90d7a1ad414c869d03b5077e0d285b51a5212a4a9984e109c637fc6a7868f01da05acae48dba83b712a414c844d2a660a4c13a81a506de076c39d8e7b1bfe187407688370e66530a0edc1a103264ee20d2c1a51b7236cc34381db034a47dc6d581df09520dc435e81a10d6a064c34e93b90e75077e6af8db909521af435a819303361a746d981751a5e1a1c57641db8182078c02b84a9088e107c30041a5818205de0f1805682c752641ed40c182c6363c0d2947d018236ac0bb8d9d236e36841cf853106ce1e9c3d9875f1b4e373c0738d5f095234bc42c417782c60694a3e91b71b42030421f8da708a20e9427284e3196a0f743164169848a20ea0b1c1a50182015c1058163087e05a40ed83a50762346c0bb83dd1a3105dea3e91b71c8a05dc69f41db9cb60f7473a8d4f1c9e05de2bf950122de10b20b4c0c1034a058c02b820b0342064c0bb94c502d105de2718b7e82d303040d28d2902c605a42ee837703a61b1c361855b045215e4125843f008214cc02b820b09f612a427081930336135c273837d03be161c6848e3f00ba115c22c83dd0896120c24283851a8e05d40b594e91aa605dc5868489036616ec0ed458786b603040d28d2902c605a42ee837703a61b1c361855b045215e4020853300ae082c27d81c903be1084285962683bf13945be4169887e010402b84e109ca138c3538dbd1bfe531c3468df7196a32dc8c884ad29421ef20b1cd290182015c0d282cf0952139427184e703be11146e5948d01ce00841ca86fd008214cc105836725ea1e9c3d8827d0f661d5439a8df7020a01743c68705105646440b181690186161a0efcd290182015c10581a50a6612a422287db291a077c1d5860a8fb7450c27284e71c56386c1d8946f1a291dfe2558aca8ed3010c6f046fd9b3a36f46fa41a5881a103c36381a506921bf23b3c20b2b1d1d7e22891908eaf1384271888f172a12b42558b128c03138c27285f328e618046bd468f8952111ca468d811a9e05ac347461d8a7a09fcace436f86de36021bec3dd0c390dbe27084e50336138c1b78ce319ce12b4a768b2086df0dc4270819b09c60df41b78cc5095a53b4589437d89c2139c237837d19b51cee39d84e109ca3344675846f19f51cee272873b0e7b11d42388cbc8e7713842728ce708e6332a397c5c90b961cbc6d344b78b02364a225c4e509c637e4a398e4c870b13942718e0328e6398a060c0c10709077ea8192b3116103062da84a90d7a1ad427084e50326066c36184e308960dc40ef8db91a5a03040b581750d3a36cc3438b290c964dbc6d541df86e2082c0ef86b509c21394361864b28ea39ea0efc20b0e7634a4144804103be1d3c41284b7291a34d49f88d4e8e77082c060816b007a0a240ef85d39a161d42225c5b509521cec105873d1c7634f4060816b0512112c6dd948d0ba51cf639d85b529151cee2548db91b3a34b4060884508961cbea468d948e5b291c51f84ab14811c6e2b4856d15a11c662e5885e8e2f46dc72046fd84720922378c1e327fe0844688469f900e062422c84f08d1f39ec6d58dff0a7a010407685cb1cc91a366fd84511bed18b66d284811b4d187672784811cb5185e02882c88c172c746ff46019cce0a246d345f38be6362c6af827f1ad117ce58b8e0504fa36e22e9c0ed1be916d629785331b7115362e485cb0a973894a468df4896f12a4223449989a21814909449585960b34174827088c3125424c44438c461182215d5650512557220bc60b0c0208a21d6d4b525d90dbe1b88cca8247174c0918466855f2b9c2578c208003006c00040238272195c18640018046238419288ad064e243c18d88eb185e1e844038001269a0ff4481425185123e8a0f3d4051b8507162649532804700041ff80230036243c0008135044e09241fe8321061e240c1b788ac82b706dc05e9264820701d4099409d817217aa014c4af0c59008e09a822702b5000609a80230b3e00a404e81c50172071c0009463275a4684940891d0f421e6439491ad0ffa040c8e341c7836602e436e859f0fae1f343b8872b0ffe209c8e3823101be0374afc93b30207014401985810a5a0ec4108859728062082000c023013a07141288029036604d436e84d90b3e30346f38103000249a49308483090a0aba000c135075a0f041e183590172071c00092450bd637b43ff803300a614b42a387f10b2e461c40c86612c2e10942464001826a0eb40d984ad0906121400092f903ce1c9c40291e680030d640d9813501721b7426c859f066a00048f384430a5a1ffc963803300a646b43c587471b5205b411840018a5a151c1d2801b22b22064410881b0f66) (ReplayFast.packedGroup 6 0x17ce2f9847508de314c16b8c908e1f1c3c3af88d3808a3c72467c0431e01232e83b820b2041232610782131fe123164988f1c917f082c83248bd867203aa037cb5900dd22ee30295f6917303dc224478d84161e3245ac2971b810e3e1c7802e91672dec1718cb091632dac8d08b80915b2dac96d8b8091532cfc5b582d116a50e16374864b0d8a0e12453cb4316762cc45a38943168122965d591a116f10e16374864b2c561ae41c248a3ac1a0e4c8f8938e914336bcb0692ec80df01bc20d82e31be5227e2d88c2a913706740c78130912f162c114489587a2162a448c371089122265b2865f1755208636c86cf19f114ee29d853f2b2a417a33ac30d0cea2082442c14118bd214e59684b109562c8a0d0c3390212068442948818cea0c3243ac6b910e921fe204864a90ef12c4abb48758b1616c2439c67b299921c6005839890df01a40fe47eb8d720c1c16646958d2a1faa435c5b1021121a6817901105023dba432d47516d62e1c7e78b808f7b40b43de8fbe90c70ba461548618412080a42cc2bf0211048e8ca812290a719d411446319a0e18c41144845a19a09f47e4483784ba0eac300d2770c02548c82c483387560e947ac482f87560e94818482d98d2311c66581431991208633c822890274dd4a1b47f79f920ebc75447eb8d3204223f3c63d1ea11f6e3ed83af07423a923edcea307523f0a2d8c6330c5e08a22d6c227026a16c42d687d9803a542a3dec27d21891ee6323864902111ed681a83a1207d1dde75c83af20691d7e01f870e821748b40854757874243da39dd5411eb91cc62ab949c8e5f2ddc2388b6e8e2f06dc3ef470f8a624c1a382c12d025603aa37ec5330a5a3caa378d1ef281503fe0cb819d01fd1b2e21f84668d8f1d4401d87330e3a495a361d10102d63d3a05fd18f017d1af68aa87d92c2a003c21446b58fda11da0c9c19308351a9e2bf94e4886b10d41ed46a1855e09ba347cbc9190656c461e449d893a16262c483da8d1b090c17b41a78932069a2eac5d5128d19565a18b4116762cfc5a387e11491041e04b816b007602bca3281068c5b14d434380bf287e17f230ed1a7250651ca0c9c19308ea11cc60c46178162111a305c15907ae028a300d277051209f486d45f99e3a40ac0b58f6e8be73154ad145e187ba101a0abc4b109562c2a0a9c15702a600ba2efc64f0c4a09ba2ebc46f17f1175616b81e50d410b6693582d90fce1e8ca1d45c98676047407540c7837a031c07545b5885e54f22c3c42f097e4e722a6c4b926a6152e35884f88a3b536417194da89f70704afa44e78a7e540a036c93b047101a6036806901d5139607e85e7289d138e297914489c318a432944d7817606cc9e8406f96b22cec20d82d91679002e005806e896f002c28e448980164a6a242c00b26cd120e005963c8897002c70b43898016175a1c2c00b2bd90df60058bea85ff002cb0842c980161952157c00b0bc103de00580f6855b002c8e94209801647e20e7c00b2299069e00582ac8343002c8cd410980161b2a075c00b034d02c600585df01610306005806f072d015e01e803b1edd00d607581610215002e0058035073a04241b284e709ca51f4a3791431c8100d60058d81001600d406080571cb503060848365260500d60d08109006a030417f843d2472396a0d0c1090a7e36aa02bc10901820bfc21e948d1cf6076c6ff400b9a5204240e7839f0016114402b8035034236e431e8482834304240e7839f06f9015e06082ff087a015c0d08da6839f51f43bb810907560b246d081a1821200d410592f4801704241cf803509f614c41b387a70f621eb43d987350fda46441c4847b00ae002c31e8d8a82130abc715844b0211064e6048471180904260848e3b0c7a06840c981310212073c1048035059e121420d82f5070a2fd2242c109059e073c10481a103264ee41788c7b070b030442d4209806a1ad427086c3199258bc60441cf839e042471d854d006a082423e87eb106617e429e8d9c8413042431e8e3a839f042435a86c30c96042471d852f0c7a13ec2a680350bf220dc39988310f66106ca3e80c105fe06840c984e3089235bc098841f00160b3c17883b90a96082470d83df039e216c285882b1c3e0f0464c4109870a34f406082ff087a0e147128d6f01de00ec01a81090e6236743a7805704160762241c72f240d115e3a586fb28490df601a8d2a83b714ec0ed436f8b9233ca104c35506ae386a01bc03704124fda01ac36f006a1124157c0c107c20bfa01ac0c105fe10f469482af06fa0e1402b8da71b563674021853106da1e9c3d887b30e261d7c6d087770de200d4688437d81820bfc220837d08970e741d587da86fb36ac157c2af070a0df41ce87db07560ebc68e437d80ae0abc10587671a2a34f471a95010e1e0df2157c0570416030417f843d0896115c1c28d3d1c4a38ac157850d294638d470d95011b9a1d7a157c44b055e0e146fa80c105fe115c02b820b0a6613ec69480410d3609d46e0863728ba15da22bc0c105fe0e7422087da88970d94225839d22860eac38b444b8ece015a20ac3ab2b1d0e16060844105fd0df601b8051041202021b7c0c105fe107c21e8600855f34a413e824b039e030417f85f3087a015c3058da70baa05dc1578d110de201441d885290e261ec41b584411b390abe6d080c105fe)) (q (ReplayFast.packedGroup 6 0x2492067c4e9019d138637584e0893b028424e46a3800209144ee41e78422079a16cc47305b105b6351816c8d3f136434f41ef850207ba1c3c357070d250e19389428a130ccc284436386ae0d8a492c6bb1249340ead495a690270b3c4094b25974612b45d44a25944a2c9c59784ab164933d604a93db23c60882512ca25096212b467a4cfb99ee4b6c6514cf98116021c0174b1d8d622c72677c1b314c533ae0d9951899cf442c31e910499c70b8c16d8a7498d323e41354c559d123a1c1448e9698a7019441d4c4ba2563bea4c2d58913092556aa4895504d516c62d882f6986f513c28c9452986715ac23e4c2585760c1c0844339867209aa610c32b067230821a5c34b0de51f6e14487da984303ac18481088c2f36bc30b4c1b9dd209fc76c4c0588e2306a600cb8725d22e02512ca2519f52fae0d784f097772ec45d484b115a116c62d88918976b50d499e48b7a32a1122185c2b905760c2c45b80ea972b0dec6f34b63842a082c7664b5985ee070491f4b4b84163a6a55cc2ef188107962cf880e81870794061482189622ae2067c8210da61b7467e40cb8196033a59dc407025d246648c82f6965b082c762430b81d60c2c4fd497792ee0802594d371175d2c8e8ee916705ed031e08f84690d621ae436080c6964306cc9634b1f9d7e08447fe4b1d8d721b0436280c681f303e41374b178d6a31043ac4ae5a4e2384a554c2171d11289e513859294e352f41d783a92225291e6178b6c947f2a542588a3a946b05ac6d44a3398662dba39dc73b07620eac7484a3196f24b6c5d54a118c4e2842517c581143928b65278a5725162972515c03f1aad28a62c08d56944f45cc1b64121833a04820d0c55b034128962578cee8eff12c43bf4a23847e52d2510c6030c1e08a250fcb8116d62b145bf84ad10b5287629c942f03c1286e63b82e3199128665058b6b167e0b7c5c240bf8a7202fc0ee4a1797522dcc16f8b4680e7028c2038072872758341c94a1587623b8a509c11f25da58241014a118d72189444b42d5970a2d4c16a8b3e941f390c52d4a0d9686106c2388b469417247463d82e117e9282674782151e391886310896a940f40a469590e88a3f147c1ef83d5265d0e4ea65839323e2155416546b58b661ad2502ceb9075240fa35ac0d1047117f6269844c84e723e413945f78f5a18f435a44ff8bfa13fc2fb47e78fce3d5a501c4ab271a17ac3ff817f0fe2496a500d225077927fe2578aa888cb4a648b38c4108ca119c2ab94d6824f18ac8dd40f181e207f4a5a81ff024e58224fdc8f904e127e613791951d0527de8ca844693eb56441a294fb19ed26264fa8fc686bf0d7c4c4827d0512426a4fad03504fa432a4f9d0d91fbe09f482a467d8c920e2433e49f18e52473a4f7d085041640d24f6cc7b13cf15ac63c49e3a6e62ea24f0cca50956325a4eccc7d18ee12ac63a49d1996e32f42558cb4939f2c3465f80291995070e10581c2939b2f6cafd48398a66082c2a4883893930bf411c49c7841642424e2c029173d227628b91fb113919f633e87b89383067411c49bd85720c1407549b98416421a4dad3f10ec24c7a4d8c2390b66559a0b9c17302e203aa249c44d092611224d6c60d089921d636088749353143491b48f981ea23e24d2c5a70ab5268635c9222905f2d4c9718b848f6b20bc3da499f8c56192a4c4d4d5201d25e64bc89889317262c879499d967a4b6c5a34999a506469a45ed5630bba03e607c80f5117a09b24cac41b132a2cfc2b58c0a932b15bcaf34493892610e24c7c16b125125fe4bf937c8de31604378487b90f614cca2e498d85fe21824c5c3a50756438a4c1c045130525e62b78979194526264bc8b74930f063c1fc486b867621aa319c63324f92616a8e8932919f00fc4674983807a010478449818d721abc325497fa312529a4becb6316c20c74599497ba23a34ac82a471b8e362cac2b78ace92f315b42b48b7692ef472c104497581da11724b8cf1100763c9a429c4e910a517ee25685fa892b047424a4035807600d24b7c539183925b6260934e925300fca5445118a3e14422f2c5e51251208636b882092d706bc8de45b58cee16d24b4c5dd1695259e11e80008413078c10449658aae0422284c4dd264111761ac845c884b1424212422b8d9e08aa4b1c3592491257e31a94d092b706dcaf449599f0e09f48354897848a000444b495580320df24a7c6d9194d250e18b91a7053d23e607c80ea8be717cca3a48e591e6239447c894311f925265aa8bab168e2ea40a18b6492832504588484b8daa523c4254947ac161802092c12508d1225e1588896928b2dac5e281e5186d250657a8b1302862bc249ccbd703ca312a49acc73178a30dc63886d30b4624b2498cb6f16da2d444a18b3481ef111407b8dca8c634b2c63a40c78c620422034cdeb037a01a4063820092530c1c1364435886a08a2492c3070526112a490c37b2559247616e82e30835246e1088e12922b21b490249098db60d0a482c5372b82164a47dd4b5261d2386aa588e091cf078c0ff82099ac20822470cc250561185e8f894b5271e0e4a1d6c33b0c2e0eb46d7488f911e055c58984ad1989236eafe843f1c6123665c38b8109622b12090c19501460482061c0c327c5235e63e8c891886324c4a18bce91ab1b4c92a486383ca384a3afc26310c5) (q (ReplayFast.packedGroup 6 0x8147bf4d8f9efe082c5118f909b173dfc7e583a10b6e01142998fe9144e16047d04d8180ca45d26bdc04722e935de1d28fe29ae70f7c3ac4d6f844e4c7c7d048d587ba3f741e5c57f012e29c425b83cb07c212bc7f341198cba12ac46a406ba5321ad4035811893ff12c44ff464f8dd2193a6b4c01b049134a687390eb087a43ba12dc66304b64c424e0c03f2955033620382f3036e4b4c18a86490652033433991f51a5216b44e04d29880e232e00d96348ce7006c000808b010e05ce0db8672819b4f7c0f18d6102e6022c8fd81cf02964ed449d91cb086e03320b9cc4112b611041de414b836e006c000808b010e04ac0b9866c819b006c000819d254a0334064814b1a51101e00d8001036e04c4099808b26520f7c20348c9a302025c9ee46a19192232a157c6a11e4d03e615780f89abf00f4a054d57807a21ee105887a931b21dcae542738406146413949018d721ac41048900913f1ac415d833885d71b6423a807f25610b2e8f08e7f131908f654f8a9708e22a6a090c12110ea0b2a0f3c05103cd07460e89075203e082c80f823d0ea21ebc17584e7219d0bae7a390e1203e14e411e874d103a1d248aa83dd07c2435c86f809722b229c42579614847b407c7a3950121c1074680f823d1dba085429981d12136089c6e1874921c2454c2c088410442435c0049407075e0f74867423da1c2074411e909b044e407c86d82eb18a6433c7a383ab26fa1d763ae931e85d7407c7d9804121363d1c1ce901f0a664c7c3b187af06da0eec86741d1a03e14cc0e8801b296a434c6a38edd00ca49f49da850d0a2e227c1758fb321c2092486d80410b6e0e9484d8581144e433c6a7c3bb1075115e299845729c5351e2998215281134d6180931710ad347ea808d530e961404a0a4cff99fe3ba41d58efa99ff0ebc1d8912099f7197c92942fb85f6230a661cb5d25b62d921c7d51b024a0e3a60dc1190eb13016467917e964b575c34e4a71807a4fbc9d34a33a7b64b9c60e4a05a71610724f6d5bf2b750c2e3218e5281f30c2c07c49e3a32a4e749a5436f86b60dba013c9fb04e2009c069410b8b9603b408549dd88e237c24e7c9cf0dba541a4e7cba70dae2ea2111c581044524c601f8cff25ad233e4c188ce844b0894617490fa1d2081481445518aa22b345d58b97085e34d22a8c551096212b45ce842f174915465648ad3085e1dfa27cc4b9085e154427c86b929a5122608482bb0911023e00c8021011d034e03080d2920f2c3c51e8b070f1e2bda481c39113b9240615f81fe91fb28cc5a848f3874a0ec4777437586ea0122475c56d19f9185ea5a861691cb09fc83547db8fb629c2453c9cf111e216a440c3b50a8514862a481f4818b148406288ac90b3563c60d4633858a18cc61548538a8621fa25bc539251254021ccc4b707311df66d7938f07351a6628c94f3271d18465928ad08c171a641a545e184ea0caa2ebc0972c2903164bc8521018914ee38d8ac5162215ac587442b8856438482f827d1fd104de29d81368ac30744038802e8a5f3aa410a8f7c898b08d442c4499875622a2209cc050835103e2eb856088032e042628cc8845b0e94863401b81ca006a0dec3b11d69058e24c935c82334a6411c86b52aad01a62f088ac803706f4097840f269210048f8841300d2012408c801b120623cc47e846f22710466116812f0236046495293491676182c1ef8dca81f70f8c050c0fb0142126c0b1406981ca04cc072936500d1021629780848beb14cc297852d20bd175e2eb8bf48a43148496d85248bc3178496d89308bc32cdc5cb8b551a3e2e32292c97913d914862628d4719f513162b7856b198d10c64538b3e8483216c63e40c5a5b6278a034c06901ca06f4097801b018901a61b88069037a039419382f105e64d24167824508260de41ee88651676241c48540c586f21782044ca0507620e9475b40858c7a17d2039d19510e6220421c4069837a039495291d90b920d2417b81bd06f204bc08c91d9269201a41f083dd088e2cec292843913021292034c06901ca04ca034c44100d2256c0348611059e11042a085e9037a02140448413098a19b414c85250a42006c309890f12020bd4a3b88ea80d303941bc81bd025e046c08c91d9254a11040349613087e47741778371047a10040fe83dd072a01cc09a852100362392034c2990c221504309843106e2110420982450a8226a430985250a1e37042f481bd04820bdc2d8833b023a01a40978197018a1df4a3a8d4f19d215b42b58cd119864b2c588477d8efa223c51288532b924dca429c56910a5353ea3a8ce50ad6351a3bec9f31329184630281bd0c22090417b811d0ef933966638ce508e633da6a3c56d19913386670847508e2351a670ccc3297e12b4aa84cc3998611bc6704d4baabe2c0a6a3cb09095a32d269fd05b1fca09f486e4d3d8b7253f269ac4af09622e7a410c821156534be59e92b7168d34b65468a8f09562a5243bc8772aa934a6045802e9a3b25842c08d57143a566a092c02708660492091d2ed02451a8631e8f2c86730ce43504d1b94c635dc5364d1989a2113268ac8730576465a683cd070835344626c84dd09be3352684c087045933be6778bfc81b306c49ca80d892cb07fcad791cb12c9341e536847114d13416204865281ff08e407f806c93bb2c74a9449258d5e) (ReplayFast.packedGroup 6 0xf1c68783df1aaa34ec6a083c522aa1e9c8b68d268a3705ac40482890d8d0f1e42e8d0f078e14d428d8d5b1b1e0f7c6ba4d8f807e14d48bf87ad0ff658946c14d5b9a1e0f1c42e803f0a6a45fc3d8875310121eb43fd96251ab60f7c6d64d5b807e14d48bf87b10ea6202428d8da290bb0f1c6878d5b1b1e0f741f08e512c4a1fec40f885d1bd1363e1e38d0f1b1e38b4b1287fb103e21746f14d8f9ab60f7c70e4d5b9a1e0f1c29a84df09ba13642bf94590f961f1c8aa87530fda20646ad8e291b3648aca8094491b1e164a6adc3e11ab5363e2f8856d08ed356e26f94590f8e1fecb128dad09be51643e587531012360a289c09709be136cb0e8d5a878f144c71983dd1caa025c2898e331a1e137c26d83c70f8e1bfc3fd96291cc2361c6ad843b1cf9144e01f8e730a26343a6b0c42f1a21144e26e84d90a25356e26d84d92c41146e28d96229ab30eac73545f7a3124fb2289c3ab0bee144a687ce851a1e36da691c03f1a4314dc1b64d0f9a1e348471c4d0f9ab2343c26f8dc30e924554a2c83dd1cad343e69180e51a4635646908e3907760f841ee8e811cae1a9c1058d0e9a43356401e853909be348474083df1cae363cb164d219ab214e473c816907560792687cc531bb534263e687f107e21a94246454d8382047c2a6424f849e1964999401f8cbe55e200ac015003e3422634c8c32a76379a612c04128bd2dfe0d895da942b0bcc20349fb874a3f0a4ded13907560e9450a49799b9244b2434c3b11fc10946434825102d209fe13e81d084a309fc1284301827e0c020c0d4c9030238f24b2c2b70bc90cb61968594918b24e446249558426255249cc213127125561078ffa9273083c78c48f99e06082c780400d801a373a15ec00d05791c16006870484e70034139414b801a052a165c00d0595009e0068026891300342444399801a0e6207cc00d01f1235600689bc898b003426248b9801a31a2438c00d184921860068964908300344aa40c7801a031a33ec00d0cf91f7e00689fa8f73003445c4761801a23e207bc00d01ed1a5600686948e2f003443846c9801a2182362c00d0f711afe0068716834f00340d340b1801a02c2060c00d0181002e006800a889700342254389801a0e221bec00d06f91ade00687de855b00341564109801a042231cc3cf0eb1128e9a9842f0945180e1878b5e8ab7180c190855a8c07156c5c28b83170e100406784d90a7623649a687ff100220d41878b5f0662197c9d1868b0c7234f22adc01b16d62e1c2008a51255614ec92684a90956499c5bf4529896206bc9a691ab03d9149613b82831f4a0e847d34457850a05a21dbc52512f22daa19ec76127910cee3149352866f0f8422341e582d623520cfc01b28d9066629b94191081064619a81e480230c2c7389028801b4efc00893bb008e00440068541088206440cc8175287235840f186bf0d921b1419b801b076e50a42ad83dd0532225c30181a4801b067c19d833d1ac2082c00885291a42006c0b483b72852003472385b708ad14a66e187510e2235841058d6100a205a4294800c867b0cec2998d610a92082c00d93c72852003413a85b70c7a504219dcd0f1b6a067c6c880111ac20cec19e83b7001a1adc6cf863d074a24e45c24d0f9b6a343c6b082111ab600341d88814833f00440cf8191008e04ba6d8c359012e52926c8c01107764eea692c3dd07f100460088d25007e006ca14800d0b6e0eac6ea8db11ba636426eac3ab0ece35826e9c581144d373e0cb81510161373611c86b5236525ce4b98f849b933f4c0b58f649b833bf41d891309b7f0dc420e481580a214a431e88148a530ec42944815902a08442714dbb8ad62e1a6dcd31f279a1d8a572cb29170d25164a28bc515ca31c26d9c0cf09dd21be0d6943a876f019c1db9174857b0af443742cda5fe0b32118c59f046136ae28c8265040513d637b892909ea502a6c0c0471b0115de2a383a50aed30de1498c369a9f0a5ca4946a78a721a9a60dc0d118351a660ca8698824b0064092489f8d82227a675c0e51a9d15d61dc8574919f0d9446749258d7e24924fac1b5003633aa4e4d13513e9259e4b389c88a3f0f7428f4a278a6e289a075c15125721afc6d581b7265603aa6d5c18f26c5369e78e958f1e9136961df92949b43197454c46cf86661b3c30d86ac88af0e9422b482f905e2cfa1cbc46908ce15541cb466d836e19b26cec6090ca136566ca86d90db631da6caccc90dc231ea6c7c8c728b1362e35781a49aef478473f858a91ab00ec1e5c36d0f621cd4498800f801e04120b4cd771efe0f2c7e5958f02d2084c7e088d51adf0d246b448d587963f2c6bb88d51fd214dc78b836d0f4e454c6b74d779fc60f2c1d58fca91ab0f2c7e580451efd15d61f9941a87973c5c1e583dd1fb90f2e7bf8fe90aea54043a491550a660f2a2bac5751d560eec0728d768d4f025ca8088d50d4d35de2ba8eab1efe082c6298f9091ab15fc53884af096d231e29987cb22aa1d4c40c942b102f15b48c045759fd23c5c7bf852d042a370c3a4915511a905a67d08fe90b0215d47bf8fe902d23aac2db88c68aeb05a475582151efd05a67bf816900ca3e440338fd50b6e35dc10585330aea205c3a993a71e2d05a66c78fd51b160eec6c78fd502d2362a6c9c1b72be9363e1dc82451b1e20ec7e54d8f9b1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48600081b90a7229c44f6808f020e048413a827d07d3558c40741b98076409c81580ef03710e4602b803b07c20f741c8439fa2aa1af4a4f844f08a20f94a378f4a87233d5487f9103221203bc0b581b886d3040c77083e100ae442c1dd80e518a656f48178041221a3d5c854816b2bbd015e02b836907c23ed21b4cfbf1e0e040c1b4805707be3ee21b4cea101ca015c254857f06d23edc1dc8f6f072251641f2960d28de25cc27d8ddd1aa50e4601f9155118e1e9c6904369812e00fc29b83a11a4224c43d387b122aa1c7cb0a945928b605041f4873880af0e447db83691f6a015c7b7839f06d20f8a1cfcd3912e608121c8c3691f6a0e441cf8fba8723015c78383691f6a040c75080e51ede3efc047937d1a561e9c13a84e722a6151c7ca93d91ac60be412994931f450da67838f6f1f7a3efc1b486a707ba3ee21b4c4f50721015e02b81031d41015e1ce8f0700ae3dbc1dd83b910fe3efc7da85331f6e0da40f183550a8e1e9c3d887ab1a56454c38f881d1f2a45f437b892919e64c7ca0585b90cc604fc1298d3489cf139c7ca494f846a567a43fc3bb1f6a0e747b789732b1d13d67df83e11f7a0f747dc83bb01ca314c4b986a71edd139e0b48f6f1f6a0114128824b09ce1ec43d5871f103a25bc34384f51e0d21761e689a890ab007443f4039807e00e40228e88902f1b84369894e902b4abc8e7481188e257e205ec18b0179203e1059068901b083c7fe47fb837e04746e8454f842220520fbc54f03ed1fe66b9841c8fbb183417986508c9b1934aeb862b11cd0f9e1f391168f4b16fc0844747a3764b74099473f87560ec4596472d87560ec477341bd875606f2385cf1f1e1209f47a04709a0ae081488f46cb866e1122283c4dd23d106e60dc87151bb1115e22b872c891312a400084b1095628e453585072421115e4ff8aaf095a2ad2158c3f701a509c6141845684db15fc88b4249a35a1e2c9a1823081eb006c4a186970bba0a5c18b826d0d26150436583cd05861224158827101ea04c40df818f12ce0922367cc8d2a9a3242365c5410bba0ac40e984050dce36fa357d029220a441c7a886a721f50ac62ee8297062e15040e982b1079a09b40e983dd10e90826104820085fb4504afc424f844e04d417e41bb8376093a0c8c1bb03211ab60dd86ce8bef06ec69e45d9837648d2289c1bb25d5137e0dd952e89bb06ec9d844db8376203226cc1bb0e7d06260dd818889af06ec38444cd83761c2a25ac1bb0d59128e0dd885488f306ec40844778376203a201c1bb0e8d0f3634b869302110f1e5ca84d6878b16d458e4391842a3a820ddc47907be0e440dd8d7f07560f14251847709be136c20143c5872206ec6bf84a308f211dc26f84dd075613346b883c507e632a20ddc477079a0f1423b83cd03760ff42518391078e137c26e8b1509b232a21e6c47707fa128c1e68391078e137c26d8cab096a13660b58d58896b0e441e391db0f5a1fec26d84d9096a24a46f744a3881611da1e6c3c7072200fc26d84d91cfa39cc25187f9079913361c88531078e00fc1d085f706d911e61e384790a26588c8aa87a70722139c2668d5c8a2711e41c883c709b613647288d7502d612d43fd87ad09ce368a23cc4c908ef136c26c84790a2632fc26f8cd707fe11da289c4db09b211e426f83fb19ad11e625f847889f3006c520447987220d9423c83e28947128c1e34479879e11e2251cd8702d639f223cc39106ca3584222447799da15b45cf43d9803610721e2c4f90d6211e21c8c3c7072211dc1e2844107ba10fc2ec84a307b2144a2ecc4db09b239446ba8e0f1c95144eb1187c70dfe3574289961f1cb913366d685131b4512f600d8aa48947361c72a85131cf911de23b8e3288f31abc251447788ee38b41e384db09b211e43fd84b502d635b223cc391073a0f1c26f874f0f8e516470e8d9b2a02082c6e28e291a720e9470c44779c660f1c1c883df1c3a366c1ecc4df28b2455440c87cb0ea614e440b950087230e441ec84771ada102c26f84db09b20fec66b8e29085e11e4711447787b2102c3ee41bb897a05440dd817487b30e446b683c707b21334716816b08ed133626484db09b212fc65f442780362a6a1ecc4db09b20f6426684c1197d0f6626f84db07b206ec0ba815108070ff465543d989b613649338cbe87230f1426f84db09ba13642a084270f4a12a41ee84030d9632fc6568cb713aa17640a883d9080a05d41c889868d9712a499483c5076a1b2c3eec3fb1a21100e213932909be136c26e81bb02ea05443ee83b50806493c9cf8cd28fbb0f1426d84dd196a10fc73691988f4b0f14220842702be0f1c6c1803b07ba3944b1184b3a2b63762213c3c707ba0f8442e842688ef137c26c87a508160fec58c442787c20f746c18d752c461f1c37f87ed0ff60f142a084db09ba136421f84b31af235fc33f87dd084e11dc6b385c30c6e272a42ec3c5087e0dc43d2816b1cba39448a5961e8fbb136ca2187dd0f8a0f74b118d748f4b137c26c8b0707fa2c32363c52d28910f1e6938d4d078e34ec26e84d90d8e520c3d246c7878e0eac69d43cd87560da21e3c3c5087e3514b0f87dd0f8a0f746a083cd1a610f161e38d550d8e343c1e28d4508763544b0d83dd1a810f1668784db078e349c8b187dd0f8a0f1c6aa86c707ba0f146a046c7889a) (ReplayFast.packedGroup 6 0x47746c28c8c8fbf133c0db95f5191a056c2608c950262047461e832517fa0c546308d8505a62dca3ecc31518c11f1e4758cd08f8717c460e40158036000400a415182a2097a3c3c19729d91dde05982388e7315ac6184733836a06cc549470787e60f8a37fd3751026094a175c1b305d50ac633c858a81c7038c158400d8316003229cc53922f90af60ca82bc8dfb189c3294639919e18e20ecc6df03b107d630281f4824b03d445a402b80560492366c36518091b0e2748ce08bef16ec2fb46bd867e2722357c1b3140519de4aa88cc8cdb1b8c5924633823a18ca308cce919c916be4798c4a8b57367468242c5837a1dda161c26305890a1e19c82c3024109ee13d82871ed915deade82131019149602b8213041e3da2240c16903a209e4128442d847e4ed2186c01b0002054c18644298a4a1ed21e3c3c71752537c1e38ba90dce10a41e38ba9099e10b2214c577078f16ac1e38bb115a212045b484290e6e0c6c20d442996ee16ac27483c7085112062d584e9078e2eec18792b716ed0f1e1e3832316ed0f1e1e3801b14b50f1e27484810b5649348d09281095218443d0879f0cde1f541e383cf07f616bc24f43c7975a03542748b911b7e0f1c20e44818b5613a448582450dca296c1218b770dc21344470928109021e8430888070cde49d408483c5270e1034a3a45af885e51d22d5c32106522ec45bb92b7095212ac9338ba28b4b134c0ad457788222ea2240d2b7175110b62168481170a006c5d68b7714b657741fe8b908903102c216cb77175210a65dd92b6841305ac01a41df9066583a0e9c34724de07620c8c6930d2e1b242628208819f189c4d2403980724c9475a80331e3d001e0038176806300c4020803d1e2500c6794803b1ef5001e4678639226e0eec2bb8031119e18e489b8075000a000c31b91e10ca210fc30284410d8610b401d8f1d1e521bf40ef83dd093e3c8c24096150f961f1c3e187070dfe1beca568a7908523c6c28185cd0ba2113c22881d30d7a039462980cf00ce51bc1cc89391e320ff436680070ae6115c9f08190885b15dc0ef8577119e18e489b80310ca211047bd8f01087e1b0c00283dd1eea15fc240842d0f8e1bfc2148451033e1af22bbc0310082015c01e88cf0c7244dc00186370ca210fc10985331e1e110478983dd1e2a3c3424096150f861bec2bb819f1e1500c64678639226e0eec01841779e2201044b84031a26e03940188177119e18e420e80cb87c2584a018c8cf0c7244dc01885a50002023c065819f1a4a169ea8585ab0b5e00722d2c0e5226d05de4678639226e05dc2d285a7048a00043ec41df9e56069e01d8f7c82ef44dc46786390dd20eec122803128da23fc17982ef011e0ce417a85a723f600042db82cf00ea18dc1f0841107fe0ddc42a81a70af219b4362843f0cee01b40ef86af02ee1af44b883a513a21144361cf7700763c9235ecf2100763dca0bbc041007a3c447818f0f1e0a05dc78546af93e634fc296859310361bec35783a51fa2010482046afab5615c40ea85491ff1077e0ef884f09121a145fb8bf917fa1f845f3448994da346c2378a6883bf077c3428a6d091229ca342c1b106821e8439491cf0ffa2eda336c6e907ba284432545a7848a169c1dd8c5328da219a31cc9831e3e00ec7b845d393424ad22a7c8072719152e36a9639048d0f2632f933e83fb0adc0fe42738a72347a0fec087025a07f4119870502a609ca070c0e1079114f61d8854e89c70ec427144ff976a0daa27ac11d2861139e0df87fb113622f20a9c0870116054a21dc9f50d562bfa129d0a3205214cc1298f51220e1604814803d02063b7c8be8d53103257348a98065263e33ac11390e9296a139a129d0290a663d448518095007a040c76f91070b7210ecae6820b0ada157c0328ceb21d2281c1aa8d2112621e9c3d8915319e61c7c9ec931f04a6198c6af8857262e0c0221dc43b121d139e4c58a2688cf1bac165444b82d6015a21dc3e107ba1aba219c63908390e7e1ee83bc87230e441dc93488723047c233846b087a152a1b4c1c12691097e08f92d483eb1b8c4a541d98db61b5467e41b9851209c41b4418f91aa1f7a090c109060e112a074d4b51d91033e02380670cd9028e06784f080e301c43984055941e338c02a405984b205a202aca5b15260b5c53f4035907a45f2017c02f1e3a0f8401a8057005e0eec0728c53118a3d5437e8f531e9e3d441ee8f4d00aa1d24a71405589020e7a01ac057005e10fc1b482891eaa20243a788251ea61a1c3f384fe805f015c1dd8059087e0da401782890a7a10ec0728c53014620243a487510e9e1d2c3aa8733104a1bec01a8d0b02d6059c70a907f13da339c8828549233a097c27f857301d2171c2e286850b72176425180550f0e0acc0fa40a3851200ec466910903b205ac2e9402f80b210ec8168059087e0da4815868707ba17e481583bb00b210fc0728001008e1944008902902b602f45888b2f0ce20e943739023164e019c67084332bea00bc0c780a280b3015c01d83bb01ca314c1c886cb08820f7409085f90d8605ac0b08167039214e41ad80ef1c2a41fc4f690fd0a92538c2bf80970e92354c37a850b0b7616e402a80590ba217342ec41218a820f7402383bb088203946298120830b14e453841218076048481290f920f614e4077820b0309)) (q (ReplayFast.packedGroup 6 0x31242a293af1971181e663815f256e12a425895c7199e19bc45d45fd85e617f45878cc7256e12a42588ccf0c0e19b22fec1b7107617f2446c6e7199d054651e81511531220e4468075110608344598c7b13ce2daa459c01b041a25ccaa981b1068e1e8439491cf1165220ead6811d059e4824ad6888326260b3c4418d93134a56b41679511041a459c20f89c518f22bdc63a8dfd18b127164d292b7064e223a4d2ca1b1701268600d86b50839260e4c18b5e927f2c445848b0d08e224fa106d5ad059e08341c9c635267609161ff8392841b09141068973134236544468075134a0b8c5c0947529720ffc5bd49a5943256b408e82cf134208346648131036e17641938cd0934356b408e82cf24110836ad6811d059e482463b8d9518f656b45b583ff059e0e4c638820d25da5532106c245150e06cc27894b90ffe08348d689879c2608fc5e248b19446532a441c3ff059e56b44418d6900360ff43fc875907ba10cc446808f1b95220e1c9888325320ff475994751161260e5c38225158925ce52882e3153d1dc66f380a70b1e455a2ecd2ab16210a9605c84a30bb21dc4152885692e306ac0d88af692df368455044cb8996473a4b3ca7314da12ac53548bd803636fa41dc83b0036232c1b888bd24060f84b09841d07ba2c5a41dc83b02660054675483b803604c40998063107522f61f0890f25a622f432882f313ed22f6969860d117906e60dc8056921f006c0cb92a50776011c1be490b91f209f40b948f3807e52ea15cc2b9117917f630685fc91d711fcab0877f095a2b4a46dcacd138a2dca467c2151e55151e9fd905e884b15a4188c56d078d014e2bf854706ae14b4285805306ae455437a842506225852466c371111d231e076887e916b03f48d3919512762352449c3b103cd21fe04a9309263d219e6069347248911a621e846890ab0e8487a43eb87d640b2427c28304ee3ec2240c4811411005e047837d002e0572421c1890ede08c241ec66f2c6520ce75c8ef91da63a4a40dcc4f05ae321a409c1b1035a290a406cea304fa3b623f3d1a712311f7e29692d88047092c01147d988de4e1a3c8c46f25b51d9e1df837b23051c5e14c83cd06551bfe5e292db17a91bbe51b8a57096229721ccc06707311b8e61e862319191a769f591d50e2d0d863768d0485b30c4c0d242d186c22dd41688321159d0b461b08b7505a22ebc16c8ba70d3a1cdc1878b668d3b0d845ba831b16910d8616c8ba705a22ebc1b08acf0a9a216c2558879174115362698473859e056a1b0c2d1175e0b649558ba685a30b645d3832316ea0b4430286e306522b3c4a58ba1095a1bba168c32716920c8c16c8ba716ea0b441b084a910b50d865ba82d9174e11cc19482d1226a1e841e3869d06e254cc22285e9085e0d845cc447385b20f1c5d38b83064e2d249b0832316e90b6637386ff09520b646f28b7485b3006c52c86ff07fa2e3c2058b83175e12a419f81b1099e2b3c257854d0382584c23983c710862d2416c93b716ad1bfe37f84cf159d1bfea6f8b75003629640d584c90382584c373840b078e0ff45d78b83171e30bc3ce87a10f3620fc3948835239e01d437f8b49276e4d245ab82d917311bfe16f83b126091bbe1938b490dce2e9c42d82d1859e0b7c16883c724c62d5a34ec807159e2e842d886e7174d16c60d684ad1a65148e2ce86dd0fc911e631993b4882b197c95192170c2a092cabf847881cb04fc32f85d880b315242a3908c8033148c82f9123082a44cc072820b0756084c848910d00ca45d400c8059186e0742291c41520be0394023917500ca271a20ac523082a011c072801b025a0df40b4905f27e61b2c0e882930bce53ca20ad05f2246105489940e5a0be03941dd912283fb03b404640e58d3a44340728001073a01640e885b103fa424234ec2cf0dfe1a3e3288213078d16c61ce87668a471bfc32883c68903084c554408d8a660232181c21704220ad2142c6bb0dca03d434e427ba34e2282128c25109020a1413d4287a76a0a1c3194135844e04d418183cc88e7006c25496130dce379490083c70dde11cc2a684a924021bbc26781c11bca584c00d8b29095e28dc5618acf159257d41fe82cf0a462b1a2a6c54d16e22e8452a83fd2bba2e2a2a6c54d16de294c5cc95dd07fa2e22287c893117513065c98a47158d124642b930b045d05ce797820b1e35053e19484cf0fbe05cc63b814f187a0bbc64f856f16e5053e26787df064a2ff46508879192a053c3ec82cf036e133c0a18d852682327c6468793023e4d248ee95ef0f2e107c0cf91f72a4105ce2678ca110f232540a787df059e06dc00d8001062a0c946308bfd02e6327c9698c3d16e636149a08c8d0f2218a408f934923ba58ac3b691ff0116052cb03868f193905ce267831518c20c945fe81b7002a006c0008143187a04748fa808b02e5053e26984cf029e0ca4650414f89221f7c14c867f0a1e13040db8175029e4d146a7819724ce0a6400d800112b603dc0a58c530a8216c2260c4cf0fbe06dc0ba814f18c2124464f829917fa050c61e867f0a1e499c0a692ed164610fc9234491899e1f7c14c8bfd059e06dc96983150c0a192461e8c611942197c260817524ce04e464a83c91b0a1e4c64687972652325471888db083e49ec24844c1899e0c5463081b725a630f4260843d192a) (q (ReplayFast.packedGroup 6 0x492c69141038bee1ffc34040f385ba0b7c1e340d58822035416782430839035606a80f30486040c1948c7c820703cc12180d50b4a0ba45fa82ef18f6006c54385fd18ee17c490a8c730b4a0ba418a864e81e7090c06a8c7715ee040c393880501e6365411540f381aa4d340798c7c820709ec09383ff01aa006c63b8c710876040c6ca80d515ee08ac3ff91ad16d608444c3427b81aa2bdc00d8c7707fe31c421d810316d60bbc6ca823f178a08ac3ff91ad123508ae63d8beb1c0255349898c748207006c54391cf07fe31c206ac41102060ba41778285059e035419f801b17022a6c4e989d7161a33246ca8c09036221bc3ce87a10f361ca43ea883506320b2466583ff195a02ec5bf827b014a05ac11542c982060bbc06a833f1b2a006c54d83ff195a1a8c06a801b1536040c177833f1b2a0ffc33f832c850b0ffc00d80d5099e2a6c19f810305de365408e82cf195a234403a91f482070cfc1648637041a040c06a801b25460a140f181b128761e648d6841107fe32b470986fe8633473c1ff8cac8593040c06a91bb0591040e06a801b0c560a1408182c988223322142c4111535040e1ff833f0c56083436d80d5082232b408188d084f71dec66585f1042a0a4206ac0d50b4a0a1206ac0d501e6153496d885b0952035400d800107260c6417488e10dca0b24084866f0d86459c1ff827a86331b9418c85bf021219ac08e91f5011e125462983cd08990e4e370854d25b6035433f84e900360e4a142c6e10a9a4b6c42d80d50cfe13a400d8127050a0e4e31a823d07fe0cb2142c12709521b946158285021219bc1c986c28a9b0cfc167841d824e083206ac41d0a9a047420e801b0dc206d4274834525b605443d0880723ea01d406a823d11a20ffc34f40d5883a006c37083ed10b612ac254815109d2035493383ff1955107620e801b0dc20fb495584e9067e08342ec885b25b611c40ab9313161110760a882cf00361b841f692ab09d21534093833f11b20b5c57841518dd2006c37083ed036a216c3a084a902a2499c2a28a3d16120ffc58388d100ea58c420e862b05de194a20ecadf15e2278c9d7887315e9054642d84e902ae06dc99593b925a6054460343ed8c3a2a820a8c1b50dc20d143cc878b10b612ac0ab8c45062a53b463381390791035600d83e5083a1b8419f820d02a208fc06a415190b612a400d8aa10e8212ac0a840d581aa0f9420e873d12460cfc10688d100ea0fb41bd92ed064e0bdc099473d81aa0f9420e81b1067e187408f873d041a0d14468885b0e821e6403a84ab235a47d458588d915ae4c4cb028af08e7b047c0d888ff06f6255c167834511a21d043d080750faa47d49568ad687db047c05d81b1067e08341a288d110b61e8403a84a9100e1f548fa92ad07da2b5c1df85b125422f4a351c33f041a06c41a28b810d461bfe11f8bd48d471e648d687a10faa4ab4b02837b25da311a196c1b1067e08341a287a1100e1874373869f065a0ca449f469f996232b44ee8ca8865b18740d8833f041a0d143cc91ad0f421f5419780bb11a22dfc03a80a5047e1bfca3a832d0d4633245eb885b255a05960b2869e865b1e648d687a10faa201c2db8cb717a216c49708e13065a078c76546a38b6e1a8c26888e10f3246b43d087d50dca11c430c8bd50b464b84b028403077e311c32b858b24ea21aa37fc33f041a22b448d86fe8c9f08fc4af461d8e7a0ffc2088cb319961874327881b10b601d4254895b111d193e3278b868c3b2e1c1ff8cb30822332c39e85450c3a193e16782dd05ae303c626862b0c1a193a30eccbd017606c419783451036216c5bf87a100ea12a43ea92672c622c4c0b281890d3e045c8c18c4d077e480c30e80e08e7b06c419f820d19a20d143d088070faa1f7c1ff84111966332c9c3885b0e7a12a408f92b5085e073435c8767093d1f7e19f820d0822332c42d8411067e083444787df2c7601d41ff88d119651f7e2088ccb067e0834668873d25b508ae11585f123e6152c35286590cb61f7a467c909068206c454f488d8a82184a2fec1b312e2133c63b44b9a4a24b22075c5fd161e03ac25c8cc706460c3c18d8ccf18d61cdc60545fd864203ae2fe84b9198e03ac6608ccf09564adc63c45fd8972331c63c80eb0652571c95b44b9911a537c63c84cf161e06b40758cc1095e30bc2a587a10bd21e5cac3841f0d9503ae075888d119e17f458781ab01d60ff465780bb0972272c63c832f0daa57843ce87a10f321dec39487d50382584c66691cf00ea2744635813f09ae043c09749d186264a0c60583bf05be17c41f68d4728d221ca4e5d4df01d517f626780eb919e035420e84bf0bfa333c66389db13be03ac9428b0f281e31aa2fec5fd064631e22feccc723424adc25489cb13a2333c1e79461085e17f430849d19396233c66381b30dc20d1c3d08807269a03ac58749cb919e035420e48cf80362a7238ac8cf1d2917462e685d10805014e02987149393140451349c78f621cd400789c091b32e045b588d9256d206e0d992fd239d0b6e40d82db05c630e2456c20d1159176663d85d91991252e372894a938b4b748dd49a5a1da36a484e4973a10e43346de8fc89177150409248b3883615a4a604607a70e4d1c8c145fd80362a7466381b30bfa302c3038b0f062a0ca40db8c6b199e4adc25592d31982) (ReplayFast.packedGroup 6 0x6ac05d86dd24660dec43383c1028224dc4778bf906fe108422893011cde3524713858f024d109e213848902fa15a456e842717fa17ac2568bfb09f212242ea8c030a1e106c1b882eb17fe286c1df83d50a4611c45fc921f08c517ae213848905d62ffc5fe84f90b4e286a2eac42709122ff42b48add09f2286c1758bff0962169e354886689132ff450d856915ba06ac1758bff09f2167405d8bf50912300c2589573075217aa213c40b084d13e65fb83fb084f0bac2138bf485d710441758c0314362ff451f856915ba10345fa934d100a1c9c1ff8bf709f2473a175c6e70b4e2ff450d816308360ffc5fb80bb05d62cf22d3c40d17e915a62718bf509a614f60ad887d0296256a27cc07f1679138e0c985a489132fd40b1841b0ad22ffa231ca2128fd109e5ff856d16790f267968f011d1214f478c43ad8c0a19b21c0c3d907ba1d6215ec12d107509ae31e826a81c706c42fe409f813e038a0c6c18d05790a0600c8efe8377187c0dd410b8502042a135c21109c5063e149818e83270e7405881931ad2023c26781b706520e04177883b04d646144d0426b873a01ac21987f91b95064e1ce826b064a02c416784cf036e58ec0c9883b119601ac4de4193873a064c459426b873a02c426781b7075a20ec19488cb04d620dc3c383c910f2103e18a82ef0cfa22749b243c9873a0f22135c31505de0c940db88b904d6023c95243c98b660f621d6c329073a0e0612680b1099e0e042b7842519ed0e0612680b1059e0e043e383b710b612a42559267084a33c21c0c56f049b02c412684cf05a21094194855a849b133c05883d9065206dc41d831509a621e422685a707c60f4433e416f849a05ba058c4d3016105d62e087a4816306dc0ba813924ce21f41948325062a090c16783ad12b60bbc11f80751082118c0cf85bf07fe23fc26780b10702103c5fe43818d0a109c4b384888163133c47f81b70dd202c41ff88610d9617a427c86d3079212f489a87910f422f841c085f6897b2eac30e8c5719b617545f143c98daa0d0c3d087990e521e2c25e8791139a277c1e487de897b12f4a3b81b519a6473c3bf44bd98a212f466a8b970baa2f7a369c4cf029e235c369846f178e2dbc6458c5d0956545461d46d38da627cc52184ab2972320227cc851084f0544665842717b600b2231c1b702ea0eb42df83ff07c61274362844c875b0eb43588325048619a417b9267062a08fc4af808f1b96360423143ad864a090c17b8315047e257c334808f065206dc43e92671b96360423186c1057618bc44683ac88c724643f38d4f088d0a9e19a82a70552210a17ec2fd08c510ee35589f509f210ea19fc33f1e7529560fd8d6886bb0d74afc4a378dda194a4ccc629146d03864cc80e085930c841644a5380ea0b441a392b723421e843cf84a90e521f544148a550b3a294c1d8896506e20f8c93983bc94ab4d945634a53a56e12a4aee92f9181a176c01983bf13e205f45c349f1812e12ac259961489970b4426589fb159a2b1c561893d23f9132e4f88b790dfe2e4c265927893e327c44f38b6d16e602ec25885ea93e349e495587a1171a27c4427412382462612266c3350172133246dc8db175528a6514895392a64002528c20b1f1d293e2db8efd1d7628bc76a4a4d885e07340cf844894973d0c789827d1e51292611a8d6889f306c427c46c9898a1b22523c0d50d190fb619086688003000467c401b80360fb2467c01b119d259e00d896692df006c4b7465580361952409c01b1025005e00d8016871f00041c7436180020d82377c01b0ddd1cce00d87328913006c24448538002214a2d3c0010b4d281600d8a048877006c21d41538002054a3fcc01b0ff110ce00d843288af006c22b43c580020f12522c01b1a25241e00d8906847b006c11e408f8036023a013c01b004d240e000890281a7006c0694a43803634b2410c01b1041290600d8d06834300040d04a3f803633ba2d5c0010b55210600d8840818f00040634a3d80022cea51dc001163928b600d8a2c80ab006c02a4a39803628fa510c001144119d6000867490d700044354435800210d243ac00110e9105e00084168d57006c35548998036226200ec0010039056600081588833000420c4409800210221bec01b06f928de000951a880b0004202429580020a52445c01b1115221e00d88869447006c5394a1b8036298a507c01b14c9282600d8a60940f006c5364a03803629224ffc01b149527ee00d8a3693cf006c52749df80362a124eec01b1501276e00d8a8293af006c5264229800208a24eac01b14bd274e00d8a8893a3006c55949cb80362a1a4c3c01b1541259600d8a50927f006c53b492380362a6248dc01b152d242600d8ab091d7006c54848e18036299a456c01b14dd213e00d8a568fbf006c53e47bd803629ea3bfc01b15451d9e00d8a9e8e7b006c51c46ff8036297237cc01b14e91b9600d8a3a8d87006c52146a38036291234fc01b156d1a0600d8a8a8cd7006c547464f80362a4a30ec01b156917de00d8aa68a9b006c54a454b80362aaa20ec01b14d50fae00d8aac8727006c5464001803600020bdc17b28f101261bc8048867f4ff47a6432d91d62e943bf8b9e8633408414490ee85bf1ef442783ea85930c6c55e42858526259213dc6f9075627ea115cccb18ee152c65f412786aa)))) (q (q (ReplayFast.packedGroup 6 0x3aea143c0f907ba1ba40dec64b06ee284207cc7dd0822108407c88dd11b206f406786370b6e077c13987b481f308fc1ff82871a6e034c0de88ff084216fc374841105de15d40968163276a10c407c832b0c12191c0d04287826606f44de857484370e544518021124906f61ff960d019e32ec0de946f0e8e15d431b85b70e7609cc16241bd819e16fc37484110c5247740848957232a15d4058962b0c0a113c8ee85511a5e255c08f86290c6e16dc184823f08d20f8c4f98a4b013e09cc0de40cf8b7e0ffc37487dd0ac21084067812b02c6086c14392dd00ce51bc1c28109072e0c2421e823f013e0f8a143c21b0ac2023c37487dd0b7e033c17783390b0a15d41ff841111fe519c32a83ab1089086e3ee85610842033c0b1808f0dd216fc1778339025604b469b83ff0822011c0cf890f1332308432a86470855033e2b084210fba16fc4e283a10ae60a1c1ee83e11b0246ec1d680cf0c4a0cac158821a8ae7035445442878ac227147af8e7728ce4e9c3a586fb0fba08fc04785bf0dd218dc2db85a10ae60a1c2a4908a8b4315844e28f5f1cee519c9d3874b0df618dc2db94f8874315844e2842100ea10440b190f7006a0e8446c4561826615d42b08585859e058c20885bf14621f744ce857507fe1ba405882ef087628b42c28b7316da2b0c5a881190fc21cdc5b88b6f198618a48cb458588220b3c0b182ef14620ffc96d86d506862e345aa879d0f421f8c3ea926b047e2e5c59b892111fd15d6167816308222dac0a88b808ac3058c3ee872d07ba0f846e08561087e104405891d909420cb22b0c3ff0dd210444cf962b070a19544fb950c8aab2d8c58f401b99a231f436d801a896f08fc4804497827e2212243cb9b078e4bb423a8e36890b065c0d2409f813e1c12240c55724f911764f3885b109d02de05b80de87ef484c18b849681f309d407c894687e71b2411c434f98fa332c370801a867f22844514319911e01fc22b42c7923a0baa015d29900561582136c5b70e120b1c9e0826d14390b1e2d0903484b300d41d88252821705ac343810a829f053c57f424987620e947764223858e3cba10dc377045106161779194820b40b405589c90e1d039e113823b292a087a013c487020a039c79d8f4d0b0a3c740e480ab0a620d941aa8f5503320db46d38d2b144e089c3d384810abe09d42db8d6922a6455428581bf23ae0cfc2e1847905f20f94013410586ca0412073c3651e3a369c10a8093806a0f7473b83df012603ac07383e507fa0fcc1e7821b030a0fdc099808f006a015c0f28f1d1a560964a7082751e7e3d5ca4980f5109a1214447421b9cee00d4055836d0f621c7c3d3915322123d4c81590f512fe086a073c09301d60f7473b803501560db43d8871f0f4e454c1ef80e722123d4c815958f0416086e10d90a481cf0f7c04983d9006a0f7473b805703ca3c74695825904ea3cfc90484450bce13d2049c03507ba39dc1ef83ff0126039c0c2c10503ca015a082c8c51b4d039e81589ed2b1d003e049803506ca39dc02b86cd0f62003c2fc85eb0409003e02b81331a6e00d4055800f0aea51bc28b8555256a0f6a007c71f0e6a121c00792d6812700d41b28e770156583402b809310aa121c0b589c70d99024e073813280b70ffc099803500b6583404980e781aa10b2049c5b70156024ca19875680b700d402d80ab807e234a02dc0350b6e016c81694332049024e1d090f080b716dc10286772866175201ac02f21da408429980351e9200f402b816b02ce427402d90bd01da09f491587490ea21d348aa871d103a024c872945b28b24604055845d00ba1e22049c3df21d5016e01780351e92015c0b590eb07be00bc810853321da00d47a4805b21ce015c84e858102d6024c8f482f9234e09d4915874d103a1d4438e874922aa1d549f2829d02ce00f4872945b28b24604055878d0f11024e8a98749101234a202dc02f204243b401a815f1e92015c84e809502d643ac0b08167007a0724703841f06b603bc1ef90e501ce078c055922b04ea0c6413e869b217a041417c8223228e1bc43b183e50126473c38082070e42438c02d84d6820b139c19540ab812a1d243a8915322aa1c7498f94590156168c40a885681cf0d6c2c090210a66072483b86a10a924e9c25b8d530e9216ec2dc915306de142c8f485cd09bd00d60178f49005e04cc07390eb204200f48768533213a16049ed8a33006a33d438e867f0d0e16dc113875121de540491586a104ea35a4032927d069e0b2c4d440e780ae12a4810803d21da14cc07387cb10460f7c872857f030a23242eb8dd90b2e082c32e871d0ea248ac404827d23be212484e89a5049233d2073c057204200f439a87650ea648ac13a831904fa42f484e93d905f2524c07381048bd723140b589ec8bab41ec1059024805f00bc09945a582d600ec9ed42e78cbe1c8a10dd31f1abe086c05c823103560b9a2b4d1cf1a8e31a227cc04f00a24dda26ac2b110a5124635a8d6889131a742aa8652884f13544ad44218162169209dc0b902750f06028825a827704fc09d8490822304441d1437f8b3e02e436e81b31bce48cc25881c684b7160404a803301020e8c38691530a16096c1114127884e049c2648488824f0e741b8842709922ff42b48add05d62ffc50d84f9097e2fec2688c030cba388420f84a90b3a) (ReplayFast.packedGroup 6 0x11ac00188b0807b01bc00782650006023c11f863304c600f46c0849507ba0ddc43a403d801e08fc01e806f000618cc08e82ab04ca023c14b932f0a8617041f183d508c221aa01ec003023a23ec97640318006091200dc411005a000ca65947501aa0f1c2db8243047e10ec9b588a5003646844be8ac311d223b4a07401b971a2d945668b370662168c20a400f800604ca002c00300ea0ffc02d83df001d000e0378293053202c403482750b6e0c4c00d812d008e005c00184bf07ba012c0338031000a00f4827863d0c5900f601e80411e19019e2fa806721aa3f6c0fe904c80cf16dc06780d30b6e28bc85a90b70a363e6a025c5b702ee44bc8598a2f2091000e00d812d016201bc1898069008e005c23f8d7b0096019c6c08293053209d41f08003000a17d404680971e8a07f4795409780d20f840378275020e43744ba905a811b16dc7be8f8f1fc23f4c1d28838800b0014046803d034d023678a808d1e55000e2db85f5230220648aa85d72c2a000c061401b80de0c9c189823f05260a6404f8243016201a413a84110b6e44dc1ff85c107c20f742fa80ab019e02fc1ac88c9230215fc04b8819143a45542eb847f003621840748f7b203641740f78ff881d311fc25784ad097a263205fc5f5226e16dc05f80d3a00e412c1048f74817f16dc51790b51da242dc10a80be819f16dc0618f23145e3cf2061c5b7230215fc40f8a1d104a3c6c79687191e5102ae037827500d20f7414980ab019e030c08387151e8a4fcc79540c39de64354061904c819f01a41f0806f226e0a4c13a8a4f21ba416c061c21527e502ae12180b108223aa4297886911b101a612180b100de0c4c07485c1047e027c06180a101562184037827500d234dc1ff80cf01a61c12074c06f005a18e406180a1003602ac167827508220f1c226844907be107c136847511b5033e0c581970f720572050c32700dd006e20882cf143e00b46ca83ff0876027c00d888f0bb208fc050885b128a13ba050cc47195a32fc0508bd4818702ac25f844c81570a6403740a18cba186c061409f85d201be11f809f048601bca5a802d0d1a0afc15b82cf07fe17042df8a47019e02846c0927d10ba129a050d4b52a1a0e241e686130a8226f204fc06f005a04cc04780651b0208fc10080f108f2143428c8125126501be0508133005a02ac1e384210822090c21d8075014208fc074806f041a285ca6585a9090e1b641ff809f26c2279ca5c8b6c81d302ac03a80a10b6e00d4129820507560412049c075006a0d941ff83e3001e024a055c0a1122602840558243014200b420882c7123a282c170806f193e532c23786ce815719dc03a85b7006a02ac51440a1816200b434680d501d202844de823f01f103a611f80e901f300b434683ff0c2e0aec2df85c102ea04848af821a81d30f7411f80e9005a1a3415d82430b7e170443887170fce1b2a074c243005a1a3405082cf12320ffc43a85412a1a033a050c02d0d1a0b3c69b8421011e04ac12183ff01aa08fc06980cf0e0a03a434c89190d720b344a3862f01420f742a08896814318e4016868d1a6e108404783ff048608fc06980e90e0a035416780cf0b6e4bb43da81df04f6129c13e80a107c61a6c19582f902a2081407c81c282a309ec3da827d045a262207cc6f72866425a050c3ff07be028422240e9848604b40c788d50e0a1774195894b02b9033e016841108360bac36d9447168e281c03f89cc813f2cc45a18b41063a2d1a016c243084200b2034c0391d9616dc68e402d80d2033c04f80f9122a00b439f82c4805b03a404f81330c8e18142f4802d0b7e1ba414c832b232e054207cc5bf01d2033c04f81330d8a195c16786050bd200b41ff841103c658344de80d5069e08fc0ff818d2c121fa449a8c7681d31ba432580cf013e19444c0802d00d216fc42980e907be162a04fc0cf0dd2023c04f864b2c561894499409f8b7e027c1ef8075019e01a437485b701f2478402d82ff0dfa073c4aa8249127103e62df86e90c0a027c1ff864705e60bbc095846928de1824195842d0341027e01680cf00d216fc1ff86e907c603e40de91e1093a08fc04f41bd85fe1b140e789ec81f3033c1f181bd11fe023c3748272805b033c37484a907c603e404781bd11fe00b4139c51f10a500b607c80cf00d21ba42df85b7005a478417f86fd039e19dc46282498d4228ac2bc801c805b12a4287802c837b34dc2df83ff138a4b74a3783850d8a4ad42c440f98952143c1ff80f9070a04cc016c5bf0d8a195c32382cf0bd201a41ff86e908220a641959197047e00b207cc0cf137a035425483e30822223c1ea80f90c1a278c439832a81f3033c3748852819f1ba41ee80cf037903a625b8ec8819f03e406782cf0b7e0f8420883ff07ba01a42f486050d8a0a641958657047e4a0c01680e902a20924aa74151859e104421d822b069e05443188af6805b10ec4c6845706320d043d08729005a1ff48e78bdc805b1b543f4802d11a2273425880b915b103e62df8ceb019e04b403086e905e604ac1ee81bd0c0a191c61040cf8b7e0f7437480ce80d316fc37480f907ba01a4067c65123c20e242a086fd112d01a60b180f90fba0a1c21f85bf0d8a15d416783e1019e0ffc31b84110b6e02c41778b230656179411f86550cf601a41968a4b07620e941399041033e)) (q (ReplayFast.packedGroup 6 0xeec3218271042618fc97a912080871a3c002c005073a010c7aa805700ea00d49be87b10ea61e9c8a9958f101234ac8538677050209d416f809502060be418782650439040e07a93df058245ec3fd832a800b01d401a839d008614fc9be87a90df600143d5881d0a721ec43a9805704a620242ca859303b614042bd857d0ae218ec3208ddf02ce100c0b5952c800b040c2b583b903b601d401a8057073a010c9be87ab0f4e454c3d8871f0ea6202400287ad0fda094c84f90a902ce05ac8f590a5087a42820edc05700860e7403a80351a5609f49be87b10ea620247ab8f3f1e76160407a85dd00860e7403a80351a5609d49be87a722a6139c27a81a722f6039a081c075006a345c021c05700ea00d4021839d205a14dc1b687b10e3e3c7408185e90f4e454c3d580052001040e1ce805700ea00d4021902d0a6e0db43d687ed04a60c2c23d810304ea0e7402b8075006a40bc0ed9011205a094c1dc90231e3a114481380fd0841040e8178075006a015c021839d205a14dc1b687a90df61eb43f688251b2e094c3b4830b233a48c423e85030b8a1a1c081857082cf010c1ce85370795001640e85370086160437b917d0b4a24a4a0585970b76059c00282e688430d94ab582f90dee400220ac0350a6248f402b42ff9fd6083c4a9410b8a6a042a143c3b7050e15bc17f441387fa0b6a208c1b117e60d02200c235046647ec3138c2087ff13e405b43b787fe05bca848cca84cb089c0d3424182de537c665416f930e090403a80eb02de02745ec8265076d05be1ff84e9095205bc200888f081a02f48f094ea880305bc254815a82df090403a8265189a0ffc07586dd130e0b3c17a82f3080231f46078315226a57ec0b78c6e88030ffc1798c0f095213a4589888f0a8a100465e4241848212a41328c4d07fe13a44ad8b13111e1514b188cbd181e1004099440d87b20f8a200c11707fe261c07582cf05ea31f489a87750f3a32cc3c092852a8a31ba120c3ff02660b3c17a824084cb0ffc177826502650f661e781a084cb0ffc172840118fa0474177917b16260f646629203197636045c3808f05ba303c1328297149a24ca200c11d07fe0bbc8bd8b13130e03ac63e885b026601d422582fa87ff33446dd80ea87830f0411843d9930e03ac25689eb13d20ffc5ec83d9076f0edc62643ff8dba380440288290e4e1ffc3c591ad1016050425681b30172133411891c70976027496393b3009e1524296825a87b3050425680eb0dba261c0d98b8707fe0f6424743ff81d61b747008805105227ac4f486a50cca19842de852d0abe461a1ecc0eb1c42107c8b383bf09d201ac3ac81a0876f08ec5c3891f18f90e5e35286c70b790e562b5876682cb23741688407072a102c1cb86dd08762de437f8ad3065e0edc1968545173a4a043d087290faa0fec5c980bb1bce059497c43b7872a2de420592b7072d0eb611c81a6872f23745d54395880e102c16886d10cfe0e5c561839507ca0d2e5618acd08760d2c1ac4397880e102c21d82d10c6e0e5c95589e707420e961fd8b6c87434d3440288290e4e12c4368859d01764d6c91991cf26f2029c6b54397880e102c21d867f0c6e0b444278b7324f20e543d083e5108e1e3c3ea877106b10e561ca83fb158d0e5695583fb17190e26168946315d627ea1c2cb3d25562af21c0c42505a1000e0018490857b000c15e4377800629221acc00309950d3e0018a548697000c529433980060e02075c00301d50c76001883a8633000c4094309800635ba168c00305a10bfe00187c685d7000c39c41d38006074a16dc0031409076600181d88147000c05142cd80061fe2163c00308650b0e00188bc8557000c2ad42958006554a143c00315c909ee0018db2819b000c066427380062912136c003120d098e00189ce84bf000c20040c580060312124c0030a750916001860a8487000c209423f80060eda116c0030c21086e001834a841b000c35e420980062782100c003132907f6001871a83df000c49e41df800653ea0dec0030a39069e0018d688343000c1ec418d80061bca0bac00315d105760018bf082a3000c5e5412980063212083c0031211041600188ea81f3000c45640f180061b0a074c003160103560018c3e81a7000c65140cf800630a2061c003193902fe0018c628163000c64b40ab80062f92050c0030d3d027e0018c30812f000c6784093800633da046c003136501be00189b680d3000c4a640678006254202dc003191d01560018b2a8097000c6524041800633f201ec0030a9500c60018c22805b1dd422c8c688037000c465400f852a162c1144005817202d49864003881a003c121841100de0c9421d8327007a0f841ff8005000600b403a801b041a340c02a8031102e13bc9c385f308ea02f412f8a24807b0014037802d08220ffc1218327064a10ec0078075003608346818817006213c427785f308ea12a4222842f144900c602a880510161c9c3d191cf05b6130200dc0750006024c00183df00b5001600d800300de09d40208265026601d40478093000a015c01a84bf1a5614c491c8439204d006e050842104860474001803d00de00b410683ff07c200c4161801b0d420eacae240318062012c11f8480809700f401885c100de1d7c11f8065097e25da018c031005a00f4121820d07c226f2020c1290c6a) (q (ReplayFast.packedGroup 6 0x720a6c14d04f20a0c80d414d9f5e09dc7bd4127aac6177a07cc737019f0c6c01640b7864e00b2018c4d302fa0efc99b402d8062102c01640438cbe1642018c02d2a120802016c043005a00c439e80b710f20c841948967019e049a05bc02d00621cf405b8321034d00c60168031008603e4093823b13aa280c0a6832314464d343ff856d235a283c1728a0910c60fec470414d806200b40ed8a0281f3010c01680f9029a033e067885a829b00b402180f908364aac51184a9095a10748d08a4108ea10bc08f81cd0b6a283c954838d144103e601680432556288c0fa88f7083903862e7918a819f247450140b7865206dc18e84d329da0f8c43e844d24ce056c0a683f5081d00b601681a70642033c05b8043036600c436e832315da2d34963856d248a380412084a9184e038420d86ed05ea16ac1ea817c81c302dc19182eb1699033e01680b706462ef205bc02d016e00c4021832115aa12c4187809f176502de19080cf017200c42cf8abd0ada02dc56f876f10ae46942b5820f15b6106c1768166819f010c0d980310b3e12c49a68ded013a51443ff92c70a5a46b43c588e311be471c42b854900a2096c0df839d084a0ec41d483af0dda0bd418e86910912444205bc0310086201c3ea9245269a12a405b819a805b08ec01640b7816e05f456f40b7877e0f3c067402d8062049c05b84a9008605740b6815f2556143c07c802d0ada05ba016c0b7008612b401892ab184e12a41fd8c170a8a307c070802d25b503861fd82cf05ae36745f6811d240632ec07081fb07aa0f5c098818b086905b60ae80b70952143c093815d006202dc254804302ea55640f684ab02f2230c3d0816d033a305a0f6c0b7024e057401884a902f2230c3d0816d182206762d980f790fa06dc9b2932b04720c74969913b01ed05e6254847282eb049c0ae80b7095221e407c8aed0a8a2b8c0ba82cf05ae2b6c9018cbb01c207ec1ea801d0ca105d601880b7008606cc46187910f421e7c56f87290faa20a41fd8ae1019e473c97c85db00f627c20aec15d008602dc093803108360ca48d0856b0086106c23a8abd141a2cfc2568371168a04d609a947e82bb05740938043083602dc8d08475095221e429e8c0682bb106c018856b01f3010c1c28b4c816f010c11d924d024d027e9228801106a46a43ff878b03661b740f693a3243a46d49c980a701da36e2034c58d0aba1b743a287430e261c0c034935b02f202d4a2a4069a48a201439387ff0f9a06cc05394271bce15aca1691ce80cf01dc05b4031808600c40938323013e01a4033830f06420574a0781748063010c018809f25021e8440380f880630674021841b0dc24684940824308ea1e8408f80eb100e4834018832902e900c670080310b6a0dc4231419d80864a0495b87a10952201c07c850f013d03e607c81b3271a4d34018887902e906560c995f4826b04d430783c482db010c36e81b3100e1ca43ea84f109de473c6f38c0d09520e9c1df817d180d033e39e8175181a2b82021ca070086049c0d880cf0dbe06545a383470f421ca410b856d239e05b46044043832a033c503819d06422b9c1918c2d0da208c41878bef0476197c09f8bb900860b945f44231819e076c5a3419d940e06ac1908ae68277197c09f833102760aa415181892a6904ee32f8331094604ec3ca82a1272506565a3819d04a206520cec0cf140e08c409388c30f421f540ce837b1bce05b20ceca07019e049c36f82310536281c0678b47024e230c3ce8781032a033c2b5821108360bbc47f819d17d10a6e468816c84a3033c17a81da84633024067856d168d076e2b5841a833b4e1460c419584a604cc03a8005006a0eac604416d87f6304a0b3c00502650556217833b032a128209dc1ab01c9048e2699130822b1ad418441138ade0e02081c1031d9e081475741038206563c0f3906482073fac27f900281bb067415c40c7818e329c32780d30246327c43c8b03269a201441487ff0f1646b425886dd0e6626fc4dd8103179a167c05c809d1bda4b1c118822f276600cc05280510b02163c25f813b01ba31940b684dc8207031c65380d30246327c43c8b03269a200441a87ff0f1612c436e8227097e03746328737236a33ec32f852906024c7c2c7833d0d1503760638ca70246327c43c8b030962193c06992852506321c1df8866818f048c64f87330c9e034c26180c716064aec2638c87077e30343eb872b239e01d44ad40c7818e19bc06e8c91256a16d43589275147503760918c9f0c9e034c33f8bcd038e02e426180dd190e56cc92f83bf0229037606983fb0205031e06e815f02aa20f4261866f0226324421792b50b6a127c063860f07ed044e0918c9f0c9e034c227811302ce31ec7088c1b190d059e261817c822b05f463d41138986048c64f864f01a60f3c24d8c871c2231ec1b8844481bb19fc0698123193e1b74399864f137e26ec3388599251e0efc64380bb0b3a148c60687d70f9a1f4c3958827062e10bc6328c91066204fc70884d9022a044c22d84b50cc6199c06e9379239e14b48c380a7014a157c1d141398b3a02ec2848623027211dc25287d51829048e069840b02070c4463d40438b3e02e419a82a7054900461dd8011077209d4091825080230ee41dd80430022194420d829b0a2256244c292ed2a09010e0028043073a) (ReplayFast.packedGroup 6 0x20048d4806900ee089c019839d014a07d4046806f0096503c25880bf062600b494e80130e021ec43b1821d217642e469183df07c20f9a0fac141029e0fec09a843b08fe008c0f7806903da32242ce87e5282615fc2eb85650f9107b606381bb804612c400f807500d2085c10a825305de0554620886c82ab01f482a414f803e031c01180690a9a1b944b588030f02085c108825305de151437c93850d010506063813d80ea4d92072c1b30b3a1f94a0984b30bad031e01180e5018e04f443c81ef2972077a09ec0c700d221e457b856d01d1039606388790dc9031e03480c7020a039408bc56d139503961ce8023018e15340af8a39020a221c44581350d5601a41fd89d32826163c2c6855f06e212fc09e83670f4e25ec28586590bde4ce2063c02303de52e403480c7009632241fd856d076d031e09a86ab003e008c034811703de12c427888050e4e037ca5c83fb132e04a4063839d01b6029c05a8067100246a42b2814106da1e9c37a929d01c90506258813d86e212fc88e4117826a1aac00f802303de13c4402872701be02e403488030f7e045c09e856d076605441bd82c6827b0f640d08bc50b660b1c25f815525321dda08bc13506ca030e25f840c804704d40118c7700d215b40614023826a007c0f6801f004603963ee802c80470fec0a7813500d2045c0728c3d05a6008a072c0e5029e04d41fd8c830d56030c335801f00d218ac0b392a303c6085c32891cf0e4246b43e68e13181a2f241df81fb02b9045e072814f026a0fec64186ab018619ac00f8069022e4bb48bb837b0496379c3c48217042a1f44328877b0bd20a3208bc0e5026a01a461e82d302cd039609a80c307f6320c0a7866b003e01a416782ef004618a48ee88ff083e0dec6f387cf0fe6561c95a8c94804730f4199866b01861b4464180bb0b3a1aac4d789ab191a1b8c08b80e50376318401181f50f0a1e0c3c087d5031220a426d8141027a4de432d858f25b107d608b83028047045c199866b190602ec061859d239e1c94390878109ae100c011932683db058c650414f826a053a063c3fb1335007e00f823f026a07b464f81f5194e031c64c8733271a201439387ff0f9a12ac327820107f6321a100c5a71bce473c1bd807500f907d60f680c7003e04d464f864f047e0ca46a584d107f6169c64341ed803e15ac03441df87f62be20dec3fb1911035632e958723be107c2f4889081a70fec640401f826a01a4061808d00de034c00f807501aa03a40de802d05c2077c025940f0c8a17c405f8471259607d402d41df803e01d409981bd047e007c03a80d501d204d406981df0186041417b84d102fa0fec1df839f02520dec303847100b608040f641bd803e01d406a80e9048204d4037808d0186503c18980be81ab0c94334401f847e04d4061810501a606f402d84711be2200441a80d501d20ca4025853d062a21e419284a9003e47cc01640d581a604d40618105037a016c2388df1100620fc30c823f04860b3c66f85e901aa00b4a38804b06e2346206ac10508e237c4401883f059e337c2f487e305d20354221841f1121090e037808d026a030c034816705c200b418980bf0c420906193804a837b08fc09a80d303be030c034811f0482059c8bd81bd05c203a431a95b9262600b43af8129092e07b2120c23f026a034c0ef80c3020a06cc12080e907f60dc41008129239e07b439382f7100a57449a6804a848319ccb1d4231883253b2100c13f028202fc0fac587016107b608280bb26264bb48b380b106f6107c70084ad1a121ffa0edc56d00d104d62059509047d01a60348b730816076a03cc325005901a616889e70366076c03c88e911da04d418a8313062e2b0c0168b7926f612c42c784b90cb20fec5b6806910cd04d616889e703b601e436b88e911da2d7409a8327064a2de4561865f19f612c49a6813f0b1e1ffc40083fb0f1620d45b693910d16219c2e58068826b2d744f381b300f200b409a832916f2197c25c84ab10f22dc209ac02d16ba0b444f381db00f218dc561832b0e6e13441b8817d07f60efc5b680bb0b3a219c29183ef095a1cbc0e38b71026a2cd20edc0790c6e08fa03ec3e1077901e61e388e913ce0b440f68b6f03ea1b740d9820116d6076c0b187d91c2201d403c807d16f21ffc4008b6d0fe246a41188ac3096258c40168737253a2d7498d8b71252a34046d8936c8463064c099420183ea07b45b783c713ce0b440b282cf05de0bcc5a8802d04022b0c0db8315019a0c745ae95450f0a201c8fb924484030e941e381f505a2279c0d983a102c62de20facb7308160f1c5b981c1082507b61e391dd03da2dcc0e096012c260c74afa82f3005a46542058b6b087a20da0f6c3c711fe0dec8ee811f089e279c16884e90dba06cc0f6838b16da02ec2ce8789246601d425491f50a1e15420f6c2d1078e477420f811f0c52076c0b1807516f247d49a98ac31c5e2dc20edc9e7078e058c5bc82d103b6477420f86af085e2dc20edcb6b13ce0f1c0b18b7905a21b742748b6f08de1f64708835d10061ffc5b6817f01721f8c3f88b3503b60dec94c8cbb11f9076e3ac82c7077e249c5b8400b80160e6a0e6c34902cd0676269817c822718dc089419b8f82509a0c5c707034105e696e8429131505d635a81a082db143428b85530aae0d8442e415d9aee))))) (q (q (q (ReplayFast.packedGroup 6 0x334226404b804600c40d9801303de13bc3ff88050f9a1c9c037804b040206f2037c023006206cc00981ef09de201439387ff0fe20fec0378129239e01d49b280e92b0e4b2c20f85e90d9501be0d984ef100a1c9c40088350ffe1fc43e6820100de0efc0ce80d515f101be94a92a715f20c5462d405ba4b612342458397009500ce43c84bf003e151401180310366004c0f7800700d200cc0748b0515f611bc57b83fb06e22be44d6859d0b4e00b402d83bf181a1f443eb87cd0ef61cac41391cf26f24a4410882170d061a1c146892d0496480c577405b897e05f2019c01f0a8a00c40098007004604d4034803307f64c6c02984b100ee11bc03f805b18ba02740374077a69a12c40d980eb18b24b1c037c737013d014e649846f076d00ce25f85450066012c6498c8908de05bc1b885a7135a00b4354804b036630343e887d70ef61e0439592f9239e4a440b58211042e0a2c9c2824b2406310a019c4bf0a8a06cc9a687ff100a1f343938033011a01bca07805b025202fc23791cf250603ac03a83bf06e235f48c14033a69a201439387ff0f9a12c425f8545006631fc2378c7106e226b4016873700ee316a019c1b3015900c600980070046007c2a68031072600cc4e5805310f20fec25f83710dca26b4016873713ba01de33d8873273a4c8c4f180fd0002280465d4053803e00c42a28392806711bc029842f0d0100c6003802300661b9401889cb08de1a040db8194806300cc37280130a9a197401184ab03de007c0188793062a06dc50a89dd25a600b49a086f88067004c2a6865d020a001c011801f1c42107c02980331395014e23780528067008c009854d026a1aac9c687ff0f9a19740f781051c42107c4038007003e0fec4e9859d0066014e8ee86808067114422983f1030e11da003c0070027058c00f4007806601a409a801f0046004c003843b00ee014c64080c7016a07bc43b84ed01624b1c4028c9b0aca269c4d18afd0e4e019c40091a90ffe1e2c06b8d89014e1f740a0802d253a1bd438087a70ec645fc10e90af07c242e206bc17f01ae149a063c0b106ba01fc1fd8c7480a7004c03b8c9b07ca014a03bc02303de04d4003843b002621dc27688050e4e01a400f803300ce200441a87ff0fe201dc046806f009603a432e92952b0e107c063812925f20f0c05391dd00b6108c37a8119234620648c040c780ee012c01181ef026a001c21d801310ee13b43ff87f101d2561c20f9295077e00cc402872707f601a4075807f01be02e40a880c70eb101de019802303de04d4003843b002621dc27688050e4e1ffc3e6807707ca02b610081a080ef01dc034856d06f6008c0f78135000e10ec009887709da201439380690066019c41587b70f661f143d38069004604d4003801310ee159405681a706ce44741b88338815b0f841ef8367222e447ca2c93d51eb901de03b8135000e10ec01181ef00d2004c43b84ed00661ffc3e68de70ada02b4893912907c216341ef91111ec644940cd93d4815b01a40118135000e10ec019856d03de004c43b84ed0ffe1f346f38077258e1fc40568c7115ee2f14ac3841f018f119435a40ad804604d4003843b006607bc009887709da1ffc3e68de700ee1fc41fd8af92b0e107c10380690772245203bc033004607bc09a80070876004c43b84ed0ffe1f3403480771bce15b464483fb02dd01de034802301ca001c58281ef026a10ec009887709da2014393803300ce0dec03b856d29724a440b780750046004c003887702a901de1bd89c303de32243ac83bf0bf6198433285650abe15b41c340538026001c57e80b10066008c0f78069190215b4a5c81bb18e900ce082806900660fec08b4033800e1b9401181ef026a10ec009887709da1ffc3f883930a9a561c94a8069020a159440091a913a60b0c2ce83c32826157c0d382271a0239a471385d112c642ba003c00702be004c01181ef026a01dc06388870a9a0e4c52184eb0ffe20143e687f11052036c1df83fb13a616741e185bd29ba0f841dd82731ece3bdc89380ad0066014a06dd29302fe4a7c1fd89d2818f01dc0038023018e02cc203814b26c9031e09e835c80ef001c01181ef020a0fec094813d2971001e0038013004601a403b856d041101de003801300d201dc05dc56d016101de011800700d201dc0d980ba80ef008c0f784eb100a1c9c003815f00d201dc03d8069017715b4082407b80fe036a03bc02303de13ac402872710061efc03481db020a012c03f865d239e037c09480b302fe02e405a848f02a20efc2d983f906f60ecc2b389c0800f04d40af8013004607bc00f8069139603ac4c8899301c605bc4ec8c750cba0684091858d000e272c075813d1b11001e1f295f9100a1c9c0338077091e509c3e5871f000e376203bc17f028e05141ae807b28f5004e011813500d2031c00980bb10f201fc0d981ef01d613c4963880123521ffc3c5816f1326264403b807b15ee050462c80c326360b0a0a0c4b1125e48748da9393118e14a205dc01300d2045c0824013818e01d40a0801326ca1b92009c0c700460504009807526ca03a417e80bb03bd0506009802303da012c2a682fd017606f2009c013034d0396025854d179e2c84afc4013804607bc0a080c7029e00cc23f83fb002603a40728af88027008c0f78135028210ec063814f09e2) (ReplayFast.packedGroup 6 0xd2410980348083011c1b28075000e0eec8ba8d8100c601840d38239044e028c360859b006a04b415e8029008209d417b8919296622ec2f386ca8083001c0758295005a0a64149832506260c9c2b5810d0a66029c02083b68157082c83040a7800e16048e088f92b6e05cc40480ed0b961d243a78c2522a6209410f885f25f5028e16782dd127225548e0807a81430d04a3c8318813f00a4441409d97020edc56280f90c05024e11d804280ef08ec040403f813a01dc1dd86ed00ee194c30a839d0476027c049807b012a19dc2c0804300ea39dc350803f126223cc6918dd322f206ac05c80df0f4e167c368872122a6141a03bc23b013e024c03d809500860d3403a832329be0c740298e770d4201dc1db80eb126223cc0d592c707064d34623409f8dda0194165409d86361bb411d8eb30c9a0b940b681fe81270d24462408d834e0206190840b073a010c1688323013e1fec04089fb15a622bc4558abf011a0f1c049830f1581024e30d81b30b3e02e436e83350cbe1374356851309461c843b685630aba1e5425d809301bd0236040832105a2102c191809f13f606cc021859f15a61fec55f86dd037e0cd4376830f0d22006c18e83fb0ca62b0416491e115922b1c30a865f26fe39dc0468acb095204e2040c40b06461fec168809f0dba010c2cf8321010218dc376830f0636006c3288653005a17a430a8627013a0fec05081c7172630341df815c81430b440d7873707422d8204ec6ff0dde137c4eb4081835e0b4436e859f06420f1c050832101460b442cf839d017202ac258934d01f251446f6809d0ffe16340538051010246b438694ff045d02ae16880b9039606bc36e859f073a24445ad81eb03d202ac3ff8805235a1e2c3938829045e12ec06f93b30ac6096a055c2d1248a20442a88b9d07f623bc5c9837b06fd028e0d782d10b3e0e7405180b910ae1dac3b78781100e1ca4afc934d0976037c321863b122224345ad80a5014e0ad41ff811081470b4436e859f01431bfc37789ff0c36025c3ff84dd061e275a04fc0430ff60c6c42782d106422b3405c859f061e00b45aa82d117561b4442781ab16ca22244a4813b266a1a445cb4097a3860b42049c3c1238d02362cf80b91bda0274ab984b91a1902262c7865f044a03842c8407f8b72100a02acdc70059010e0d3834900aa01bc021802d00fe022401481a7064602340b3830f177e2f640a18bc2811b00a40d381cd17ad022617082d3178101fe0d381bf00861bb418e91e111ce2314350867700ee348c3d39153263e01ee4a9821305fd01de489831d07561a82037c31b034d01560d38053823a06fc0984043834e010ca6f8b368087069c1918b3906422aec07c830f166501060758c7b1622010c63640298082014c1b48053023e010408986e7073a01d402a81a7000e076401484fb059e0ba489d80771b9a08e4360933a80530104029805500ea044c0e084cf0dce13ec00381d9078e24741958b2305ee107c014807711a900a61ce8873084a0a1c0fe8029012d01561a484fa80a701043738053000e076402a82cf06861e643c5879d0f02069c08981c1099e0e74035806f16b204bc89b808904ea0c4c9db8299021e16bc48b85e315e6171c2e28301056630d2037c39d0226014c0d3804100aa0b3c373800703b201d403b870500de3604359823880ef02ccafd8425014101be26483fd01f6111202ac053034e044c1e38041073a4824099811b1af601ac3da82131315014ea6f8041822601542718055000e014c1e3839d075610941248093045a4aac0208327123a096442d8b23095a10bc04b406981421a8c4e888212385016e35189d10b620faa02ac23b034e0c841e3805b084a024c05580a100aa01fc0d580b901be1c9c402832304f5016e1e3856d0126015425883230081014e1e38053034e109404980ab014202e403f81b301be1c9c40283230145014e212809304764684003404b85023aa41448ebc806709c40dc40318d6a1df2011c00701e601e200fc4412325004e00984e301d5004e00381b509d2004c00f84e3123608f419483b7036e0c5496989db127e4ebc03c401f8026001c37081b5036e174cafa82cf0326248c1a283290f42153c0b7401389d2001c00f8013059e230c42d87a109521ca42e9963b032601d440d87fd065205bc2558bd319561ad40328a131b02062a009c013000d007e00384e900260b3c42d84a912b6023c43c8dcb1b02000c161401382b612a492640078066004c0038023003e012c03d80770c1218342ff8405005a00c464d8c7500de138c47f890315fa0f44158873718bd00c600f807b00ee17a40348023000e004c018803300960f94046846f09c621dc02d841f23ba014c9658afa811b007c03d80770bfe182420285e9026a012c0198023006206cc00981ef00d227640b780eb09de4b2c9638af7178a134c07b407b826a012c0d04077809600cc01880130046007c03483e500f60f8418e8447036e107c43b807680f70f940258033004600c40098069089a112425484d3083e01de02d80bb18e9016e0d981ef09de201441487270ffe1fc402d816f2b0e2bda02dc07f00f6037c0bf805a80df31d42378c8a809700cc01180310366004c00f813506e201bc02580b1248a1ffc40287cd0e4e0804069404b826a007c009803306e2012c037c4a9131a)) (q (ReplayFast.packedGroup 6 0x3cc11d8006805f3c246ab8f868027004c6c08001005e0af416883c700521b5c032c965059e01d41a48003000e23445bd402f802600340168001005e09dc14182710882019445d82df1e0a053435383dd1f510196009889b1b020c7473f81bf07590186191830f00a600a44174041ab1e0182009c0410c7200340008013005239dcac781dd0e921d54030806380522594095812d059e01d41a481a7000e093407188cf0f421ca48e78b7b000603442d980650e62064461083fd0319018600083c705a20034016825d0aba0d240d382f71a86089c14e81f11cb24212009c0410002004c3248605049a0bd400d800d05de0004095812d00ea100408a95090089004e020800d005a0004009883700bf563c12e404180be0004006806323c239fc328804100c2019423381a700e60034016828304ee00049018fa509323eb2039c08f2ac607ec0d088950039018e32888dd005a0c8418784e7146e05e4a6f8c0080c3226c73f83ac80bf003400080750052563c01a82d500a62862020c00100ea0102006c001001a0bc402f805780ea0fec205832500ad017e00682f100020bcc174824d000e00041e386db059e01d40148b53158a25944b8861b10de1e743d087810e52473c5bd95fb03060ad40f18002801b017c205800c8047008c022405f8002003418d816500ea059c01183fb00af0c9c022c43b06b1003600680279b8e0c6c04f802e801b003418d8275000201d4022802700520116375923b2c26194c1ef8d77081101061028034801b00040d0800d0636000a013c09f25ea00d2006c31b00ca36ac4a781a1001a023c192832711b200a491d860d2bae541444a834f045100360178dc70052027c18f832101390006006808f00c6000402080270dce133c0e08045065602f444d84fb00f617240398444808b09d403a800100c24f0401a40278002018403a803503460004030825300ea00d402280410a660034031800700ae01ec1d580eb00be216c0c581e5004d01ee254802d0002018402b827d00ea00d403181a7044e01ec16f909328963cfa03dc001001a023c0308075006a00b402b828904fa018c03d8253008a001c426813122f606a405083ab0f4203ac40391c300bd01ee46286770aee203c03d8d6529250186031800d000e0b7401687dd013d00360308001825a018c02081a700020ba41798299064e0c4c00680651b56253c8c291fb04661c14043808f0925021e3828065011605648e583f3043613cc226400d80c6000413a82f30052010414c8d2b000e0c9c0ec8293034e089c09b8973014e22fa000c00100c60104006808705ee04b404c876111aa55aa04cc1a7010e0bdc15d808b025a065c49d823704ce03f422493630e2d021e0d382ef232a55242f28705046e1b14224400d80020104009800100c60104043802901d6018c0008d43001a023c44f81a7008218e4a498305062e1c1445f823702420634274895d00bf15ac02f400d8002023c44f8063034e089c0968041001a1604009802905ee350c0758087292603d417c88d5043e08dc3b181210f5e1fbc0c6937d09d230cc4f74087811e227c0d385430a2211344a1824f024213240c64013811e0bbcab188b6801b023c000802d025a01d400682ef2ac609bcaa482810a320ab4144820314a10036031808f000200b40d3812d059e001c02081c90052350c467829501d61ad44dc8a510f360a2441a8019292603d418a830513520edc13680c102f61a2425485830cb20d8c4bc4001805a018c0d3812b059e01d4006800112164b3405981c3000e069c04d82270822021a000c12d001a4b4c014809901d600b400085e903ae018c0d38227008218e4167800700ea07240328191119e0edc3ce87a10ef6201c394856b0abe1d9c4f280e3239e32c400980ad0b0202ac17d8067051e33d4080887e815b0724422884b06da160c32c924a8157157c17d80672316095443f40138ece03ac31c800701563e7c7cb805f07fa030c009815710b502ae13e8f39213242540f2924500bd0266016800d0002018c0d380990062026e055820b06a50266016800d0002018c0d3822702560b3c003807500624b3448580b30822070c043d31f0ec61c746af4031810e064411987050296054c1954001825a4b4c01481d700c6069c11380410c7204ac167800704ba10ac1b6835f0f4e16048a98755263e088404880990136021c000803104661ee2018c29d044e088c01881f71c79026e03a829501d603641ca400d805a075c03181a7044e010431c82cf000e01d417b8637001a0974215860106be160404d80ad01d60db436f94790f4e1eb43ce91530fda1e0498f821f044211ec04c954501b224fa056c041106d026e2c08637065e01d41ce836d03321e9c3d691530fda4c7c10f822108fa11ec048809b013206d43709135000203643ce87a10f021e5c0c4954508aa113422484a9086e122c3de400d80c6010400680a385ee033404586050c92069c095812d065610040a98003061a21cc6cc87050d76032407f83db087a0f8a006c06305ee181432481a7025604b402080a3129e461411984010e0a05c400684448147018c00195090341018e1a48063011e033c13a820b0426015c144827d00a6028c1f490828147033c13a805300c6023c051949b23f5028e11d847880c70d24030c21302cd0106020807506ca) (q (ReplayFast.packedGroup 6 0x20c026804f03624ddc26b8b4f027e2afa004c309044e004c005802d001207540eb800d073a00041de8ab9000225840208ecb08da1452005c34900160004334400b805a00240ea800d073a075c009803906da1e9c8a9800106ea002c1a4840b05ee04741848227000e0b3c050843b0f421ca40108235069e0afc0fc871705f247941c784690122087410a8e8d1daa079474e4039842a012a010c1d5000207244b080411d96145401c858119ea13f41aa810100ce21fa005c009005a002c00082151d3d0026006839d00160004168958f0012006c90182f5044e001c9b286df06e24c9473b840b077a07741fd8c410e92008402891530c0a01141a58083006e0294832930d210d0026006808d0476001c16883c70dae0b3c1a187990002004c992832f044e0e74ac7802d1cee07743a4875122a61c74017940701060024026804f0362135c000932500162114385930d015e05847cb401386e200360098309044e0d2400382cf0002003413a8325064e028489b85330f420784394874922a6021402c8d2b00be01cc17983fd0555021600682f3001a01640008327064a0c241a4808500d60da404dc0eb076e17642b588d8810b0c2419c83dd000207041bc8a3c80b30bcc014400d86120034042809b061200340358349000e0b3c005800105ee0cfc8b38daf0c6a19a42d9841f00b20ff40c582450d2a1314195867b114d026e184800d00520216035800b0002480c1b48c4102e9016621f8058801b0c24000800d010a4e6404ac2cd12b5021616783490612025400089bd001a058c00380eb28f21e6c41a87a10f2e1ca4005832b10e602141fe86eb00e648041db800701d61b7c25483df013617a4345824712de32ac07192908137542c26a4085876e223c16692b707c62c346d28cbe801b0d2400382cf000202544de80eb28f21e84394802d05ee4bb4334800d010a0edc07588650ad61762006c309044e1b9c0d0811503f206440064095861202540658338812b0d2400382cf000200a446780eb0cd21e843948339010b0ff4039856b16221d9c0d69291196101ce075800712ca2dec071856880b300b4113800b00025324299835f085608546e1892b183a160412687490cfe454c073400d8016000400694c90a6605a41af842b0302085449587c28097002c000880c80671b9c6c59200804314cc016800b00022164ac7803711ca0082005c0730096002c273800100e6012c005835101ba04ba005c04b00e600b400583490065012e02585dd001615040d3824f00e6000445d8441026603d43628285060e08e443e832a8097004c03981a7012a0adc08a829d044e002c000804b0aaa0bbc5ac80590341012e0009137002601cc0d38095056e0a7411382cf005a0a2401c942b05de1d3c5ac83c7104a17b42f880850096031204ac00b232a0cda02cc39d000244dca1587490ea21d5438883b5013601640f88ecc80970a241ce8001226e50ac3a4874b22a61d5437d809500964c7c04e863d10f63e0204ecea703e63e2a04dc1e7285a4232025c2890002012c7c7826b1fc1026619581b7117102560008c55267a3c0a03dc32b273a2332039c293002500e6000803880bf000410a802e808308540008b2c807308545a540218002448477488932111002e0208013059e0a5c2ee94f3005a03d42f480010072092c1a48007034e089c03d839d077a0dec8d88115004204944d482f716b20fb400580990876028403982f90f3a166c3bd828f00be1454ac7805080bf0b3c00380a10f421ca417b829d1cee00b400081c900be3b2c4b086f1012a4c7c22f8da918d2019c3b1856b020227f4380405f800e00040ee8389237e040a010c01300820d24000807b077a46c408a81a70bba0a5c324864700be25a42f289f90042120c1cd4099852e353c8e2955a80f7004c1a48041052e000403d80879a862d6408a81a080f7004c1a481a70082177414b800100be1794a1886c5025e16cc0e081a080bf004c02083490c92069c07a82970b5a21c402f400b843613dc1c8800a80e70aec438812102120cac4b691c880a3000474881e71e650106028801306920104149802d1182069c113807280a3004c020829300a200b2039c001009631548ed87a722a64c7c74e82891dad014603d91b1075e000467f94e11d4e1cfc102404180260144149802d042a0102028c013052600b4020805103ce01cc272844880e742241448f8680a3004c149802d000200e409b81dd0e921d54020807b236201cc1448f6121120144290829d232a446c1ad80ef0ef242c2039c293005a01ec8d88001007204dc0ee874900821fdc0b480731f0d01ee00087da80e71d5414980510a92148414e91951f8a0dbc7cb404180023a8c1448ee8805f3a44773931f1d9d004e0008132801b0a2413f400180260eec000807305a20d240d382270026022c096839d001a00b431c8041006239dc0ee87490eaa00bc1e382f7053a01ec2ae81f12b1e256203dc0f50bba063c49d826700bf0cac2699570805f01cc1a481a700020034009804100620e74016863705de1814066832b02a61c1411b86c50bca563c03d827d005d010603980010c72004c1ce800d026e07743a4875500be010417788b680bf0004009839d001a017c01640738026059c006802d000201cc009800100ef01dc0b2407b9e82355c8354073811a) (ReplayFast.packedGroup 6 0x4a00dc32b034e011c6c0837d060a002a004c349001e0024267801d00360bbc0ba8c41099e025200ec00d04ea19a4004401982ea069a00ac2750892465401b400980020054167800701421e6c41a879d0ef6069c007800d04ea476416280eb003217a4146824b001218142d686c5076e0cac32b867b23be12a4019888e801317a407592a523b20b3c00380a10f3620d40d38b5905ee047400492cd0c1e0ddc1db832b034a063468a8657111e477a00cc001002a0b1489b800f001a09d401b8449030a021a00ac001059e001c050879d0ef6069c007800d04ea476400a85e9087e11041468b23049601ac0198338802b003c0068275002a021c1f082ef13ed005695291d9034e003c0068275002a0f842878021003d005695291d916b20bdc0d08339023a4b3402483d300e200aa007c30904760064045812d002a08c40008019001a09d400e808b0256001c03a82cf01421e743bd802f0bd20a34125800f057a0bbc051400f80020b3c00380a10f3a1dec2f4828d04961e8440381a704ea0bdc48c938f259a002c6d786c10c5e02cc49d86e70c1e1a6c00780ff086e0efc21f80390822226402d856b01e2041c012803c805f022c09681a7073a0eec13a8639089222d401b401d825a00540d3894f04661cc401887050296054c19586950776113200cc0190642007200fc02f034d00760068275003201040db812f084e0054b1d932906ea28f400e80cd1352007a00ec42704ea4a940db812f023a0c5404c815f003a10ac1af892900760972020c1b7025e0474921803b87c2256a01bc00104ea052412e842b06be00dc691867f0f4e0cac8a9946a8073000482b89f31ef23c9c81a898f201500de12e842b2ade0d7a00ec00107923c9a00cc349003a00640d392a5005f16b411c401d8002003413a8b59059e001c21d820d0f3a1dec17b811d254a069c00e80190d6a08e4966807d0d82092c146802f062e1f9c139829e805f17a413a832b2a622204127401d86920004167800701421e743bd81a70032003413a92a523b208e436086bb003a17a4146824b1232143c0d2401d8d8209d4a858dd705ee24641958269049e0dcc2a1401986920ddc00c802f007200dc32386c508821c5c1de86790ab2007201cd1b100f900de00081a7044e0e74006842b06be052498f87630f5e348c1f0825c805f069c1bb8019001a09d46a182f7023a47641a782bf03f21a54195867500fa0dc42a184690fe9006600680190002143c31b82cf0692001c050879d0ef60e7413a961305de476462083bd004217a421f828d00f6415482080a920a500861a48981034a1394223401980020d24006827505ee0afc14e8d43059e001c050879d0ef61e640d38233044e0cbc1bb839d16b244dc8ec803704c600642f4871700120f34146829105f221cc16c8541065a195c69f802f1d7500662158021003100de0008349001a09d48ec913716b20bdc15f829d1a860b3c00380a10f3a1dec3ad8799034e08cc113832f06ee078c1ce8219004217a438b8009079a0a3414882f905b214ac2a081d90cae00bc38a905b03ca40e2017c0ed005e0dac3d3877304c214142e7807f120900be000870b206e28d4801402180020e740a4842b06be4c7c3b187bb0f5e348c12e83b51c7a515c1f282c28033000489b8ebf1d323a24758810b1d750036016800d05e2006417983c705a21b5c178812d0052001c17482cf28f21e743c0802100ca2d4c0f19185270a2df2010c2f100ad00660168325000200b40d38227001a0bcc1e38029000e0ba4167913705260a64193831300320284157803911e225945a98b5f130623d4562879d0f4202940d882570f021ca41ff83a2803300b4006800705a20b3c14c80a10f42201c205843b2a660fec254807d012e11741bd8c6917190036000802d001a0bcc0148075059e0a4c14c806f064a0c6c2fa8227000e02843ce87a10eb61ca410c81e30006006401780010526008481a8f791b1a4062017c00103a205a4917903a80430a64167832501421e843948807064e0bcc0ec831b00ea18f4009844d038a12a421d806909de473c66c40198002067c0108f2b0032415c80e8f7d201a410c9f880ed00760d5c02e87791061008600080211e4e00bc79640218002067c0e58037005e402c7bc903f203205dc01040378002072c80781d102d24114076803b06ae017443f402f80ea18f41dd80138ece32c40d891ce801b00040168293053201bc18d85f5044e001c89b8039001a004c1628037005e117c2c0931f19ea15ac3b191530f5e1fbc40c8d23183a4aac23e9034807300047448ebf10663af47588e99136a3aba009c2cf005a0c9418d800701421e743ad879900de0c4c193829905260ba4179802900260dc404d402f8002402c8078f6b27f63ffa009c1d900524a9411382cf06d20704097811b002600bc006803708160edc07582490ad6157c2dc89e518da022426e40378002415c80e85471ef900be00091371d12086475e8eb11d323abc75b81cb00430174076835710fd004e62089b0801b00047808f2d1e364fec793400b86564b343f5848480130d2408e92cd06ee0d3c15f86750e2d0006000813300120bcc0008013001a0e7400482751a560c241139137053204dc0f0874922a600bc1a48007059e0c94050879d0f021e6418982e900be00dc19783c7280e)))) (q (q (ReplayFast.packedGroup 4 0x9d4273402f859a010a015c06b0085009613a81a4804709d450c4021913a010a00fc2272769000600087b4803b105c016401ba76e00b200cc2390085005e0008fec802b000478e4013800240b2006c0012001002e0048003000a002c016800d000e0b7403b400d801600b40048003000a03cc003400b800600246e3840b000a0c9c03a8007064a10ec00583fb0045002e0e987a10e52201c1718069239e0fec58d8cd925563372004c1330007003c004800b000200a417782bd0f6a310417a812d00060b6a005c00b0642003c07580070dbe0b3c1a18001001e002c004824d00ea0b3c3ce875b0432078c267801880170d24004800d0016004c302801480270024006827505ee0b3c003800f01d6002c373843b2b221e8439486df034e01d400b86930d2e131403280030ad6004a00bc00900160c5c007800d034e04b400b8639128600da00bc08f008e36040369547002d002e004800f001a002c17780eb000e1b7c167827506861e84403812d011e0cac00a85e92ac621cc9c5843b111e13bc1154015857a18e4177801480170004004800d04ea0bdc00780eb000e1b7c16783430f3a1d6c1db81a7025604b403a801b0c72007401b800b03c60864031401d800203ac00386df059e0d0c3d087290f3a1dec03a82750496350c14680030be2) (ReplayFast.packedGroup 3 0x14004802900ea003c001800a801b005437b800c8023001401480eb001201d40078003017a226c005832106461fec187802d012606fc00f8941105a231448986b70a4a06bc0b592e50479002e01182650015003e06780b700f2003c001800500aa001c0148033076e097c3a08248801f033c132800309f6001401581c1019e226c099801b004201d40138001001656b432886eb0dfa0072005c415002600343ae8014800b002c01d800f00820044002803d0072014c018801f0a4a09e410780168083003c099403d819e002a01dc093001500e61138080805b09d40304027804e00b201bc275024d00ce441802c8063)) (q (ReplayFast.packedGroup 2 0x3c0018005001a2374003400d913602f4002815b0d7e00ac0174007800e178417c88d905ba004c00680348003002c001800500221bac0e084e109120002008c0090016000c00291e100221a440df86ed0732000618e800080230994001889b0016001473f8651003236040008465087a062a005c01129be) (q (ReplayFast.packedGroup 1 0x23c00086e70dd6133cb0094df1cfe478401b81cf04ca00640cb802480030014000800b001e000c003832306420c3c01f8c00800f01d413280010016) (ReplayFast.packedGroup 0 0x12002c0078003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32913 : (runProg 6 (evenMask 217) (s32913,get4 s32913 0) p32913).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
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
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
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
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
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
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h52 h74 h76 h84 h86 h88 h94 h102 h104 h106 h108
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u116 := (R u52 Z2647 52)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32913 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3759,(R (R Z7190 u82 82) u85 85),(R u1 Z3 1)⟩,⟨(R Z966 u84 84),Z4648,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5540,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z2995,Z6436,Z2995,Z2995⟩⟩,⟨⟨(R Z165 u12 12),Z3998,(R Z7341 u118 118),(R Z165 u12 12)⟩,⟨Z1298,Z4838,Z1298,Z1298⟩,⟨Z2300,Z5727,Z2300,Z2300⟩,⟨Z3182,Z6699,Z3182,Z3182⟩⟩,⟨⟨Z465,(R Z4234 u84 84),Z7674,Z465⟩,⟨(R Z1470 u30 30),Z5145,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2514 49),(R Z5886 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3325,(R (R (R Z6884 u70 70) u74 74) u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z734 15),Z4482,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1783,(R Z5273 u84 84),Z1783,Z1783⟩,⟨(R u49 Z2707 49),(R (R Z6152 u74 74) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3575,(R (R Z7053 u74 74) u85 85),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3816,(R Z7228 u82 82),(R u65 Z25 65)⟩,⟨(R Z1046 u22 22),Z4710,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2095,Z5577,Z2095,Z2095⟩,⟨(R u63 Z3036 63),Z6546,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4040,(R Z7428 u85 85),(R u65 Z238 65)⟩,⟨Z1344,Z4867,Z1344,Z1344⟩,⟨Z2343,Z5749,Z2343,Z2343⟩,⟨(R u63 Z3234 63),(R Z6736 u74 74),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4332,(R Z7762 u108 108),(R u79 Z550 79)⟩,⟨(R u94 (R u86 Z1540 86) 94),Z5182,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u113 Z2536 113),Z6026,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3392,(R (R Z6908 u70 70) u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z753 79),Z4532,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u52 Z1821 52),(R Z5304 u84 84),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u63 Z2824 63),(R Z6200 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3618,(R (R Z7081 u74 74) u85 85),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3861,(R Z7261 u82 82),(R u1 Z43 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4764,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u106 Z2179 106),Z5606,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u52 Z3088 52),(R Z6584 u108 108),(R u52 Z3088 52),(R u52 Z3088 52)⟩⟩,⟨⟨(R u15 Z318 15),Z4148,Z7572,(R u15 Z318 15)⟩,⟨Z1381,(R Z5061 u84 84),Z1381,Z1381⟩,⟨(R u106 Z2381 106),Z5780,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3257 127),(R Z6764 u85 85),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4398,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5227 u84 84),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2575 113),(R Z6071 u70 70),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3462,(R Z6961 u70 70),Z3462,Z3462⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4548,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1885,Z5441,Z1885,Z1885⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6244,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3661,(R Z7117 u74 74),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3886,(R Z7294 u85 85),(R u65 Z115 65)⟩,⟨Z1261,Z4813,Z1261,Z1261⟩,⟨Z2212,Z5659,Z2212,Z2212⟩,⟨(R u63 Z3136 63),(R Z6667 u118 118),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4198 u84 84),(R Z7632 u118 118),(R (R Z379 u24 24) u40 40)⟩,⟨Z1409,Z5107,Z1409,Z1409⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5855,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3274 63),Z6828,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z676,Z4432,Z676,Z676⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5250 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u52 Z2656 52),(R Z6106 u74 74),(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3522,(R Z7000 u70 70),Z3522,Z3522⟩⟩,⟨⟨(R Z889 u22 22),Z4580,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5498,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u113 Z2953 113),(R Z6310 u85 85),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3716,(R (R (R Z7165 u74 74) u108 108) u118 118),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3763,(R (R Z7196 u82 82) u85 85),(R u1 Z8 1)⟩,⟨Z973,Z4680,Z973,Z973⟩,⟨(R u104 Z2065 104),Z5547,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u106 Z3005 106),Z6454,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u76 Z178 76),Z4006,Z7361,(R u76 Z178 76)⟩,⟨Z1308,Z4851,Z1308,Z1308⟩,⟨Z2313,Z5731,Z2313,Z2313⟩,⟨(R Z3199 u30 30),(R (R Z6714 u70 70) u82 82),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R Z4244 u84 84),(R Z7683 u118 118),(R (R Z483 u12 12) u42 42)⟩,⟨(R u94 Z1483 94),Z5151,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2522 49),Z5930,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3342,(R (R Z6891 u70 70) u74 74),Z3342,Z3342⟩⟩,⟨⟨(R u15 Z741 15),Z4500,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1789,(R Z5286 u84 84),Z1789,Z1789⟩,⟨(R u113 Z2743 113),(R (R Z6164 u74 74) u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3585,(R Z7062 u74 74),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3829,(R (R Z7233 u82 82) u108 108),(R u65 Z29 65)⟩,⟨Z1141,Z4718,Z1141,Z1141⟩,⟨(R Z2105 u42 42),Z5581,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3050 127),(R Z6551 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z268 u22 22),Z4048,(R Z7433 u85 85),(R Z268 u22 22)⟩,⟨Z1351,Z4894,Z1351,Z1351⟩,⟨Z2348,Z5762,Z2348,Z2348⟩,⟨(R u63 Z3241 63),(R (R Z6746 u74 74) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4350,(R (R Z7789 u108 108) u118 118),(R u79 Z557 79)⟩,⟨(R u94 (R u86 Z1546 86) 94),Z5189,(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u113 Z2540 113),(R (R Z6032 u70 70) u74 74),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3397,(R (R Z6913 u70 70) u82 82),Z3397,Z3397⟩⟩,⟨⟨Z758,Z4536,Z758,Z758⟩,⟨(R u52 Z1828 52),(R Z5308 u84 84),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u127 Z2841 127),(R (R Z6214 u82 82) u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3633,(R Z7099 u74 74),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u70 70) u74 74) u82 82),Z3873,(R (R Z7267 u82 82) u108 108),(R (R (R Z87 u70 70) u74 74) u82 82)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4770 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),Z5614,(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨Z3110,Z6600,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z340 79),Z4168,Z7591,(R u79 Z340 79)⟩,⟨Z1390,(R Z5067 u84 84),Z1390,Z1390⟩,⟨(R u106 (R u102 Z2385 102) 106),Z5784,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R u127 Z3261 127),Z6775,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4406,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R Z5232 u84 84),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u52 (R u49 Z2598 49) 52),(R (R Z6081 u70 70) u108 108),(R u52 (R u49 Z2598 49) 52),(R u52 (R u49 Z2598 49) 52)⟩,⟨Z3488,(R Z6972 u70 70),Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4560,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1894 u38 38),Z5460,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2920 49),Z6260,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3668,(R (R Z7135 u74 74) u118 118),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3923,Z7320,(R u65 Z126 65)⟩,⟨Z1274,Z4820,Z1274,Z1274⟩,⟨(R Z2238 u108 108),Z5668,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3140 63),(R Z6674 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4209 u84 84),(R Z7647 u108 108),(R u1 Z408 1)⟩,⟨(R u76 Z1423 76),Z5112,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2454,Z5860,Z2454,Z2454⟩,⟨(R u127 Z3295 127),Z6847,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z684,Z4450,Z684,Z684⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5256 u84 84),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u52 Z2664 52),(R Z6120 u74 74),(R u52 Z2664 52),(R u52 Z2664 52)⟩,⟨Z3538,(R (R Z7037 u74 74) u82 82),Z3538,Z3538⟩⟩,⟨⟨Z934,Z4585,Z934,Z934⟩,⟨Z1990,Z5517,Z1990,Z1990⟩,⟨Z2965,(R Z6319 u85 85),Z2965,Z2965⟩,⟨Z3725,(R (R Z7172 u74 74) u118 118),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3774,(R Z7215 u82 82),(R u1 Z16 1)⟩,⟨(R u52 Z980 52),Z4690,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5561,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u106 Z3010 106),(R Z6474 u108 108),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z194,Z4018,(R Z7397 u118 118),Z194⟩,⟨(R Z1314 u30 30),Z4856,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2321,Z5741,Z2321,Z2321⟩,⟨(R Z3203 u30 30),(R Z6721 u70 70),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4251 u84 84),(R Z7736 u108 108),(R u15 Z524 15)⟩,⟨(R u94 Z1529 94),Z5155,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2527 113),(R Z5964 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3357,(R (R (R Z6896 u70 70) u74 74) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z745 79),Z4513,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1808,(R Z5290 u84 84),Z1808,Z1808⟩,⟨(R Z2775 u22 22),(R (R Z6174 u82 82) u85 85),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3594,(R Z7067 u74 74),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z35,Z3842,(R Z7248 u82 82),Z35⟩,⟨(R Z1154 u24 24),Z4726,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2112 106),Z5585,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3061 127),(R Z6562 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4124 u84 84),(R Z7452 u85 85),(R (R Z273 u22 22) u38 38)⟩,⟨Z1363,Z4898,Z1363,Z1363⟩,⟨Z2364,Z5766,Z2364,Z2364⟩,⟨(R u127 Z3249 127),(R Z6751 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),Z4362,(R (R Z7844 u108 108) u118 118),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5208 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u52 (R u49 Z2544 49) 52),(R (R Z6043 u70 70) u85 85),(R u52 (R u49 Z2544 49) 52),(R u52 (R u49 Z2544 49) 52)⟩,⟨Z3417,(R Z6920 u70 70),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z766 15),Z4540,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u52 Z1838 52),(R Z5312 u84 84),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u127 Z2850 127),(R (R Z6226 u82 82) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3641,(R (R Z7105 u74 74) u118 118),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3878,(R (R Z7278 u82 82) u108 108),(R u1 Z91 1)⟩,⟨Z1241,(R Z4774 u84 84),Z1241,Z1241⟩,⟨Z2191,Z5639,Z2191,Z2191⟩,⟨(R (R Z3121 u108 108) u116 116),Z6615,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z346 79),Z4176,Z7599,(R u79 Z346 79)⟩,⟨Z1395,(R Z5071 u84 84),Z1395,Z1395⟩,⟨(R u106 (R u102 Z2391 102) 106),Z5788,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u63 Z3266 63),(R Z6785 u85 85),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4411,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u88 Z1649 88),(R Z5236 u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2632 113),(R Z6087 u70 70),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3495,(R (R Z6977 u70 70) u108 108),Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4572,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1900 102),Z5467,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2929 49),(R Z6276 u108 108),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3683,(R Z7141 u74 74),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3963,Z7328,(R u65 Z130 65)⟩,⟨Z1286,Z4824,Z1286,Z1286⟩,⟨Z2248,Z5709,Z2248,Z2248⟩,⟨(R u127 Z3154 127),(R (R Z6682 u108 108) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4213 u84 84),Z7652,(R u1 Z420 1)⟩,⟨(R u76 Z1432 76),Z5117,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R Z2479 u40 40),Z5866,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3300 127),(R Z6858 u108 108),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u94 Z707 94),Z4458,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5263 u84 84),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u52 Z2668 52),(R Z6135 u74 74),(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3543,(R (R Z7043 u74 74) u82 82),Z3543,Z3543⟩⟩,⟨⟨Z939,Z4630,Z939,Z939⟩,⟨(R Z2002 u40 40),Z5529,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2978,(R Z6336 u85 85),Z2978,Z2978⟩,⟨Z3733,(R Z7178 u82 82),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3810,(R (R Z7222 u82 82) u108 108),(R u65 Z21 65)⟩,⟨(R Z991 u24 24),Z4698,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R u104 Z2074 104),Z5573,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u63 Z3024 63),Z6535,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z206 1),Z4032,(R (R Z7418 u85 85) u108 108),(R u1 Z206 1)⟩,⟨(R u94 Z1327 94),Z4863,(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2338,Z5745,Z2338,Z2338⟩,⟨(R u94 Z3219 94),(R (R Z6731 u74 74) u82 82),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4322,(R Z7754 u108 108),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u94 Z1536 94),Z5168,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2531 113),Z6000,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3375,(R (R Z6901 u70 70) u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z749 79),Z4522,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1815,(R Z5300 u84 84),Z1815,Z1815⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6194 u82 82),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3614,(R (R Z7073 u74 74) u85 85),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3849,(R (R Z7255 u82 82) u118 118),(R u1 Z39 1)⟩,⟨(R Z1181 u85 85),Z4754,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2135,Z5600,Z2135,Z2135⟩,⟨(R u52 Z3073 52),Z6567,(R u52 Z3073 52),(R u52 Z3073 52)⟩⟩,⟨⟨(R u15 Z308 15),Z4138,(R (R Z7479 u85 85) u108 108),(R u15 Z308 15)⟩,⟨Z1370,Z4903,Z1370,Z1370⟩,⟨(R u106 Z2375 106),Z5776,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3253 127),(R (R Z6759 u82 82) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z618,Z4378,Z618,Z618⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5221 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2548 49),(R Z6062 u70 70),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3455,(R (R Z6933 u70 70) u85 85),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z786 79),Z4544,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z1851 104),Z5427,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u52 Z2860 52),(R Z6232 u82 82),(R u52 Z2860 52),(R u52 Z2860 52)⟩,⟨Z3647,(R Z7110 u74 74),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3882,(R (R Z7286 u82 82) u108 108),(R u1 Z102 1)⟩,⟨Z1248,(R Z4781 u84 84),Z1248,Z1248⟩,⟨Z2198,Z5653,Z2198,Z2198⟩,⟨(R u63 Z3125 63),(R Z6654 u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z374 u24 24),Z4186,(R Z7623 u108 108),(R Z374 u24 24)⟩,⟨Z1401,Z5094,Z1401,Z1401⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5833,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3270 63),Z6808,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4422,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5245 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2636 113),(R Z6099 u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3506,(R Z6992 u70 70),Z3506,Z3506⟩⟩,⟨⟨(R Z885 u22 22),Z4576,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1911,Z5472,Z1911,Z1911⟩,⟨(R u113 Z2943 113),Z6290,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3697,(R (R Z7147 u74 74) u108 108),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z148,(R Z3982 u84 84),Z7334,Z148⟩,⟨Z1291,Z4832,Z1291,Z1291⟩,⟨(R (R Z2264 u12 12) u42 42),Z5714,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R u127 Z3165 127),(R Z6687 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4222 u84 84),Z7661,(R u65 Z449 65)⟩,⟨Z1447,Z5140,Z1447,Z1447⟩,⟨(R Z2503 u108 108),Z5870,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3319,(R (R Z6876 u108 108) u118 118),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z727 15),Z4468,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5267 u84 84),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2700,(R Z6147 u74 74),Z2700,Z2700⟩,⟨Z3563,(R (R (R Z7048 u74 74) u82 82) u108 108),Z3563,Z3563⟩⟩,⟨⟨Z960,Z4640,Z960,Z960⟩,⟨Z2029,Z5536,Z2029,Z2029⟩,⟨(R Z2989 u42 42),Z6420,(R Z2989 u42 42),(R Z2989 u42 42)⟩,⟨Z3745,(R Z7184 u82 82),Z3745,Z3745⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3760,(R (R Z7192 u82 82) u85 85),(R u1 Z4 1)⟩,⟨(R Z967 u84 84),Z4674,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z2061 104),Z5541,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u106 Z2997 106),(R Z6444 u118 118),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R Z167 u12 12),Z4000,Z7342,(R Z167 u12 12)⟩,⟨Z1302,Z4839,Z1302,Z1302⟩,⟨Z2303,Z5728,Z2303,Z2303⟩,⟨Z3185,Z6700,Z3185,Z3185⟩⟩,⟨⟨Z476,(R Z4238 u84 84),(R Z7676 u118 118),Z476⟩,⟨(R Z1471 u30 30),Z5146,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2515 49),Z5890,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3326,(R (R Z6885 u70 70) u74 74),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z735 15),Z4492,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1785,(R Z5274 u84 84),Z1785,Z1785⟩,⟨(R u49 Z2718 49),(R Z6155 u74 74),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3577,(R Z7055 u74 74),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3817,(R Z7229 u82 82),(R u65 Z26 65)⟩,⟨(R Z1048 u22 22),Z4712,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2096,Z5578,Z2096,Z2096⟩,⟨(R u63 Z3037 63),Z6547,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z4042,(R (R Z7429 u85 85) u108 108),(R (R Z244 u70 70) u85 85)⟩,⟨Z1345,Z4889,Z1345,Z1345⟩,⟨Z2344,Z5750,Z2344,Z2344⟩,⟨(R u63 Z3237 63),(R Z6738 u74 74),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4338,(R Z7768 u118 118),(R u79 Z551 79)⟩,⟨(R u94 (R u86 Z1541 86) 94),Z5184,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u113 Z2537 113),Z6027,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3393,(R (R Z6909 u70 70) u82 82),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z754 79),Z4533,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1822,(R Z5305 u84 84),Z1822,Z1822⟩,⟨(R u63 Z2826 63),(R Z6203 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3619,(R Z7095 u74 74),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,(R (R Z7263 u82 82) u118 118),(R u1 Z44 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4765,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R (R u106 Z2183 106) u108 108),Z5607,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u52 Z3091 52),Z6588,(R u52 Z3091 52),(R u52 Z3091 52)⟩⟩,⟨⟨(R u15 Z320 15),Z4152,(R Z7573 u108 108),(R u15 Z320 15)⟩,⟨Z1382,(R Z5062 u84 84),Z1382,Z1382⟩,⟨(R u102 Z2382 102),Z5781,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3258 127),Z6767,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4400,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5229 u84 84),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),(R Z6078 u70 70),(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,⟨Z3464,(R Z6967 u70 70),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z793 79),Z4549,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1886,Z5444,Z1886,Z1886⟩,⟨Z2912,Z6248,Z2912,Z2912⟩,⟨Z3663,(R Z7128 u74 74),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3903,(R Z7295 u85 85),(R u65 Z116 65)⟩,⟨Z1262,Z4815,Z1262,Z1262⟩,⟨Z2214,Z5660,Z2214,Z2214⟩,⟨(R u63 Z3137 63),(R Z6668 u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4199 u84 84),Z7643,(R u104 Z386 104)⟩,⟨Z1412,Z5109,Z1412,Z1412⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5856,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3291 127),Z6839,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z678,Z4438,Z678,Z678⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5252 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u52 Z2658 52),(R Z6108 u74 74),(R u52 Z2658 52),(R u52 Z2658 52)⟩,⟨Z3524,(R (R Z7004 u70 70) u108 108),Z3524,Z3524⟩⟩,⟨⟨Z917,Z4582,Z917,Z917⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),Z5505,(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,⟨(R u113 Z2955 113),(R Z6311 u85 85),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3719,(R (R Z7166 u74 74) u108 108),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3764,(R (R (R Z7197 u82 82) u85 85) u108 108),(R u1 Z9 1)⟩,⟨(R u52 Z974 52),Z4682,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u104 (R u102 Z2067 102) 104),Z5548,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨Z3006,Z6456,Z3006,Z3006⟩⟩,⟨⟨(R u76 Z182 76),Z4007,(R Z7368 u118 118),(R u76 Z182 76)⟩,⟨(R Z1309 u30 30),Z4853,(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2317,Z5738,Z2317,Z2317⟩,⟨(R Z3200 u30 30),(R Z6715 u70 70),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4246 u84 84),Z7684,(R Z484 u42 42)⟩,⟨Z1492,Z5152,Z1492,Z1492⟩,⟨(R u49 Z2524 49),(R Z5935 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3347,(R (R Z6892 u70 70) u74 74),Z3347,Z3347⟩⟩,⟨⟨(R u79 Z742 79),Z4502,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1796,(R Z5287 u84 84),Z1796,Z1796⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z6168 u74 74),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3589,(R (R Z7063 u74 74) u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R Z7234 u82 82),(R u65 Z31 65)⟩,⟨Z1142,Z4720,Z1142,Z1142⟩,⟨(R Z2107 u42 42),Z5582,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3051 127),(R Z6552 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4121 u84 84),(R Z7444 u85 85),(R (R Z270 u22 22) u38 38)⟩,⟨Z1356,Z4895,Z1356,Z1356⟩,⟨Z2351,Z5763,Z2351,Z2351⟩,⟨(R u63 Z3245 63),(R Z6747 u74 74),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u76 Z599 76),Z4354,(R Z7790 u108 108),(R u76 Z599 76)⟩,⟨(R u94 Z1549 94),Z5190,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2541,(R (R Z6034 u70 70) u82 82),Z2541,Z2541⟩,⟨Z3399,(R (R (R Z6915 u70 70) u82 82) u118 118),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z760 15),Z4537,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u52 Z1832 52),(R Z5309 u84 84),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u127 Z2846 127),(R (R Z6216 u82 82) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3635,(R Z7101 u74 74),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z88,Z3874,(R Z7268 u82 82),Z88⟩,⟨Z1235,(R Z4771 u84 84),Z1235,Z1235⟩,⟨(R u106 (R Z2187 u74 74) 106),Z5615,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R (R Z3118 u108 108) u116 116),Z6607,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z341 79),Z4170,(R Z7592 u108 108),(R u79 Z341 79)⟩,⟨Z1392,(R Z5068 u84 84),Z1392,Z1392⟩,⟨(R u106 Z2386 106),Z5785,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3263 127),(R Z6777 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4408,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u94 Z1645 94),(R Z5233 u84 84),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u49 Z2608 49),(R (R Z6082 u70 70) u108 108),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3489,(R Z6973 u70 70),Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4565,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1896 u38 38),Z5461,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2921 49),Z6264,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3670,(R Z7136 u74 74),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3931,Z7322,(R u65 Z127 65)⟩,⟨Z1282,Z4821,Z1282,Z1282⟩,⟨(R Z2240 u108 108),Z5669,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3151 127),(R Z6675 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4210 u84 84),Z7648,(R u1 Z411 1)⟩,⟨(R u76 Z1426 76),Z5113,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2475 u40 40),Z5862,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3296 127),(R Z6851 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z689,Z4452,Z689,Z689⟩,⟨(R Z1735 u38 38),(R Z5258 u84 84),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u52 Z2665 52),(R Z6130 u74 74),(R u52 Z2665 52),(R u52 Z2665 52)⟩,⟨Z3539,(R (R (R Z7038 u74 74) u82 82) u85 85),Z3539,Z3539⟩⟩,⟨⟨Z935,Z4587,Z935,Z935⟩,⟨(R Z1998 u40 40),Z5519,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2966,(R (R Z6330 u85 85) u108 108),Z2966,Z2966⟩,⟨Z3726,(R (R Z7173 u82 82) u85 85),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3794,(R Z7217 u82 82),(R u1 Z18 1)⟩,⟨(R u52 Z985 52),Z4692,(R u52 Z985 52),(R u52 Z985 52)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5562,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨Z3013,(R Z6476 u108 108),Z3013,Z3013⟩⟩,⟨⟨(R u1 Z195 1),Z4020,(R Z7411 u85 85),(R u1 Z195 1)⟩,⟨(R u94 Z1315 94),Z4857,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2328,Z5742,Z2328,Z2328⟩,⟨(R u94 Z3210 94),(R (R Z6726 u70 70) u108 108),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4252 u84 84),Z7740,(R u15 Z525 15)⟩,⟨(R u94 (R u86 Z1531 86) 94),Z5156,(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨(R u113 Z2528 113),Z5968,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3359,(R (R Z6897 u70 70) u74 74),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z746 79),Z4515,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1812,(R Z5291 u84 84),Z1812,Z1812⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z6176 u82 82) u85 85),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3595,(R (R Z7069 u74 74) u85 85),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3843,(R Z7251 u82 82),(R u1 Z36 1)⟩,⟨(R u88 Z1161 88),Z4728,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2113 106),Z5586,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3062 127),(R Z6563 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z300,Z4130,(R (R Z7463 u85 85) u108 108),Z300⟩,⟨Z1364,Z4899,Z1364,Z1364⟩,⟨(R (R Z2369 u38 38) u42 42),Z5767,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3250 127),(R Z6752 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),Z4366,(R (R Z7848 u108 108) u118 118),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5210 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u52 (R u49 Z2545 49) 52),(R Z6050 u70 70),(R u52 (R u49 Z2545 49) 52),(R u52 (R u49 Z2545 49) 52)⟩,⟨Z3418,(R Z6922 u70 70),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z767 15),Z4541,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1840 u40 40),Z5419,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u127 Z2852 127),(R (R Z6228 u82 82) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3642,(R Z7106 u74 74),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3879,(R Z7279 u82 82),(R u1 Z92 1)⟩,⟨Z1242,(R Z4778 u84 84),Z1242,Z1242⟩,⟨Z2192,Z5641,Z2192,Z2192⟩,⟨(R (R Z3122 u108 108) u116 116),Z6616,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z349,Z4178,Z7604,Z349⟩,⟨Z1396,(R Z5072 u84 84),Z1396,Z1396⟩,⟨(R u106 (R u102 Z2392 102) 106),Z5823,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u63 Z3267 63),(R (R Z6788 u85 85) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4412,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1659,(R Z5237 u84 84),Z1659,Z1659⟩,⟨(R u113 Z2633 113),(R Z6088 u70 70),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3496,(R Z6978 u70 70),Z3496,Z3496⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4573,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1901 102),Z5468,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2930 49),Z6280,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3684,(R (R Z7143 u74 74) u118 118),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z139,Z3967,(R Z7330 u118 118),Z139⟩,⟨Z1287,Z4825,Z1287,Z1287⟩,⟨Z2250,Z5711,Z2250,Z2250⟩,⟨(R u127 Z3162 127),(R (R Z6683 u108 108) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4214 u84 84),(R Z7655 u108 108),(R u1 Z426 1)⟩,⟨(R u76 Z1436 76),Z5125,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u104 Z2494 104),Z5867,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3316,(R Z6861 u118 118),Z3316,Z3316⟩⟩,⟨⟨(R u94 Z713 94),Z4460,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u106 Z1752 106),(R Z5264 u84 84),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u52 Z2669 52),(R Z6136 u74 74),(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3553,(R (R Z7044 u74 74) u82 82),Z3553,Z3553⟩⟩,⟨⟨Z940,Z4634,Z940,Z940⟩,⟨(R u104 Z2004 104),Z5530,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2983,Z6410,Z2983,Z2983⟩,⟨Z3735,(R Z7179 u82 82),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3811,(R Z7223 u82 82),(R u65 Z22 65)⟩,⟨Z1038,Z4700,Z1038,Z1038⟩,⟨(R u104 Z2076 104),Z5574,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u63 Z3025 63),Z6536,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z211 1),Z4034,(R Z7422 u85 85),(R u1 Z211 1)⟩,⟨(R (R Z1338 u74 74) u82 82),Z4864,(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨Z2339,Z5746,Z2339,Z2339⟩,⟨(R u94 Z3222 94),(R Z6732 u74 74),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4326,Z7758,(R u79 (R u76 Z543 76) 79)⟩,⟨(R u94 (R u86 Z1537 86) 94),Z5170,(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨(R u113 Z2532 113),Z6008,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3376,(R (R Z6904 u70 70) u82 82),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z750 79),Z4523,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1817,(R Z5301 u84 84),Z1817,Z1817⟩,⟨Z2806,(R Z6195 u82 82),Z2806,Z2806⟩,⟨Z3615,(R (R Z7074 u74 74) u85 85),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R Z7256 u82 82),(R u1 Z40 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4757,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u106 Z2167 106),Z5602,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u52 Z3079 52),Z6568,(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨(R u15 Z309 15),Z4140,(R (R (R Z7481 u85 85) u108 108) u118 118),(R u15 Z309 15)⟩,⟨Z1371,(R Z5058 u84 84),Z1371,Z1371⟩,⟨(R u102 Z2376 102),Z5777,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3254 127),(R Z6760 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4380,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5222 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2549 49),(R Z6063 u70 70),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3456,(R (R Z6934 u70 70) u85 85),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z788 79),Z4545,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z1857 104),Z5429,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u52 Z2870 52),(R Z6236 u85 85),(R u52 Z2870 52),(R u52 Z2870 52)⟩,⟨Z3649,(R (R Z7113 u74 74) u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3883,(R (R Z7288 u82 82) u118 118),(R u1 Z103 1)⟩,⟨Z1254,(R Z4782 u84 84),Z1254,Z1254⟩,⟨Z2199,Z5655,Z2199,Z2199⟩,⟨(R u63 Z3126 63),(R Z6656 u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4188,(R Z7626 u108 108),(R (R Z376 u24 24) u40 40)⟩,⟨Z1403,Z5102,Z1403,Z1403⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5834,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3271 63),(R Z6813 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4426,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5246 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2645 u116 116),(R (R Z6102 u74 74) u82 82),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3510,(R Z6995 u70 70),Z3510,Z3510⟩⟩,⟨⟨(R Z886 u22 22),Z4577,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1923,Z5484,Z1923,Z1923⟩,⟨(R u113 Z2946 113),Z6291,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3699,(R (R Z7150 u74 74) u118 118),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z153,(R Z3984 u84 84),Z7335,Z153⟩,⟨Z1292,Z4833,Z1292,Z1292⟩,⟨(R (R Z2266 u12 12) u42 42),Z5715,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨(R u127 Z3166 127),(R Z6688 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4224 u84 84),(R Z7662 u108 108),(R u65 Z450 65)⟩,⟨Z1464,Z5142,Z1464,Z1464⟩,⟨(R u49 Z2509 49),Z5871,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3320,(R Z6877 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z728 15),Z4470,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1765,(R Z5269 u84 84),Z1765,Z1765⟩,⟨(R u49 Z2701 49),(R Z6148 u74 74),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3566,(R (R Z7049 u74 74) u82 82),Z3566,Z3566⟩⟩,⟨⟨Z961,Z4642,Z961,Z961⟩,⟨(R u104 (R u102 Z2057 102) 104),Z5537,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R Z2990 u42 42),Z6428,(R Z2990 u42 42),(R Z2990 u42 42)⟩,⟨Z3746,(R (R Z7186 u82 82) u118 118),Z3746,Z3746⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3761,(R (R Z7193 u82 82) u85 85),(R u1 Z5 1)⟩,⟨Z969,Z4676,Z969,Z969⟩,⟨(R u104 Z2063 104),Z5545,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u106 Z3003 106),Z6448,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u76 Z172 76),Z4002,(R Z7357 u108 108),(R u76 Z172 76)⟩,⟨Z1303,Z4845,Z1303,Z1303⟩,⟨Z2304,Z5729,Z2304,Z2304⟩,⟨Z3188,(R Z6711 u118 118),Z3188,Z3188⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R Z4240 u84 84),(R Z7678 u108 108),(R (R Z481 u12 12) u42 42)⟩,⟨(R u94 Z1479 94),Z5147,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2518 49),Z5902,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3327,(R (R Z6888 u70 70) u74 74),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z737 15),Z4494,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1786,(R Z5275 u84 84),Z1786,Z1786⟩,⟨(R u49 Z2719 49),(R Z6156 u74 74),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3578,(R Z7056 u74 74),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3823,(R Z7230 u82 82),(R u65 Z27 65)⟩,⟨Z1049,Z4714,Z1049,Z1049⟩,⟨Z2099,Z5579,Z2099,Z2099⟩,⟨(R u127 Z3045 127),Z6548,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z249,Z4044,(R Z7430 u85 85),Z249⟩,⟨Z1349,Z4890,Z1349,Z1349⟩,⟨Z2345,Z5751,Z2345,Z2345⟩,⟨(R u63 Z3238 63),(R Z6739 u74 74),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4340,(R Z7771 u108 108),(R u79 Z555 79)⟩,⟨(R u94 (R u86 Z1543 86) 94),Z5185,(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R u113 Z2538 113),(R (R Z6030 u70 70) u74 74),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3394,(R (R Z6911 u70 70) u82 82),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z755 79),Z4534,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u52 Z1826 52),(R Z5306 u84 84),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u127 Z2834 127),(R Z6204 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3620,(R Z7097 u74 74),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R Z7264 u82 82),(R u1 Z45 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4766,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),Z5612,(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,⟨Z3094,(R Z6596 u118 118),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z328 79),Z4158,(R Z7576 u118 118),(R u79 Z328 79)⟩,⟨Z1388,(R Z5063 u84 84),Z1388,Z1388⟩,⟨(R u102 Z2383 102),Z5782,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3259 127),Z6769,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4402,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1629 u30 30),(R Z5230 u84 84),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2594,(R Z6079 u70 70),Z2594,Z2594⟩,⟨Z3465,(R (R Z6969 u70 70) u118 118),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z794 79),Z4550,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1892 u38 38),Z5454,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2914 49),Z6255,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3665,(R Z7131 u74 74),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3907 u84 84),(R Z7297 u85 85),(R u65 Z117 65)⟩,⟨Z1265,Z4816,Z1265,Z1265⟩,⟨(R Z2236 u108 108),Z5661,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3138 63),Z6670,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4202 u84 84),Z7644,(R u104 (R u88 Z398 88) 104)⟩,⟨(R Z1415 u12 12),Z5110,(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5857,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3292 127),(R Z6843 u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z680,Z4446,Z680,Z680⟩,⟨Z1712,(R Z5254 u84 84),Z1712,Z1712⟩,⟨(R u52 Z2660 52),(R (R Z6112 u74 74) u85 85),(R u52 Z2660 52),(R u52 Z2660 52)⟩,⟨Z3525,(R (R Z7007 u70 70) u118 118),Z3525,Z3525⟩⟩,⟨⟨Z922,Z4583,Z922,Z922⟩,⟨Z1977,Z5506,Z1977,Z1977⟩,⟨(R u113 Z2956 113),(R Z6312 u85 85),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3721,(R (R Z7168 u74 74) u118 118),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3765,(R (R (R Z7200 u82 82) u85 85) u118 118),(R u1 Z11 1)⟩,⟨Z978,Z4686,Z978,Z978⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5549,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u106 Z3007 106),Z6460,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u76 Z185 76),Z4008,Z7369,(R u76 Z185 76)⟩,⟨(R Z1310 u30 30),Z4854,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2318,Z5739,Z2318,Z2318⟩,⟨(R Z3201 u30 30),(R (R Z6716 u70 70) u85 85),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),(R Z4249 u84 84),(R Z7687 u118 118),(R (R Z485 u12 12) u42 42)⟩,⟨(R Z1499 u85 85),Z5153,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u113 Z2525 113),(R Z5960 u74 74),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3351,(R (R Z6893 u70 70) u74 74),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z743 79),Z4506,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1799,(R Z5288 u84 84),Z1799,Z1799⟩,⟨Z2755,(R Z6170 u82 82),Z2755,Z2755⟩,⟨Z3591,(R Z7064 u74 74),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3831,(R (R Z7236 u82 82) u118 118),(R u65 Z32 65)⟩,⟨Z1145,Z4722,Z1145,Z1145⟩,⟨(R Z2108 u42 42),Z5583,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3056 127),Z6555,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4122 u84 84),(R Z7447 u85 85),(R (R Z271 u22 22) u38 38)⟩,⟨Z1357,Z4896,Z1357,Z1357⟩,⟨Z2352,Z5764,Z2352,Z2352⟩,⟨(R u63 Z3247 63),(R Z6748 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u76 Z608 76),Z4356,(R Z7792 u118 118),(R u76 Z608 76)⟩,⟨Z1553,Z5191,Z1553,Z1553⟩,⟨(R u52 (R u49 Z2542 49) 52),(R (R Z6036 u70 70) u82 82),(R u52 (R u49 Z2542 49) 52),(R u52 (R u49 Z2542 49) 52)⟩,⟨Z3412,(R (R Z6916 u70 70) u82 82),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z761 15),Z4538,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1833,(R Z5310 u84 84),Z1833,Z1833⟩,⟨(R u127 Z2847 127),(R Z6219 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3637,(R (R Z7102 u74 74) u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3875,(R (R Z7270 u82 82) u118 118),(R u1 Z89 1)⟩,⟨Z1236,(R Z4772 u84 84),Z1236,Z1236⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),Z5616,(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,⟨(R Z3119 u116 116),Z6608,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z343 79),Z4172,(R Z7595 u118 118),(R u79 Z343 79)⟩,⟨Z1393,(R Z5069 u84 84),Z1393,Z1393⟩,⟨(R u106 Z2387 106),Z5786,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3264,Z6778,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z646 79),Z4409,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z5234 u84 84),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u49 Z2609 49),(R (R Z6083 u70 70) u108 108),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3491,(R Z6974 u70 70),Z3491,Z3491⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4566,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1897,Z5462,Z1897,Z1897⟩,⟨(R u49 Z2926 49),Z6270,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3680,(R Z7137 u74 74),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3934,Z7326,(R u65 Z128 65)⟩,⟨Z1283,Z4822,Z1283,Z1283⟩,⟨Z2241,Z5670,Z2241,Z2241⟩,⟨(R u127 Z3152 127),(R Z6676 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4211 u84 84),(R Z7650 u118 118),(R u1 Z414 1)⟩,⟨Z1427,Z5114,Z1427,Z1427⟩,⟨Z2477,Z5863,Z2477,Z2477⟩,⟨(R u127 Z3297 127),Z6852,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z694 u30 30),Z4454,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z1736 u42 42),(R Z5260 u84 84),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u52 Z2666 52),(R Z6131 u74 74),(R u52 Z2666 52),(R u52 Z2666 52)⟩,⟨Z3540,(R (R Z7040 u74 74) u82 82),Z3540,Z3540⟩⟩,⟨⟨Z936,Z4588,Z936,Z936⟩,⟨(R Z1999 u40 40),Z5520,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2969,(R (R Z6332 u85 85) u108 108),Z2969,Z2969⟩,⟨Z3729,(R Z7175 u82 82),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3799,(R Z7218 u82 82),(R u65 Z19 65)⟩,⟨(R u52 Z986 52),Z4694,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5564,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z3018,Z6477,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z200 1),Z4026,(R Z7413 u85 85),(R u1 Z200 1)⟩,⟨Z1318,Z4858,Z1318,Z1318⟩,⟨Z2329,Z5743,Z2329,Z2329⟩,⟨(R u94 Z3213 94),(R (R Z6729 u70 70) u118 118),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u15 Z530 15),Z4314,Z7742,(R u15 Z530 15)⟩,⟨(R u94 (R u86 Z1534 86) 94),Z5166,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u113 Z2529 113),Z5992,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3372,(R (R (R Z6899 u70 70) u74 74) u118 118),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z747 79),Z4516,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1813,(R Z5298 u84 84),Z1813,Z1813⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6184 u82 82),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3596,(R (R Z7070 u74 74) u85 85),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3847,(R (R Z7252 u82 82) u108 108),(R u1 Z37 1)⟩,⟨(R u88 Z1162 88),Z4730,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2115 106),Z5596,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3063 127),(R Z6564 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4134,(R Z7464 u85 85),(R u15 Z302 15)⟩,⟨Z1366,Z4900,Z1366,Z1366⟩,⟨(R (R Z2370 u38 38) u42 42),Z5774,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3251 127),(R Z6754 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4370,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5211 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2546 49),(R Z6052 u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3420,(R Z6928 u70 70),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z768 15),Z4542,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z1845 104),Z5420,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2855,(R Z6230 u82 82),Z2855,Z2855⟩,⟨Z3644,(R Z7108 u74 74),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3880,(R (R Z7283 u82 82) u108 108),(R u1 Z100 1)⟩,⟨Z1245,(R Z4779 u84 84),Z1245,Z1245⟩,⟨Z2193,Z5648,Z2193,Z2193⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z6623 u118 118),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z353,Z4180,(R Z7610 u118 118),Z353⟩,⟨Z1398,Z5088,Z1398,Z1398⟩,⟨(R u106 Z2393 106),Z5824,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3268 63),(R Z6789 u85 85),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4418,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5243 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2634 113),(R (R Z6095 u70 70) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3498,(R (R Z6980 u70 70) u118 118),Z3498,Z3498⟩⟩,⟨⟨Z878,Z4574,Z878,Z878⟩,⟨(R u102 Z1905 102),Z5469,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2932 49),(R Z6286 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3686,(R Z7144 u74 74),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z141,Z3978,Z7331,Z141⟩,⟨Z1288,Z4827,Z1288,Z1288⟩,⟨Z2259,Z5712,Z2259,Z2259⟩,⟨(R u127 Z3163 127),(R (R Z6684 u108 108) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4215 u84 84),Z7656,(R u65 Z446 65)⟩,⟨(R u76 Z1439 76),Z5128,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u104 Z2495 104),Z5868,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3317,(R Z6869 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z4462,(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨(R u106 Z1753 106),(R Z5265 u84 84),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u52 Z2670 52),(R Z6139 u74 74),(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3557,(R (R Z7045 u74 74) u82 82),Z3557,Z3557⟩⟩,⟨⟨Z941,Z4636,Z941,Z941⟩,⟨(R u104 Z2006 104),Z5532,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z2986 u42 42),Z6412,(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3739,(R Z7182 u82 82),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3813,(R (R Z7225 u82 82) u118 118),(R u65 Z23 65)⟩,⟨(R Z1044 u22 22),Z4706,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u104 Z2081 104),Z5575,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u63 Z3030 63),Z6539,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u1 Z213 1),Z4036,(R Z7424 u85 85),(R u1 Z213 1)⟩,⟨Z1341,Z4865,Z1341,Z1341⟩,⟨Z2341,Z5747,Z2341,Z2341⟩,⟨(R Z3224 u118 118),(R (R Z6733 u74 74) u85 85),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4328,(R Z7759 u108 108),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u94 Z1538 94),Z5178,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u113 Z2533 113),(R Z6012 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3378,(R (R Z6905 u70 70) u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z751 79),Z4524,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1818,(R Z5302 u84 84),Z1818,Z1818⟩,⟨(R u63 Z2814 63),(R Z6196 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3616,(R (R Z7076 u74 74) u85 85),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3858,(R Z7257 u82 82),(R u1 Z41 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4758,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u106 Z2168 106),Z5604,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u52 Z3085 52),Z6572,(R u52 Z3085 52),(R u52 Z3085 52)⟩⟩,⟨⟨(R u15 Z315 15),Z4142,Z7568,(R u15 Z315 15)⟩,⟨Z1375,(R Z5059 u84 84),Z1375,Z1375⟩,⟨Z2378,Z5778,Z2378,Z2378⟩,⟨(R u127 Z3255 127),(R (R Z6762 u82 82) u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4384,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5224 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2550 49),(R Z6064 u70 70),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3458,(R (R Z6938 u70 70) u85 85),Z3458,Z3458⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4546,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5430,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6242,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3651,(R Z7114 u74 74),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3884,(R Z7289 u82 82),(R u1 Z104 1)⟩,⟨Z1259,(R Z4783 u84 84),Z1259,Z1259⟩,⟨Z2203,Z5657,Z2203,Z2203⟩,⟨(R u63 Z3127 63),Z6659,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4194 u84 84),(R Z7628 u118 118),(R (R Z377 u24 24) u40 40)⟩,⟨Z1405,Z5104,Z1405,Z1405⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5837,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3272 63),Z6817,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z669,Z4428,Z669,Z669⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5247 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u52 Z2652 52),(R (R Z6103 u74 74) u82 82),(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3517,(R (R Z6996 u70 70) u108 108),Z3517,Z3517⟩⟩,⟨⟨(R Z887 u22 22),Z4578,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5487,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u113 Z2947 113),Z6292,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3701,(R Z7151 u74 74),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z154,Z3990,(R Z7338 u108 108),Z154⟩,⟨Z1296,Z4834,Z1296,Z1296⟩,⟨(R (R Z2268 u12 12) u42 42),Z5716,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3175,(R Z6695 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z452 65),(R Z4230 u84 84),Z7663,(R u65 Z452 65)⟩,⟨Z1465,Z5143,Z1465,Z1465⟩,⟨(R u49 Z2510 49),Z5872,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3321,(R Z6879 u118 118),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z731 15),Z4472,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1770,(R Z5271 u84 84),Z1770,Z1770⟩,⟨(R u49 Z2705 49),(R (R Z6150 u74 74) u108 108),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3572,(R (R (R Z7051 u74 74) u82 82) u118 118),Z3572,Z3572⟩⟩,⟨⟨(R Z964 u84 84),Z4643,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5538,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R Z2991 u42 42),(R Z6430 u108 108),(R Z2991 u42 42),(R Z2991 u42 42)⟩,⟨Z3756,(R Z7187 u82 82),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3762,(R (R Z7194 u82 82) u85 85),(R u1 Z6 1)⟩,⟨Z972,Z4678,Z972,Z972⟩,⟨(R u104 Z2064 104),Z5546,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3004,Z6453,Z3004,Z3004⟩⟩,⟨⟨(R u76 Z176 76),Z4005,(R Z7360 u118 118),(R u76 Z176 76)⟩,⟨Z1304,Z4849,Z1304,Z1304⟩,⟨Z2312,Z5730,Z2312,Z2312⟩,⟨Z3194,(R (R Z6713 u70 70) u74 74),Z3194,Z3194⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),(R Z4242 u84 84),(R (R Z7680 u108 108) u118 118),(R (R Z482 u12 12) u42 42)⟩,⟨(R u94 Z1480 94),Z5149,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2521 49),Z5915,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3328,(R (R Z6889 u70 70) u74 74),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z738 15),Z4498,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1788,(R Z5276 u84 84),Z1788,Z1788⟩,⟨(R u113 Z2738 113),(R (R Z6163 u74 74) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3579,(R Z7058 u74 74),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3826,(R Z7232 u82 82),(R u65 Z28 65)⟩,⟨Z1129,Z4716,Z1129,Z1129⟩,⟨(R Z2104 u42 42),Z5580,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3049 127),(R Z6549 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z258,Z4046,(R (R Z7432 u85 85) u118 118),Z258⟩,⟨Z1350,Z4893,Z1350,Z1350⟩,⟨Z2347,Z5752,Z2347,Z2347⟩,⟨(R u63 Z3240 63),(R (R Z6743 u74 74) u108 108),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4346,(R Z7787 u108 108),(R u79 Z556 79)⟩,⟨(R u94 (R u86 Z1544 86) 94),Z5188,(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R u113 Z2539 113),(R (R Z6031 u70 70) u74 74),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3395,(R (R (R Z6912 u70 70) u82 82) u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z757 79),Z4535,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1827,(R Z5307 u84 84),Z1827,Z1827⟩,⟨(R u127 Z2837 127),(R Z6212 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3632,(R Z7098 u74 74),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R Z7266 u82 82),(R u65 Z65 65)⟩,⟨(R u88 Z1228 88),Z4767,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),Z5613,(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨Z3101,Z6598,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z334 79),Z4160,Z7588,(R u79 Z334 79)⟩,⟨Z1389,(R Z5065 u84 84),Z1389,Z1389⟩,⟨Z2384,Z5783,Z2384,Z2384⟩,⟨(R u127 Z3260 127),(R Z6774 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4404,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5231 u84 84),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u52 (R u49 Z2597 49) 52),(R Z6080 u70 70),(R u52 (R u49 Z2597 49) 52),(R u52 (R u49 Z2597 49) 52)⟩,⟨Z3467,(R Z6970 u70 70),Z3467,Z3467⟩⟩,⟨⟨Z811,Z4552,Z811,Z811⟩,⟨(R Z1893 u38 38),Z5458,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2917 49),Z6256,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3666,(R (R Z7132 u74 74) u108 108),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3918,(R (R Z7302 u85 85) u108 108),(R u65 Z118 65)⟩,⟨Z1273,Z4818,Z1273,Z1273⟩,⟨(R Z2237 u108 108),Z5667,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3139 63),Z6672,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z406,(R Z4206 u84 84),Z7646,Z406⟩,⟨Z1416,Z5111,Z1416,Z1416⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5859,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3293 127),(R Z6846 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z682,Z4448,Z682,Z682⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z5255 u84 84),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u52 Z2663 52),(R Z6119 u74 74),(R u52 Z2663 52),(R u52 Z2663 52)⟩,⟨Z3536,(R (R Z7027 u70 70) u108 108),Z3536,Z3536⟩⟩,⟨⟨Z923,Z4584,Z923,Z923⟩,⟨Z1989,Z5510,Z1989,Z1989⟩,⟨(R u113 Z2958 113),(R Z6316 u85 85),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3724,(R Z7169 u74 74),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3773,(R (R Z7201 u82 82) u85 85),(R u1 Z12 1)⟩,⟨(R u52 Z979 52),Z4688,(R u52 Z979 52),(R u52 Z979 52)⟩,⟨(R u104 (R u102 Z2069 102) 104),Z5550,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u106 Z3008 106),Z6472,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R Z190 u84 84),Z4012,(R Z7393 u118 118),(R Z190 u84 84)⟩,⟨(R Z1311 u30 30),Z4855,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2319,Z5740,Z2319,Z2319⟩,⟨(R Z3202 u30 30),(R Z6719 u70 70),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨Z512,(R Z4250 u84 84),Z7733,Z512⟩,⟨(R u94 (R u86 Z1528 86) 94),Z5154,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u113 Z2526 113),(R Z5962 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3352,(R (R Z6895 u70 70) u74 74),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z744 79),Z4510,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1800,(R Z5289 u84 84),Z1800,Z1800⟩,⟨Z2764,(R Z6172 u82 82),Z2764,Z2764⟩,⟨Z3593,(R (R Z7066 u74 74) u118 118),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3832,(R Z7237 u82 82),(R u65 Z34 65)⟩,⟨(R Z1153 u24 24),Z4724,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2110 106),Z5584,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3057 127),Z6556,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4123 u84 84),(R (R Z7448 u85 85) u108 108),(R (R Z272 u22 22) u38 38)⟩,⟨Z1361,Z4897,Z1361,Z1361⟩,⟨Z2358,Z5765,Z2358,Z2358⟩,⟨(R u127 Z3248 127),(R (R Z6749 u82 82) u85 85),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z4358,(R (R Z7810 u108 108) u118 118),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5192,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u52 (R u49 Z2543 49) 52),(R Z6040 u70 70),(R u52 (R u49 Z2543 49) 52),(R u52 (R u49 Z2543 49) 52)⟩,⟨Z3415,(R Z6919 u70 70),Z3415,Z3415⟩⟩,⟨⟨(R u15 Z762 15),Z4539,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u52 Z1834 52),(R Z5311 u84 84),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u127 Z2849 127),(R Z6220 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3639,(R Z7103 u74 74),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3876,(R Z7271 u82 82),(R u1 Z90 1)⟩,⟨Z1239,(R Z4773 u84 84),Z1239,Z1239⟩,⟨Z2189,Z5630,Z2189,Z2189⟩,⟨(R Z3120 u108 108),(R Z6612 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z344 79),Z4174,Z7596,(R u79 Z344 79)⟩,⟨Z1394,(R Z5070 u84 84),Z1394,Z1394⟩,⟨(R u102 Z2389 102),Z5787,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3265 63),(R Z6783 u85 85),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4410,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z5235 u84 84),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u49 Z2610 49),(R (R Z6084 u70 70) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3493,(R Z6976 u70 70),Z3493,Z3493⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4568,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1899 102),Z5463,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2927 49),Z6272,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3682,(R (R Z7140 u74 74) u108 108),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3943,(R Z7327 u108 108),(R u65 Z129 65)⟩,⟨Z1285,Z4823,Z1285,Z1285⟩,⟨Z2247,Z5671,Z2247,Z2247⟩,⟨(R u127 Z3153 127),(R (R Z6681 u108 108) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4212 u84 84),Z7651,(R u1 Z415 1)⟩,⟨(R u76 Z1430 76),Z5116,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2478 u40 40),Z5864,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3298 127),Z6855,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z695 u30 30),Z4456,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5262 u84 84),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u52 Z2667 52),(R Z6132 u74 74),(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3542,(R (R Z7041 u74 74) u82 82),Z3542,Z3542⟩⟩,⟨⟨Z937,Z4626,Z937,Z937⟩,⟨(R Z2001 u40 40),Z5528,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2972,(R Z6335 u85 85),Z2972,Z2972⟩,⟨Z3730,(R Z7176 u82 82),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3800,(R Z7221 u82 82),(R u65 Z20 65)⟩,⟨(R u52 Z990 52),Z4696,(R u52 Z990 52),(R u52 Z990 52)⟩,⟨(R u104 Z2073 104),Z5565,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u63 Z3019 63),Z6492,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z201 1),Z4030,(R Z7415 u85 85),(R u1 Z201 1)⟩,⟨(R u94 Z1321 94),Z4862,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2330,Z5744,Z2330,Z2330⟩,⟨(R u94 Z3216 94),(R Z6730 u70 70),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u15 Z531 15),Z4318,(R Z7743 u108 108),(R u15 Z531 15)⟩,⟨(R u94 (R u86 Z1535 86) 94),Z5167,(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u113 Z2530 113),Z5996,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3373,(R (R Z6900 u70 70) u74 74),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z748 79),Z4521,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1814,(R Z5299 u84 84),Z1814,Z1814⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6185 u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3613,(R (R Z7072 u74 74) u85 85),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3848,(R Z7253 u82 82),(R u1 Z38 1)⟩,⟨(R u88 Z1165 88),(R Z4751 u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u106 Z2116 106),Z5598,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3071,Z6566,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z305 15),Z4136,(R Z7467 u85 85),(R u15 Z305 15)⟩,⟨Z1369,Z4901,Z1369,Z1369⟩,⟨(R (R Z2373 u38 38) u42 42),Z5775,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3252 127),(R Z6755 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u108 108),Z4377,(R (R u76 (R Z617 u74 74) 76) u108 108),(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5218 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2547 49),(R Z6054 u70 70),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3452,(R Z6931 u70 70),Z3452,Z3452⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4543,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1848,Z5423,Z1848,Z1848⟩,⟨Z2859,(R Z6231 u82 82),Z2859,Z2859⟩,⟨Z3645,(R Z7109 u74 74),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3881,(R (R (R Z7285 u82 82) u108 108) u118 118),(R u1 Z101 1)⟩,⟨Z1247,(R Z4780 u84 84),Z1247,Z1247⟩,⟨Z2197,Z5649,Z2197,Z2197⟩,⟨Z3124,Z6627,Z3124,Z3124⟩⟩,⟨⟨Z354,Z4182,Z7611,Z354⟩,⟨Z1399,Z5092,Z1399,Z1399⟩,⟨Z2401,Z5828,Z2401,Z2401⟩,⟨(R u63 Z3269 63),(R Z6792 u85 85),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4420,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5244 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2635 113),(R Z6098 u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3505,(R Z6981 u70 70),Z3505,Z3505⟩⟩,⟨⟨Z879,Z4575,Z879,Z879⟩,⟨(R u102 Z1906 102),Z5471,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2940 113),(R Z6288 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3688,(R Z7146 u74 74),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z147,Z3980,Z7333,Z147⟩,⟨Z1290,Z4828,Z1290,Z1290⟩,⟨(R Z2263 u42 42),Z5713,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u127 Z3164 127),(R Z6686 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4216 u84 84),(R Z7658 u118 118),(R u65 Z447 65)⟩,⟨(R Z1442 u84 84),Z5138,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u104 Z2500 104),Z5869,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3318,(R Z6874 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z726 15),Z4466,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5266 u84 84),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u52 Z2671 52),(R Z6140 u74 74),(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3560,(R (R Z7047 u74 74) u82 82),Z3560,Z3560⟩⟩,⟨⟨Z943,Z4638,Z943,Z943⟩,⟨(R u104 Z2007 104),Z5534,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z2988 u42 42),Z6416,(R Z2988 u42 42),(R Z2988 u42 42)⟩,⟨Z3742,(R (R Z7183 u82 82) u108 108),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3814,(R Z7226 u82 82),(R u65 Z24 65)⟩,⟨(R Z1045 u22 22),Z4708,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2083,Z5576,Z2083,Z2083⟩,⟨(R u63 Z3031 63),Z6540,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4038,(R Z7425 u85 85),(R u65 Z233 65)⟩,⟨Z1343,Z4866,Z1343,Z1343⟩,⟨Z2342,Z5748,Z2342,Z2342⟩,⟨(R u63 Z3232 63),(R Z6735 u74 74),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4330,(R (R Z7761 u108 108) u118 118),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u94 Z1539 94),Z5181,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u113 Z2534 113),Z6016,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3380,(R (R Z6907 u70 70) u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z752 79),Z4530,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1820,(R Z5303 u84 84),Z1820,Z1820⟩,⟨(R u63 Z2815 63),(R Z6198 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3617,(R (R (R Z7077 u74 74) u85 85) u108 108),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3860,(R (R Z7260 u82 82) u108 108),(R u1 Z42 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4763,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u106 Z2170 106),Z5605,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u52 Z3086 52),Z6580,(R u52 Z3086 52),(R u52 Z3086 52)⟩⟩,⟨⟨(R u15 Z317 15),Z4146,Z7569,(R u15 Z317 15)⟩,⟨Z1376,(R Z5060 u84 84),Z1376,Z1376⟩,⟨(R u106 (R u102 Z2379 102) 106),Z5779,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u127 Z3256 127),(R Z6763 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4390,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1606,(R Z5225 u84 84),Z1606,Z1606⟩,⟨(R u49 Z2551 49),(R Z6068 u70 70),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3460,(R Z6959 u70 70),Z3460,Z3460⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4547,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1871,Z5433,Z1871,Z1871⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6243,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3654,(R (R Z7116 u74 74) u118 118),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z113,Z3885,(R (R Z7292 u82 82) u118 118),Z113⟩,⟨Z1260,Z4799,Z1260,Z1260⟩,⟨Z2204,Z5658,Z2204,Z2204⟩,⟨(R u63 Z3128 63),Z6660,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4197 u84 84),Z7629,(R (R Z378 u24 24) u40 40)⟩,⟨Z1407,Z5105,Z1407,Z1407⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5854,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3273 63),(R Z6824 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z671,Z4430,Z671,Z671⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5248 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u52 Z2654 52),(R (R Z6104 u74 74) u82 82),(R u52 Z2654 52),(R u52 Z2654 52)⟩,⟨Z3521,(R (R Z6999 u70 70) u118 118),Z3521,Z3521⟩⟩,⟨⟨Z888,Z4579,Z888,Z888⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5495,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u113 Z2952 113),(R Z6301 u85 85),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3703,(R (R Z7163 u74 74) u108 108),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z160,Z3994,Z7339,Z160⟩,⟨Z1297,Z4836,Z1297,Z1297⟩,⟨Z2295,Z5726,Z2295,Z2295⟩,⟨Z3177,(R Z6696 u118 118),Z3177,Z3177⟩⟩,⟨⟨(R Z455 u74 74),(R Z4232 u84 84),(R Z7665 u118 118),(R Z455 u74 74)⟩,⟨(R Z1469 u30 30),Z5144,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2511 49),(R Z5882 u74 74),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3324,(R Z6883 u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z732 15),Z4476,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1782,(R Z5272 u84 84),Z1782,Z1782⟩,⟨(R u49 Z2706 49),(R (R Z6151 u74 74) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3574,(R (R Z7052 u74 74) u82 82),Z3574,Z3574⟩⟩,⟨⟨(R Z965 u84 84),Z4646,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5539,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u106 Z2994 106),(R Z6432 u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩,⟨Z3758,(R (R Z7189 u82 82) u85 85),Z3758,Z3758⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32913 ok32913)
