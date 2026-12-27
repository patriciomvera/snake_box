import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s29121 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277107) (lf 8560199085085080240196) (lf 57349)) (node (lf 1237135) (lf 864776895462899740) (lf 1237135) (lf 1237135)) (node (lf 98531217785703672605851654) (lf 860278797419986952) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274567) (lf 1098993770618060882) (lf 7047274567) (lf 7047274567))) (node (node (lf 13490135177) (lf 3260771) (lf 13490135177) (lf 13490135177)) (node (lf 1908921) (lf 981880382318870574) (lf 1908921) (lf 1908921)) (node (lf 12322920488879339913230) (lf 1044912086343999500) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7852679251) (lf 6051198665889813790732) (lf 7852679251) (lf 7852679251))) (node (node (lf 10805715085) (lf 9150449830861283524624) (lf 10805715085) (lf 10805715085)) (node (lf 16443220117) (lf 1008911876090331200) (lf 16443220117) (lf 16443220117)) (node (lf 9076798001593970114710) (lf 860280998456541222) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615707) (lf 9002812830075578630164) (lf 8389615707) (lf 8389615707))) (node (node (lf 828750302635262088) (lf 8265006119719660945432) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1548349) (lf 138546787287116) (lf 1548349) (lf 1548349)) (node (lf 105181121531399715726983244) (lf 1004423675531460664) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 8657838145) (lf 6789203553321033809962) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1089541) (lf 3547567) (lf 1089541) (lf 1089541)) (node (lf 10805813393) (lf 85767544733724) (lf 10805813393) (lf 10805813393)) (node (lf 57729259987013) (lf 909801897895477256) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751488355205487820872) (lf 7231754255613330292744) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 13624369291) (lf 3277173) (lf 13624369291) (lf 13624369291)) (node (lf 4093943821) (lf 8265042165009354391606) (lf 4093943821) (lf 4093943821)) (node (lf 15034024080) (lf 1004403881905946644) (lf 15034024080) (lf 15034024080)) (node (lf 112434676557187077582389332) (lf 6936723446222775697420) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12013756563) (lf 79172354080784) (lf 12013756563) (lf 12013756563)) (node (lf 135801968418967) (lf 9150548936441364922432) (lf 135801968418967) (lf 135801968418967)) (node (lf 8120868889) (lf 1044940128051331110) (lf 8120868889) (lf 8120868889)) (node (lf 14020102025499227619420) (lf 9002893894868871446548) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1286173) (lf 981868287690899480) (lf 1286173) (lf 1286173)) (node (lf 139100906021021) (lf 113257214541902) (lf 139100906021021) (lf 139100906021021)) (node (lf 778327) (lf 990896933999181884) (lf 778327) (lf 778327)) (node (lf 3178761) (lf 8560172049193664806954) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221601413) (lf 3342667) (lf 13221601413) (lf 13221601413)) (node (lf 1400995) (lf 1116978477548601372) (lf 1400995) (lf 1400995)) (node (lf 128106595131529) (lf 860277698176778252) (lf 128106595131529) (lf 128106595131529)) (node (lf 1958123) (lf 6936723444023752441864) (lf 1958123) (lf 1958123))) (node (node (lf 85771571798154) (lf 3506559) (lf 85771571798154) (lf 85771571798154)) (node (lf 12886327440) (lf 7379562422871689527354) (lf 12886327440) (lf 12886327440)) (node (lf 6241820755) (lf 1044916484390510612) (lf 6241820755) (lf 6241820755)) (node (lf 16712130803) (lf 8117396131735627300876) (lf 16712130803) (lf 16712130803))) (node (node (lf 10268876933) (lf 702645112269930520) (lf 10268876933) (lf 10268876933)) (node (lf 16711622839) (lf 7896134315027861192776) (lf 16711622839) (lf 16711622839)) (node (lf 138003542139091) (lf 990885382885965866) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445872513900345000124) (lf 6936804524210208047140) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 103914386186389) (lf 8043744270026546003992) (lf 103914386186389) (lf 103914386186389)) (node (lf 11806208975238779568160) (lf 1135026961187029076) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 942187) (lf 990899676537126980) (lf 942187) (lf 942187)) (node (lf 3178773) (lf 7231970454783723536440) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355901063) (lf 3342681) (lf 13355901063) (lf 13355901063)) (node (lf 8486322024707295297670) (lf 7379535394676855488558) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053962173398212802) (lf 882810539720867852) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584211023) (lf 7453331357280361742344) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892706439) (lf 684626313834856464) (lf 13892706439) (lf 13892706439)) (node (lf 12416606357) (lf 9298140900131284402234) (lf 12416606357) (lf 12416606357)) (node (lf 64327672045637) (lf 891817740586237988) (lf 64327672045637) (lf 64327672045637)) (node (lf 70926621024313) (lf 8560199054298754662412) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 13745439023113) (lf 8264961083723387158552) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622809) (lf 1008916275210747976) (lf 16711622809) (lf 16711622809)) (node (lf 51133398294605) (lf 1004423675128807474) (lf 51133398294605) (lf 51133398294605)) (node (lf 2056383) (lf 9002893903664964468772) (lf 2056383) (lf 2056383))) (node (node (lf 270351) (lf 783712102706954268) (lf 270351) (lf 270351)) (node (lf 1613893) (lf 1135030259722092640) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 1044957722384859206) (lf 7047258181) (lf 7047258181)) (node (lf 3195173) (lf 9003002001051137835064) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 155659) (lf 3277113) (lf 8560280149878373056580) (lf 155659)) (node (lf 8191210140627507527822) (lf 9150449837458353291292) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 113812943986823) (lf 860285394489851912) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040927463) (lf 1044956066809110620) (lf 16040927463) (lf 16040927463))) (node (node (lf 5033271307) (lf 3309929) (lf 5033271307) (lf 5033271307)) (node (lf 1400875) (lf 1135002771931168814) (lf 1400875) (lf 1400875)) (node (lf 16040714439) (lf 1099000914021089292) (lf 16040714439) (lf 16040714439)) (node (lf 16577896691) (lf 6125057699778824273932) (lf 16577896691) (lf 16577896691))) (node (node (lf 1319057) (lf 7896107262643771342864) (lf 1319057) (lf 1319057)) (node (lf 1098981675520901268) (lf 927847081992372288) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 5839167513) (lf 1004403883113906214) (lf 5839167513) (lf 5839167513)) (node (lf 16980599027) (lf 8117396136133673811988) (lf 16980599027) (lf 16980599027))) (node (node (lf 6107144219) (lf 900803493458673688) (lf 6107144219) (lf 6107144219)) (node (lf 4094124061) (lf 1117010363385823308) (lf 4094124061) (lf 4094124061)) (node (lf 123709890977949) (lf 1098979471933562936) (lf 123709890977949) (lf 123709890977949)) (node (lf 17249018081) (lf 7305739408983605051434) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630585349) (lf 3260741) (lf 4630585349) (lf 4630585349)) (node (lf 12953329817) (lf 85769423781916) (lf 12953329817) (lf 12953329817)) (node (lf 57729259986953) (lf 990896930509520904) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835915977) (lf 8117197971152999383048) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 42332338626571) (lf 3449251) (lf 42332338626571) (lf 42332338626571)) (node (lf 11142112669538808283150) (lf 927841584031563830) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 63228026216531) (lf 882786897200971796) (lf 63228026216531) (lf 63228026216531)) (node (lf 13724936101522781798484) (lf 7231889365801174908940) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 46731190542357) (lf 8265123208911926280208) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651925142) (lf 9298167925027583557696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120770585) (lf 860285396771553322) (lf 8120770585) (lf 8120770585)) (node (lf 14020102025498824769596) (lf 9002956945263654748180) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 33537319477269) (lf 1134990677303197720) (lf 33537319477269) (lf 33537319477269)) (node (lf 16980091037) (lf 963883577471844430) (lf 16980091037) (lf 16980091037)) (node (lf 1827031) (lf 1098981670956818492) (lf 1827031) (lf 1827031)) (node (lf 3326217) (lf 7453313365971596410930) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1105927) (lf 3359055) (lf 1105927) (lf 1105927)) (node (lf 1351813) (lf 8265123215508996046876) (lf 1351813) (lf 1351813)) (node (lf 50033081294923) (lf 747674510333100044) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943819) (lf 7305676339897124077576) (lf 16040943819) (lf 16040943819))) (node (node (lf 1140973579) (lf 900809546141335580) (lf 1140973579) (lf 1140973579)) (node (lf 11289668611578869858322) (lf 864793390553235514) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 51132995625029) (lf 860278799299035172) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880279) (lf 7453331359479384997900) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838675991) (lf 6862972505321892069400) (lf 5838675991) (lf 5838675991)) (node (lf 12416639129) (lf 981894675970031688) (lf 12416639129) (lf 12416639129)) (node (lf 120410684874907) (lf 1098983323848310826) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007727) (lf 8117396144929766834212) (lf 1007727) (lf 1007727))) (node (node (lf 103914386137229) (lf 9298122867041077215256) (lf 103914386137229) (lf 103914386137229)) (node (lf 11806492703664705568800) (lf 136347495825492) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990885) (lf 1044957722250641476) (lf 1990885) (lf 1990885)) (node (lf 3375389) (lf 7305793459875714990136) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9739988966106397196292) (lf 3490139) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637733541) (lf 864786791604420654) (lf 15637733541) (lf 15637733541)) (node (lf 8634058124478159274122) (lf 891789698409218060) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943823) (lf 9002857859474782650376) (lf 16040943823) (lf 16040943823))) (node (node (lf 9346855575561) (lf 702640711807500304) (lf 9346855575561) (lf 9346855575561)) (node (lf 16443220147) (lf 7600959383852160712768) (lf 16443220147) (lf 16443220147)) (node (lf 1761367) (lf 909817291058266148) (lf 1761367) (lf 1761367)) (node (lf 136905775456441) (lf 9003001976861882023948) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3825410069) (lf 837753098675372056) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124558541550665770) (lf 9298276015816687157320) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 51133398229021) (lf 1099000916571226162) (lf 51133398229021) (lf 51133398229021)) (node (lf 1958111) (lf 9002956954059747770404) (lf 1958111) (lf 1958111))) (node (node (lf 516111) (lf 7379517370382741323804) (lf 516111) (lf 516111)) (node (lf 97926681115941660810297348) (lf 122609640030271) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 1004418179181199434) (lf 6778560549) (lf 6778560549)) (node (lf 3162407) (lf 7748515319844572790844) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 8560280153176907939914) (lf 1204357)) (node (lf 6509830173) (lf 900805693018800156) (lf 6509830173) (lf 6509830173)) (node (lf 118211393151111) (lf 846751503112175624) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040911047) (lf 1099005865245966440) (lf 16040911047) (lf 16040911047))) (node (node (lf 80396297311661228071944203) (lf 3408241) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 837765199679471754) (lf 7379562420672666271798) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 15101190345) (lf 860278798225293332) (lf 15101190345) (lf 15101190345)) (node (lf 16577880275) (lf 7231862344203410636812) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570207763) (lf 927820693310636048) (lf 5570207763) (lf 5570207763)) (node (lf 1499191) (lf 963875879145603136) (lf 1499191) (lf 1499191)) (node (lf 8120885321) (lf 882796792805621798) (lf 8120885321) (lf 8120885321)) (node (lf 16846315739) (lf 7305757411287486660628) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550643867) (lf 8043681219631762702360) (lf 12550643867) (lf 12550643867)) (node (lf 8389140541) (lf 123152819290188) (lf 8389140541) (lf 8389140541)) (node (lf 123160135155868) (lf 1004410481660166204) (lf 123160135155868) (lf 123160135155868)) (node (lf 3187075) (lf 8560118005998136262698) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483200005) (lf 3211591) (lf 2483200005) (lf 2483200005)) (node (lf 15101075617) (lf 7896134290838605381660) (lf 15101075617) (lf 15101075617)) (node (lf 7047028745) (lf 1044909887320743944) (lf 7047028745) (lf 7047028745)) (node (lf 16712016101) (lf 6936642379230459625480) (lf 16712016101) (lf 16712016101))) (node (node (lf 42333143965709) (lf 3391869) (lf 42333143965709) (lf 42333143965709)) (node (lf 11745452175) (lf 963870381587464246) (lf 11745452175) (lf 11745452175)) (node (lf 102158438020455122562727954) (lf 1004411578487455764) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980549875) (lf 8560054939110678544396) (lf 16980549875) (lf 16980549875))) (node (node (lf 10182981044251920580612) (lf 7084252369413516525592) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 35737953558553) (lf 109956800544840) (lf 35737953558553) (lf 35737953558553)) (node (lf 12691900407449786056728) (lf 882810541734133802) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 16980598973) (lf 6936723459416915230756) (lf 16980598973) (lf 16980598973))) (node (node (lf 51131384569877) (lf 9150512885654113337368) (lf 51131384569877) (lf 51131384569877)) (node (lf 516155) (lf 981902372551442516) (lf 516155) (lf 516155)) (node (lf 17248821469) (lf 1004411581708681284) (lf 17248821469) (lf 17248821469)) (node (lf 3260685) (lf 7231970451485188653106) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4765048839) (lf 3162451) (lf 4765048839) (lf 4765048839)) (node (lf 56628540203047) (lf 9298167905236374257692) (lf 56628540203047) (lf 56628540203047)) (node (lf 58829174300683) (lf 860285394758287372) (lf 58829174300683) (lf 58829174300683)) (node (lf 16913350884) (lf 9002812823478508863496) (lf 16913350884) (lf 16913350884))) (node (node (lf 5301723147) (lf 1008916278633300040) (lf 5301723147) (lf 5301723147)) (node (lf 12550856883) (lf 900822187572265018) (lf 12550856883) (lf 12550856883)) (node (lf 46734814781461) (lf 860285396368900132) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577650871) (lf 9002857861673805905932) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282175639) (lf 8264925054926368129048) (lf 12282175639) (lf 12282175639)) (node (lf 12953526425) (lf 1135017065582329928) (lf 12953526425) (lf 12953526425)) (node (lf 9224371956933029675162) (lf 1004403883919212594) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105595) (lf 8117414159328276348964) (lf 2105595) (lf 2105595))) (node (node (lf 6936696433977169445004) (lf 1008889886931681304) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 565315) (lf 981902374027870294) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 909835982755938374) (lf 1990887) (lf 1990887)) (node (lf 3522845) (lf 8560172056890246201400) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9740205143287027277830) (lf 3277149) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12416508041) (lf 900815588086579246) (lf 12416508041) (lf 12416508041)) (node (lf 51132458639373) (lf 1004413776973873164) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040714415) (lf 8117450172732132589576) (lf 16040714415) (lf 16040714415))) (node (node (lf 1224988445433233416) (lf 783705505637187600) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12685090981) (lf 8265042170506912530496) (lf 12685090981) (lf 12685090981)) (node (lf 135804116164807) (lf 990896932388569124) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956185273) (lf 9002749779680795328532) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 84122774184073) (lf 9150422813661565763608) (lf 84122774184073) (lf 84122774184073)) (node (lf 103916399583387) (lf 1008919572671742028) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555767837) (lf 882810542673657912) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658067569) (lf 6789203551122010554406) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319063) (lf 7379535384781250838556) (lf 1319063) (lf 1319063)) (node (lf 1026930679425286276) (lf 630578720997998600) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2007269) (lf 1044946171204460618) (lf 2007269) (lf 2007269)) (node (lf 3457325) (lf 8560181066288524214332) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597575) (lf 3408193) (lf 1597575) (lf 1597575)) (node (lf 4362346513) (lf 900805694897848348) (lf 4362346513) (lf 4362346513)) (node (lf 8486466154191170060422) (lf 1004410478170505224) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15503777959) (lf 6051162634893771505672) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624254603) (lf 3506545) (lf 13624254603) (lf 13624254603)) (node (lf 8633913991695749628042) (lf 8265006136212335362102) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15034073288) (lf 1004396185324437524) (lf 15034073288) (lf 15034073288)) (node (lf 16309182643) (lf 8560027917512914272268) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013707411) (lf 8043708236831480463376) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 1116998268757901376) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120967253) (lf 945860936248999974) (lf 8120967253) (lf 8120967253)) (node (lf 16846119099) (lf 8560136008302017871892) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550627467) (lf 9298059816646293913624) (lf 12550627467) (lf 12550627467)) (node (lf 106115557187741) (lf 138546787516492) (lf 106115557187741) (lf 106115557187741)) (node (lf 138553499295900) (lf 909832140706365500) (lf 138553499295900) (lf 138553499295900)) (node (lf 3260675) (lf 8560136020396645777450) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10000343173) (lf 3162443) (lf 10000343173) (lf 10000343173)) (node (lf 352291) (lf 963856087936303132) (lf 352291) (lf 352291)) (node (lf 13490512009) (lf 1099000913752653832) (lf 13490512009) (lf 13490512009)) (node (lf 7449960523) (lf 6936714436824497684488) (lf 7449960523) (lf 7449960523))) (node (node (lf 86321394720907) (lf 3539325) (lf 86321394720907) (lf 86321394720907)) (node (lf 8781505959233624260750) (lf 1135007169977679926) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 981902380672499858) (lf 1004418175557320724) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980549861) (lf 6936804511016068513804) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268876947) (lf 702645110390882328) (lf 10268876947) (lf 10268876947)) (node (lf 1405189058262908952) (lf 109958679593032) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 51133398212635) (lf 909832139498405930) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980549853) (lf 8117333094534983532580) (lf 16980549853) (lf 16980549853))) (node (node (lf 85837127663781805736280084) (lf 1008889885857841176) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564859) (lf 1135024762163740756) (lf 1564859) (lf 1564859)) (node (lf 942181) (lf 945863686705791044) (lf 942181) (lf 942181)) (node (lf 3440913) (lf 9002902918560800620594) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13355786375) (lf 3342675) (lf 13355786375) (lf 13355786375)) (node (lf 12282355879) (lf 7084369475098456277038) (lf 12282355879) (lf 12282355879)) (node (lf 99740291233317385788735498) (lf 828739303625916428) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16913350884) (lf 8117396129536604045320) (lf 16913350884) (lf 16913350884))) (node (node (lf 9731956871) (lf 5756068777307456864272) (lf 9731956871) (lf 9731956871)) (node (lf 16308986035) (lf 1008908577555447866) (lf 16308986035) (lf 16308986035)) (node (lf 6241820693) (lf 1004406082002976804) (lf 6241820693) (lf 6241820693)) (node (lf 8121131113) (lf 8560172032700990390284) (lf 8121131113) (lf 8121131113))) (node (node (lf 12282159239) (lf 7379517368183718068248) (lf 12282159239) (lf 12282159239)) (node (lf 16711622809) (lf 9150548940839411433544) (lf 16711622809) (lf 16711622809)) (node (lf 53332555817045) (lf 1004410480989077554) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105535) (lf 7453367401470543560740) (lf 2105535) (lf 2105535))) (node (node (lf 8117414155484147122316) (lf 1134990677303492632) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1614019) (lf 9298167937122211463254) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 990900782491205702) (lf 1925283) (lf 1925283)) (node (lf 3473695) (lf 8117477220718175928376) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10268778629) (lf 3490145) (lf 10268778629) (lf 10268778629)) (node (lf 1908901) (lf 1008901980485681198) (lf 1908901) (lf 1908901)) (node (lf 1495245658989821964) (lf 990896930777956364) (lf 1495245658989821964) (lf 1495245658989821964)) (node (lf 1657395039200723048) (lf 8117477194329896861704) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9731956877) (lf 9150404794865009737744) (lf 9731956877) (lf 9731956877)) (node (lf 16443187365) (lf 927847081589702720) (lf 16443187365) (lf 16443187365)) (node (lf 1108007568553951430) (lf 1044957720103157796) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1121531563521933496) (lf 9002758786880050085908) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 720660063086346376) (lf 7600923333064909127704) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 9224227824150620029098) (lf 119852807913548) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718556749) (lf 1004411580903374904) (lf 68725718556749) (lf 68725718556749)) (node (lf 8658034785) (lf 7231970444888118886438) (lf 8658034785) (lf 8658034785))) (node (node (lf 1269911) (lf 837755300114546716) (lf 1269911) (lf 1269911)) (node (lf 47834058006599) (lf 1004384089891045384) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443547813) (lf 1099000918181838922) (lf 16443547813) (lf 16443547813)) (node (lf 3440943) (lf 8560280145480326545468) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 155653) (lf 3309875) (lf 8117513256112264724548) (lf 155653)) (node (lf 1564823) (lf 864776895999770652) (lf 1564823) (lf 1564823)) (node (lf 98531217821732469624815622) (lf 1004393985495842824) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 1098993765584724050) (lf 7047274535) (lf 7047274535))) (node (node (lf 7379382255801213173892) (lf 3178857) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1908873) (lf 1008901980485746734) (lf 1908873) (lf 1908873)) (node (lf 13893198023) (lf 1044957718492545036) (lf 13893198023) (lf 13893198023)) (node (lf 7852679219) (lf 6789068428839538032652) (lf 7852679219) (lf 7852679219))) (node (node (lf 10805715085) (lf 900799095412162576) (lf 10805715085) (lf 10805715085)) (node (lf 16443023509) (lf 105560633081920) (lf 16443023509) (lf 16443023509)) (node (lf 6510272597) (lf 860285396503117862) (lf 6510272597) (lf 6510272597)) (node (lf 8389615675) (lf 6936804515414115024916) (lf 8389615675) (lf 8389615675))) (node (node (lf 1269787) (lf 864774698855563288) (lf 1269787) (lf 1269787)) (node (lf 4362575931) (lf 981902372551442508) (lf 4362575931) (lf 4362575931)) (node (lf 105180088500219139439820828) (lf 1044940129259290680) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 17249050873) (lf 9002812842170206535722) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 872488965) (lf 3178821) (lf 872488965) (lf 872488965)) (node (lf 12953329821) (lf 963856087936237596) (lf 12953329821) (lf 12953329821)) (node (lf 40136939708425) (lf 1004413776705437704) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196226605860044900) (lf 7305541231908302716936) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 13624500363) (lf 3309941) (lf 13624500363) (lf 13624500363)) (node (lf 164930771042316) (lf 900819988549009462) (lf 164930771042316) (lf 164930771042316)) (node (lf 1728595) (lf 860290892853379092) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250681444) (lf 7231871351402665394188) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14161240211) (lf 1116971880478834704) (lf 14161240211) (lf 14161240211)) (node (lf 135801968320663) (lf 9150566950839874437184) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120967241) (lf 1044957720237375526) (lf 8120967241) (lf 8120967241)) (node (lf 114852675792889672658288700) (lf 9002902902068126203924) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15944730714125) (lf 1008889885857775640) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559197) (lf 1117005965339295822) (lf 12953559197) (lf 12953559197)) (node (lf 778319) (lf 1004423675799896124) (lf 778319) (lf 778319)) (node (lf 3211529) (lf 8560181056392919564330) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221666949) (lf 3391821) (lf 13221666949) (lf 13221666949)) (node (lf 1466531) (lf 1134992876326518812) (lf 1466531) (lf 1466531)) (node (lf 15638012041) (lf 738667311078342668) (lf 15638012041) (lf 15638012041)) (node (lf 2056427) (lf 6789167505832317108232) (lf 2056427) (lf 2056427))) (node (node (lf 85771370446980) (lf 3539327) (lf 85771370446980) (lf 85771370446980)) (node (lf 1466419) (lf 864793388137316410) (lf 1466419) (lf 1466419)) (node (lf 5704933445) (lf 1044957719029415956) (lf 5704933445) (lf 5704933445)) (node (lf 16712130791) (lf 8560117989505461846028) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537312389) (lf 9150287705672744402968) (lf 10537312389) (lf 10537312389)) (node (lf 12953526455) (lf 8043708267617806041160) (lf 12953526455) (lf 12953526455)) (node (lf 121510733439131) (lf 1004423674591936554) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056891) (lf 7231952429390097743908) (lf 1056891) (lf 1056891))) (node (node (lf 121506572230805) (lf 8265105198911463276568) (lf 121506572230805) (lf 121506572230805)) (node (lf 11806492703664705601592) (lf 123152819290196) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 106994141370981130044981282) (lf 1004423676336767044) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277077) (lf 8117414170323392626744) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13356032135) (lf 3359067) (lf 13356032135) (lf 13356032135)) (node (lf 1368229) (lf 837765193840148526) (lf 1368229) (lf 1368229)) (node (lf 981897982089117834) (lf 882782499154460684) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584210991) (lf 7748479262460251439112) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892968591) (lf 7895891089861657165840) (lf 13892968591) (lf 13892968591)) (node (lf 16443187379) (lf 1008908578629353530) (lf 16443187379) (lf 16443187379)) (node (lf 51132995510293) (lf 891802892548751396) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121032761) (lf 9002920912068589207564) (lf 8121032761) (lf 8121032761))) (node (node (lf 18143619751945) (lf 819738702581776408) (lf 18143619751945) (lf 18143619751945)) (node (lf 1531963) (lf 9150593976835685220424) (lf 1531963) (lf 1531963)) (node (lf 68725718605909) (lf 1044940128856637490) (lf 68725718605909) (lf 68725718605909)) (node (lf 2023663) (lf 8560181053094384680996) (lf 2023663) (lf 2023663))) (node (node (lf 778273) (lf 8264925057125391384604) (lf 778273) (lf 778273)) (node (lf 97926681115943860034904130) (lf 122606687084582) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047258149) (lf 1098987173548294214) (lf 7047258149) (lf 7047258149)) (node (lf 3260709) (lf 9003056044246666379320) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 9003002007648207601732) (lf 77978150488493595035746308)) (node (lf 2214830105) (lf 9298023790048298139676) (lf 2214830105) (lf 2214830105)) (node (lf 127008023060679) (lf 1004400582565707784) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577798375) (lf 1044957723861254236) (lf 16577798375) (lf 16577798375))) (node (node (lf 2885804043) (lf 3539307) (lf 2885804043) (lf 2885804043)) (node (lf 3959808043) (lf 1008901981559586862) (lf 3959808043) (lf 3959808043)) (node (lf 13893165199) (lf 860277698713649172) (lf 13893165199) (lf 13893165199)) (node (lf 16846332147) (lf 6567779557548658819084) (lf 16846332147) (lf 16846332147))) (node (node (lf 1204243) (lf 8043681215233716191248) (lf 1204243) (lf 1204243)) (node (lf 1098979476094877844) (lf 7896134310629814681664) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 6510272585) (lf 860290894061338662) (lf 6510272585) (lf 6510272585)) (node (lf 16980599019) (lf 8560117993903508357140) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107389979) (lf 7600959361861928157208) (lf 6107389979) (lf 6107389979)) (node (lf 8389107771) (lf 1135024762163740748) (lf 8389107771) (lf 8389107771)) (node (lf 139103053766813) (lf 1099000916973879352) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249018049) (lf 7453313361573549899818) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1409392645) (lf 3293509) (lf 1409392645) (lf 1409392645)) (node (lf 15100813465) (lf 1116978477548535836) (lf 15100813465) (lf 15100813465)) (node (lf 7047028805) (lf 990866691188293640) (lf 7047028805) (lf 7047028805)) (node (lf 16712016103) (lf 8559919828922833928200) (lf 16712016103) (lf 16712016103))) (node (node (lf 1946263563) (lf 3187075) (lf 1946263563) (lf 1946263563)) (node (lf 11142328850567594852366) (lf 100061195894838) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 50033618214931) (lf 1004410478975811604) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724936103172250566740) (lf 7453250294686092181516) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10182728842672787832836) (lf 9150593946049359642640) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076653869361651826838) (lf 1116998268758130752) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691900407449786155080) (lf 828755794152849450) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 16980599029) (lf 9003001981259928535060) (lf 16980599029) (lf 16980599029))) (node (node (lf 51129505521677) (lf 927825091759816728) (lf 51129505521677) (lf 51129505521677)) (node (lf 1135012671898730652) (lf 9150548944137946316878) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1827023) (lf 1099000917242314812) (lf 1827023) (lf 1827023)) (node (lf 3457291) (lf 8117396152626348228658) (lf 3457291) (lf 3457291)))) (node (node (node (lf 2617319431) (lf 3408207) (lf 2617319431) (lf 2617319431)) (node (lf 1876133) (lf 9298140883638609985564) (lf 1876133) (lf 1876133)) (node (lf 43435877294091) (lf 1004393985764278284) (lf 43435877294091) (lf 43435877294091)) (node (lf 16040943787) (lf 8560054936911655288840) (lf 16040943787) (lf 16040943787))) (node (node (lf 3154255887) (lf 89620667269148) (lf 3154255887) (lf 3154255887)) (node (lf 11289920815357227327522) (lf 9150449853951027707962) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 64327672045651) (lf 1004393987374891044) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880247) (lf 7748479264659274694668) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838921751) (lf 7084333434206809341976) (lf 5838921751) (lf 5838921751)) (node (lf 16711622839) (lf 1008916274136907848) (lf 16711622839) (lf 16711622839)) (node (lf 138003407855771) (lf 1098971775352168490) (lf 138003407855771) (lf 138003407855771)) (node (lf 1007711) (lf 8560118002699601379364) (lf 1007711) (lf 1007711))) (node (node (lf 121506572181645) (lf 8265123213309972791320) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559225) (lf 138546787516500) (lf 12953559225) (lf 12953559225)) (node (lf 1876163) (lf 1098986074036666436) (lf 1876163) (lf 1876163)) (node (lf 3391773) (lf 7453367412465659838520) (lf 3391773) (lf 3391773)))) (node (node (node (lf 79791760533807327459983364) (lf 3539291) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1515687) (lf 8265006131814288850990) (lf 1515687) (lf 1515687)) (node (lf 51132458688581) (lf 1004411577950584844) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040943791) (lf 7305793433487435923464) (lf 16040943791) (lf 16040943791))) (node (node (lf 18143082815497) (lf 7600761199080276983824) (lf 18143082815497) (lf 18143082815497)) (node (lf 12013838485) (lf 900825484228100160) (lf 12013838485) (lf 12013838485)) (node (lf 5839151175) (lf 945860936114782244) (lf 5839151175) (lf 5839151175)) (node (lf 141303956283625) (lf 9003056020057410568204) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 31338296188937) (lf 837753099212242968) (lf 31338296188937) (lf 31338296188937)) (node (lf 94905178124558541550665754) (lf 113255335444556) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605853) (lf 860290895269298232) (lf 68725718605853) (lf 68725718605853)) (node (lf 1958079) (lf 9003056033251550101540) (lf 1958079) (lf 1958079))) (node (node (lf 778255) (lf 819740899189112860) (lf 778255) (lf 778255)) (node (lf 97926681115943859833552900) (lf 122610311200831) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1908965) (lf 990902981514461258) (lf 1908965) (lf 1908965)) (node (lf 3260711) (lf 8117450201319434911804) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 9003002015344788996178) (lf 1335429)) (node (lf 2214797329) (lf 7896107269240841109532) (lf 2214797329) (lf 2214797329)) (node (lf 8486466157489772093634) (lf 1004406080123928584) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040911015) (lf 1099005860212703327) (lf 16040911015) (lf 16040911015))) (node (node (lf 9597722763) (lf 3441009) (lf 9597722763) (lf 9597722763)) (node (lf 1053944579064422562) (lf 864791189114060854) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 13893181585) (lf 1004393986301149204) (lf 13893181585) (lf 13893181585)) (node (lf 16577880243) (lf 7453223273088327909388) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570453523) (lf 79170474967056) (lf 5570453523) (lf 5570453523)) (node (lf 31339772796967) (lf 981890277923520576) (lf 31339772796967) (lf 31339772796967)) (node (lf 5839069209) (lf 1004410480183771174) (lf 5839069209) (lf 5839069209)) (node (lf 16846315707) (lf 7453331363877431509012) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698127515) (lf 8265042148516679974936) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311901) (lf 1117015860944044108) (lf 68723839311901) (lf 68723839311901)) (node (lf 1135030266232520860) (lf 891817742196850748) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3195139) (lf 9002839863767970807850) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630683653) (lf 3227975) (lf 4630683653) (lf 4630683653)) (node (lf 8265006124671490523280) (lf 8043708243428550230044) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 13490512069) (lf 1044957718224109576) (lf 13490512069) (lf 13490512069)) (node (lf 16712016073) (lf 8117233999950018412552) (lf 16712016073) (lf 16712016073))) (node (node (lf 5167521805) (lf 3416479) (lf 5167521805) (lf 5167521805)) (node (lf 16040452267) (lf 1008906378532257846) (lf 16040452267) (lf 16040452267)) (node (lf 133605361377491) (lf 909808494965243924) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028069) (lf 9002776796880513089548) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10182981046450943836164) (lf 7379400274593406222360) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 66524816023607) (lf 963880277192048712) (lf 66524816023607) (lf 66524816023607)) (node (lf 1794139) (lf 882798991828877354) (lf 1794139) (lf 1794139)) (node (lf 17249050869) (lf 6789167521225479897124) (lf 17249050869) (lf 17249050869))) (node (node (lf 51131384569869) (lf 9298086838244058185752) (lf 51131384569869) (lf 51131384569869)) (node (lf 516151) (lf 1008923970718318676) (lf 516151) (lf 516151)) (node (lf 15101304993) (lf 909834889686761540) (lf 15101304993) (lf 15101304993)) (node (lf 3326221) (lf 8560136024794692288562) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9597689991) (lf 3227987) (lf 9597689991) (lf 9597689991)) (node (lf 10846928735012479320070) (lf 1116978477548830748) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99739700883462732043010058) (lf 1004400582834143244) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16913350884) (lf 6936804508817045258248) (lf 16913350884) (lf 16913350884))) (node (node (lf 5301723143) (lf 10939433036) (lf 5301723143) (lf 5301723143)) (node (lf 12282388627) (lf 927843783054819386) (lf 12282388627) (lf 12282388627)) (node (lf 64327135158293) (lf 1004400584444756004) (lf 64327135158293) (lf 64327135158293)) (node (lf 9150697582724241866934) (lf 7305793435686459179020) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429659287) (lf 9150368770466037219352) (lf 14429659287) (lf 14429659287)) (node (lf 16711688377) (lf 8043744296414825070664) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956933029609626) (lf 860290894866645042) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105591) (lf 8560136017098110894116) (lf 2105591) (lf 2105591))) (node (node (lf 8117288054694580748428) (lf 9150593950447406153752) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 581699) (lf 9150566962934502342742) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 1004413780866187334) (lf 1892547) (lf 1892547)) (node (lf 3359007) (lf 9002893914660080746552) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9740205143287027277828) (lf 3318163) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 15637733513) (lf 900815588623450158) (lf 15637733513) (lf 15637733513)) (node (lf 1495245658989871172) (lf 945860934504169484) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 1076488969238724782) (lf 8560172030501967134728) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1224996691971784716) (lf 7084369458605781860368) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 12685090965) (lf 900825486107148352) (lf 12685090965) (lf 12685090965)) (node (lf 118211661586583) (lf 990882084351082532) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410315284712) (lf 6789149498030877360148) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 88520954912905) (lf 9297996766251510611992) (lf 88520954912905) (lf 88520954912905)) (node (lf 102816351084699) (lf 1117005965339246668) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725987057741) (lf 882806688410271800) (lf 68725987057741) (lf 68725987057741)) (node (lf 8658067553) (lf 9002812839971183280166) (lf 8658067553) (lf 8658067553))) (node (node (lf 1319055) (lf 837755297698627612) (lf 1319055) (lf 1319055)) (node (lf 1026930679425286276) (lf 1004379691844468744) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876165) (lf 1044957722653294666) (lf 1876165) (lf 1876165)) (node (lf 3506477) (lf 8117477222917199183932) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1204363) (lf 3473729) (lf 1204363) (lf 1204363)) (node (lf 6509830161) (lf 9150485866255372320796) (lf 6509830161) (lf 6509830161)) (node (lf 8486466157489704943750) (lf 891817738707189768) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266164902) (lf 6272523563778688778248) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476787339) (lf 3539313) (lf 11476787339) (lf 11476787339)) (node (lf 4093992997) (lf 864791191529979958) (lf 4093992997) (lf 4093992997)) (node (lf 123159128375440) (lf 1004400583371014164) (lf 123159128375440) (lf 123159128375440)) (node (lf 9224480056519836713138) (lf 9002749775282748817420) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161191059) (lf 963849490866536464) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669491) (lf 1135012667535818816) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510256153) (lf 1004418176765280294) (lf 6510256153) (lf 6510256153)) (node (lf 9298289549712696230074) (lf 9002857866071852417044) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698111115) (lf 927825091357147160) (lf 14698111115) (lf 14698111115)) (node (lf 139101174472891) (lf 963883575726997582) (lf 139101174472891) (lf 139101174472891)) (node (lf 1826911) (lf 909830485197799484) (lf 1826911) (lf 1826911)) (node (lf 3285391) (lf 9002857878166480322602) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221568645) (lf 3195211) (lf 13221568645) (lf 13221568645)) (node (lf 417827) (lf 981870486714220572) (lf 417827) (lf 417827)) (node (lf 128106595147913) (lf 860268902083624972) (lf 128106595147913) (lf 128106595147913)) (node (lf 8255266891) (lf 7231862342004387381256) (lf 8255266891) (lf 8255266891))) (node (node (lf 86321394720901) (lf 3359103) (lf 86321394720901) (lf 86321394720901)) (node (lf 1581231) (lf 1008906379606097974) (lf 1581231) (lf 1581231)) (node (lf 1089988771729391762) (lf 990873288258060308) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1135043461982863588) (lf 7231952416195958210572) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10537312403) (lf 7895909108658213191704) (lf 10537312403) (lf 10537312403)) (node (lf 12953526455) (lf 1117002666804346952) (lf 12953526455) (lf 12953526455)) (node (lf 104576584825608357357961242) (lf 909820589593149482) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980549821) (lf 8560054952304818077732) (lf 16980549821) (lf 16980549821))) (node (node (lf 85837127663781805736280076) (lf 83570400591896) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564855) (lf 1008926169741606996) (lf 1564855) (lf 1564855)) (node (lf 827459) (lf 945863680263340100) (lf 827459) (lf 827459)) (node (lf 3457297) (lf 9002920932959310135346) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208351879) (lf 3178841) (lf 11208351879) (lf 11208351879)) (node (lf 11745419399) (lf 8264961095818015064110) (lf 11745419399) (lf 11745419399)) (node (lf 129207314800843) (lf 1004403881369075724) (lf 129207314800843) (lf 129207314800843)) (node (lf 2064612) (lf 9002839845076273135624) (lf 2064612) (lf 2064612))) (node (node (lf 11745222795) (lf 6715299469142098378768) (lf 11745222795) (lf 11745222795)) (node (lf 8929061901273685835922) (lf 102262098264122) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7852433477) (lf 882810541331480612) (lf 7852433477) (lf 7852433477)) (node (lf 66528306077753) (lf 9002893890470824935436) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429642887) (lf 819738700165857304) (lf 14429642887) (lf 14429642887)) (node (lf 12953526425) (lf 8265123239698251857992) (lf 12953526425) (lf 12953526425)) (node (lf 53332555817037) (lf 891817741525762098) (lf 53332555817037) (lf 53332555817037)) (node (lf 2056439) (lf 7748515306650433257508) (lf 2056439) (lf 2056439))) (node (node (lf 8117414157133615890572) (lf 7084333436405832597532) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1630403) (lf 1008926170815397978) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 1004423676470984774) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490079) (lf 8117513249515194957880) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13490004101) (lf 3514795) (lf 13490004101) (lf 13490004101)) (node (lf 12416491657) (lf 927837186387722286) (lf 12416491657) (lf 12416491657)) (node (lf 1695823) (lf 990868890211549196) (lf 1695823) (lf 1695823)) (node (lf 202318730371176) (lf 8117513223126915891208) (lf 202318730371176) (lf 202318730371176))) (node (node (lf 1187983) (lf 7379562399781945344016) (lf 1187983) (lf 1187983)) (node (lf 16443187349) (lf 105558754033728) (lf 16443187349) (lf 16443187349)) (node (lf 999917328870719638) (lf 1098983323445657636) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153058410315186360) (lf 6789167512429386874900) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 828750302635278484) (lf 864774696976515096) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9224227824150620029082) (lf 123151745450060) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 51132995575837) (lf 909828286174543928) (lf 51132995575837) (lf 51132995575837)) (node (lf 8658034753) (lf 8117414160427787976742) (lf 8658034753) (lf 8658034753))) (node (node (lf 1269903) (lf 9150422815860589019164) (lf 1269903) (lf 1269903)) (node (lf 47834057990151) (lf 860277697908342792) (lf 47834057990151) (lf 47834057990151)) (node (lf 15369543845) (lf 1004423677276291154) (lf 15369543845) (lf 15369543845)) (node (lf 3457327) (lf 9003002003250161090620) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 548869) (lf 3326259) (lf 8560235113882099269700) (lf 548869)) (node (lf 1826967) (lf 8265006121918684200988) (lf 1826967) (lf 1826967)) (node (lf 98531217821735768159698950) (lf 860280996443275272) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449927719) (lf 1099000918718709842) (lf 7449927719) (lf 7449927719))) (node (node (lf 1138699) (lf 3211625) (lf 1138699) (lf 1138699)) (node (lf 15637880969) (lf 95665028497454) (lf 15637880969) (lf 15637880969)) (node (lf 16040714443) (lf 1098983321835044876) (lf 16040714443) (lf 16040714443)) (node (lf 8255332403) (lf 6936642381429482881036) (lf 8255332403) (lf 8255332403))) (node (node (lf 1187981) (lf 7600959357463881646096) (lf 1187981) (lf 1187981)) (node (lf 846777896962130068) (lf 1116998268757835840) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 5839167561) (lf 1004400584578973734) (lf 5839167561) (lf 5839167561)) (node (lf 8255266875) (lf 7231952420594004721684) (lf 8255266875) (lf 8255266875))) (node (node (lf 1946378251) (lf 9150449835259330035736) (lf 1946378251) (lf 1946378251)) (node (lf 35738222026781) (lf 1008923970718318668) (lf 35738222026781) (lf 35738222026781)) (node (lf 105181121531399715726917660) (lf 1044957721445335096) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 17249050849) (lf 6936804527508742930474) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1409359877) (lf 3195205) (lf 1409359877) (lf 1409359877)) (node (lf 15100813469) (lf 981870486714155036) (lf 15100813469) (lf 15100813469)) (node (lf 7047028807) (lf 945860934235734024) (lf 7047028807) (lf 7047028807)) (node (lf 13282160193960349040712) (lf 7453115184498247565320) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7453250302387237781643) (lf 3342709) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 164930770993164) (lf 9150485880549023481910) (lf 164930770993164) (lf 164930770993164)) (node (lf 50033618231379) (lf 1004406080929234964) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724936103172250681428) (lf 8117315066942334484492) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 14161436819) (lf 8043744265628499492880) (lf 14161436819) (lf 14161436819)) (node (lf 7010591510958326464662) (lf 1008911877164236864) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510157849) (lf 1098983323579875366) (lf 6510157849) (lf 6510157849)) (node (lf 14020102025499227422780) (lf 9002920916466635718676) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 33537051025429) (lf 83570400526360) (lf 33537051025429) (lf 33537051025429)) (node (lf 16980123837) (lf 8043744299713359953998) (lf 16980123837) (lf 16980123837)) (node (lf 1843423) (lf 1044940129527726140) (lf 1843423) (lf 1843423)) (node (lf 3227913) (lf 6936804531906789441586) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221798021) (lf 3457357) (lf 13221798021) (lf 13221798021)) (node (lf 1351717) (lf 8043744272225569259548) (lf 1351717) (lf 1351717)) (node (lf 1044945627757707400) (lf 1004392886252634124) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1925323) (lf 6936741458422261956616) (lf 1925323) (lf 1925323))) (node (node (lf 85771571798148) (lf 83567984271384) (lf 85771571798148) (lf 85771571798148)) (node (lf 63225878470707) (lf 864793388674187322) (lf 63225878470707) (lf 63225878470707)) (node (lf 7852433491) (lf 1098983322371915796) (lf 7852433491) (lf 7852433491)) (node (lf 16712130775) (lf 9002839847275296391180) (lf 16712130775) (lf 16712130775))) (node (node (lf 702645114753925252) (lf 9297861658262689251352) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 106115288719513) (lf 8265069196502723313736) (lf 106115288719513) (lf 106115288719513)) (node (lf 121510733373595) (lf 1044940128319766570) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056879) (lf 7453313358275015016484) (lf 1056879) (lf 1056879))) (node (node (lf 88521223348365) (lf 963853890657894424) (lf 88521223348365) (lf 88521223348365)) (node (lf 96718788228421268288241696) (lf 1117015860944044116) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892581) (lf 1044942878508122180) (lf 1892581) (lf 1892581)) (node (lf 3293461) (lf 8560136028093227171896) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1122313) (lf 3391835) (lf 1122313) (lf 1122313)) (node (lf 12416508069) (lf 7379562416274619760686) (lf 12416508069) (lf 12416508069)) (node (lf 1053955576127045770) (lf 1004410478438940684) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449960527) (lf 8117414143935113560072) (lf 7449960527) (lf 7449960527))) (node (node (lf 7600842263877932630150) (lf 9150269686876188377104) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12685041829) (lf 9298167921729048674362) (lf 12685041829) (lf 12685041829)) (node (lf 64327672045589) (lf 1004411579561197604) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905775554793) (lf 9002956940865608237068) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 31337759285257) (lf 7084387477402337886232) (lf 31337759285257) (lf 31337759285257)) (node (lf 33539064487979) (lf 1117002666804641864) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398294557) (lf 1044957721042681906) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023647) (lf 8117477209723059650596) (lf 2023647) (lf 2023647))) (node (node (lf 221199) (lf 9297942725255005323292) (lf 221199) (lf 221199)) (node (lf 97926090784102505085681668) (lf 105014769737770) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852564549) (lf 1098987168514957382) (lf 7852564549) (lf 7852564549)) (node (lf 3309861) (lf 7305793462074738245692) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 9003056050843736145988) (lf 1106053)) (node (lf 2214830097) (lf 900805692481929244) (lf 2214830097) (lf 2214830097)) (node (lf 118210990497927) (lf 860288693024784392) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257863) (lf 1098999263142862940) (lf 15638257863) (lf 15638257863))) (node (node (lf 5033385995) (lf 3285391) (lf 5033385995) (lf 5033385995)) (node (lf 58827831861259) (lf 9298167915131978907694) (lf 58827831861259) (lf 58827831861259)) (node (lf 16040714383) (lf 738671709124853780) (lf 16040714383) (lf 16040714383)) (node (lf 16443662547) (lf 6789140486433576091660) (lf 16443662547) (lf 16443662547))) (node (node (lf 1812111379) (lf 900799097828081680) (lf 1812111379) (lf 1812111379)) (node (lf 1098981675118133396) (lf 8265069192104676802624) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 8120967255) (lf 1004406082137194534) (lf 8120967255) (lf 8120967255)) (node (lf 16980599003) (lf 9002839851673342902292) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361555) (lf 900803493995544600) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860061) (lf 1008926169741606988) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218653) (lf 882810542942093372) (lf 139103322218653) (lf 139103322218653)) (node (lf 17248821441) (lf 7748461266753439596586) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2483134469) (lf 3342661) (lf 2483134469) (lf 2483134469)) (node (lf 12953329809) (lf 1134992876326453276) (lf 12953329809) (lf 12953329809)) (node (lf 4899512329) (lf 1004423672310235144) (lf 4899512329) (lf 4899512329)) (node (lf 15638257865) (lf 6051198663690790535176) (lf 15638257865) (lf 15638257865))) (node (node (lf 42333143932939) (lf 3219847) (lf 42333143932939) (lf 42333143932939)) (node (lf 11142328850567594819598) (lf 1116992771199696950) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102158438020456222141603906) (lf 891817739512496148) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104933028083) (lf 7748398199865981878284) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 83418980732527781374738436) (lf 6715317487938654404632) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653868811560468630) (lf 1135012667536048192) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691792315561036808216) (lf 860288695306485802) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 139105067245789) (lf 9003056024455457079316) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 33537050976269) (lf 7896134288639582126104) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564735) (lf 8265123242996786741326) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 891820491177246788) (lf 1843297) (lf 1843297)) (node (lf 3522827) (lf 8560118010396182773810) (lf 3522827) (lf 3522827)))) (node (node (node (lf 4764803079) (lf 3490127) (lf 4764803079) (lf 4764803079)) (node (lf 1368103) (lf 1008892085954936860) (lf 1368103) (lf 1368103)) (node (lf 58829040082955) (lf 860280996711710732) (lf 58829040082955) (lf 58829040082955)) (node (lf 16846250155) (lf 6789203534629336137736) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301739535) (lf 837769590745808950) (lf 5301739535) (lf 5301739535)) (node (lf 11289920813158002606098) (lf 900822185156345914) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 51132995624981) (lf 860280998322323492) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577781975) (lf 8117414146134136815628) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268893331) (lf 783709903146827800) (lf 10268893331) (lf 10268893331)) (node (lf 136901614297241) (lf 109958679658568) (lf 136901614297241) (lf 136901614297241)) (node (lf 9224371956933029675210) (lf 828760192199360562) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 909407) (lf 9002839860469435924516) (lf 909407) (lf 909407))) (node (node (lf 121508719730837) (lf 9150566928849641881624) (lf 121508719730837) (lf 121508719730837)) (node (lf 12953559201) (lf 1135043453861691476) (lf 12953559201) (lf 12953559201)) (node (lf 1876131) (lf 1098986069003329604) (lf 1876131) (lf 1876131)) (node (lf 3473693) (lf 7748515317645549535288) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9740205138888510980100) (lf 3178845) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1368201) (lf 9150449847353957941294) (lf 1368201) (lf 1368201)) (node (lf 42336231399437) (lf 909832137485139980) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911055) (lf 7453367386077380771848) (lf 16040911055) (lf 16040911055))) (node (node (lf 10035172900632860393480) (lf 702640712344371216) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16443138213) (lf 7896107289032050409536) (lf 16443138213) (lf 16443138213)) (node (lf 5839151127) (lf 945846088077295652) (lf 5839151127) (lf 5839151127)) (node (lf 141303956283577) (lf 6789140490831622602772) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 2214797321) (lf 7896044216647034552344) (lf 2214797321) (lf 2214797321)) (node (lf 94905178124558541550600218) (lf 963883575726948428) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555767885) (lf 846777891391242296) (lf 53332555767885) (lf 53332555767885)) (node (lf 9445859000902036996286) (lf 6789167522324991524902) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 86441664369572614215221262) (lf 819740899725983772) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 125357748953282) (lf 134155384815679) (lf 125357748953282) (lf 125357748953282)) (node (lf 16443580645) (lf 990902975072010314) (lf 16443580645) (lf 16443580645)) (node (lf 3309863) (lf 8560172059089269456956) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 1138823) (lf 1138823)) (node (lf 4362346521) (lf 8043681221830785957916) (lf 4362346521) (lf 4362346521)) (node (lf 7896134315035445444742) (lf 882810539452432392) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16577781959) (lf 1099005867393450088) (lf 16577781959) (lf 16577781959))) (node (node (lf 10403029131) (lf 3457393) (lf 10403029131) (lf 10403029131)) (node (lf 1053937981793255562) (lf 7600923349557583544374) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 15101190289) (lf 860280997248581652) (lf 15101190289) (lf 15101190289)) (node (lf 16846315731) (lf 7748371178268217606156) (lf 16846315731) (lf 16846315731))) (node (node (lf 10134659219) (lf 1008885487811264528) (lf 10134659219) (lf 10134659219)) (node (lf 30239992635415) (lf 1008911876090396736) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120885273) (lf 1004411579695415334) (lf 8120885273) (lf 8120885273)) (node (lf 16846250203) (lf 7748479269057321205780) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550627475) (lf 900803495874592792) (lf 12550627475) (lf 12550627475)) (node (lf 8389107741) (lf 1135030259721961548) (lf 8389107741) (lf 8389107741)) (node (lf 1135030266232520860) (lf 891816086688284732) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3219847) (lf 7231970447087142141994) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630814725) (lf 3260743) (lf 4630814725) (lf 4630814725)) (node (lf 303139) (lf 8265069172313467502620) (lf 303139) (lf 303139)) (node (lf 110514274869385) (lf 1098983321566609416) (lf 110514274869385) (lf 110514274869385)) (node (lf 1117020816129425608) (lf 9002677715489687502856) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5167620109) (lf 3473789) (lf 5167620109) (lf 5167620109)) (node (lf 11745419407) (lf 100063075008566) (lf 11745419407) (lf 11745419407)) (node (lf 120410953375891) (lf 1004413777510744084) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980582645) (lf 6789203536828359393292) (lf 16980582645) (lf 16980582645))) (node (node (lf 10182981046451145187332) (lf 702645109854011416) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 66524279136281) (lf 981894675969966152) (lf 66524279136281) (lf 66524279136281)) (node (lf 51133398278219) (lf 891817740988891178) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249050845) (lf 7231889378995314442276) (lf 17249050845) (lf 17249050845))) (node (node (lf 85835946946058649289785356) (lf 963853888913047576) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516143) (lf 117655261069396) (lf 516143) (lf 516143)) (node (lf 1153045214564941984) (lf 909834883244310596) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3375377) (lf 9002857882564526833714) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10134560903) (lf 3277139) (lf 10134560903) (lf 10134560903)) (node (lf 10847144907794593103878) (lf 1134992876326748188) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291179273090748661770) (lf 828739301478432780) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1917156) (lf 7231952413996934955016) (lf 1917156) (lf 1917156))) (node (node (lf 5301985295) (lf 123156241842252) (lf 5301985295) (lf 5301985295)) (node (lf 16308953267) (lf 102260219150394) (lf 16308953267) (lf 16308953267)) (node (lf 6241820741) (lf 860288694903832612) (lf 6241820741) (lf 6241820741)) (node (lf 2039929) (lf 7748515293456293724172) (lf 2039929) (lf 2039929))) (node (node (lf 12282159251) (lf 6863008534118911098904) (lf 12282159251) (lf 12282159251)) (node (lf 1515673) (lf 8265105225299742343240) (lf 1515673) (lf 1515673)) (node (lf 9224371956382669815962) (lf 1004406082942500914) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105583) (lf 9002857874867945439268) (lf 2105583) (lf 2105583))) (node (node (lf 8117414157133615939732) (lf 9298167903037351002136) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 614467) (lf 1008923971792142422) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 945864786217418822) (lf 1990891) (lf 1990891)) (node (lf 3408159) (lf 8560181064089500958776) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10268778631) (lf 3408225) (lf 10268778631) (lf 10268778631)) (node (lf 1515685) (lf 900815590502498350) (lf 1515685) (lf 1515685)) (node (lf 1495237412451287052) (lf 945832893937762316) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 202317723713640) (lf 9002893888271801679880) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 1224996691971784712) (lf 7379517363785671557136) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 16443220153) (lf 9150485886046581620800) (lf 16443220153) (lf 16443220153)) (node (lf 135804116164759) (lf 1004423674189283364) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445854497302812360888) (lf 6936723450620822208532) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 101715094446217) (lf 7379562404179991855128) (lf 101715094446217) (lf 101715094446217)) (node (lf 138001260109995) (lf 1135020364117164108) (lf 138001260109995) (lf 138001260109995)) (node (lf 53332555702301) (lf 1004410481391730744) (lf 53332555702301) (lf 53332555702301)) (node (lf 8658067521) (lf 6936804525309719674918) (lf 8658067521) (lf 8658067521))) (node (node (lf 1564833) (lf 837755298235498524) (lf 1564833) (lf 1564833)) (node (lf 125357547602052) (lf 860268901815189512) (lf 125357547602052) (lf 125357547602052)) (node (lf 1876133) (lf 1098989372571549770) (lf 1876133) (lf 1876133)) (node (lf 3359023) (lf 8560199080687033729084) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597579) (lf 3506497) (lf 1597579) (lf 1597579)) (node (lf 6510092321) (lf 9298059818845317169180) (lf 6510092321) (lf 6510092321)) (node (lf 1646665) (lf 891787499385962504) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 6789032397843495747592) (lf 1908841) (lf 1908841))) (node (node (lf 13624270987) (lf 3178869) (lf 13624270987) (lf 13624270987)) (node (lf 2885984269) (lf 900819986133090358) (lf 2885984269) (lf 2885984269)) (node (lf 13826064528) (lf 828743699524943892) (lf 13826064528) (lf 13826064528)) (node (lf 2007157) (lf 6272640659568023879692) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 981863889644453904) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 8043744292016778559552) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120868937) (lf 990896932522786854) (lf 8120868937) (lf 8120868937)) (node (lf 2072701) (lf 7748515297854340235284) (lf 2072701) (lf 2072701))) (node (node (lf 14698373275) (lf 83568521478168) (lf 14698373275) (lf 14698373275)) (node (lf 12685107357) (lf 981897974504915022) (lf 12685107357) (lf 12685107357)) (node (lf 794719) (lf 945860937725395004) (lf 794719) (lf 794719)) (node (lf 3293443) (lf 7305793452179133595690) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000375941) (lf 3244363) (lf 10000375941) (lf 10000375941)) (node (lf 1351843) (lf 1008892084881096732) (lf 1351843) (lf 1351843)) (node (lf 15638012101) (lf 666609717040283660) (lf 15638012101) (lf 15638012101)) (node (lf 7181262891) (lf 7305649318299359805448) (lf 7181262891) (lf 7181262891))) (node (node (lf 702640716170477700) (lf 3383707) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1433745) (lf 9150593966940080570422) (lf 1433745) (lf 1433745)) (node (lf 1089990970752647314) (lf 1004423673115541524) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121147447) (lf 7453313345080875483148) (lf 8121147447) (lf 8121147447))) (node (node (lf 86321931657349) (lf 8043483061248158040088) (lf 86321931657349) (lf 86321931657349)) (node (lf 1515703) (lf 1135017065582264392) (lf 1515703) (lf 1515703)) (node (lf 104576584825608357357895706) (lf 945860936517435434) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139104664395965) (lf 9002776810074652622884) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 85837127663780156267462668) (lf 1116976278525345816) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564847) (lf 119854284357716) (lf 1564847) (lf 1564847)) (node (lf 876647) (lf 1004418178778546244) (lf 876647) (lf 876647)) (node (lf 3490065) (lf 9003001997752602951730) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355835527) (lf 3211609) (lf 13355835527) (lf 13355835527)) (node (lf 12282290311) (lf 9150404811357684154414) (lf 12282290311) (lf 12282290311)) (node (lf 120410416439435) (lf 860290892316508172) (lf 120410416439435) (lf 120410416439435)) (node (lf 1957999) (lf 7231970428395444469768) (lf 1957999) (lf 1957999))) (node (node (lf 13892706443) (lf 7084234350616960499728) (lf 13892706443) (lf 13892706443)) (node (lf 12685090995) (lf 1116994970223018042) (lf 12685090995) (lf 12685090995)) (node (lf 5704818709) (lf 882795693293994020) (lf 5704818709) (lf 5704818709)) (node (lf 8121131065) (lf 8560181039900245147660) (lf 8121131065) (lf 8121131065))) (node (node (lf 14429905047) (lf 7600878297068635340824) (lf 14429905047) (lf 14429905047)) (node (lf 16711688377) (lf 981894677446475848) (lf 16711688377) (lf 16711688377)) (node (lf 68725987057755) (lf 1004411580500721714) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056431) (lf 8117450188125295378468) (lf 2056431) (lf 2056431))) (node (node (lf 270363) (lf 783712102170083356) (lf 270363) (lf 270363)) (node (lf 1663171) (lf 9150593986731289870426) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 1044943978019749958) (lf 1876069) (lf 1876069)) (node (lf 3522847) (lf 9002956965054864048184) (lf 3522847) (lf 3522847)))) (node (node (node (lf 110511187435657) (lf 3539297) (lf 110511187435657) (lf 110511187435657)) (node (lf 15637717129) (lf 8265069182209072152622) (lf 15637717129) (lf 15637717129)) (node (lf 43435743043599) (lf 1004423672578670604) (lf 43435743043599) (lf 43435743043599)) (node (lf 1990771) (lf 9002956938666584981512) (lf 1990771) (lf 1990771))) (node (node (lf 9731940489) (lf 864770298393133072) (lf 9731940489) (lf 9731940489)) (node (lf 12684927125) (lf 963875879145537600) (lf 12684927125) (lf 12684927125)) (node (lf 1108007568553951382) (lf 1098968476817285156) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153058410180968632) (lf 6936741465019331723284) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 828746454143238280) (lf 7896071238244798824472) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9224227824150619963546) (lf 7516880972) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718556701) (lf 945860937456959544) (lf 68725718556701) (lf 68725718556701)) (node (lf 8657969249) (lf 8560172046994641551398) (lf 8657969249) (lf 8657969249))) (node (node (lf 1564827) (lf 9297996768450533867548) (lf 1564827) (lf 1564827)) (node (lf 98531217821735768226848834) (lf 738665112055087112) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1892455) (lf 1044950575089516626) (lf 1892455) (lf 1892455)) (node (lf 3522863) (lf 9003056046445689634876) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 155655) (lf 3424567) (lf 9002956971651933814852) (lf 155655)) (node (lf 1564815) (lf 864776897878818844) (lf 1564815) (lf 1564815)) (node (lf 118211393167559) (lf 1004396184519131144) (lf 118211393167559) (lf 118211393167559)) (node (lf 6912794663) (lf 1044956072647655516) (lf 6912794663) (lf 6912794663))) (node (node (lf 2885787659) (lf 3260777) (lf 2885787659) (lf 2885787659)) (node (lf 1044936279761125512) (lf 1116988373153251374) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 13893197967) (lf 1098955282677751820) (lf 13893197967) (lf 13893197967)) (node (lf 7718199347) (lf 9002677717688710758412) (lf 7718199347) (lf 7718199347))) (node (node (lf 1187977) (lf 900799095949033488) (lf 1187977) (lf 1187977)) (node (lf 1098981675520901284) (lf 1135012667535753280) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 8120885333) (lf 860288695038050342) (lf 8120885333) (lf 8120885333)) (node (lf 8255135803) (lf 7453313349478921994260) (lf 8255135803) (lf 8255135803))) (node (node (lf 3959660571) (lf 9298023787849274884120) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311931) (lf 117655261069388) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103322218715) (lf 1098983324787834936) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249050817) (lf 7231952432688632627242) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2483101701) (lf 3227973) (lf 2483101701) (lf 2483101701)) (node (lf 10805780625) (lf 1008892084881031196) (lf 10805780625) (lf 10805780625)) (node (lf 4899528713) (lf 1004418174752014344) (lf 4899528713) (lf 4899528713)) (node (lf 13282196222757368004680) (lf 7748263089678137262088) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 9298059833138968330294) (lf 1433647) (lf 1433647)) (node (lf 47834460741651) (lf 882810540257738772) (lf 47834460741651) (lf 47834460741651)) (node (lf 13724918087124272316500) (lf 6789167508031340363788) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1220629) (lf 8265105194513416765456) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 9150593972437638709312) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120967193) (lf 1099000915765919782) (lf 8120967193) (lf 8120967193)) (node (lf 14020088513050675216444) (lf 8117513229723985657876) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 18143888187405) (lf 1116976278525280280) (lf 18143888187405) (lf 18143888187405)) (node (lf 139101174472861) (lf 8265105228598277226574) (lf 139101174472861) (lf 139101174472861)) (node (lf 1827035) (lf 1044957721713770556) (lf 1827035) (lf 1827035)) (node (lf 3293449) (lf 7231952437086679138354) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7231862348606289805445) (lf 3490125) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1315106069256880132) (lf 8265105201110486532124) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1663051) (lf 860278797688422412) (lf 1663051) (lf 1663051)) (node (lf 1925291) (lf 7231889363602151653384) (lf 1925291) (lf 1925291))) (node (node (lf 1171471) (lf 83568521142296) (lf 1171471) (lf 1171471)) (node (lf 63225878437907) (lf 8265006138411358617658) (lf 63225878437907) (lf 63225878437907)) (node (lf 5704933397) (lf 1099000914557960212) (lf 5704933397) (lf 5704933397)) (node (lf 16712130743) (lf 7231970430594467725324) (lf 16712130743) (lf 16712130743))) (node (node (lf 3691192343) (lf 6715398552731947221016) (lf 3691192343) (lf 3691192343)) (node (lf 136902151184567) (lf 963880277192114248) (lf 136902151184567) (lf 136902151184567)) (node (lf 138003407855819) (lf 1044928579018416170) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056863) (lf 7748461263454904713252) (lf 1056863) (lf 1056863))) (node (node (lf 121506840682645) (lf 9150548914451132366872) (lf 121506840682645) (lf 121506840682645)) (node (lf 11806492703664705601568) (lf 1135030259721961556) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925349) (lf 1044942872669577284) (lf 1925349) (lf 1925349)) (node (lf 3326229) (lf 9002857885863061717048) (lf 3326229) (lf 3326229)))) (node (node (node (lf 40133852274697) (lf 3440987) (lf 40133852274697) (lf 40133852274697)) (node (lf 11208532105) (lf 864786791067549742) (lf 11208532105) (lf 11208532105)) (node (lf 1053962173196812426) (lf 891817738975625228) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449731119) (lf 8560136001704948105224) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187857) (lf 7379400270195359711248) (lf 1187857) (lf 1187857)) (node (lf 12685041813) (lf 900825483691229248) (lf 12685041813) (lf 12685041813)) (node (lf 64327135043605) (lf 909832139095752740) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775554745) (lf 8560280119092047478796) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1677893641) (lf 7379535382582227583000) (lf 1677893641) (lf 1677893641)) (node (lf 33539064487963) (lf 1135017065582559304) (lf 33539064487963) (lf 33539064487963)) (node (lf 68725718605901) (lf 1098983324385181746) (lf 68725718605901) (lf 68725718605901)) (node (lf 2023615) (lf 9002920925262728740900) (lf 2023615) (lf 2023615))) (node (node (lf 778267) (lf 7084369465202851627036) (lf 778267) (lf 778267)) (node (lf 97926681079912863791333380) (lf 122608834625599) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 1099000917913403462) (lf 7852564517) (lf 7852564517)) (node (lf 3326245) (lf 7453367414664683094076) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138821) (lf 3473723) (lf 9002956974950468698186) (lf 1138821)) (node (lf 4362346525) (lf 7600959364060951412764) (lf 4362346525) (lf 4362346525)) (node (lf 127008023109831) (lf 860290892048072712) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257831) (lf 1099000919389798492) (lf 15638257831) (lf 15638257831))) (node (node (lf 5033517067) (lf 3375473) (lf 5033517067) (lf 5033517067)) (node (lf 102816082649227) (lf 9150422830154240180278) (lf 102816082649227) (lf 102816082649227)) (node (lf 8781650092016033906830) (lf 1004392886789505044) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662515) (lf 6936714439023520940044) (lf 16443662515) (lf 16443662515))) (node (node (lf 3422724115) (lf 9150485859658302554128) (lf 3422724115) (lf 3422724115)) (node (lf 1098981675520786580) (lf 9150512907644345892928) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 6510272537) (lf 882810541465698342) (lf 6510272537) (lf 6510272537)) (node (lf 16980598971) (lf 7231970434992514236436) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361547) (lf 7896107267041817853976) (lf 10537361547) (lf 10537361547)) (node (lf 4362575901) (lf 1135026961187029068) (lf 4362575901) (lf 4362575901)) (node (lf 138553499295962) (lf 882808887433527356) (lf 138553499295962) (lf 138553499295962)) (node (lf 3162371) (lf 8117396148228301717546) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630618117) (lf 3162439) (lf 4630618117) (lf 4630618117)) (node (lf 15100813457) (lf 927827290783072284) (lf 15100813457) (lf 15100813457)) (node (lf 57729259970569) (lf 1044940126038065160) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835899593) (lf 6789068426640514777096) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1946296333) (lf 3375485) (lf 1946296333) (lf 1946296333)) (node (lf 11745452199) (lf 9150512902146787754038) (lf 11745452199) (lf 11745452199)) (node (lf 102158438002440724053245970) (lf 891794096455729172) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712114419) (lf 8117333081340843999244) (lf 16712114419) (lf 16712114419))) (node (node (lf 10182981046451145187346) (lf 6862891440528599253016) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1515577) (lf 927851479636213832) (lf 1515577) (lf 1515577)) (node (lf 12691900407449786155032) (lf 860290894329774122) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 16980599005) (lf 6272640672762163413028) (lf 16980599005) (lf 16980599005))) (node (node (lf 51129237020685) (lf 8265069170114444247064) (lf 51129237020685) (lf 51129237020685)) (node (lf 532543) (lf 9150593980134220103758) (lf 532543) (lf 532543)) (node (lf 12987084341976450695200) (lf 891820484734795844) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3244301) (lf 9002839868166017318962) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617368583) (lf 3539279) (lf 2617368583) (lf 2617368583)) (node (lf 30239724199943) (lf 9150593952646429409308) (lf 30239724199943) (lf 30239724199943)) (node (lf 58829979639883) (lf 765688908842614796) (lf 58829979639883) (lf 58829979639883)) (node (lf 15772246187) (lf 6936777487219280986120) (lf 15772246187) (lf 15772246187))) (node (node (lf 3154239499) (lf 105564055633984) (lf 3154239499) (lf 3154239499)) (node (lf 11289920815357025861650) (lf 900822185693216826) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 64327135158341) (lf 1004396186398179364) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577781943) (lf 8560136003903971360780) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268893319) (lf 783709903683698712) (lf 10268893319) (lf 10268893319)) (node (lf 1581241) (lf 1117002666804412488) (lf 1581241) (lf 1581241)) (node (lf 8191345281055680184474) (lf 860288695843356722) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 115457138689183988937637950) (lf 7231970443788607258660) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121508719730829) (lf 9298140881439586730008) (lf 121508719730829) (lf 121508719730829)) (node (lf 9445602264933595545760) (lf 8265123247394833252438) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1925351) (lf 1099000917779185732) (lf 1925351) (lf 1925351)) (node (lf 3490077) (lf 8117450199120411656248) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9740205143286557491204) (lf 3244381) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1908903) (lf 9298023799943902789678) (lf 1908903) (lf 1908903)) (node (lf 51132458688525) (lf 909804096918732812) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040911023) (lf 7748515291257270468616) (lf 16040911023) (lf 16040911023))) (node (node (lf 10035172900632860393480) (lf 8264843985735028801552) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16443138197) (lf 8043681241621995257920) (lf 16443138197) (lf 16443138197)) (node (lf 7986667591) (lf 1004418176631062564) (lf 7986667591) (lf 7986667591)) (node (lf 136905641238713) (lf 6936714443421567451156) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3825410057) (lf 837753101091291160) (lf 3825410057) (lf 3825410057)) (node (lf 103916399648939) (lf 981897974504865868) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725987057749) (lf 1004406083345154104) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658067577) (lf 6936741474914936373286) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319067) (lf 9150404801462079504412) (lf 1319067) (lf 1319067)) (node (lf 109964384813188) (lf 860264503768612872) (lf 109964384813188) (lf 109964384813188)) (node (lf 15638241477) (lf 1004423676739420234) (lf 15638241477) (lf 15638241477)) (node (lf 3391789) (lf 9002893916859104002108) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 1204359) (lf 1204359)) (node (lf 6509830169) (lf 8265042150715703230492) (lf 6509830169) (lf 6509830169)) (node (lf 8486430125394151096454) (lf 882780300131205128) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781927) (lf 5460866824533992112136) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476770955) (lf 3482023) (lf 11476770955) (lf 11476770955)) (node (lf 1053944578863022218) (lf 864791189650931766) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15101141137) (lf 765693306889125908) (lf 15101141137) (lf 15101141137)) (node (lf 16846315699) (lf 8117306059743079727116) (lf 16846315699) (lf 16846315699))) (node (node (lf 10403094675) (lf 7896134284241535614992) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 105560633147456) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510256201) (lf 1004413778718703654) (lf 6510256201) (lf 6510256201)) (node (lf 16846250171) (lf 8117414150532183326740) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698111123) (lf 9150485864056349065240) (lf 14698111123) (lf 14698111123)) (node (lf 12953559227) (lf 136347495825484) (lf 12953559227) (lf 12953559227)) (node (lf 138553297944732) (lf 1004411581171810364) (lf 138553297944732) (lf 138553297944732)) (node (lf 3227907) (lf 8117414162626811232298) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9463472261) (lf 3342663) (lf 9463472261) (lf 9463472261)) (node (lf 319523) (lf 9150512887853136592924) (lf 319523) (lf 319523)) (node (lf 15638012103) (lf 1098953083654496264) (lf 15638012103) (lf 15638012103)) (node (lf 1925227) (lf 6272631650169745866760) (lf 1925227) (lf 1925227))) (node (node (lf 81000833945388945089052676) (lf 3506557) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452263) (lf 1116992771199762486) (lf 16040452263) (lf 16040452263)) (node (lf 1089990970954113218) (lf 945860935041040404) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712114405) (lf 9002812825677532119052) (lf 16712114405) (lf 16712114405))) (node (node (lf 86321931657363) (lf 7600761203478323494936) (lf 86321931657363) (lf 86321931657363)) (node (lf 66524816023577) (lf 1008916274136842312) (lf 66524816023577) (lf 66524816023577)) (node (lf 67626206978123) (lf 891806191083634730) (lf 67626206978123) (lf 67626206978123)) (node (lf 17249050813) (lf 7748398213060121411620) (lf 17249050813) (lf 17249050813))) (node (node (lf 85837127537679366701088780) (lf 981868287690965016) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1581247) (lf 1117010363385823316) (lf 1581247) (lf 1581247)) (node (lf 843877) (lf 1004413780731969604) (lf 843877) (lf 843877)) (node (lf 3408145) (lf 9002893911361545863218) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11208302727) (lf 3293523) (lf 11208302727) (lf 11208302727)) (node (lf 10847144912192639614982) (lf 6863008546213539004462) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99740291233316286277107722) (lf 860288693293219852) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 2064618) (lf 7305739390291907379208) (lf 2064618) (lf 2064618))) (node (node (lf 9731956875) (lf 136347495596067) (lf 9731956875) (lf 9731956875)) (node (lf 12550824083) (lf 963872580610654266) (lf 12550824083) (lf 12550824083)) (node (lf 7852499029) (lf 860290893927120932) (lf 7852499029) (lf 7852499029)) (node (lf 8121147497) (lf 8117450174931155845132) (lf 8121147497) (lf 8121147497))) (node (node (lf 14429642899) (lf 7084369463003828371480) (lf 14429642899) (lf 14429642899)) (node (lf 2039993) (lf 963880278936961096) (lf 2039993) (lf 2039993)) (node (lf 1810525) (lf 882810542271004722) (lf 1810525) (lf 1810525)) (node (lf 2105567) (lf 7305793448880598712356) (lf 2105567) (lf 2105567))) (node (node (lf 8117414157133615939724) (lf 1116976278525575192) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 680003) (lf 9150593984532266614870) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 1004418178912763974) (lf 1925315) (lf 1925315)) (node (lf 3440927) (lf 9002902921859335503928) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13490004103) (lf 3473761) (lf 13490004103) (lf 13490004103)) (node (lf 1351817) (lf 95663149383726) (lf 1351817) (lf 1351817)) (node (lf 1495245658989871116) (lf 1004418175020449804) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 202318730371182) (lf 8560181037701221892104) (lf 202318730371182) (lf 202318730371182))) (node (node (lf 1224996691971768328) (lf 819734302656217104) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 12416491669) (lf 9298059838636526469184) (lf 12416491669) (lf 12416491669)) (node (lf 135804116066455) (lf 1044940127917113380) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058410315284664) (lf 8117315071340380995604) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6789122479188201341064) (lf 864774696439644184) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 7010609527555859234970) (lf 117653516222540) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725987057693) (lf 891813887665029176) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658034801) (lf 8117396146029278461990) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826977) (lf 8264979100320919928860) (lf 1826977) (lf 1826977)) (node (lf 1630279) (lf 666607518017028104) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 1098989367538212938) (lf 16443547845) (lf 16443547845)) (node (lf 3408175) (lf 8560235109484052758588) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 7158066364012550996100) (lf 3522881) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10805813401) (lf 927827290380402716) (lf 10805813401) (lf 10805813401)) (node (lf 4899528773) (lf 1004411577682149384) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642313) (lf 6936606350433440595976) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11476885643) (lf 3195253) (lf 11476885643) (lf 11476885643)) (node (lf 4093992973) (lf 900819986669961270) (lf 4093992973) (lf 4093992973)) (node (lf 15034073232) (lf 860288693830090772) (lf 15034073232) (lf 15034073232)) (node (lf 68727597867093) (lf 6789149493632830849036) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161207443) (lf 1008885487811330064) (lf 14161207443) (lf 14161207443)) (node (lf 135801968418983) (lf 8265105220901695832128) (lf 135801968418983) (lf 135801968418983)) (node (lf 5704851481) (lf 1004423674323501094) (lf 5704851481) (lf 5704851481)) (node (lf 68727329235005) (lf 8117450179329202356244) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8043618171440365453450) (lf 963853888912982040) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16980091067) (lf 1008919572671791182) (lf 16980091067) (lf 16980091067)) (node (lf 778331) (lf 1004418178241675324) (lf 778331) (lf 778331)) (node (lf 3326211) (lf 8117450191423830261802) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074117765) (lf 3260747) (lf 11074117765) (lf 11074117765)) (node (lf 1368227) (lf 85769423847452) (lf 1368227) (lf 1368227)) (node (lf 13490495625) (lf 1004384090159480844) (lf 13490495625) (lf 13490495625)) (node (lf 13355992209000575352874) (lf 8560027915313891016712) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 79174300680324) (lf 3408255) (lf 79174300680324) (lf 79174300680324)) (node (lf 1581201) (lf 1116992771199991862) (lf 1581201) (lf 1581201)) (node (lf 8929206034056095482002) (lf 1044940126843371540) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986667575) (lf 7748461250260765179916) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537345173) (lf 8264843990133075312664) (lf 10537345173) (lf 10537345173)) (node (lf 12416639129) (lf 927851480038883400) (lf 12416639129) (lf 12416639129)) (node (lf 121510733439179) (lf 990896932791222314) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980353213) (lf 9002812838871671652388) (lf 16980353213) (lf 16980353213))) (node (node (lf 85837127663781805736230924) (lf 1134990677303263256) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1581121) (lf 1117012562409111636) (lf 1581121) (lf 1581121)) (node (lf 942183) (lf 990899682979577924) (lf 942183) (lf 942183)) (node (lf 3522833) (lf 9003056040948131495986) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208417415) (lf 3277145) (lf 11208417415) (lf 11208417415)) (node (lf 15503646887) (lf 7084387489496965791790) (lf 15503646887) (lf 15503646887)) (node (lf 129206509461643) (lf 1004406080392364044) (lf 129206509461643) (lf 129206509461643)) (node (lf 7584211051) (lf 7305757404690416893960) (lf 7584211051) (lf 7584211051))) (node (node (lf 11745222791) (lf 684626313297985552) (lf 11745222791) (lf 11745222791)) (node (lf 12416606373) (lf 8265105217603160948794) (lf 12416606373) (lf 12416606373)) (node (lf 7852433429) (lf 1004410480049553444) (lf 7852433429) (lf 7852433429)) (node (lf 8658034793) (lf 7748542315054057996300) (lf 8658034793) (lf 8658034793))) (node (node (lf 1253401) (lf 819738700702728216) (lf 1253401) (lf 1253401)) (node (lf 136902151184537) (lf 9150566955237920948296) (lf 136902151184537) (lf 136902151184537)) (node (lf 53332555816989) (lf 945860937054306354) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056415) (lf 8560172045895129923620) (lf 2056415) (lf 2056415))) (node (node (lf 270359) (lf 7600842270470639566876) (lf 270359) (lf 270359)) (node (lf 1728707) (lf 1117015860944175200) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 1044943972181205062) (lf 7852597349) (lf 7852597349)) (node (lf 3178789) (lf 8560280143281303289912) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13490069641) (lf 3162467) (lf 13490069641) (lf 13490069641)) (node (lf 1515657) (lf 963865983540953134) (lf 1515657) (lf 1515657)) (node (lf 12322920488879339945998) (lf 1044940126306500620) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8255348851) (lf 9003001974662858768392) (lf 8255348851) (lf 8255348851))) (node (node (lf 9731940489) (lf 864770298930003984) (lf 9731940489) (lf 9731940489)) (node (lf 16443220133) (lf 981890277923455040) (lf 16443220133) (lf 16443220133)) (node (lf 1108007568553853078) (lf 1099000915631702052) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389615723) (lf 9002776801278559600660) (lf 8389615723) (lf 8389615723))) (node (node (lf 828750302635278472) (lf 8043645190834743672856) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9224227823600260169882) (lf 136347495596108) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718491165) (lf 1004418177973239864) (lf 68725718491165) (lf 68725718491165)) (node (lf 8657969217) (lf 9002893904764476096550) (lf 8657969217) (lf 8657969217))) (node (node (lf 1826971) (lf 7379562406379015110684) (lf 1826971) (lf 1826971)) (node (lf 98530627489893313900199942) (lf 1004392885984198664) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449944167) (lf 1044957723190165586) (lf 7449944167) (lf 7449944167)) (node (lf 3162419) (lf 8560181070686570725444) (lf 3162419) (lf 3162419)))))))
set_option maxRecDepth 524288 in
private def p29121 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x405a1fac3d907e942e62d490b8a1b30ee486c504187be438a1a8c351208142b610d90aca0f71e0483d509d87ba427284fc3dd213d42a634c90a8a10b0f74842505b87a2416a846c3dd211941ce1e9907283b70f640ed504b8772412a15cc3bd0571123e2d5848e85230904148429584820a52149c241052515362d3854c87db0f641f6446987ba11a2231c3dd08c511861ee8460864f0eec193432b87760caa196c3bb065912de1ef84b686ff0ee41bf437987720de21bbc3b906ed098611f8260852f090414b44bf87be12fa25cc3df097110661ed84188a0316a428044ff8b5213fa27ec5a909f90c961dd832486530eec19442db84860b6a14cc2410531106e1ed841a882f0f6c20b441387b6104a20ac3db082911961ee846488cf0f7423344bd87be12f227cc5a909f113ee2d484fa879f0edc1e745b58b4a16d22aac5a70aa915462d385508a9f169c2a745538b4e154a87fc3db21fd43f61a690fc8c2f0f7c30b50c98482432282bc5a920ad41861dd9060a22b010481a5113808640ca3eac7d503d9444601983e8915339ec1f448079152201a02dc05b0411443e88486a6a21b1a9c885c3e9221320ac45151078f8a228a882c22b02fd440e0cd9050a203015c0318444a1ff018c30c841a81bf090c387870905b5036e06f80db003d0fa61e883e8a1fb0eec3638151065143ee26284df09b63c7287cc70d0b161d0225dc3df097543de1078385030e06e287ac4d320051f4641087d0a1e71c3c1bc43f380760fca878c5210a32141c4e150ef877605441924e33a1de38cc0d881b31c2d38ce71981ad1c5143be7188e1f035e3992876c2af052543ae79084c7200d43a6795900b09a2404a86ec3d1006604c473d83e889771a6425d49fba1ba28241c189fa8977049425d4f7b9ef6293c2b68a2a9ef715c42bd8b929def26141c189709d4b3bdc75281ad1ef5439e2d2822b0f0a16d21bdc3b906f5439611585b487eb01141fa50dfa1be087c0fc81d4a1c7046c25e50e185b6007c147819906f9185e2d385a9096d184e30b86130ed90b3611d82cca1bf087c0bb50dd87120e3c56550db87be046c25d50d98e1e0dea86bc787079d43561ef84baa1a71804026862700de434644487a790e61e9a820c3b704520e941e747f5a0821fd2867c0cb05590df61dc837ca19b0ee4387837ca19706440eb50c98c9e028c14b50c78bc2189a337c66f0cd6176a1f2c3d107c9431622284890835240e48180af1419430e2948b54a1831454287851316c542fe0b781671d0542f621785e107d142ee3ad87510df542e60a984fc905721cc4154e7f83de07e40bf47c590e61f1273dc82d0f8f20543e34e719cf639fc2678e708e37173c2e8871aa16f0edc3c68231079d42d633183b501960aaa859c8b1116622421e3c773075e08741c883c6a163198c33b50af8eea0f12856c59d0efa16ba855c0c50f061db2378c3db0b5616a420d46e98dd21bc43b647ff91561ffa0c0c5db0d5a19420bec17d03e20602854c125097d0c5e1d98316a14f1e8c41250a58a06143c4ce507b875e41ea851c02907cd42861ed805d01c6106a84fc09908c542760c9818f08c5196e2d4865b003e0634104509b917a1fd284cc59d0b5e06dc84bc8750f9722cc3e550958452424e0a9817ea1231df42ce8661090219e4847d0411091031638587090bb50306060800f0189423604c8464a11707940795089831214f2843c6630cf1421604c8466a10717ac840c6450ca941fe2ce821d20f616bc83ec81d10f321ec43c507b843a0f2283cc03d2092007a1a2c15104520d140bf43f18b4e0ee438c876c83b7010c1f841d983b207bc0ed507789ce043c09950758bc6091a839c60700a2100a838c06d20df1f843d1c8ad0f4541b607f80bca0d7041405f46fd846a1f7c12346f98dfa1d4c37c50698f22208a833c03720cb03f405f5063843e05ea830c6d102ba0ca241cc8391156208a82fc83911561f7a82ec17302e2082282dc5e50066139c1f5505989a6044409950578da2057427e50558fc61f0e44687c2a0a71b94375876c803b191c2ed801d052d41463868550a09f0f7432780a308c9413617f82e51e01412e38b8378a093045c08a8208a08f13dc36950458ffe22ac44e50438b5619c424743ef87b20fba19fc151067e05da820c8bd111d20be45588388f231e444174845912e211281fc3d90be60fd281ec831107521560a982088f371e6c42a4005800a00043008400910b17ec81b47958f2a221281dc6270b7e1a82400c79b100120c63ca8830a0730f641f9503787b20fd281ac5ef07b210f41f8503387b217dc1fa47e991561fa2818c0f7205f21dc3ddc8970f75196e0ab815b003d195e32d85c70cad40b60ac8155003d40ae0a7814d003d40a606580f483d307a40f2870306da1c9440588bd115d409e1d783c681db02bc07650258a36146428189c6923f248c48f850d1235408e26084d51f993f660f881f903ad3f2e7e58fcf08da3f627e5c46f08e23f2a810c9a71726143c5c445d38bbe1b6c3504019847e00642e98260a03f07cc0fd81d6a03b13842648fdca0371d643a8819106f5406602d805f04112f765ee85190a0e2f3a5eecbdd0a062f4a80bc04107e9405626184d51e4d3a061e884dd07c938b680a8e2d0046009c7404e2da02a38b40168e16a02b009401580311c31) (ReplayFast.packedGroup 6 0x14845d950c3a182274c4c985111385430686090c317ad47b68f689bd0a2e265a8fcd1fb0a4a47e28fec55d128947ee8fd8b590a4e263a8fdc50d0a1e265a8fcc5230a16271a8fbc18d03a147d62939020a3e7048c08f8208a3e347c42b98577126947c64d48575128947be292851b169d47b62918519131947ae21f91b8a3d315cc2ba856d1485479e0c8839d03a147960c8837ca3c7088c1a790d6a3c3096415c436d86da477e4068818a32b191c14a519187424652893c21d224d1fde38387f68fb71f6c8c8508b841a1ef43e7908aa2ff45fc8eed02f01e546768ce80f2a3b7012c12b51d9842245fa8ebc7010e49470e8e181b8949f475c527857f1725475e2bb85731455475601c8082a3a7057427f51d182a613fa8d2c213234907a614581e8a0ff1dcc83f51cf8a1e2f4a3fbc28b216a1fdc1b651cd8ee2472e10680af209947263e9884ea38f065c10451c58fa206ea8e1c7cf10211fde40687f69173061c38188b9037547063e88722a37f1e5441251bd888e123a8ddc041207d46e601d83eea36f0e3c8d751b58c2a10628d9c1930b12075a8d8c129036d46be81391ad837646ae3e7881ca353033407951a7a2ba0fa28d2c661019a413232dc0bb0cb545e60c39178a3471fd433b51a1831a063c00f5179871a45e28cfc68d21b546763dd87d6a3372194425519986b642da8cbc78d0b6946560c890cca3270fdc2405191911e19da8c7c775072245b28c6c6c90ed9462e224866708fd1a4e349876ca313199c15550cb8446432a8c3c6270f2a1f828c2c71706f9460e0658663209944f61c9913ca303032c079517f8aee1dcc2d7517d851242d28bdc18722f31c0c1b651778c8e0a4a8bac5f7207121562d48854a2e71dd48b8d0270e4a45be4458818a2db0864059914aa2d704f409b801ea2d30a2c1b6516780ce03d283ec21d20f945963319148a2b702bc8ad516380820fba8a4c77f229145860f2914aa2bf091c8aec7e71059456e065828b01e642d48acd09b0f69455e38384490a79455606586630ee241328a9c57710ed4546107857720f9425e38c855490ef084405790ad212e21dc0f287bb01e544963309124a29f032c8a5514d807a02f28a5d027225203ca8a4d12f228f446433b48b98e4a1f463e888b8a15f06ec85780f2a28b054419551438ee615cc83fd07f0b5d422e84581baa28317cc1f6513fa252409a89ec775204d44ee0c98552a273198423f51378c32106289ac1890ad644ce380853ca12f084484b50eb8f8e2182457c7031166198c145888f2136202c87582aa83d31c0c39281e9115e426c1555131833a1c642a9467b825206e233ac67b0e8a19d2897c20f225b1dfc813512b8e9219da894c7bd10391fc681382a50fe2206a893c781204d425e8569097037541f63c0902720fa16ba892c0cd08fd448e4468678a243061c0dd511f8132030a88ec70d0aa5446e33083f90901446640f889aa22f1e3c41150ed816a0a92875c1e506d943862d790d390f22262867c7bf01e942f633382aca167083405881bb01ee42be3dd87cca1471e6c4145099a1661c92844c20102fd41fe392888b10e941de856902f01e940c681890aca0eb07b43ee504d81e619dc3dfc7bf113540ee2f2910ca053101c27f4e81819a03d2461c24321c106062f881809183177c81d48bf8852434a45ec211213122ee87d90ea91671dc4858401d848200721d7c3af20fd03b610680ec916300a485e48ad847e43b2455c3b5219d229e1d790ae91430f4485148978b3e422244ac23520e921ee019907690e70bf482642c984760b221e4c3af07910aae1da82aa88b30f5422c4869843240a22d7c59d0b5d0ff61e983fc88070f4c201431987660c6212bc23704ad095611b825484a708dc12942ad876a0ab2154c3b5055111561ea845486d30ec41b44247846a091a167c23b059d0b2e11d82ca878b0ebc1e243c3875e0f0a1e0c3af07810f9e1e883e6904300cc74043e387a20f8a1f5c3d107d512be1eb84ae87ff0f4c1ff440187a61002202c3d3080912b61eb84ac8a7b167c29e447f8b4611fa3e9c8210fa502464108090903f208440f48139042204a3fec8210ff91efe41087be83db21ec0f647cf90f61f3a423c87b108d213643d884c902b21ec43447bd90f61ef2005c81500151f9e40a87e68f6720543d947a9902a1ea2402c81510091e76439879c90af21cc42b479f912e1e7a446c89711291fee44b87fa8fe3225c3f8488b916622c2432c8b310c9210e4598842901b22cc40647ef91661fba3edc8bd0fb51eae45e87aa90c722f44314849917a2122405c8bd1015220644688a090e32234438485f911a217a404c88d101121be453886e907b229c41e47af914e1eba42ec8ad10b91f6645587d88f1f22ac3c74851915621423a7c8c30e9d21fe45f874e8fbb23043a747db91761d3a31fc88b0c7d170e44085c28fb321fc2e141ed8fb607b23ebc7d903d91f4e3ee81ec8f5b1f5c0f647ab8fa607b2048c7ad01211e7e3d5809080171e7c005479d8f3a002a3ccc79900151e5e3cb800a8f271e4c005478f8f1e002a881c043206d0dae1d8836a86db0ec41b6453b8b3e14ea240c5a30901114e1ea845288af0f5422b44b187ae12c280ac4dd202943ce2d39102a1cb0ee487943f387b20fca828c5a720a1435e1db90d6a1c71694872501787b2)) (q (ReplayFast.packedGroup 6 0xeec1de9037001a0044021803b04c22fd460d85d121aa309427584c716ed23168108b8523ea267a307c63d08a90fd6633895507ea183a3d1c9a70f2740d455643f5a2060fd403283ed087a41bc20e8c91118a1e4c92288dd02ce1e8c0b392450eb21d9c6ee8ce11baa131c687868f0de6378c36c89a68f47491402684eb00de37f467587a30fc2225246eccb709d632b23c9c793118b009c0128c8a8f2732441f6843d00ca41bc6ad84eb083a13a43c98cbf1916178c462816f04d6327a462c8bf0a0e26723c9c04d07a60ee41de816712d22534462806f0f461f8446e8d63021e1e4c14580850522351246ec8dd112a33ec675868d21aa498600890369ab71d643b38ddd195a33846ad802502ce340428389a7247b0d5c37d502189d2408428685151345461e2e78464a22b14d4512503586620cd4582460f92aa0eec1de90350c1e4216130800d206d40d6032903520df080c0fa910302f140d6633876712aa324410184ff133e059c0b7903516ee14841ab8b88a06b1d643b386fb193e2e248898b2a98cf319c4aa4cc98bbe33226afc4030b7e12ba69cc5e3230e2252692c9cd0ab6274a68ed06f00dd23762ef86d9117d07b62d180d503d9236e46d833311b9343e1dc83bb02ce34046ad82db021648f2680c10f24793326341925098cf324410183b903ea0eec3b383bd07ea40dc1f6800d001e004401080430076010413085cf0ba217f431682991992119424984ff02f243546808c3b18e6319c5f7816709d6131c4da4d018ece080c27f8d391a3a0f4c68080871a1e0a745fd4d0187a643546028d3d1a1e13ac26380a9123533261dc83bb05b6332468083d5011234746928d0f1a7334d414e8ce09a4b2fec690c29d18093476645829d1929343e02683b907760b6c20e8d0f199a334411c810f0f1e059c3d0806e9a1f01341dc83bb05b608d468787910f1e100c088810f09d243546af4d0f8f4202cc0364d019a720a746734cc998fe30ec6338c5118da2fbc6208c4d07a608ec087804d011e22543ce87e499230eec1de8c018c32018c1304b2b96561b8c36e8e109657360c36c8d8692e719148424955a4da343c6808c9112aa4984690495592aa33242f18c010fc622049368d0f12e634746808c912226349459584d7188f1b643534c0192aa33246008c47005a3404648926d1a1e010c81a88951a4130066808c9124da343c8898d251656255466491151a42178c4b98d1d09ae1b6435388a50fce49c40138c00a4e3255444a8cc8a4db25cc68e926d08e2311c937c3bd076e0414160526d92e6347426a8955199249ae01a85e924d3457c1f552678fce091a932d1ab0371498e0b7806ea4c317bc881504f8906413a92fc4eb176d494e30083fc9a3314fc8424d019a0225cc9294d0b80b21062681c08f0c7a115a680cd031a3a25ce4aa8cc907720edc4b992431a16340414e8c470e7e073c1d54d0392aa3324018925f1a4a179c123925f1a4a2cac4aa8cc90bce346401887e50fc61f144408d02a4bf25cc685925d8e76195a92dc5f724b310fc1f9525782d204c2681c1330d521c7468152558e7a0eaa929c4d91a3930068f58c00a4a31b6426f86a69a0f0684683524f8bee405a926ca59066a252a681c1a107720edc0d88d02a49710f41f652498d1a1aea681c3ab1a152cae3418b2b1a053466088810f1a32491468152478bde0fb2922c3b907764906092869905b53bde32286509a0f1c741d54b2b87720eec33e868105b6049468c497392aa332414d924492e32cac19a8a9a92ab09e4920923f1a0209d468383b90eb20eec3b383b71a422554648830305d60bf469286f51a06342c36d89fb06ca2a3c09f8acb06623bda4aad241247e340413a8d0704060ee40fa83bb076e049c923897105da0bfc6818d0b06ca09dc600817702ca255419983911dee1ad44b94971824e3484920923f1a0209d4683820307721d640fa8767077a349437a86db04ee30040bb816512a60a2c4b8524784ee049c920923f1a0209d46838203077207d41de83b7180205dc0b289650516252a91fc3b9077a48fa920c2751a0e080c3ac81f50ece0edc92382fd05fe3244692924104f2348437a86db04ee30040bb81651309490692082791a414906623924705fa324401582ff1a4a0b9468182751a0e177c26f9240a48f311c685829f248b3404921c3b9077a45da920c683021e490416688030ffe1f1444e8131066e1a9a920c333066204c488386a6a47f025c148523d8262415444a523b885218040268402a47317dc1f95237810205fa91ac031246704c482a8246a463108430090c6a45f0ef41db82c0a45b183420c522b8d0e044c257522985061bea912c107010511062209224a44f1a0c35352258bde0fca911c68d2081452e3bf86978432452a349c6970d2548863818724a43f02c410681baa43b08ac0a985b524371d4c27f52198f1e1f0409852178c8e194290ac15302f1484e21590c6a423009c2f3920f80de41bc123520d809600a403790a707c903663c486f681af035c06c801ea2531e249044185a2520f22056c0ad030a06ea1b5c1870e060daa905c7730aba16ba904c2250b6946a610d91a8a40f0e54145917aa40b17a41f448b9871a22e2901d02d003e0b4c19452018cc219da83cc097048241e25e3c56b0aca2f1a8ffc335028e1af418c51fb8a2a) (ReplayFast.packedGroup 6 0x18d26bec41d1af930a601a82470fca20ac3d387df0fd20b8431f85c90ba230a420e86d51afb0914002824d0c6a0a1a614c11905de491400283e9165630a465b8d4f809601ba65bcc25099e30d2614c03d000a057c19a814504ae072c0258c2909923092595c2e1248a0b0c6a784cf1af922568fa8035196e0bbc17088950fc21e5400286030c3a10ac5954df5899e1a9a6adc4cf1a7b1b6c3534cb7a3ea091492283b9077634f465b8c3b1ab6133c662868f05b6004400d82e31bea41945fa4df5800a18741268065050d356e01a83d124222fd46ad88b09bab00d444a87e51056352269ed1f5006a22543f2882b1a7a139c6a4c42b07d134f601a88950fca20ac3e283d1248a0ee41dd8d3d18e6321408884d10d1e22c41f4813105b62fbc20e815f0022005c9124d3d806a22543f2882b0f8a375491f83d1248a0ee41dd8d3d1a920444268868f026622c416d81a1180a004400d906c9bab00d40028895248a37d46ea8e010022006c1718d7d20ca3094025842f241d49b60d0923c9beb1f943e280050c060ee41dd811109a204cc0d08df505b648f6008801b020a02f26fac67d0d1e0f4400282370fbe21443ec84b10c7a14cc4b98df4a4230ef41db80fd058147d69378c60a2bb14d422b506f81ce48ba6fecc61053a34c26f1c6e30c4d37766ee8029004631826eecc15005e2fba6ecc68d21a9353e6c382ef1a9d2556123915d07cd00164aa826f00092a46548833515e90a662ea82989bab0ee41dd924505b61a3c7004dad821e0444668ccd1248a33aa656c087011234c46878db2800b25541318004992300a441688250f521e540378335218d0fd63d4806e87571e9c93c400587ea001400cc0190bc6178466d40199b8a17a467b400587ea255400280191b8a32441d547ad900e1eb2648c26b12a90eae6c18035192237743ac8767048e1f94415826d185e0134211920f07d20f9c65f83ab0dea0c046d29243053635121d5c3b9076e32b4703927d1c22133c6fe9245060e1cfc0e683aa995b11c460dd26f18fd00663ac8767247a00621b3c5cf0ca1015e21790c6803325541fa800500320d9c1e88035048e1f943f0882b0f2a015c45884e709c2133c135842f0d3a32441dd83bd183617f43008261195a37646ea800d0092005c908924502be0c1c0e68144983710bc34e8b2b9656431a02bc00507760ef402b869d1922306c939826b24ed0d9e4aa83f51b5a0d9c1234dad8fc21e544aa8c9107ea36b430083bb077a378c3138429182a015e02b816b04c140d6187863f060d378e93a8954803325541fa8c9120de006269acd310536363200cc01912aa0fd40028dcb0be21b8439d8d8d0caa191c678c29b1a611b862f8927a86cf009c8fa401992aa0fd40028c91006a091c3f2882b07d200646f192431a6a0d9c65683010536364a1b3c5f109a2138c6ea8dd90d1a0d9a0b5c5c50b9e195200cc95507ea00143008035048e1f9441583e707d21e9c3ef8791003209b40b5463f87720eec146c11905b505ae61a927d185211c4048d26f17dd006602692790a12100a002ccdb19ee0f44048800500321e4441186e119f649f4678826d17f61354458401999b6024467b8005192233842108019191600cc31f882d0f8e1ea481a8cf109c60a3467d816b24d90a366788c8b07720eec1de85f124fe09842e785d10ca21cec66b81b1051a04ca93fcc8b1922338402b8bfb24f20594936c26b19a940d666d80912502336c0488cf7000a1b866488ce10db248c200cccdb012233dc0028c9119c2006467886e119aa49f40b58cfa8dc332446708cdb19ee108413882fb19f6111426d86d9169d00666488ce1084240d400c8cfb09c20fa4414888102d6335417082f319a2335c341871f0d5105ae36d9230803340d46488ce1084218041dd83b705f6006466a882d0f5209b45fd804d080248c4312927900da1b843308335066e05ac0668a9308e24132002cc9119c233dc210888311121e44415863f191649fc678801919f613841f483e3005e00142358c4108f6339c846c645211900666488ce107760ef400c823f0be240d41f483e7099211ac2388ceb19ce3104346811b0c8a026401e85db003e01249365035805240d293fcc9119c233dc2108889105618fc645888324fe4a0667d927d8be249f293fc79119223384210860107a21d840fe83bb077a136c45883e907c62fec000802f000a015c13884031882098466a84e90ba249b436d90db19ce15542248bbea4fb1ce493dc6bb0e0b175432c463f80660fa426884e709c633ac67d8cf10d1a11462f883678e721aea146c10b021e0b6c668409186ae0242054c8810d4d024636a8c9119c233dc3ac876719aa1bd43579035084218041e88029009a22fc91881651106222464587910ffe1e9c41582ef06021004201806d07ce334466b80cd09d208ec86d8ceb0d0e044c3ec82cf0f1e199414684510e0a0d9c05480910c7d49ce01a9273048d49e6026806ea4ef30d436d8c0ca41f00c40b2920ea4eb1b6c1358d70a4e71f843ca9230a34f469c123506fa0de36b421491f4a0df3244210842f20dd49c604b8298a4db173c2fe908d08f610028fac26d182941be1368c1aa06b09b45fd4d5b905a1f9c44a4d0f87720ef432780a305310fd62f983f498cf1f9c46ec02711290fd64aa8c6707ea1d9c648820309fe))) (q (q (ReplayFast.packedGroup 6 0xcc26e83e9104a1e5456f8c890db245c256fcc83187e00cc8fe85e109ba0fa4412879522e230fc01991fd0bc213741f4882d0f8e49d43af85a50b5207fc3718c5b05ea0b8c098813318be0dec293851507122b7a93ac5a90b4e042c088810f18ee314c34c84bea4e716a42d39266a4e31a3430b526d83a21642933c11b0971495e1ef90a8a4ab1cfc0e68592a34b20943ca882d0f52208c3c8860115ba013431291a500d9494663590ff189548962d385ab24231914230520f8b4a169c39f858ea3fb16a42d5841d085e10845f98c6b235f016420a51718bc216a42d5923118d643fc62586030c4e1074217841500b22fca8b0c7850b1a48228aec57f016208343b8839322c246ba89bc719033a0df2851c7750e0245c2342c6850e060b3a835c063226d378e1cf90d89b7f24f48fe893e9b430d241954d9da37e18926ccc42b0bc2378a6c9c5df24a1354e044846f22b934d630684168d431b64350485790ae200a694c4af000e100a683c4a30aae341a68cc70d0a99341e2a6853508de2de2678c53516f133ae323865488cb19142324ce7933a328e2938b7a8c431b643104c4d8c9e119a18ac315059d311e2c781930b3130ee2c7859917cb064c2aa4ae58c06012c12a4ae19102311a56ec601085201342004a9b8c06476a54bc495082d27f63e381309147171c2e28483082e00542324859805a009c7104315862a091a127c24f060231723ebc53f20811f16142817a8f3f1e042d7463f8bd20b1601a8246819f16ec067863f05890c563ff87de858b31841298d57194e043c3e283150f3e0b1417a8dca858b00c42f382c4862b329c1dc83b709be136418a8dca8f8b329c1dc83b70d06372c3e284d9062b0c546df47c58d06372c17a879f994e001410181f5077635c40bd83130f3d18fe06785bb04a6001410181f5077649bc6288c3b0c7e315c189817b09ba1e7e0b4895e8c7f137431f82f5190918fe1298c51021e17a401a8683058b0b14123444d841e46ba1d6c10501810c560e79254858b0ee41db87e50fc61f1444081331a0e1aa2128c1130d0e12c2067c5bb04a6033c6c68c5d194600d42f48d53021e091c3ef87e510560944607827f0609094691f8d2f07a2001411b804b0f1e02140478d990c8a119412883e90846120c6c9425189a2138c6ce8d191b41033e2dd80cf049f0a6c9218c4c819f16ec12980cf247e33c20d4c16700dd033e18280cf053618fa067c0cf09ba21620d2c5f11ded033e2f4803510b20a6c123810f07a2001411b83ad07760ef41db87df0fca1f14415813302620fa41f581a9034a228c1c28a9714d20c541628251049e1f643c78637089a033c54d879f17ca1f5a451c3b906ae14a456e4859a47e0a6c64a463fa47e34a2045cae115ca157c4fe404f8ef60f22005c2370116013c00545c38b8e175435d45bba4de3102129c3b90776094c69a8c410b7633ec34782db0022006c83545bb84a634d462085bb247e33322ddc253248a34d467586810b76310466d84cf1afa18fc64583b907760b6c008810b003600cc2e189730a6612c442c87c72145170e67584cf0d02228c35386d500660f44002823719ce18f490788290b860fa42fe8603083a380467b520f80661f0c85148a38066133c45187c5214704cc0d080c29afb17542e486549a6b0bb469a926f190934d6175926f1a6a09d462b4d3585ca07d40fe8c5d03a20cbc34e83b90eb21d9c1db827918fe1f0637a86db13f516ee12985bb0bbe17946e2827919b516ee129924507720eec69a85e10f821a3c16d82ed05de042c67585bb19151f0667d82791c2116ee26880330bc216e42dd8005046e0ee41dd868f05c60b6c00b82ed19ee310466a923f199a495c3e08851095e12c4274853312e6339c047878f009601445fd8ce10c1a10ec20c4d3599b60bb46e5425384a617a42f38c611b960ba491f8d3484a7094c9174c7383420302614c3e9184b428c25748958036004405f425384a622540828c3a912b001463980e7185200d444a9245048e1f943f187c50f4e22045958d7d241e484426880fd18494846002803501ce091c3f287a716561f1401a80fd248a0ee41dd8c25186a0444347813324da0b6a907d24509ce03f461281110d0204c435383bb076e419619a8337152d35f6002803501ce091c3f287a7165631fc1418bee98e730a401a8253248a04146398c3b18ae35f41718c849c0317ac31a4c2984a649146308db9194e00c49178c291afb091c34084d302221f7c3f287e310a21f1444084af026214543534c2981ce00c40028dcb05c635c412387e50f4e2cac07e8c149657012c0b2806884a7225431f85d505ce094c6308d8d153633c2129c03504a6181693388a484a700d431f85c90cfa1744177924504a631fc6398c85099e1a9c12386d50fca20ac83283e884a718fc177924504a618146148b2a996f0ccc19b8946985319f4354871d0e0b17243824b2b8506384254dc3b9077a49c2302c4db1535094e170863f0b92175433e85d105de491412986050d461c7432c46058c0a2a6e2618e008c0b00d412387e510561d643b383e90dee35f2129c6d5006a0eec170863f0b9217441778245248a00141db82470fbe1f943f487a7105630a4302906d20ca0fa45958cb7009601b40378213066a0cdc12980cb15361ddc826506d800a09341435065883a) (ReplayFast.packedGroup 6 0x361482c4bdd894e46942f98cc3136749640b38c3290f7041424d486b8a1e2f12433c79b0f311f4e3e984a702be16a44d98b76902716a42d384b90c2e005c2e886f08fa738543e984df19851f4e70a9273098a37fa342c52723f5002e34187c70bca0f4443d810f0d521a9c10581890d0a0b3c166856b0a760e340a3886710d6201c40987d323fe002c8bd4bd189ce133c5ee8cc293ab16a42d590208f4b275420f8de086cf17141b344a7894e320c2d485a717a237fc1ef90a924e612e430b92711aca330c008810b002e174433e85c91c2a1bc46f08d231c1613949128df30f4a16ac81b8dc90bca11ac86e83f916d5348e2d285a7237642442c785911b921c740d085e50d52441c43d4bd1894e320c2d285a717a238543408d231c1646ec2c785911b921c740d081cb0bca133c66180331b0a04d2691cbd11c2a48946f987a50a6a132c6914bd1a44a37cc3d285a50b4e24dc7058535098213ac5dd8de10a162d242198b7908d63722253d2251be6169c25389371c1611bc5e88dc924e237fc29a84c916f1408602c843508292f4649b85f1244a37cc705846f014e16a40fb81ff0b4e40dc88980111986074c25c81af222a37fa49bc73917a1129e9128df3011238548108e0b22e249cc6ff84a7234a3724267802f0bca462449b8822a34b17cc881518988da0faa253d2731bfe1e9425384ab1a4716942d38bbb0eae1d94379850d177d24de2d585a90f4a13ac6f090ff1a4608dc9128df307aa24dc3c78049009610540408c32a2e3029c2d281f703fe169c2c8920f03a142462d485a709ce134c6e48dff207e004425c5021a042489470a92731bfe132c6f9875f1a0d408649b820503ee0d540bd49fd93fa20b2234c5a70b56028c32784689b4f1cf42c94cf98b4a169c2c84bdda4e637fa4eac5a90b561074216841500b230ca49bc9370e3a27545e8c5a50b4e163a585c4332071034e2d385ab08c6118400785c7206d034606880d30f1d273e88483ea926f27542d38937139e1ce45e84937a44a37cc49b87a50b5649cc5ee84a51bfd26ce3ab85a50eca2c2a49bc5a70b5648946f98937139e26cc22489a8926f330c9128df313aa169c2d587390e7e385449b91bb1b92139c4db8bdd933a11244d54bd18b4a169c4e587a50eae1d943798cf896171bcc81049379b4e330c0fb81ff0b4e16ac64181d1035a24d449e8449126d27564ea8e0b0b4e2c2c70585a50b4e2f744e54b0b8aba42424eace0b0b4a169c5e889cf16162752891c5a50b4e45c283dc5a90b4e495a6dfc47107d533e628689cc97a32f44705875f0eae07dc0ff8cf90e820bec0ea918899f31c7416e873b05e60bc46b28e15198633e4087868309ca179c01881311b0b441c3544bd19c161d7c3ab87650b4e36fc37a8bd10e820ea483d8d85139a157c4a14d859b0a36fc36e8e14a0f716942d3893f139615944dc4bd19c1616945e88e0b0b4a169c8914dbf9c1616942d3907b231236fc8d289cb0aee273a8d2c55f0ad627528c4c5a50b4e1ac430b8dff098245c64db89b90abe24e283dce0b03ee07fc2d3907b03ae07549398dff12e637cc2608535136d41ee2d285a7075241ec891c9cb139e42462b789b6a0f716945e8cbd113aa2f762b189b897a31574585c559137d2b7e06a91888f4b16942d485a717a21e947058adf179e15845c24adf9c1616a42d3856d0ab22e0a3d2cbd10f4a2b7c5ee8dc91616169c2d2813f0b212f7610281f723d605fa5e8d1230b4e16a45d885ab173611245bb4ba9842241ec2d74b0b9616330a5c3ce7b02592c7642e882491c7072c06047a58b4a16ac24f88e30b4a16ac3d2849900fa169c2d4820503ee05e458e8dc924e62ec42618dfe963b16a42d385a50eae1d9488986f317ba2ec23d2c5a50b5216ac3d28ba722e22e123d2c8e3040a16940fb85ab093201f43d281789617139c2688e1524e237fa3d2cb870efa16a42d385ab0f4a427c6f98b0b08922c742ac8b76963b16ac2d3909f1be62c2c22480a7024e16a470581cb117a288a585c0a7024e16a42d58b6d0ab6382c0e58a31117b062445e47a591c616942d5849900fa30cc20e8b870efa039c19785a919061e945b6855b075e0d6c58547a58efa16a40fb81ff0cc219e444c889b10f2207c3d285af2416155c2ad855f17162c7451183a703ad1e963be86610cf22264426802303c20844848847f009a1124044806b016e1ebc3d24b878b52169c2d58ba9170e2f448b8c449224748946f9510d8efa42b483dd0d30cf12c762d485a720f62c742ac8b10a183448c40d48e384ea33e42d485a5138616ac4d6832f138a19843be86791132226c3de881f20f625f41e582bf1b4e238c15091a895bf16ac2d489ad0b4e2704912899f089237ca443c6d50b4a16a429390c082db320c2f091fd15be49ec44386e318b644341f48c830dc6316c13f882d104a1e543d488230fd2320c36f85a90b562fcc0b690ff18d6469493c416d97e6320c36f8c4b0c06012c12a862500de01b4065866302da4132886c0350052311413d8bf2910f2b7c93d8887190647f42f09171111220ac88683e8a4f7130c93bd27318ed443601a83031889221e56f8c8323fa178464484db0db249dc8868035110e311293bc5a90b4e19f43408c7718bf046c25f48878bc20bac629868322e21a9c440888695bf320c8fe85e1187e)) (q (ReplayFast.packedGroup 6 0x7fc3e08c3f01160bfc0ea83ac811700743e085a7187e25cc65a803f197a129c3ab8765198e022c17282f11936328437a823b0d060b7c1d4865685bf1b6c2ef83d50a7216940618f7b149e025c2e98c9917f22272045c01d0f82331c61f803f197a1d7c0fb81ff03aa3294061809719320df416f808b19351f06181875705fa1d7c3a0865685bf331c253875f0eae07dc0ff876505ca0b7c0ea8ca506fa32841e787c081171d7c3ab85a503ee07fc2d383810e3e0d940ea874101150076912801c900746fc863440188021084658474f858209ac15c46f182260b3a34dc42f1141186e0e685a50b4e369a1fdc42f1921007637883fb234a00740168d28803b129c8d28d5b24e61d7c0ff87651006272c17e85f5060609d4175886704c609dc34d837b104620a441287e911021e5400e8d8b1ad2349c61c83131535007625391a51ab649cc3a784a7003a186c21790c70b7e180c35384cf1a35186e609829f180d007625387690b521d942d58647003a0a5c2fe861b002a189c20e8414939716942d392551006272c9398cef094e46946ad8cd9053e333c686886719fe20a4267868115c134363238c938e7217c432949cb926e0a8440184a7234a356c93985a50b4e219c4e592551b55272e4148881094e272c17988250f2a16a42d586d92462365c87f8d0d0c06484a4e5c4a7234a356c9398c931b3e272c6b74c938b4a169c92a4803a34a49cc2d285a71b6e0f54044880319be0a8492a8d90900736f412282eb04c609dc6ac8c931a26306411d81131006012c3ce4d5b8bc617842ef8cdf0606373a694c02f0046337c13b8c189a0f191c14b4c939b7a337c6ac81130d0e09d41318d75059a0c4c6894bf98c7a1f62433c4a710ce2fe46f484cf1bf12fe64d984a690cf16942d5918907d2219c20e849b820e126a5f6c6030c022f7666590ff19c9272e3408d5a936711b421583e690cf37a46db8c231bf20f5c26788b08fa716942d38bdd0fa51ff62d285ab09311bc68b883fa880316a42d5841d085e105402c8bf887f7029c0fb81ff1a0e0fec65e81d3080114e62d485ab0c06180464990ff1961100666384a70eae16943b286f30db2135c29c8bc50abe29021fdcd0707f6100437887fd08de49cc3ab87650b4e1bcc433853509822efa433ce0509ae2dfa3fec3fb1a0e100437892730b4a16a42d387fd1c0a130481047fd8db2129a3a7c6d90dc6362a378c4a71bf21d3c36c86f08e9f1d5c3b286f28de337e49398de90996129c9398de90de22d3c2188425184627546e946f18b5210cc92f8dd28dbf16a42d586030c02345c87f8dd28357472423f40eb88e200bc0d580eb016d16f62e085bd1a511b5e2d485ab0c06180431ccd1321fe36c2128c3d504a2044c433440187f6341c25387570eca1bcc2008db71b9e1b6426b85390a6a18969398dbc8a73169c5df45378a7214dc83a44018eca341c3ab86f307f6129c20086d91365100625384010c06180470a4401894e10ac01785e109aa36fc411882f1bf237fc4128795105a1ea43c883d10eca1d5c37985a90b4e26cc36f86d70dc6362c82c8e0b0ba218941ef90a907ee35a411d87d90802349c31c888704e249e461c463984e21112200c3f70b4a169c83984010a1a145422789cb16b605d4222462597da1fa425385a90b3616ac70a8de7046e1f6431e86390c761d3c3fe84130de210e40248c390c4a01b485a8254a0b316942d485a71c0a408629a8bbb0a1a2ec270ac5a90b56349c87f8de6936726cc6fc84d524e6169c7028535177d382e2d485a718bd37fe2d485a70b8219f46a98c5f1c0926ce01785e10b4a169c2708dbf105222045df8bc50aba1aaa1fdcd0707f512ae61689d51bb50fee1fd8021005e008c0168dc3185a33d42fd89b287f7383c9398dfb0d02129c2ef8def011237fc8d28dc3099e11b42d485a70b562ddc5bc8b6b07d612ac22783fb104537fe11a823b19ea0bac6b04de18b5216ac30186011acb347c87f8dda9a471cec6d14d079a46444c6838d64998701242d485ab21fe105468f8439009630b21fdc82f07aa11543c787d900920fec6614d65860633d414e82a11a86320c6d14d079bc2341c26a8d649be71cec90b4dc98b4a169c2b285711719359623780a71b91341e2379271014e1d7c2d281f703fe169c6de85351a0e2e342b78571171e35945124de19b6e029c6f7847124e237a42648dc98b4a07dc0ff85a716f22dec2ae855f170228846b2c73b03ad348e65a8cbd24e232e43af8d0724e2130465c42518a6a0942661c5fd0de2376a641c6470be21cec3294c338b4e16ac84f486b986616942d4886b176d30ce2d285a90d091f4e92785a503ee07fc2d3911324d91e9628d8b9a894f1f4c3d28dc9094e444c66149b3887e40e2253c7d30f4a37242fb89b3094d2f7639e858e8f4b1f4c9388dff09861e92200c0510c0e10023d2c7a517ba1f4c9388dff094e16942d48c83176613ac6f08d231986059c21c8c329a471d943ab8c830b4a16a425391fb178a1bec17d87d29907129c2d285a90b4e143c5d88c83177215742c78e0a9907129c28785a90a4e2edc35a87d297bb129c2d285a917a32d1c2878b4a8fa716942d485a71c2a1f4c5ee8dc9244a17946f9846b08da382c6418bd10b22163c0d081cb0e3a330c01990211bfe0f7c85486171aca19f469150218d02) (ReplayFast.packedGroup 6 0x13ac2f180d1084a034c1fb85a50b5218741368c19088a009c5aa8b470a36146445f40d381a208140fb861d084a14e42de8d130bf2049c25884ed180605e406945f98b52169c2d5801d0802312c9398c331a36345c2758b4116a6112459945bd81a21094257861d0bc217e431c808b0802332c11a8c1307a613ac26183e910461e4442885bd0fb21a043438d2705de341231cc61d0bf2178429c80d1084a16a425883e91052220431c8d1b09d62d1a31cc5a90b4e18e22fcc033006a022c66545dd80020fa229cc5390bba312a29cc5391a261784068861d244a345c2d485a7003a00ac4d9846d096220a444085f91a3618e61ef90a924e234146648d268bf313ac5bb45dd8a7203441fb861d088a16de2d285ab01fe127a29cc5392376312a29cc20503ee07fc30e80a7003a049c25885391a3e074c21f81af180605e40b389388a73187400e812722e113b601d84b101a210943ab87650c3a45d43798b4f0db2349a258c4b109da137426f8dce89db131c258927109ba36f2258c5f324b203442d485a70952405c2589261097112c625884c7184d12c60938e2d0962131c67744b1809a10a425785e302ce49e445f87a10f22141c20144a9808a2212068cbc717ba03442f08639008a177481b40d181a234545e3826317b9113e0bc844501a7059c4c640d18c3a2f1c5ee808b17c6307c257881319220f5c25880d3008a0342069cbc717ba187404580d31c2a17e4258881319220f5c5f18c1f095e2c2c068c6391162208c41687c707ae16dc60f8025024e14e410285a50b5207dc2cd85a70b5605e40b389b5137226ac4db88c7025a12a427680d10fb20624108844f0cca06aa069c813192218745e38bdd0116134c4098c9107ae1b641ed86df0d3a16ac2d490ff0eae1d9430e86f317c6307c25780d30862189a069c5ab1746169c5df88d717c6307c257888311121f64415844f1162345c069863897bb16a42d58bdc978f18745f38401178e49cc6484bc787ae2f9c5e3861d08022f8c60f8c070fca20ac45891a50c71301e5f188dd183d18e62d485ab0c712f1e30e801d180e10042d285a90b4e16ac9398c91178e43fc61c8db1099232d46ed4c398c3a0074603840124e632442d585a9178e43fc8898e15099e46ec6d84bc78c3a10049398c91178e131470a4bc78c3a10049398c91003a301c2d285a7249e344c2648cb51a3d16de088810f178e324434c85b697cf2f8c60f80270bc6059c2588d010b6e41ec6488111246512c626f84c709612f8e4ea8c3e978f16a42d3810b022212fc6484ae1839245324eac439149d1b7e2d485a70d021a0c64890a90b6d1b5e01882468b7f13448c445b78b5216ac64d44b18962385229cc5a90b562f9c87f8be2895f14e43008603095e385436c87650c3a1d5c3798c390dbe0d544de45398eca18743ab84af0de630e443544af8c02180c25784b1a4e23242257c4af18721b7c30086030b6e0be417d8ae10a7200c4088923302ce307c4ea82711a2912be36b842b1872180430185b70c3a323c6f084af0116375457044af8b6e16fc2d28111006643741f4886b104620b442887c7095e12c4099850f0d6a2f1a647c5a50b4e323c088803321ba0fa4435882d0f8e04cc0d086b50b25323e2d285a7003a100465a8c06987318043018c8f1c2a49c461c8c9109861b5a647c6010c06187426284df1942324261cc6010c0618749388c91098e00749278c068dbf1804301861d193200746038ca519221b7c26184c50dae493c70a46df8c0618046528c911872187464c808b15c2100400e8c07007a1b8c3b287570df616dc2df85a50b4e375436b8c330dbe32c470a8c8f113a229442887e7048e000c25885351bc232d60e58590996308140fb85f7207221ac91b89bc994b187464c8ca1a4e6100264dcd5d21fe341264cc20503ee049c0bd86010c0630e40b487650c3a1d5c37d86e30b4a274c2d489c70a0626f2648c5a90b56346c87f8dd6991f16dc2df8d3c987f09b468a4c1f8b5216ac60f90ff180530e62d485ab1af243fc6844c13a4e6346a603c5a90b5649425fcc7e90f412fb601a91a695c316a42d58bec8b2b00742ca816d8c2e05b2527c5a90b5646ba45ec7a9106d174e264846b19e105b60b68c648b2b444c200c08b003a129c61f8c8f080216542f18401237632ac01a915f0ba5185e2d285ab1179174e2d38973196a0f9c23589371979100620e840122c632aa2caccc7003a30fc253808b191e178c2ca8cab006a174c2e491a7099e185c65c45d3991e00d466385d30b4e25cc65a85e30b52293c1f383e908d6133c65e8cb9241e0f7c854830c949f169c4b98cb507aa178c11a853910461f6431e8ceb1931165600e91bb187d022e045859513971ce432b459584ea165245ec105093d174e2d485a70d021a0c65c92571935165625388bd0ba6022c3ab87650dea331c65086db007e16942d38595039e0c2483d8cb90d02163c2ef85390e3a1a8c8dd889f19561e5420090c68b2b1d7c3ab85a503ee07fc2d3859501861cfc04b8ca5079e0df44fd48bd8116174c0e58cf890f7200c1f148678b4a16ac43d47c1803a16942d485a716b2284c5a98b550ef222f22e9c01d187e09d425382050eae1d9462d82630656312c18186f519121b6c1818c8924e631dc2628ab706260bac62942df843640c2045c01d03ee)))) (q (q (q (ReplayFast.packedGroup 6 0x1844209517b845e16d28b8c5c522e1430e8fc90c2a2eb26041058a04a2a71dec3bf8b64a29f453c8a985110a0e2baa862d0c50c22111282cc5eb20b145c62e38672a27b1dac3ae87690eaa44f204ac095012608228b7c05d082d455e04f8208a2a72bd42828b18a29f2c84576851d162144f63098260a247087c09f835521be075403c8075031a063c00f823d04860c12890c50d136944561688de3220f07e419440c3801a00540614c1398262f1428f8b62a1e300f406190c780360512854c5270a422c52603c35502f9219689b85908e0f168c603870710c907b60c381eca13f066414a47d18afa1f42848c6410ca521fe0c8839d05a20dea432c86510fd41d63b587690386050c06b8208a0b3182431a50318c82195231cc66d0c710b6616c837a8d5f0d5c35780d8a05f09641a58d28a04b00f40a2502189fa13e40ad841687bf090c1ef86990bb5405e31986fa9ec70b541944f579ec6108c7af4e158a3a2c526d0c4ff1b4213e2705c09b052937fe603919b181520362aa81f90a011f4639187d103711f5640687d486d31c0c1b44de7825206f2667c357199d37862c5913a9bab15fc0de87d10e51374e16890609b93013491d88bd917a01b26dfcdbf16ca147c5e44dbf8a5214845a64cdf99be2d842948bde957f0cdc1988abe9b4f0cf41874da182ae12f26cec2d11bc5365e05a85751b2d0c5e0a383169b330b0c18b4d9784220e24890454d8aa615340cb90d4972f15d45cb4d918b0e154a18cc8070631229e453916f23ad35be21784291ead35760ad82609ab7143c5da4d3d806a0faa202c607080934d60ce8195097934a60ae832a81df40bc0774d27841e0e4c4534d1b90ca206268bd1f3097907760c491c523ad06fe1b7830a837b06f40ee81be95472bcc5518331132934565e48b1706662ad2689c5110a3a26d2680cd0113ae2f2428d8bde9a132614593851b16310dfe0ce837e9a0b012c6504d019a02274428c89ba9a03149c2908bc299e3148c4ca4cdf8a4a149c5b24cd9982647b2647c00f191d333e3aa87630d6e18c437a41cf839e0302665d0d100d932d612c832a996309645f34ca585c20742650c029194110ee21d80591a6932860368c9ba14e228264cc82b0d35324604b80be991f00540414bf9805210bc0258ae517f201b262dc22103a1312e02c8416988b36741f34c3f821e099a128c23b04a130e62ef8d3c8b7f00cc2df48af871622ba614c219229d236626d88d890cf18244334665a1e219922fcc21b0bf1309e017918881a717840694c258c06366260fc02f1b7d07b61da81ec9827149c8f74c0b81aa462a603c18b22ad26de1ca915284bb17a44db415982b20972601c38f225d2ffe2bd8dc897cf05446d04859806a21621b5c38d06d52f8e1d191e297bb083c89e4bc7844a46ca585c22b212522c61e888b086a31e1c1a849b7806a0f9a34dc5e10d3526ce21684dd07d123662f2842d07d1235e29f8466858b178416248c78da2474a45fc6090c161db218bc6bd062d22260c98550910f018420a488583f207c40e948678c8217ac2ed48138c22105a3e9c05d0411097612e832a8f83180c12a46df841e086410a88d88ccb40944e990250a122f5a31cc6690bb517e606591dd215916f61088781236d0ebe3c083ae8b6f1dc433b4481819a198424045458462465a29cc0a10a8a119a276c7830de512c62d391c6889f088c1e74403898e137c26e85391b9d09c6199833113a5099e34182cc81a71084888406b84ce49c4069806b0fa637ea035c0d301a210942278267095e187427585f7040a16a40fb81ff0fa6444c20081d304e201ac92c8179185a059c49d4271880208142d481f724b205e46168167133d01ae63e802b016201ac92c8c2c80d701340b38403117a01aa069c0d1089e099c2d285a903ee07fc2d3855701a613ac88981d304e212c45c28569179d12c62d485a70aea157c5c142718b4a16a42d38a23148a156c52340d38aae113c93880d303ee07fc30e8c77003a049c25881d309da16dc0b482711afd16de22781f70aae07fc30e927118ee007409381d30962034c102912302f6099467782a105ea367a276c127040a07dc0bc8c2702ce448a227d24f04cf16f430e844f080249cc045801d04ce1784068842509da314c63b8c4524f61a1c08984eb006a30a2276c5bd0c3a113c200927301a2099c06983f70b6e187400e808b0c72034421280d307a613b413885f919a633bc33284eb0d0e044c2618c248bf3187420085e1006a1b7c411882d104a21443d48795246217e493c8c27181613ac91545f98daa100426a85f90a0e072c3e046df8b4a169c1f48cb50bf118e62f080d1084a034c1e985a50b5218e444384ed04e248c4444882b0cca00d41f4851b0a122d52332cbff19de130c458463981a2034c1fb861d0b6d17e626184d51bf516f630e844f05de10022dbc26d088913b63b2861d0eae1bec21284ed0dc6219c62d44ed8b4a16a45ac8b630a062d3a227c44f04da034a227c4b101a210941fb85a50b5218742228bd1024e07dc102817901a20fdc30e8445096210944c6426781a210941fb820503ee187427681270962099c2278c1884cf099c29cd2711b79099e27684b101a6099c66f8539054236442db816905ea35d22dbc5e3022248d229cc5b718c913b6068861d0116100466f92731b7a) (ReplayFast.packedGroup 6 0x102e38687090eb613b43598da108160312928c45d091d18be31780c498b7088462d873f03a5493e0e980a7019d48ee2798061083101ce36284fe80e301cc0008070a4670e748f2523188264624909c6150ed9483e45f86348bf717ec81c52038f1216d209bc13d026e0ef406d8209031e45aa8ffd0c9057104d61358134882b08648e9405d80ba10528fec219204d1fd633182ad0fea2af63bb8abca0ab06140794ff79fd23fdc2178e62825700c41239055025547ee34684b6a3f3174431a51ef8cc2474a89fd13f01ed04be330812ea29703348a551ed841a0e5405781dca317010c1f751478c86194a890c3a507870d3c85b413584da05da035c06b094d04be3bf91470785000e09a8003025d2ea63be8ba888ff079423f4c47988e316c2cc50c58efa1dcc59649b3804a26ca595c0251655250e38789429b231c346c84f638d963d8a817c6c7205d0c5e19a831691b300a446c4de18e1a3782694c6d11a5114de2cf85368357168c0d543d987b243125acd1ed23162d8c2818b58902712244094bdf860a1cec18546858e7e1ce418746658cca1a148908bc48d0b1a145ef518ba3da14648c551ed96962d3c2868b46a1f7101c46348bb917643ec26e84c31e51356e6ad8bc29f333d4c767829d1f313cde820858b157d21be1c78aea904f160443788269d6715a42ba8bba8a9302842a4819e9d5b3aa47568f37053e3a542678e9a9d5b0a8414d8ead099e3aca4aac5e9006a255279aca6314d20e144f04f2f95f60e3c5104e899d120a7c7974ea99e6a0a6c1508ea8a3c7083c88c496f870a25ba6adcd5b1376475e28189c49ab7146c6ad50e18efa438433b5119a232256a563c5e30852013483849f793ee2b1a8e9d1192259388e71184211c55446688c91c88c1f023c3074f3d898e13648094f2789be135c2628f269e6b3cd414f8e909d3b0a8414d8e9c9c370a6c70d4f379e7a3cd42678f36a1e743cc2324e7d89c2132473e4e37853e38da8e3c5f3206146fe2618f689ed717947b551b7861e046418351b18d061aa28d4c6810d51462e2838b54a2eb2d54284899299e30e1467851158d6a13b24aec33312b9434e0259070a1831d543b190d8a0e3009c8388246a15340ac0bf503b8066139c81d46998d3212f2092c6990249344e182873d06152b1e5638a0499bf2cc44c4852116752b0668989ff07122b024f7c9ef19bd41d63bf90c1225d2b1e1c48ac69dbb157c5bc4d13871e0e0c4f84d098a322882678c1870899336611e8249003d2a5619a8a9492870e7c1be492d925a250a407ccd917251fee40787fb15bd1e7e68490a90f3d337e8d4917499b3268c2908b7a999f288428d893498270e245614b97a3e612e24fcc38f070627e2496c33712592af630f867892c3271c689918b169e14245ac427184e22af419b896095c73c9c2678f1e957717a468249d399b2304c4c989b90a3a274a545c24b0ca9256e3bf83c88f3f1e7c4c048f986660cdc4ad43dba1a619d218ecabb0662274208cc1190289016e0838109057a190432a824b0bd6016c1aa83db050d016e15e86410caa45c42498495199e016c15f831c9137108c76e479f8a3225ea18ecc1319b22602149c20b2361016e15e86410526041c3cf8655075208843ae87550b8a172c2e6824b0d7217ac18782870e820c1c09d81c320ea0c7402d479f852646dc15e864106ae0d5432a83a90eaa1d8c2e491710d72124c24490f91b42430a149ccdf020a041c08491b7057a0afc32086550496333c2f5828705260f6e47c817e8527190432a9171092619743b189ef07b61dec3cf91150526226c545881b111a149c33b8cf095171dec1e49027066e0e3c8e3489b8ef62a2c33b889b103e0f248138337071e24fa545cb91149a27445458ae3016a0cdc1458ea68f3f190432a917109260f6c5cb879e99bf46dc15e82bf065e0d5c1aa879f93de190432e865522e2124c1ed877b0792206c44686770f3e149c678479f99be27421edc9ef0cba1d8c3cf83da93ef0e3c1c189f6a24f059c7815121976e143c4de4d398c0634e286cc6b50ded427e88c912c97bf44844dc4b97866e0ccc8df4a53a1ca427c86c479f903622343cf91d30f0219dc5cb8a5287b727bc1ed832f23ae44544fd9127225a2f7a8ebc943157a0e3c893479f903a206c43c888d0f3e474e5ef91c98efe19da1edc3c107921dfc1ed51c79266148c49f51bf92b2148c4b051b7857a190432a849522e10f6e1c78a5287b30f6c1ec844493df46a410a820f127d14ee38081890ad614ea4a1c9ef0662250a8d9c2db06192af61388abca27b1d8c89e510783f20804052902a8c93192424284609783014412b467b8afa19ea480c1f10b691da62c4913a80bf15fc2b4857b1781016e3b5876900be016c13040ef81de16ba092c125097923e60a8805e91e70b44883837a880b014420248e5806e020a46dc8e511b60cdc19a88f291cb2404472833111f144f624491d09827057c66c8c130a5214845a546f18d061bc2406c75d0ec62032496c931066624b2770c46b08e23b82652c191194a0dea55fc11b0289258e4b18333130525c655f897080bf017c89e51a9843a084410b8930a34f05649015197a32e10ac2188e5ca32f3fb42168e66a317148428a8b469a2726344c78507132d271e4e385130a52147c5db49c79a2626f428289c6a313)) (q (ReplayFast.packedGroup 6 0x18c42ed424f849e31021b7c5e11ed50d9626184db1dc90c561678315171214244d343158a0e14844cf42cf933a2ddc28a8b7e859b17642e686508597173c2e3863485930b4c19242c7810205f2132d1f504ca336c05392431bf9099600282cd1aae09e413b82751b8a30546b8860300960c4c12b87eb1002099416482cb021e1a0c65383031b950996132923f1a62001413c8dc50c060b346ab82751ae20c4c13b8c150096095c3f58801058e0d946c682ff04ce372a132c00504f2371430182cd1aae09d46b8831304ee305402582570fda099411b8c611bba32b416782c70f3a0f546d9828b1a1e34c2163c00504f2371430182cd1aae09d46b8831304ee305402582570fd2220c3f5888104ca0b1c0878ca70606372c36d85df0d4622bc31142cf98c232b413b8ddd000a09e46e28603059a355c13a8d710626305402582570fda08dc1dc875907761d9c466879d021e329c1818dcb0dea1b6c54742cd859a09d46b8426584ea00141dd83bd076e35c413282cd1aae0c4c52c83831b1a09dc17e8c151ae2080c0fa83bb077a329c0bb8165128d0b3600283b90776490412982ed05d636e46568dcb194e0f5c08884d300560b3413b8c14859b08dc0258165243109966b8800504060ee40fa83bb077a0edc52b8a5f06260cc46ab894905d609dc0bb4255890610ea0d2c6b50d9102365108b810aee2dea042c6030626189c44187e90ffe095c00382cc80a312ac6e185fb094e014437e836f1859014612a84ab1b86069467a85fb011600cc25385e107d2023441188291102014468f806b1c1e4aec61c82651b0101462558dc30b4e16ac028808508c637bc23692be84ab069467a85fb011612ac6e1831509a22284707408d811a095461640518956370c0d28cf50bf6022c01992b907a208dc3c78cc300a2376a12ac1a504ee33d2046c4ab1b8617ec25385e1034a33d4045803307ce208c95c83d1059e02346f784691866350c63e81638472021c3c7408d859e12ac6e185fb094e17840d28cf5011600cc1f388230fd24ae425783d117d6166c456806b046e483412a878f194205840b180cb011202348ce48ad9c1e4aec4148881034a33d42fd808b1b26129a450d2711bf517ee0d2827919e9011602285fa895706942548cf486df10742108a4f1bb50c5627384cf235232f2167c5a90b56012c0268d64834b08d4167836f1b860f4401a85e9115a0c5461681a51bde185c63e84ab003a022423692b91142445c025806b04de347a0d2c2cf08d2350c69181a4862b0c54456836f1b8625542348def08da31f46b0c09720cd12ae16785ed095522b61b78dc3083a1bf46168a4f1bb6108414184a68dfb10742d485ab085e108c25392b11bb50dbe16785f706de31f4255c29d0542350c6f98da286df0b3c9388dfb0bee08142d481f70b4e30cc0208def207249648898433185a32f40bc8ddb02ce0dbc27589c10892267a1b7cc2d24e237ec09382050b5207dc2d5816709d605e44d642cf859e0c566a1829d257d0b3e70785e708d237bc96092c300620c5463e8089059e370c273915f184d0b3e323803125724aec2f382350dfa11a46f783d50ffe1e3c16788ad1a3e014402584aa859f0d8c1b782cf1ac10c5604b92c1062a35841b78d06862b4b0c70792b9257600c42f38d0706c60c52961d2c12586129c2f58ceaa35349cc6fd5109899e309c88491a88c0b179c30291a8a58732f430e801d18fa025c0e4810522994b066d182a1257f185c63e52bd8bd6194a691c29b1a454ae6088810f25714aee34186812573358483d8dfaa56f032c8ce52b58d8a13e294bc353252d4ace1749060a563183420952af8b0e414294cc19b25314a0601b9280a55b054c10f8178a5574a541ee8552a38b471439152a9a0c2049482b52a7a52a176c22d8552a54b168451148898d161a3444452a1833a425c25d92a0a5470674950c71906f54a7e1af8229079d19ee1c9867aa53b1b14814529b863a2c928e0c2bf11d119ee2be91c10cf54a3e2fb83ec87bb0f742f8928ea533065c00f502186b205f2364c78306b21bda259c4b30d924082142c2850ded0f168d583c48a0308042805097833a425a94bc3a5079d4a5638887150bb54a4e2f384cb0e3e46a2863c00f218d4a4622981af107e21c42c1528f8c8a176a946c02f08a620e41f3528b8b46167c047863d08b14a2636286f2a50f005c0a2505fa0be116204cc099007a02fa942c099017d4a0e1f48b1d0a55114e2d1859f08a512b62cf85a10d0212b2940c099003d494e2d185a124a549fe42f852c88a70224229527b835e160a8edc453105e21b28e1c11b003d406602683fe9f430a0c70946878d0e0b327cec543097a12e436491d087f7180c025882307f61fa48ed4f5787761b1c3b64c4d8146313271ec0631c79391e36286f49c7f40641304e3b9f3a3e842148e469adf38ec6b78f569c7b186420b4e3b9c7e38ec2108e3ca2f31b3427f4ee9830e470c8bc46958d2a1a443b645d39dc63ba476d85d31dc949e6238869aa4db1a2c344876ca4bf08341ca80af0375495e10c90278722409a85ec2190706409a843c0d5217921a636186c10bb51efe3bf88690f7e421a92ac58921c518be3c58353074503d610c80f4869b054411586c721fa0d340bd82ef01b106161a6914481eb061407a43a38746113a314c6290c5d) (ReplayFast.packedGroup 6 0x64c2c58d80a52b0e3c83e48a78eea0e444535077843641da946c5f32101000600080070261347601a8d1d0c7d11fe2b3866108fd295e1088a56a4271d8c3aa86f4a19f15cc8704abd8426019c8678abc835300940d446118c22484a2e5c26f057104de2e581368d5b172c35643d78b960f5a940c5cb255549fe2e59280a4cb172c95352638b964a5292bc5cb2531196e2e5865aa343172c8d046298b9618a2205c5cb081521a62e58868a153172c85451078b96441a66cc5cb19b1469e2e591a6a247172c89146398b9618e2433c5cb10cd035e2e580d6a2d7172c8b550798b9641e2337c5cb0cdd230e2e588c2a157172c85541818b960602062c5cb018940b62e5902ca057172c815401f8b96007a2edc5cb0bb516f62c485448abf157c2de5003805e0f92452c1fd114937561ca8dd48bf70e2c2fd4a5989ae400a30cc66314b1018e0318618a49711b494644b38ba212ca328c6150ca11bf62f286fc86df17a41b750c58bc61b5a164c78b252d05560aa82c89e7b1e0486248a38866228a06dc5cb0bb2036a005c59f001503be10d80ee9bab02d46ea492d877e24b2652c39d194937262148dc89d6715ec75947f789be3cf2357c6c10d5d062e0c587f6a2171df4885523f8cc6474a91bc3bf05814886121823f069638a290cc1f1079d47d611490d6a3bf054c03951dd875236028e1c77524ad46a606680f4843b0874870495b8432256a8d1c201057146763a89208a33708648f748978892225a2ecc5d90b9a19528c6c661043a474a8c3c70d0e81460e3198286a2bf15d483e466b8cd60ae2394c77b01e91c9e39487430e4d372e3ad8753072e372c1bd515b874207528abc6030bc6189a5c3c033170e0fa205ec0bd229a00dc90a500389b6131480144c189ae13542609006a27f15dc39251398aaa153c386859881ef172c10080dd01c205fc07b817aa26744cc72e84291fd944ce21184211ccd445e2f283e8a217086c8c151098ada0eba311c6630c46472286cc75d0e813e8e2178fa2a02f1e2480b444f8732113a64dc029193542c63308abca15b3f2c76050018eb61d02764d0091db211bc8004687831215a41c786868e0f0ec43bb87069d3b3b1c2358ec88e0f19843834e899d3a3a2283fc201091d389e1cc8e2688ff213440a844908fe44ca0dcc38d030e049c0dc4f1fa02a3c7c26390029fbb130478e4ca7994e136c2618fdca0cf087c0e881f902f5410e1b082c694b31dfc33c47dd8efa19843ee887914b140e6059904c9eff0d9476a84c51db53dae93291fc9dcb3d347c9829d1d890dae8ef836a9beb02bc22648a583fe1db2089c5e50d06044c40288a51be938a636383269c4f06441bb45f985a20c9c192875b0bf1386e1fd869a9937326c0374e198eb61d4437b4e158f064362707c5351a052f063038bc09bfb0bfc18181d89bf702cc0784df38ab637fa6f7c0cb043603ca425cc0b0892212c42184769bd747742d741e9871607a26f1c66321c1376e10d90e09b9707bc1e74dc584460e9c86b4dc386a642da6dcce291c4e14d47124db39c3e386c70c4897a272466c44b488f8162223a6d1c15309f5366611592028baf07e40f881d48b97172c2eb86549b27378c38782ef0e81363607190429b03087c09f81d49ae31794884418d831a04ec0ea41bf837e0c3a6b2c5230a2e2c626abce15164d350e2f886548a8f1db42a389d69a631cd4397876c9a4718543688d0a9a3f156c2ba856d1475345e2bb821120fd343e238846d1bd533d632086430ed9336e3c186fa9987146c5ea4cbd8d1a12f2356c6ad0d66176a1a3c78b068d04de10f813702f532b66568f0f09b63c6a656c4dd09be3fba653cfcd098a3f4a63ecf2109ae3c7a630c6150d8a106a622c3030df1310688586a8985b1b647bf4c1f9602146457d4c158bca17847f14bed8bc2180c622497b8d1a0f720efc1df12f52fae2f48bec951f054c52fc6c509f92966108855f0b5d295e2ba90e0810b1a0c04248a99152000a401c42f10061a6a527c04b24c5186630c826b20c20982327c4831c790a56051864f0529275e34a84bc937f49fc41a49498ba2172431a48a39146120c81c800d001e461c20b43ab87561f924a3c53f097923367fd84e71fd50d261158151069248da0c2c6c7030922b606680af01e5228610c838f015e44fa3d6c1470f5a0c5a449c3312231223e0c3838d037507762b581dc90031e2c94f47eb8bde492a3cec27506111bf62708c1e8d9316a48c646a38d260b6a343c0b50899194627b841a83c325c44eb40f78072470a078c0f103c203da2fcc1f906f5077e4dd82bf11c2077c49c80af0576253c32889b90bf215d44ce46518576253c15f88e103be24e40578651137a08341ae90b7095646044b587bd0736226445989be8ca30afc47089bb03be24e43bb80af041a460c15d894e85b31c4c16c45fb8ee248821edc3db2159077e15d899d129e17ec4df82bf11c226ec0598771115e42c48c1896b1126223c0ef821b03220e64403909b137242d485b8289065e0d0c1ae837712be36644de45fb8bf60afc4704623a11e302a2fdc3a70446435c4dd85fb06ba26f22fdc7770576253c33185fb234642d22fdc289051646444b544d381c61a5468b42918522026c8ab44d18d6a1be21a3c3470d8e1bea255c20d22b5044e089868688d3191423343d78c56))) (q (q (ReplayFast.packedGroup 6 0x22e938847d19dd01ae25380d100fa13bc27583f9083e0f841ea808b0806034c4168829104a1f1c44087950c2e03bc098927100d609ec6128d7e82630fe41f0808b080600cc25385e10eae1d94379849b1c0a41ec6b4810f02621884099851503fe362a24dc3f907c2100c01985e10b4a166c2d385ab0db240ec66484af0cfe19f424d8be910d62e8c5e28bbf0fba22a224dc3f907c2100c01985a90b4e41ec25f810b0c4204cc6a881ff835a0bc45ff40ef98ee49c483d8c891992314a068c3f907aa07fc253842b0bc2034424d80ef08fa3394045803307d220943ca8c2504f635e224dc9d507a911f65f583f883ff16ac1ea84430b4a126a077c3f907c218942618caa80fb0fe41ea85a50b52107c077807d03fe2d5422185a50b5211f46198217176511f61fc85a50b5211f49388de909862eca23ec4a70eae16942d487650de637e436c8bd683ff16942d481ff0cca07fc1fc841f0b4a16a45ac808107a907fe2b183f9083e0f543ab85a90eca07fc37d8443131e2d1a0ffc32f02da16a41a981ff075e2c42077c5a50b5216ac5d380ef0ac61e944d640ef8b5216ac2d28ba7175614645cd407d87f2107c2d285a908fa01f4077866507f2107c1ea85a50b52164c0408b548b2716a45c4851916ed085e1fc83e10c4a130c20192710ff903be077856307f2107c1ea87570b4a16a43b281ff168e26d45d982170b26110c37945938b5216945d9816d00a2169c34e86b50b262ee4317920b0ee61c04588887511160e4439141ff87f20f840b680510eae1d9431284c3080649c465c861b05f6367c37d81ff1afd03be2d485a70ac603bc4e0456382da014410285a503ee1d942d381a506b2164c21dc13f02f501f61fc816d00a216942d487650b4e11b42248b5300fa2f4c07789c1034a163a077c5a90b4e16945e7851b176101f62d485a70b4a2f3c1ea806502da1de429380ef138201f449243f987f20f542d285ab087e126a1fcc9370c4a373c6ac83d500ca05b43ab85a50b521d942d583f9094e1bcc2ef86d9183219943538bc517462d6444f807d0f2a247c25780cd20ed0fe649b862507aa16942d485ab087636c4221875f1562158c1fc8bb30a4a0d644da43f98b4a16ac28583f9173d158e2d285a90ac62722558c9370c4a373c3ab85a50b521d946ba86f70dba27265e2896d8a162eda3afc7570b4a16a43b28db70dee2d62303c6070fb10ca60b680510b4a169c35a813f0b2507fe3ab81f702da014430d86ef079e1d7c2d481ff06522ac44be82ef0d6a0dec4e4838712d92ac62d285a90a3e146c3198b5486531d5c0fb816d00a2186c1e782050b521d9458889b505de0cc41948ab098831a046204c23984640ea655d2711bad30fe1ab866487ab30fc1ab83d48c4b100c3128dcf198e130c9398e048c4b100c26d84c50c4a32aa6ded175131f140c28d898e95db2bb428789749b6f16942d48b5916962d1c1ac8dab8a1e263261fc2050eae16942d481f70eca05fc33286f7126f05b449b805098731a0c1898c3f208a30e216cc2d90bb535563798664983310742158c189a9f009c6a745bf8bc216fa669c01b052d02a682d88230ffe043c3418c3f0bca416c49e8829066a02a24fec03313fa2082310c16921b912be2578620983310942d485ab1b6210c48d78c1898e313ac8394c6b874a0b02632c5e72361308e340868319de41ec6694bff9b56489c6aa4bf38bc200cc1f5493da0b600cc4fe47fd803a31da3eac5e5221e34f21eac35507a9158e2d285a916b2148c2acc51117650f562d285a90cc905b62ab81ff02da0f548ee856288971f548b4416d82da16942d3844b0ab22e322cad0a5133e146c5bb456382da155c3af87570b4a16a41d487410d6a23122accb950ac62dea225c44b0ade15645c7444b970215745bc43d582da169c5ff8237846e15c476e4237944a1564510416d846e4894611816d087a1ff211bc5a50b561264235846f046e185c6324237887a05b6912893d08de05b4912893d08de08dc2d285ab093210cc30b8c6a846f489449e846f0b4a16ac11b8499087e185c5f94237a44a24f423784a718e201ac2ca8025046e10a402683d50b4a16ac24f80e700da1e843c88add08961e3c30b927498e331c48d2840098e3049c03282050eae16942d481f70eca1bcc0bc8664927b24f4611cdb708e2185c638493d8b4a16ac24c8557040a16940fb81ff0b4e10fc611861718e200740d7812702ce05e40e9893f0ab624f2088c04d0221356634086831b7a41ec6ac4bff8b4a169c5ff8a3d144e15845244bff8b4a169c5ff8eb316f53a862b983ae89a719c42d583bd09a519b63b187550cda19a40c086f69d133a247b78ea1053a3cc26e5c2f5256523ce3b88395227d0cee19d8dcb11e60ca43a89218a583145c28f89a29abf357c4a78527150d357e28c851b12a504462758167022214b442d879110a2357a95fc03308d60f92620c5e9006a133c62042e985b60ba489b42dd85b60b7489b52bb8db210ac1f188c190522094440879511810aae155874922d14ae61aa8081027e05f28bfc0af22fd4aae2b9907ca54f1b1437b5229a12a1b14914488f841a15fc447525f8f96497a3fdc28b0ff6481a927c1fd03ea493a3e9c0610fa547b62b591eca53f02c48454697815e1a5a94cd1a103a5456e0c8915aa52f038400f4d818752) (ReplayFast.packedGroup 6 0x5b2724d1ab037938fe4c08513163d24fe49f8513148d38ee2898b849acb359457a851915d52c9e8748b2721ea1322046c5ad23d20232712c5ad16b225b628b852312d915be1e28562811b02342b785711459282e2b985751415267e1328d0f019d265e4cb850b0a4a267a4cbc9971311388e3628cda8d931b241024e1786160e7c16d40bb8d1a0c3205cc0b90176007a5dfc5d9177e0c3a707c2d114a5381609f90209bf304ec0a1801e9bd3050409c801e870b00141c24389958a0e245014bbf82862efa45fc1fd117d375e14e8e449b9f3a5c14f8f389b6f0a8414d8eae9b6307e4052902c98bb490c62e492f87060e3c19b892e9b570e0c1c789f29b3f12ec45d4d8b9d723d0414e8f849a5f3e5c766829d1ea1093e12780ce98833b1c7688ecb18823a3a14ac295226e484262eccd718ba0a746974d85a4ae1f126bfc01b08c935e618691e705b5347e11b8b8d16f6159451342379a3e08da678c77b19e1339e7c38ebb053a3d0a65cc06102a6106a552cce716fd17462e285d10d752a4626d8bea932f143c5994959a056007c104817a91f32cdc59e8a0d0aee2cdc83e8ae6865b057436882d106591e8e3d1899712b20ccc4ba47a58e62451a3d1ca9106620cdc55247938f461e4c47c89768f271e943c94ae1a18e2b82644ccb9191124f6273893c9aeb13c41024d698bd619526acc6cf1e5535563b187550ded215e36885aa8e271c4c38b83d68de318348bc43718de2215c915429186e20a426a8c645220d1c662c986528cb702e432d437f8e320dfa69ec78b0b5134c625790d499ff007420c4cf9921e02540cf4cf5870a11f21a0c34103021bd2663c59516f5226e6638e23085e226a677c5d121a93396363834119b533263c18416998f3b4c76c84291c412ee627184c8964f132427390e891ff190c38985da8d931b2436685da91ef23fc491833311ed2a6654c8bb9164d32e685f81691c2d32ae1e290d4991342fc70e4c778db23b0a3d2c7a5066a2a4a376cb1713760cc455a46cf89ba137c26c900a8d971b3c36585da8dcf1b9c376820498a745ec4e94c458da60812619c6470bb50dc61b881fe95db2bb45784c238e621cdc10249d59d9e27547634bb9866a26024c3c395130d036e0f9820101b605da5cbc16f172d1f4e03087d29593281c1c48ac894bb2ee437186dd1ff9254e52e833112a5306660c8fed084a3f9260cc41f08563fc25ffcd8502652fa671d8be91f4639225f4c4210846392a5e9c6590e12176a473c0b50166239a550d13315423f925dfc13b01ad2ee67e386d91f89021636d85df01092ede2c984ef0cb12eae328844486fb1b4c27742d986fa1c5c16c4b9b988a410a5cbc1691c612e1e8938e5287f3093400283f9063e164c2ed4ae3a272164216cc5d904960b62558c1fb03e6075250ec75b0ea21bd24daca1d136a27fa50ec391071e2872557caaf07220e3c5214aaf96360e5450149b389ba059c4d98b87105a001c3d481a8955b28641c78af295433fc42178e5e93af087c42a49d5885e387a434c8690509129e39984a69393123c24f49c18be61952460c6d909b6230446c40bf808202fa4dac39515ed26b604a80be931f46840ff490f820203e40ff48fba056418a47ac8f5121e0ccc47d4971a4ae15424b1c05b050924de052801e83c325c44b181e0923f2c3c1988aae917f1d842a946d78bce1b5a452caf106662a82050c85f0a550276050809d0805152e2a588a491533a347a481af1dd921ae7d5810f1e111ff60cc87dd832a007a3e9c4f723691f1605084668f4b0cc419b8aac8ef30e6c14a91368edb0eec0a881fe8ecb44dc09240db8272050406d433b85a20e5c19d475f8a1a149c4e047578f0a161c2da46e989e215042a18205003a204a353c69f0afa1c9a351c22b02a605ea34ac39723311a4e2f48d3c8cff036c15c46258bbe41c2310c42f17d5186e026842902ca009403746178bca4442309c46b1c1d132630984c91e52138478e44c98992132c790461395c63caa308c09f03fd16ae19e91a68b531b1437d45a7887213fa2d2d1f90d75007600e87d28b3700743084593803a33d22a3c01d0a8d158e00e89d689df00746984137803a04da148c01d052113ae00e86a2897f00745cb44b9803a483a04ac01d012912be00e8694894f0074936449b803a48c223ec01d1c7d105e00e8f568807007482e4401803a22fa1fcc01d0d250f5600e9078878b00748f94385803a184a194c01d0dd10a1600e90aa842f00748294209803a4122102c01d0ed907fe00e820883ef061c38191c482db083c1c283c521ed04c610f888502f503be1ad8dc481a339e473684711c49022e39f865680fb21a437b406b803a1f4c20b40518f124a2200ec3f907aa1d5c3b280d1083e01f4275801d00a249c4142927307aa110c10285a50b5207dc3e290c280a30f5422183f907c216942d4806b1972014431285030a122d64194899280d70f5422183f907c2100c028c5a50b522d645a585631b55007600e805107aa16a42d380ff112a12e2028c01d00d60fe425385e101a201f4275841f07c205b402887570b4a16a43b28cef006a03bc0d081cb0802100c454808b02be3552077c16d19f2014200ec0d100fa13ac0778401003a49da077c3f901a2107c03e84eb00d6085c04584a701de33fc36c8c2281df0fe4068841f17d5)) (q (ReplayFast.packedGroup 6 0x29c659c8ae7141a45945384e258ea640026bfc49d22f612625ebd0f3242115662ac8e250a3a14145eb454d896e43546bf854c94130994216842b185d14e629c8a089aeb0d9426184db08da403a0e3c1c7038607fa1c2c3850ce52f1e9088bc708c9182e30584ee978f2f1c8634541a08215046ba8e74958b2c4c5348ac51bfe2c22775c4c5200a1b6469c4937893e10242458483126d25b64b68e9a985b30b47be4e0b9dd6382a517c0c50e8123b651f8a0311da466c5174ee7835a3b9a7fdcec71db64a4c76a4f6786de179c2f1900c9cfb27845018a3f144228bc3118a3a9ceb12bc86d4a599cca3fac2178ff88983130452c4a4b8af215ec2b08a4a9cdf39f473784cb1ce9347e23784711fcd28f611b8a3d1a3d3bae26a84d71fdd15263a9854894b3296480584c32025382e7fd84db1fd523364668f169b574024773846d2021292668f85610af629222a7c1930a9d361680a849e8a931d6c3b186c88247048c2a44cd3876a4ada609c0b101e12f16742846d1e252c8e76c86d91db526b636c8e988a2b1454520496d88da3d9a3e2c6450f8915664b685588ecb1d9492048f98c8a121c6c240bb824a02ec25e464d964623e20e2c1c513590dd6326837519a613aa5b1d2630aa92c56730842f1fe922964528b62959b36ac6098a0093d327a41998a1a922b24540578a2695671b743718eea94a329445948395140929461c8838f14a12a7610d917e80d72c5455983331789007600e81ff00d6037400f4987803a07fc04d801e928b2a745738333167505b6506816d1599240e5988b3b0a0e2cca308c09b0c21036e06d82b88523382c14848e791ce240a498c987128a24c24c3c38f130d34c60088d309c574174715842b1c41417621684311db103d606580f49c7f147c28e89a6956f2adc1988b189413121c0ff4945872225124f3c0af125b24b44f38931066a28226d8c45d01492bb61008db092fb2bb471f85250a1625f272ac6c517a1203e552880f0a3614644d34e179c2e0c3a678c0b119e136f681b80110ac52a6625784b6851b0c1c146830e932f265c54c8e5497a336f45e85053927e285a822c4972089412671e90b6a08f411c05a80b311d9411e51080af12254116060903ba2c2195a71ec08b0a8928e627a8caa8a2b145451c41cf820a073a209ce3d08250f661ec903a9cd710c4735503b9372111265cccb9088940b639e85988d9f0904367502b83ea080c0bf502583e6422264cd10302f9221e3388d8d01c647fa209cd290826221c30a832a97f333ac81882b88fdb2b945fc87ed0166326280ac6711fbb038c15c4fc989fa1992570d0d703de250a4dcc2050b361b4a487c00d250d0c9e36583268d9f192c0c046ab8d9e136c26e8f0c8c97192c326821686e740948638117022a243c8a64209853e3cca080c1c9007a2b840a280f9020208220cfc373033d028641486d901411a9628289b88b731aac2dc86a49e9f480484784809e3f1dc48f64eb39036223433a49fd93fa20b400383f498ef31dc7624e57a1fe111271dc407093d2ea63318ba8932f10b420f8e568fbb38ec4cb437b86f20dec14787dc9c77107471d4c7da02a3c7c26c8fdc967b31f43674b23967a2b9c1c98a0c96433e8c7a7471b8e361062588caf715e21574577491b9236238428a8922961f19bc15c440b8d8a016c3c1840b040928f67598a3c95972c3c5368b231bfe2b2a4c2cb11130a141c28a81de930b26142848b1896232c844be85211621277e331866113bd331e7e48cc69eb73d6c7b050079faa3fba7f8c2a11db53d6e2628f5a9fab136c2628fe8918704844614fc98b2a2e1428489a29e2b13742618f149f473e5414e8ec68e371c6c2cd4f3983f23ce2564d2570aa91bce3b387590de5048608e812093f327e45644b279e82195a266cf510cad132659384c909ca13327cbcfcb215a3e5c2358ebc9ab717c42c9872b0ca5330e6618d5a928f235c2ea89468deb1e0c37a44b5896a297a5e8cbd11319265e4cb8b36850b1acc1424f9d8cae1e0c7a086f29f2f3f2c75d4f6f9ede3f4420f8fd49edf10942158fc89ed71d248b94f6591262baa7aec1f3091d3d666d086649eaf27b45018939147e224c4f04f5180b613ba054c4e701510a661b9829905b538ee4cb8e3b13453abe9608eaf0a4a2dea661ccc323ae2742661c5091985094604382509e8729dc5be8afb1556224c4ce4f418be21ccc2c986549d2f0e142ed4e9380b6308a748ce931d2e3d742378e909d2f11ac2368e969d273a4c7ac84711ec93ce60f881d0936710b44d948c1885e230278ec027048d1a5e1c78696914f159c45340f783e603da449c21511251a3e30a904685d31a3c1744ee989c64afa2e5c6710b9518a61ca90ec881718a42054651806a4812030c0610ca1119e29f85c708ce006c2e484bc9dbb01ec03b88058bb2007a1c2c24d0709002e402800a9d9b08347b5467b8eea19ea3d6c3b30f59224e3318892843b198410e4df5871e37d26c9c39f1b252ea62ba8ba89be7048c7ce4d59871a3ba2072c0e503fd31f626a8d588d9f1b3c63e4d5989b635625dccb070aee2802266c4cd1772401a4a5c97f12ca26044a58df312f12a662138fc884e309c454c4d859b0a07fa090c12103fd3abe960899c9cf314345bd45598ab22f12736c5d901ad392e09c817a86ef0b5c1bb416d8ef6) (ReplayFast.packedGroup 6 0x1692545c5f1250119ee10a867a94db0e7c70749f5853e3e3a365c6cb1da126ae44085b8930b26ac5cf8527174523fe7478ec68d973e6c14e8f54865723fc8f242d585aa1b2c195866f234525b619b8a9492a7254c53649378cc229f2497cdb71b9e34ba477c38313e91d9610481b303623a0a383c7650c8e0f7a302cec51f8e0a7c7c945159c6e38e21bdd1a103ad0d8e65a820123c10b6612c867e856309ac80a82c084133c0c7e181af1d71051680e8fd28043008432b816b1afa17641aa808102fa46941048355010205f409f80c1234a04e40a090251cfe05142fa8a8b206233ac3229011126d0826040878521ce0d243978c44828b0d54040817d234a409432b835102d635f42ec90ab06aa02040be813f018204e40a0901305b20a1c157900e818b08246c5402180420f0c2ec865702d60ac40108787234a0edc6be834f21ae07c40a285f505d609e413b8263018a0c9484841458042195c1a782bb05620514863919515c2127c6be905d051908261508208862b02d405988ee828b195c5f1802081cb0a84754829b08d63aaa010c02104f2195c15880210bb235f4433908301ca10dc21e841d028a127c83c904106c603042f58ceb21060dec10084fb1d5a39e418a43638cae0d8c1bdd0a105810d8e060871d040213ec8238c410a2a0e3c4c24145886e04566c682c081cb17648b081430276127c7be901080430ac40b58d7d0cae17646bc878520f212448d29211004217d41758a8b04920bdc67580c520961d0482085570b1a16cc48790c7028a24bc08b8115194e0d8c1dd908f01c90d8e060892d0f2639e44fd838f0e0d008676e80c10cae35e483c8491242205ac15891a51afa10741608d3505c209fc135890f218e410480584e900420d8c65c8f5b200e0dec42c8c2c86f728ac1c78b0486e3136c8df43639cf235d47ad8859054230b47518d391db1008606086570e3a17644b68d07208e0d8c3878c4106f63cbc010837117d63b543028eda86e33a5474583711cad3a3e5f58e8f1c723cc43f68f529a6b34d401c91b69a6b0b04060871d05b20a1c14682af128634d44b68ca70f263ab473c496d818225b276ec65722c235e6158849f234a35e42fa903119d63da271dc5df09b64aea6bcc2b11af238ec76f4a538c8e294c8bb4e3b807209fc8db4d79893e0ac409d8e3b088a3b74160826d1b1a19c40518fdc86eb0b04135888685b30cf484442b3a3ee35e2158c2d904ea195c7b0878505b20cf40b58d7d061a0ac42f9865519d61d9481b90010772250c2c981f91f621b4a158c2d9069e3d8432b830d20f2049445d916101820cf438e8d7d083a12449089047019e418c67585eb0f0a0b0413f82b30562111402383750e8226e42d9840d1185418e140827f12db411c6208db31e5e3aa45f5896d11823a627b0c2d904ea418c16c833d061a17cc32a864519d640c46be865712de07ec4a18f60a15b2254060919105b5418e24f82d9050209fc83184449fe30dd41024eeb858209ac6c242d982d6195c18785f519d640c418482491fe2458483c9037024a22ec13c8249206e09dc85b844509223bac206892f05b20b5c0cc8cd8925f03048028a5d0712411c4978c76a00b2c645e48923174627ec8cd4ff1861e12a4187824902d6176432b85f5018a33ac1848d7d1fe20edc6e2878721ae030413c827703de424416989369fe30c3c2fa8ceb2062127c7b4c2c104c63f72775d005058130b66168d751973136c26189551ed130b66168f5b1dd63fc2622ccb9161640ac4338c44a157219c8419010a14b0d6c8fa50a18bd609bc5fc5091888a127c24484071371423e12c832504022fe2844c28720f7096416050798f0a161c8c350779d762fac7464edf888a38ee71d8664848f3a4412387e3110236dc76f82a11a3d3b7e76f8c409b6f36dc6975063880e199282ed0fb0cc9414e12c8d28a02739fc49b5011893e39c621b848e8f5b032c3d649ed93da29041998a029cdf39bc73849378bb224dc222500f84de4036880826092031d4c480500b888a124420d4aed95da0c9265cc22b092232e40bf4c99887e3262804c43d050d401685090ff05714006008804323653ec621984fa9ecf063c0524f61a4c20b6a49dc5190a0e2e12432d1e510c924ce49d90531426143c499496f92de12827afc22b24292e3e21988c6959715945c7497f8bb210cc565849e92df10cc4e444e589ca3ec21b7cf6706de3d842ef8f5e90f7178443d4965a4ae2d8a409c0590872204a449c9eb140224d4514889313b9255e0f985b48e0f14844bc897f12de259438389568a2b145449c496f92de2502378c6f100e63802710c46b1c4112e6395873309713fce40f895a92df25bc4c14feb9fd611b47f94ffb8ac228345988565166915862b08b490ad228422b0c5610af628527f4c7532171150625785409fcf16c438c4e799aea401a5dcc1c7121d29265bf8e7916ed28f638283670be20f74848848e846f08dc5248a3c9417282c5dc4fb189c23c3a7cacf1b09c63fba5cec33d180124765ce891d1626466c5de47078d7a1c1a7bccaf316ce0e4c50c4e5792da3d82128c0231ef23e547d88fe71fd2012c128493f8922395a49dc93f0a4a142c49d4acb9efa123a4a5c3af1596149c4a54385870a08127bec0dd252d3b8e3aa90d89dbf3fec2358edf25263b8a73ac12109d5))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa0413f8295012617c41a78ceb1dd50a5604985f1067a0bc432b91c719d60a543c2873905310cf604985f10bb20a54160835506ae0b5c35887850e721cac33785b503e61d3c32386c912c10b5e1ab86e0852b0d4c93e8544817f103c27f409f885a0a52049c2d705e210cc04f80c120764a348e380bf0126272216bc2e1013d0ac68b084a0813f0d5404f4295883e39da04fc34f013e0bc414a849f138219142198114852b027c14a83531c7a008214ac09f05e2270432b87850c8e471c14a808b05330a642da429586ae008204fc09f048f0d5c4e9409fa2820d3c32b91610f0a027c14a8657073e1cc40458381093a35f4160833d06ae0ac41ba867113720a248648c2309e2346445d9047054638ac3f98a111ff62cc494f8906813f09d414a8047061a195c83c91610f0a12742ec82c1067a0d5c158826b054e19c407182d7189a027c1238ff1091e16cc3e98986852b0a548dd82f105c3030416dd03b09410a5614a835506ae0bcc01089d2853307cc3a7429586ae0bcc17b834f0cae458483c871d0042462c6be904104a2239c6208f7f024109468cb8e2b208e0a841b842478e821c3c1238ac111ce382c47f4247852a465a117cdb30a2a0a846eb419f86ae01220b6c22706e50126140822f05e617641a782f705c20cf4082822702da04ec0a182bd234a035c32b8d7d14a609ac38e8049038e13342c6868f088a274a024d1a506de08842ec81d7125e0dec0c987c5009241040cf8e9110b203941288246833f0dbc11380e71e863ab4737825119422c820b6c34f045e0bdc17082f3020a0cbc1138657218e243c8d282bd14a643940cf855702da27bc4e9879f1a02124c1d789f710dd05b68d28227121e05ac6be8657024e125424b8bc720f22a5c8208d6f159e05b45608e78833f05ac19e82611d120dbc32b834f065e089c14c89d3125e039c20e849308ca067c74880e521a6347c70f419f959a067a14cc49720f22a5c2b04295959a27e44fd861f179908de11081d70276050c591422f850202ea0adcb7f0a522672097c56700be28ea090caeb071e284206fc46b24d502ee19e8275025e0c3432b80fb0212048406f8105057a09ac449836f00b60d5c1178d7d05b615c424980bb099a0df40ad829910c902ee19e830d024235f416d857109260a5420e82b3069e089c0739131017608dc2648f431cfa3a4475290d31c650b5e00d82d71a0d224e32b8275025e0c341ab833d045e089c2f98d7d19d603ec08281090566048416e9141086616447128f588ae30d5c71b412f8cae0afc15e8381045e0cbc1ab83a91c6e124c11389ef0f3e3404407812f10de44244c2419f844e224c0cf85711e8521be09791d30cc629f2117c49504ea392c15e865720f235f424b822f065e089c19e834f061a04141598125228222ec7a18f57016a38ac4378be89c97195c045873722f5373e1138b3d0f3e373c6804e37844e274a54bc497152d383e36284ec84af180c12b4dcfa3de2612348c4f10c2a1a443694ccb8bea40c2603cccb0c4d2d668b5817a959f2bac567838317d12cee09f8c06964739b40e3437d9afa05ac1be447d86aa0b1a125c14d1c9506de8d581b682db2b9c59d8ffb02d9089e08382270496080c1aa817e8497041c082824b06aa089c0bf817d028217646e7424b820a0d5411382bd02fe054473f824b050e11f42e2817d0282089c143823f164605fa125c355044e05f40a0817f047a092c59145598ab22d621b8c3711eb537ce90e8df31b4536ae3c2917a8833166c20c4be9969a2fa45754d718096394a089c31302252f366d58ee11d912c6e395873313712ae658d8ab906662f325b4caab16fe0ccc57d4af795d62a7c1998b4e954f2da457b8333154d2fa60978b3e962b17dc0ed4a718bea33aa2b0cd6f125e15845668a70954319848a443858e6e1cc461182b7070929665f48aa084a329644ea8ff704a239847348d711cb909467fb8251085e2c546b88ffc84a33fbc265825097d32fa414f889a80d300a41f590a700d1373e2f58b229b6f3f7c38f8fc49adf35bc5f4829d1135361683582b9202a46226adc75b0ea2356a6bccfdf1e1606bc7614d75a0d60a1a350c5df0d41067e5808b91025e2dc204fc09f033d35462f98d358cae05ac5174b238caa33ac6a84a578be633aa4d6c66314ad0a660ff812105310bc613f82f092f313c426042f98bc20f8a178c65705e21ac439c872b0e6617c41a7826b05020b0417c895717f10be62ec866f077a0be43238d8485f308142ed861508890bc632b835700420ea4179873f073e0bc41a7841d01820be42488281167a4014823897917d62c8a4bcc9ad1d350be61ab80210cae1cc439b833d069e0a0416083bd12f10bc61ab82f905e20082697c39122e50716060803d038933e611b892e99731cfc01049799afa42424aec95d12f1311673f9025014930ce842900c974f16742d085a3174d30b61008f6296c717449248b628e4b11e43928845908a22d25e2c7a7000e01ba234d0c7157e41442344ad7871a2b5a5d5cbc51e1d25b631986f8868348841a0491f92da247a088c4c702210a6604f82988bcf179c78e43998732432a5d1c7890b512b863ba9026896b055c25a45cb81c6172a120c2411865002e019800a8207040c67c4a95841a42ba1a0c6c70681056e0ad8baa87f3090c1fc45a58bda) (ReplayFast.packedGroup 6 0x4ac31f8fb682db394413f8c251f5d04ae0128f3f23763adc14e8a571f05040601b8c9080e301340d4406380c609bc7df406380c60abc7c180251e7e01c414e8eb680e3018c1368e5104d63ebc15e80711e0200940b6830680e30594639812a80c70c6c1378fbf004a3cfc46e87e50f4e09ac7d783070202039c5638fb900c641ac20e816f00e1040616081011d6e0e5c0128f3f053a45dc7c14101804a0404135830683931b1c37a412b804a3cfc01885e311ba04ac3f280070f4e01bc20e842f22c63eda080c10103920eb2080c10104d609b40be410184d63ebc1378fbf004a3cfc1368e5102023c0486281650fca1f8c3d388090c363ee460083110dc60ce2080cd6702010c6e1368e5082db072406081c91ace05b2012c3211d6e0e1418d83211d6e09d40128309074200fc9428fbb07b2098c7b98faf1c360c7a1ecc46b11c63ef21d0c321020a3ada012c31b06423adc0128385a3763eda012c65710e609d47d7816506423adc0458fbd007e0ea488f8fbb004a10bc18f402588d6138c01289fd1dd10c865388f83053e3ed443984a91f6e0c840458fbc864309dc72882751f5e05940d7847109c6000c3e188290d360c7e13c8fbe863709dc72842cf8d92106215ad2a90cc90ace2ad875f239e3492130c99d1662096e2948b7e84a336146c6423d8b42167c5c14237892e0b02119c25b0581075e16082b5050d070611e82c104c62c3a0dfc16b1c010576385870907ad048e3b1876b1e823b8a05dc2c106ba371203bc58b0e1a1e1c1d38740808f011c05d8092808f195c0ae80bb02464124160922f00ee011c06085f50be21e1424e85b50ce207bc11581c104da323c80a8d071b2606fa0e0c5f10bd61be42f985f50b920a1c12c82af12860a3461181c11c561be42e485c50da635bc4bc90468383239c3d18ec520ee135c760415d8176048c82482c1245e01dc2f885eb0df2011c06085f30bea172404585b30cae127483c8307061e1cbc338904109de0574143825906fa2c2c12888e70f46329c83b415d893a038c0eb803900b2348c461412380ee02ec2504109807205ea03bc0770176412416080770cae17c42f586f9017632e424880470be60424091844500f617c42f985eb0df241243c290e300420e042da81f1088a01940ae85f10bea2afc092830a82bb130427d88ed123a0b3c0c485692166246a091c0770922171c08484610cae1e142f885eb0df202ec65c85b503ea0084824841d008e03042f985f508720a1c49f82af070a0964278838109822474476871d0df2411c83b85d31b722da45e68e910ad223040ae410980ee195c3c285f10bd61be405d8cb90b6a07d40f78021092217d42e385c5255e36442328015021210e420d828709e20e12084c0770cae1e142f885eb0df202ec65c85b503de008402385f50b92124432b8d9108ca006c00792af0e621e14871854d08d2231c70b40778be217ac37c80bb008e17cc2fa85c902460ef432b8cb9093e00843988737038211140eb808100ee01ec08483cd0465075e6c68c4d038709b480a41c1893e0ef41428409080e0f641434191853a3e420aeced7053a3e7a091c6570be217ac37c80bb18d60082084c7310b9a172492b89710aa6121c24288f9195613d461140bb808e17cc2fa85f10bd6171c2e28227020e02ec37c810501f6042415e8287049a00140c8841d092e124c222900f0cae45c487f8a6d02ba1b4482b917703fe13bc7498123101e3a447cb8bcd125e03947d186e31ef62faa0c8c5f50bd6041c05d8287049a001415e8109044e011c2f885c50cae06443c285b501161a147a88307121e0c7c1304191817617c42f586f91c6d063e86a84c0817702ec32b413b8fba02d449940d7960202d450240bb820a041c02385f50be2067c15f83570eb21d8405d849701ae1d042ab83b906ae0cbc113879f18ba0ebc4fb40d7857e089c02381050be2041c0cf83570176125c4f784930be60e0404582f31b9d02ee2f985eb020e28241dc8759044e011c2fa8ac118ba022c6294047808e195a024c6f913a5011e09d80d70742088411385f30bea17c42f585cd22c201249278107008e4a6405d86f9050e44044e9404981ae0e842fa85f10bd617342e481c303fa063c0c88107038238942768049028616ac14641c38276035c1d082210752075a09dc1050741035e1d081050cae0e840e18c5b027617340a180d70bd617c411391610b16172482082b3011617d42e28107046d0ace3b382030de63f2211bc65700b6316c397873504423d4411b82b31b3a329437c837d057a357414342b38566067c18342b3864239d20e1c65701160e8411085f50be217240fe81c31ea21a14186831b05650e862f983a105e20b6a1d0c3a11b8a195a1d0c5f10bd61be42f985f50b92195c8b084a1093e0084398873707420a1c222922f0582096c20383d984b20f621d0c6570be217ac37c9161094200841d0849f050a09b42b8c8870581159e13181050582225433f42858872128211fc24d000a08fc142456186ae2e8a28ac6c503490d063898340899b177c341810f17fd132606586631579112e36390168827104c46343b18c8a350a1b5c36b17b90dd684f861886e7089c94d4371a0463f3c2618fda86df48b46ba43538762032c225433d8bd621a470042998b12482214ad0d521b6047c0bd4093a45e)) (q (ReplayFast.packedGroup 6 0xc1a127c0a70ebe158a048d24304ee093c6078c05053e0242127c2752486093c6968d6b053e49bc62b424f84ca01a49218005063e36946a2829f183505b602580290bc2180c2178c0681bf49bc127406984f20a043b08265000a0eec1db8cd505062fec034902b02da10b43d087a30f221fa421b8ce1178231c41898cd080d3037c319876105062fec1408cd500d2335c13287651afa40d23b2c3b9076e1ad40b7842d12ce25d41c389988ec301a493782450ec2093c1298281060d1d8693780690ebf09141508c5c81bf089c917406980d249bc1328283245e09e407380df17f617ac04590811d221d7c1808cfa8ebf001402585e5085a328206fc28324de48bc073827904ca080c0fa83bd0bd60a4404590810ebe093c6428c7918da138406f475f800a0a746878c0502c710b455d406984ca001410181f5077a0a041418279019e058c2f4829d245e039c2f582910116420464a8c051a5a267c69f804b02ca138c0344163800a0a0c13c8bfb00960a0466a8c8b1b5a033c9378ddd04ca0f4410181f5077a0a449178ccd01ce058c3d08b2a8e271a6c41687a910461fa4217860300962b9454d887b241a1eb403646ef885e2fb20d8c6ef036206bc76746ef9dce3fe2027c20f009d181e68f8fea87a70f4c303431986321fe2347c5b70ee24262339c2271d5d0ab633182ac8cb7076c187446786ae1be205ec467206e003c0088946806300c436b9235178a1f9204ac153012a02f20b6c02902d909460718250838b49bc0e2461b8c66186a30cc1f10c310446213811087ab49bc1ea40bf8d9a02fa1bbc0dd24a106560ca83768017139c00542d584860b52072c24501c90b361668a3c8c93088432d40bd844e02f21bdc5d906f5186e1b08b9a8c33080451c46178b92412c87286528c171cec39c8f168ba70d8437c45c9808e33aa104c76504123b040d68f088523191c92182908b5710dc24f8345a04a123a11bc63304f20a0c11b83b70776001491780e7044e1e4c6068cd5157610f413242378c6617ac8188ceb0b9208dc15e85cb23c20d8c0f987530b5508de2e48633050608dc2e982c1068a203a2e9c6330b99172631985c90f0e1cdc3c2873300420af42e945c982d618cc6b486430bd640c46be82050da6172411b86330506174c84a880e8ba70b042e6c227101d08de82482368b9309bc31985eb206233ac15e85cb057207cc2d5c49f0b6a16364e58cb88acf089c250456398ba16ec14f8ccc83d31dc40f445539d323cec14f8f988a9b1904339419183223d2a2a4ca7716fa2e044578ad48a0314043bf8775173114065818771160d12f618784359bd247521fdc0fd25090b1607f82e080830b1402084f51d0d01061628501086a010479082c504ee38d434d83fb04c63be221ac2c50bea0104790846d0caa191479242c5858a04147438ef1008e1522162c041058a38d421a8e87097a0b8221acef1086a17ac2a444359e5a010479082c51c6a10bc25e82da858b10d41708e87058a3c8c142843505063cb40208f210cae458421588e6858b010479082831e5a108477882a11e36022c795847104ba20b43f382c48083010421e9247008301048f58e348083010477885f323763a1c2a4c29d19d63bfa020c26300823cb2280c2791e5910d620e85491e4210d4791854d11061e443f4827f04da3c3477c907318e22f0427485011e5115361418f2d0a923c8421a8f230c0209dc778841d0bc6189c371827f1e19152613682831e5a3be413b8ef107c201fc1788f0d006a10743718d388a0312ec276c31300490fee1fd84ec89eb00fc32b83ad0bea33ac13a90311b8a159a276c2751e19010602084a91de101061228ef90c3a019427680411d0e0a8414e8f1b1dfe191c4e08f21085e1fb455d82a701ce015a020c2450c3a019402044ed8c3a019412280411d0e0a8414e8f1b1dfe022c52b8f2b08e23c82020c657020a0eb4020916109420bc414344cf8906423225eccc5097a01942678f0d1e5a05bc371896d02fa00840458b3d137912f6662843d088638d425e8f0d099f067c17844bd883a10f421b8f23009a09e4790816f1a3a3bc216dc2db11cd006e322853f11ae192400d84bd0ac6172439a8ef6899720345f2848f0eb61402103c2070ed6123a25cc5eb20b218d4305836688d341841fc8d2880bb41ac80a805d1b09119685b84a085ef0bdc17e830304f21be401082e0828b11940a28fe088cb11947ed84cf1f9d119680e84cb1f990ace46282b3129511868dd82f08813138c1ecc033026639ec1f543598be212e2080c3d9020204fc1ce8e0506b209f418743d9820204fc377828302f9040610f813f06c205f485d923323ce089c08043cb844e0b021d0c78704590e166b88f74845b08b41e74339a4ae12f2190c6830db2136c3ea41e98cc607a20f6c20b03d90c7e0148c2521a205b20aecce502ba332208cc3d7143900f61878307007a238c0e5822702310c6e2b4884a862334c481b42af8a9213e20d4c64317a504ae0f9820102f5018e273861680af0b041e58286804b04ac0124041875a195c0209163251a22548e3916112fd00967db80571f7e0abc0318f73004a3cfc02b8fbf0506394401a81a90fca1e9c0b6c42d149d015e0d487e10f2a1f9441587a700c63dcc0128f3f02da180c2178d4f1162148402b42af85023eba0d4c0251e7e) (ReplayFast.packedGroup 6 0x2a042b48ecc81ef054c27d80f7091d1d965438a730a462a0c54287770ec9121e0a9822b0906121c6f981fe8ed70e441c78a8922c227823b2c78d0eb223c41a783a3078627841d28397041a2a2453180af117215fc53b4759857a1d623b0c38f11dd1d663b0876515061d64113894f042a2a148f7849514f51d96113894f0eca1d9e2928a728ec31d641c88a89071e1d844f04765950a1d64113894f042a47bc2498a7a8ec31d641c0838314c61c3c2e491e48ebf0e448e94759857e0af4534471b865e414c01d449b95ba013445e41578d8a19c481484071b1a055c24d92b48cdf1764160866f0e9d0ade15b82c087571fdc793804085e7279c46d409585fa0bcc143405d80ba0b02013c8dd004e0eaa002c0050129006e002801a86b300141ac44b9800a12e204ec00501390c4600283108c23001430842cf800a0b3a157c005055d0cf6002833c8e3300146de4419800a10621bec00506f91bce0028b1a8dd300145dc46e7800a3f9a2a0c0050a81071e00281c68d9f001473a4539800a14e2364c00515310076002801c8c33001430c46ad800a1c6a352c0051371192e00286ce8c930014325440b800a102a312c0050c91182e0028d5a8c0f00147ce45db800a258a2e2c0051ea116ee0028b268adf00142b7459b800a308a2c9c0050d91158e00289588abf001467f4103800a040a2a3c00519e913be00286e6894f001425344ed800a275a275c0050dd112fe0028bb6896300142cd44af800a164a24dc0050a8d104e00284ee880700142754401800a12fa1f7c005095d0f16002849a877b001425843bb800a21521dcc00508050ede0028400865b00141e24329800a0ca210bc005042d0816002820483ff00140ff431f97a20c7c28f851317650c7e35289c2861b06242af4307a41a3a7a16dc0af13e10ace0578a188523084c8b3426586c2336a0c2c26f030904d60a8818521fa0994114880105ce04d2132c185044e41ea0fac49503e9094e106820f12ee089c47e424f8d621ae42ed4207800a18444ac4203800a087c4c741fd84560cfa0fac34b082507460878408833f00148e384ef0cad05e600285eb0dd61b9431585930d5a1c620bbcc0120ae43fa0b6c79d0619058e0b18427083e39720b1cfe5085a397a03dc1631c6247ac0b18e3101fa01ec5d580e5808e420203dc1631c6205b474280e51e3201ec8dc8f0f020e10ac16d407b82c638c413b8eef083a01ec81f89551e1d05b60b18e3101fb03f432b80c105c235848b0827f04da464421c849f1b8a15c20b1c1631d0a46ec78780e51e3210bc0b18e85020a195c06084f505c24584777849f08f62fac46e87df0f222b747888483080e32b46f091fb1e29058e0728f1902da3c3c0b18eef0bea029c8408bab04ea098c7818e1b1de905b60b184a91ddd058e0b18a57053a3bf20b1c0e51e323c3c21781631e2e11c44aa416381ca3c6478789cb0082195c38e88c081cb1fac78785eb21023c4c141826f04f2058c08282e10cae0394319846b0c1600820b1cf0f175603967188ef5085a3bbc2f48e310096326c140816f1e05037e002819e819f011c32a409180ea05da042ce91125e03943038e9c80db219c90940698ad2225a02bc07500f21ff2021c8c71ba62e74196403b807641944af833303bd00ee55b89bc8033089c82184a0800b00141268069007600642b182868033015c0228018807701b401d805707de006201dc3550076006402b83ed0b8a003403482030ece1bcc4b084ff152e48ba01dc019008600ec0348057040607d40bc86f313a501b602b928f003101a600c8057248d018e48f895d1361015e00c8005049a0ef421f843d00d201b413a8063092e015a031c06d00c61d9c00c8433040613fc61f406d803210fc21e8005049a01b2034c019087a10fc002824d00d201b6254828680d300648dd81f503fa09d462e806900da0744197801900c61d9c219820309fe0ee41de83b7251a48bc4e58207117e125c4fb8357056501b60fa81fd003246ec21f843d000a0934143806903a217643ac830d0126491424b8d51251a2b8a034d1a50031018e00c843f06aa40aa014c07500f2007a00cc069003200a42b18c2e8053018c13f806d005200640488bfb040607d41de82911a4101b6031801924de09fc5f740638052158c18f402980320244132827704ea303417e8bf5000a0bfc1728c351812139c61c4019812201a413280050052012c00c8275245e039c04280cf085e05b403687a10f521fa44168a9b05ca018a067d22f01ce09d40028d83049e0bf465f8b2b019e1ea46b1882d05da416c70840cf81520bfc708408581220064917806904ca094c042810518fd02160738275000a012c014842f02da01b43d087a90fd220b454d8063800a0bfc17e806309da361a031c0630db6327a00cc265012201a4002801904a6037c067926f18fe3214628842f010a0bcc62b401980d20064002804b04ca00a40328091049a058c217830701ce01b43d4882d050e0bcc17a90711916018c67d430780d202440328005049a0ef402b416399ee41bc0028163049f11c40458e0681230244921824f00d2024418380050096099406f85bb24de31fc642842f20de1892183d243060e0eec6068563820e48ba1ddd243012209fc6078bfb05363012183c091049e0c1a18fc06920d90c1e19780df04a6))) (q (q (ReplayFast.packedGroup 6 0x177c1d38871084237040458d33053e363a210c59f0b3a11bc93d43298006318c27380330bbe0ca44148d488653220427386570e3a1b642dc40038b42167426f800318de32042f58d6919d640c432182cb189e0ca436a928b18b220fc0b4885f0a5d100e627871d242d000e26f84031b6a37c42f586571ad240c438e864305960c6419486d51bda35ec04580031b35100e20185e504d5100e0448dc70b46167c32b8d690e3a18dc16584590daa26ac41f43a789ce09aa1d1c59f0b3a3084615846f25210c662cf859d0dfa11c4270882684d711b42298839184d09768349252814310ac0509116800716842ce81ad02d214bc875800283d732041418bf0813334cc14d8d8e80ef1e24953402d820a00b401fc0a7075a195c3a6859f03c607ac3a3859d22c237845ed904d125100b62e4908d12e602649428011007e195c6be80c100ee0b0480a825904d6385a00dc02d0036080c643401b84ba33f400d8df7050b17d4840425d853a17246a5401b805a006c8a08dcc8037006c61b846d08a620bc411869b1c2617ac13c8ceb19fa0a746a5401b80360974643401b805a006c02c80ff07460a1212ec2831c2609746fb91eb1b9a09dc67e842b06310e8e07f88e5006e030212ec27719fa006c82784cf1a960a74643401b87463e846f291eb1b9a108492988330f2220f44118651003637dc18c928b190e35846a5401ba3d6373426a84c3003500b601680e51bed006e701801b1c190106929903d251500b60168dcd008233f420e85c91a964a2c417882304ba0a6c2358da901163832016c02d2376321a016c04119fa10742d0802d063237348f58433087a30dc6f28e1324a63724419883d0166114a18cc5e9249501062fa859d09ea420464380410922124c32b83a71bc224542fa90811bee13d4643846d06310e9e3a6859f03c607ac3a3859d171a24a481c8bda808313d464385f52102168c2cf83a70cae45840208b6f016a28ca020c5f5210213d464383a70cae37dc13b8c370b4641e42c382fd04ea383487380411b1211bc0b2899a874f168c2cf859d175a2dc432b80b51bc228d21d1c27719f90c662548dcc8613168c2d0804d08460ffa170d0b923a208ac3c484eb1b31007e2d18af90b3a2c042488ae7003e25dc28f8afa803f168c57c859f15fe168457e859d1602233c01b822b02a600141aa824b161601e403a801f1efa495c1038db085930c64455428f8cae35f435a83a90519080e08282e082f7064c10f8153077614e424584ca829b2ac41d3413188021b24246849c812f2e846058bbc80bb086482a4037827e11f459d827f043e00dc100843a806f00dc113849c806f2cec03c803700ba2cec10f820302f6053411385d9003e05442d883a3012e09b4160867105720a3c2014097806e16c41d1805d1676087c101817b059216248b0822704ee0a0c1368305012e0e742b840978fa61ab468586fb073a1744184405d8bb2003400a814f038e23ea01bcb3b00ea2cec10f8227093a143c28885b50eaa15142ec8109040605ec098814d006e49fc00f848f012e0172101c5d9027a05c41014511843e1764100805301ba2d62287c27f16750e9e2ec807900ea080a04fc3a70856027a1d3c3a7084e109473943a79cd63ffa164c13f0d4509960a985a72125015e75991c280a301445418265129e1d9c0288a8300ae0e9c534878b04ca253c319850f14fe0d742d44051874e29a402b823100a20b24544405180a21d6447880cd04ca253c1098a77150a19843b8903880a329ec53b83a714d212445398265129e2a142888a8900a2144c53f451184620b2402b4051874e29a42a285570eb223c4132894f00ce015c3b8851113c2304c3de889922560142288c3a714d215142ab80570b7a2a04380851100a31dc444c88b70cea1c8430e869d00a114463ac88f104ca253c03387bd1bf50e9e3ac923684cb015c1b080570eb223c41328a85074e36648b0855713c2411c1c5861d0cea226484583510ed629a21d3c75905822a0c3ac88f1150a015c1328801074e0e044f088770aea29da132ca890a222a0c54280571b32155c3ac88f104ca2784057839521160e2c44c861d0ce90e2e4e586f884cb1dc402b8d990aae0994539875911e204045318a7707161c0c2fd80b3116e22d439287bd111a03c421786748a231444544447f87ae42ea084c153043e080c084909286bf0b041af80810c36460a132ca8500ae1d64478826515061e24115849114ee29ec06686610ad22a248e685b713c2226492a847f150115a6330875911e203348b0875713c22a04034d1cb0e8601a2132c0570a222a242b4863304c915a62888a8900ae18cc02b86c3026a02042e9861b06c21acc61982868a232a143ac88f10436015c4db89e10202298c1c58703228629da243c5752529015e02b87590581015e5428487129e015c6af8a8280af015c288849114f514463ac88f104262a1c3bb80cd0cc240e453b4487950a2a1c3bb80570eb223c4243878d14ee12448718a7b019a19841ad90b7058e07344f0820d2071121e541822900ae2a1c040835b2126143453f40578eb212745438a730a52253c2888a7f0a462a0c3ac88f10eca29a4542861f0eee015c1978eb312b5015e53b848714d21d640a9913d045623c42ec8b0b02f601e403a812701ee122c0ff82030306015c92b89e11e6a) (ReplayFast.packedGroup 6 0x1be2fb801309f601cc1d492488027155c0ec83810e9a167c2d0859d179e2e9c0c9849303a62f544938223082a2c7a008c041009a000c2fb806f251e1fac8198433001e004c0088071088e028408880bd0922162423140bd8082000c34e874b0e8e16842ce80bd17b20e04391884501cd044615792b50b85039e2d0859d08e62e1205ec0330b42167479c8c4709f6249c0598b8481431ce400140718006167c2d0859d00e21cf46f091611e7213ec5e740718006168c2cf85a100e21aec2e1868b055e30ec5f2830880e3168c2cf85a1256a01c4184858e80e32f941ab90ba8023000c8198013002217dc65e8dd9017a150c2c58b630d8a067a037c04d0066000c0ec806f05fe33ca037c29d14ae3502026c03305f210f421980030bee49642d184a91c5a01c45fb8caf19823234050804d0bc6180441b879109361ea444180e700de189c290904680e310cc0198319022207ac03882a11b2901c605088370f5201c20f5c4a90866338c050804d02ce0fd441b4111895210cc00185f70b4216741948ce303d60444050816709b233b441a8cf310be1cf429886d524910ca621e8433000616842ce8329106e21840508ddf02ce14c437182f51aed0ca621e84330f52319c0388dde863312a421e8433000617dc92c8c3117fa307492988370fce4312184c49117490be6947800284ab11bc22940418066000c0208255060609ce66e800305420a746c78c831a6509562198b148083000c02091131b5d0106001825505f217b402082731b6a191477b8c930e561ccc2ec83b712f60f745eb8485094d010601680a100810be612a8dc724a6000c2f88273210236d2139c003106620f42d1859f0112114c22c846f0c6e324c6e0425d894212748b084850b26284a12ad113000500ce0018033187a09548898c6284ab09541b28c7a84ab00cc61e80030606310c139825d18d209545f5427389aa31ec2618c75006630f4001831910821f9c181827284bb00cc61e800304ba20cc41e830909aa130c63d82f918e90c2612e87911046107c0198c3d000619441818c4284bb107c016830924a6312412e8bf084ab1354215842d190209545f84319806630f400182f98d1a1f5c637928b1a1a313a139c63f188509761398c8081a719141ac92bc80670d9463d85a30b42167426c825d18c600cc17c8c810bc210ac1f480d3105231a442f852d02ce2fc421c8b31167e11ac2418c6e85f30d9463d84d905f2110c21b831885f30a0c12e8c6306ca31ec26c81270b4216745f8842d02ce2d2c5a38f5f1319095600185ed04aa09f46378c4308d60be4349425d86ca31ec26c832881a7097406943659396000a194c003251e496c219831997e231a40f5c5a10b3a059c21389bf0143168c2d090188133236441687e70bcd00b62d185a10809006e04485a30b3e11bc8ed84208007006c0168003014202640f5841d06320bc462c85a10b3a011c2e48655189e136c36e86450a5631bc42d882f25150c662d1859d092e124c26d8b9e83d7039400d80a101321794001841d2496195c38e83191bda1cfc19440a18be6000c20e802d003610cc21e81eb210202820f5c43d086617cc20e85a30b3e16842ce81eb18d2377c04486d906ca14ac42d885d105e227c94584591a6e170490b83a78e3a1a821b2c4df234a32ba0f5c5f324b2168c2d081eb24a60ffc0268c3083d720d4419885f107a4a2c0f585c91a8d07ae2f985a10b3a1b6429584df234a33ac64b40a18b4216746f88dd10db2494c41a885f0a56137c8d28cb28133000c20e85a30b42011c04c8443086e305c6d7804d07fe20cc41e8ceb210634cc9458db4813300b463180030036168c6e386d90132125c248903b05e21be451b80b516e50266001859d01320bc437c892b01662e4a04cc0030b4616742498657174e383c5d740419a2209cc60b40038142000c8a0802d0036011c02080990bca136c1358c7b08d607ac64082f911b21a4c5f8827d18850be62cf859d104620a441788712516100c2c041eb8b42167436c842b0a562c7417c4099808e167c2ce8c631952370423784d708a620fc43885830b0206cc38e8d8f05fa337490b829d1a65010600d802d228202840238003084607ac81884bf06ca0e9c654809907fa13146dd83ef21b6186436686f10482371c0208d32813310942138dc7182e09f404585c9013233721fec5a30b4216742e48d33251620fc41d885f106214ac92983fd0daa371c2fe8e00874f0d9402385e5074e136c20f843b251633ac627443b8b46168441d882f1062208c2ee83fe86cb36bc1d38c6883d7108c02390310142000c8a0802d003610ec2a081eb1b7613142568853107a4a2c6758d3283d7108c0239031003600b48a08003014210ec2a084bf0c2a0e9c63a8365095a07ac429871d107a1c149458241189d10ee65483a71879108e39a865683d7006c26d802d0d0212b43cd88511052227446c86a103d50e9e2f284db04d50286001914101ca00b400d8c6f1b6a32cc0508ded01160ca62e48d9b053e34ea050c3190e3e366c17e8ce90e3a011c90b829d1a75000e8a080e5005a006c001832900560e9c6da84e70b42167405043a7803600b4072914109be000c2ef8329074e108c41f8453251611bc699843b1b81108e19480030bbe0e9c43884211b82108c21dc08b1b1e0a845388cdc8847)) (q (ReplayFast.packedGroup 6 0x14745c9402d8026167400e806f01ce44c456c8b7b024e000c34e874b03ce078c3a38b95005a039c009859d11aa168c5b8801d00de44ec3ae807101c2123a038c00300821a3486d811b0026168c2ce8b7111aa00740c98071080e3abc59b40e78026167446a85a316e202842cc80e10006010434690db0026168c2ce8b71003a02842cc81cd172a155c03781c709e636341778a7925462e440f48ad881c3038406e8df880e313b409e8f7c80830074009806f024e000c2ce807116f60104073872d0aaa07e42ce85a316e2297c27d8b93080e147459b40e7824e01bc009801d0b3a2dec02085a316e201c461d85990e2a132c0bd84071346147c59b4041a12e167456c80030d3a1d2c0f381e30e8e34642a78b95005b00b4513401d8b3e1674009806f003e2e32009c0330b46167c0098227006e00740208919146602c45b74041803a004c01b822b00de049c001869d0e96168c0f381e30e8e007c3ab8a1f16d62dd43e8838d07022b4c17792a2803b0104248801300de039c01b822b00061d5c088913d0302046c00e40bf8d8a0b8200ec153017e176417d814101ee00742089256830317646d190b908221d6c0a08ac88223049c001869d0e96079c0f187470b42467c5bb92a51716425c56b87d081cf0104037804d0179010600980370456089c01980032446010454790b90ea649f42da40bd802200cc23684711bd9004e03780330b46167c0098491092e007c5b78911017a039c0578a1e817b168c5b5859f16de266c001869d0e96079c18085870b122dd40888a1e803f004400f8032802701bc00880330026007e236847106ca37b2009c0330b46167c0098b2f166a125400f858911cd007e00985a3165e12542cf8b3500de00cc07388e6802701bc00185a30b42004c0c0849513362db40cf913101ce0bbc17d8301216e4184566801f017a2aa20cfc5a3092a2dac4cd80030d3a1d2c0f385890b0e287c5ba82bf0cf6007a0c0c0130022000c216819f0602162417d82ef216e4a8c0c0419f80de44c42a280e70303176400190c7121e2b3418084351821044617d867b216e007a073d19d0ed1004e2cf801281a7268428f8b34817b0cc46b6407389f2240427d40718b4216745c2406f8762000a026c5870cad00b61c687d0803733cc00d8ce8802300b4008841d05f100b6008841d0066000c1b28dc1009a371c2f6826f1a2201c46da846f04aa20fc41d8871106200b46d7860d0c6a1bac372806f095e4af2038c003083a17642f6864501a63bdc37581810e560eda037c0030b3e167438e873b0b0a06cc6c7404d802200cc2188c17009a09ec139404d802210946d78431182e18741b2803300de21b4417881300b2370420e80030be20134399872b0bb235fc20c8205059e120c27886371b6a354c6dd406f802210c460b84251b5e18741b280331b821074001859f0b3a013438e873b0e66363c6bf81b3090601bc2c2404d800617c420e8ef706ce1b846da8d0b174611bc33984a08083167c2d08a45047a02c4492401396f2147c4d040118006272c0088013009a01cc2ec8033008201c465480031b82221481480bf09b21a2400d83dd1b6901ce039849f00820044026859d00e6168c654822700fe26bc0b38c1680e700cc0208011009a004c81d80719952000c2d180710922125c0398a1f035a363c5b581290222266a039c5a3016a02cc47540718006168c2ce807300e228d2039c0030b3a01cc5138071835e06b40388dc080e7124c2ce83148027013401985a10b3a004c0398a47174e124c5c280b1124d01ce2d185a1092e12445188b6d0162245a009c04d0b46167c2d0801300e612442c48ba480e7167c2d0859d179e162c32b4013809a00440208dc12076004a026c0410066168c2cf85a10b3a01345a98b551682125459989090162284c2c48193044a074a026c041002232a401980030b46167c2d0859d009a01cc6e081af141e285c50a88c9141a12542378db508b617c477b87330e1a0972039c04d0082004465480330b4602f42d985b101ce01cc5988ca9000628340d681291b1e2624088c2f50d45039e1138495167e283c094898a80e7168c2cf85d901ce02c45078a1500e62842073c5d90b46167c4858907120a01ce263807309d636ea05ec04d0b3a000c0088041195200cc50b81ad00e340b46c7404d8082004465485a30b3e16740268071017a2d6c5a288d1169601ce00184c71b761a3429f85f108a218e483f8072817b167c2c4803713222d240b485211ae60d5c5af40718b46167c03885b30b6216245a18b490912122c263856f1b7501c600185a30b3e16745ad8b4511a2064c244840f091613b44c989d30be205a493184ef1ae5013600880330b4616746e0804d00e22d142418db508de2cda038c0111b82010401985a30b3e08940e981931686120c59a806f88de36d2026c0410006168c2cf804d22c208940e981fb03260b345a1404d8082221400185a30b3e16745ad8b4511a222240c985f1017e4992008c0410006168c2cf85a10b3a17dc02680110aae01c405e806f16b62d145aa88d11112064c932863903a6103c7ae406f8aae22140ec8003086601ba05ec04d110a168c2cf85a1044a074c0c982f908661244904921b174901c60268557000601c411281d3213a12449474071809a000c2fb83ed1146155c44281d90006) (ReplayFast.packedGroup 6 0xb04137866a83d3125c31980e883c71e1432b4177a1fe13c40bb40e98b1a195a013d141083a10f421f84331fc6396c01384a91e99009e0268167004e3f5a026c0e91d0601340f18eed14e2022c77d829f1e05078e07481e91d0503a6074804d0116041410189cb0df20082074c04d0116041410189cb0c660082026c21d03d608742fa90811e0e078c71782011d06088c7828f09193a07e40f8804b811249e441687b301d6208c41787e90bc200bc238860300961bbc6828a9b0f82200c64d877701d2051c35e8663009a14dc31d8456844712a410ec2011d0607a477642018cae13d41d680e1006507e621782771c5d07c61318ef283d709e478541e384ee078a0f4c29d0b923bea0f1ceed0b9203f477d829d1d05074e2bf8e4917b9071e1048004831b0e1c9554159808a196a0a1c5f514e2070206ec0b90d6a0cbc37c80b90d6a1e0c197862b0c6209e437b8d7d04821b1c8c8828e81730ea48b0832f02860cbc6e280dd01720b0405e81590246063205ec0bd1c49063665a836303e208047ec83d50bad050e0e980dc81cf1b4433240b981ba0cbc1d480e101ce02e42e28323038d02e61d485d9044206347128159017207640a1837a81cf03741978d2901cd074e2c582b4838f098c6d38bbf038d03761978dc503c20cbc6e291610f3e0cbc6e283a922c209c401d89d301ba146428d916113a6124c4d8880f0ada087209ac953196e493206ec0e1004102960c3828b0555027613f80de800b04d40f58135013a283405280dd140204d40028935013a14a450640dda3820274506813503a624d451484c901b9074e0e98134813b04d40f18a2703d20274293893483d304d436a81f9026a078c2938a2683c704d40f186d503d207e60fc893483d307a409a41e39402078c04e86df026a1dec49a83370792206c4468491143e480451441e98a4228820f1c497144e089c66741358446333c09a8361145504d61118ccf145604d41118a2b03d228043c582290576078c11380810c660d7c73f90bb0a8d07a65158a29044616b40f48a230a062882111ca2b144e0d5c5158223141a18cc05f89350f1216a451185091441088e05f89350a3e28820c5c361044e12740409017208618cc4b691052226018422240bf8316280405f8a231442079c2828a0c83cf0d846cc89cb12d9062e11388e90456200415d8381145227740f38a2d07361d5c4f9818b144907e651581d383a60d6c1148081212607ae51185071441079e3c681e71456074c2488a1f0cc2438c2ab8695233227cc1c087030d1d079e1ae90b705762774457839713e5074e5068523144e0d6c82440dd85762772052c523144d0276500809d017e28aa04eca01000a34245134005845600140a988cb06aa1a8c585803903a60ccc4f590611a52415c12f8857118e02040928c4b013a03740cd86110149074e1aa8b0b00ca089c47481d3143e1244506851d144102fe51481e9017e079a0f4c153044e23a48ef83f7144e07a450f929d03c7078c50641e98efe3d3a05fd1df07ee1b1411388e9145208ac05f8a1f093a1204132884f065e3fca05fc78904562a3c24880bf09a5079e1df83ca83c7145c51041d3843203348d48e810e521d143da8a2b1092464c8ef405d8162017202aca4912762e242818b928063177c018405380a6015437441cd839a19a46b441cd857a18242a641c5a56a1a346d041b38eb61b1420c41ada4721be20cfc41d13a5060675d842b1d8505ee66f815b9c7e056a041c00f002a0274041414d84561db209ec4af1ad2181a08ac5cb21923632088c489231103de160867f00f20a1a073d1610cc903863958733017a08142f8903081a7089c07782c0817b1a2439d85d90be21ce435a916119d602f430a83dd01a603840ec83032226039c07b80f98822103424c40f7810a2312073d01f1ece07642ec8df881c3034c344873b0bb217c467587390d6a458433289d30da213dc20680e708c207140708dc515620702073c0f90c4903860e290ad0609034e39d8739224502f639c873b017a17c467586b522c20ec4891880f17c6034c6fe808481a745840828115093d02f68dd91a503b1028686f85d70299000e001871280e3000c1a9406f8006334a026c0030fb5010600187aa807f1ac435c863880670ea4187402d8752448a00fc4e51f2900763ba801b8d2e07946fa40138872016447240118bda40c40b5860b042e3802001c011000604141d8803e802301bc0098011003e006c26e801c803700cc00f80bd0082114c4178823107e21c40098011005e00b41f28693085a006c646827d17ed006e026801a8083007c05e8013002200cc2cf859d1bda32cc02081af0b0621c4414882117e61a4c2168df119d2013613e83a2805b0044019826b0bc2004c70484211981007e00f804d003e000c2cf85a1005a17c439c8bb10dc21b14373402d803e00cc00885a30b3e00b4020846d16de1244512803701a50106009801109ba32ca016c1a10142165a00fc3650b4616740168b710b3a00b4019801f122a124c3398b36805b000c1d880bc803f004c1b281d90006167c2ce85f10e7619643d28645227602f45c6401d89aa32ea009c06f003e000c020868d21b60074009806f0b4616745b88b7b01ce00b488e81f900e21a3486d8763091213fa038c1fb0b4616745b8848f09e2101c2a58b370f06)))) (q (q (q (ReplayFast.packedGroup 6 0x39c72387a305e60c3c022827704c629c40a1889b202a45ba073c0cf00a61ce437c873f0e720df4665830e819f00f4137822080a700f439f873901ce008425c80f700a642242fa826314e2092481882c102aa19fa029c0cf007a1cfc39c80e7004217646478277097a014c18740f7807a1cfc39c80e700421192073c7350e5e1ce46aa8416819f1ce406781850391033e07380cf0e7e47d401e8ceb058241ec80a849c81cf033c25c873f23ea00f439c85f520f60a1c03a907b228a1d8c87781510bb212f418782d302e6184407b40cf807a1cfc39c802100c718cc0e4403d8e5e1cfc39a873900c61be46aa84170dee1b0406787350e72018c9538d550e7e089c013872f0b9201b406e86f9076e176420b86f70d8217ac0ac80e717a241e4364833d0c2e46140ca8199024204d40618cd9007904d6141822704f208bc365816f1faa2632090c1211b3e43c41758eac81cf0a0c0678865092a4ac40b18279020a3aa4216822e819f09e41464063804e089c03680dd0e7e0e8439a8739019e173c2e3864101ce41e424a822702f62584234892d0f4600ec03182bd016a147428f813506362732073c0cf0e6a12bc113806d01ba1cfc1d080e7057a089c4f7855703c209c46f1813480db01b40ad873f0e721be409b8027033e239c0608c771d72286c1c7846515e9067e39f83a1044e009c39c806d0df205ac6be815b0e6a4504024896120f21254023903108d2067c6538707208205b20cfc12117d104de39c806d0df21764013916113a6156410f80d32126054c03a81368243458485b812080db009c39a872f076e17ac0ad863500da128411482271caa104a0adc7350e5e1074111815b0bd607020adc223083a1cfc39a872f0e72067c8b090b7228216cc0238f6f206212c420987d3045a05fc4e3815b08d213c465383ad0302411c05a82bd1ead08b67b7841d1a160b1462584f1030212546539046833f10742508227033e088e111841d0e7e155c03684a10452089c1d084130d8a25f41d7831e8453073425041eb9f820a7c7c3406d8e721be40f591410e7e458439c907900ee01b40608d7d096e329c8238ebb085a0a0c70e41eb8e7e42dc8b082230bd601b406088e71d722b046b48ceb230a07ec0f542238e721be2036c7390e5e1cfc2ec8d7d00da45043c184130d8a41e420b8227092a0f1411186c90742329c3ac8a9f131a3d945a642238df20a0c4cb42218b92009c24e84a1202a4124160421d81f2450204cce1d1d1a026475d4201977a06246fa41f9819a07c65a681e989222e820e0c3b70c6905de83e895106ea274209ec655093e19146c640fb8ec20e2205cc65701f610dc26882bd01f2195c08280470caa1914818816b044e009c039813d0cca089c15f8f97017207042e4846902ee1cdc04241c1826a24b40f089ad04e105de1318d28827b01cc2e6411d9f2e24b409a81e1175209c207dc02701f201fc22280fb070218cc30e80470caa191432b8073083a08dc15f8227020a0af47cb80b90cca1e7c68089ef118e0dd409a40fb81f601fc07c8445008e195432286570b9203e4013841d046e041404240fb80fe03e413c844481f312a4045865723d6024c07c873b01bd03e604580930cae124c15f85c923d6009c03991bb125e024c113832f01be0af41ab80e113de203c3cf8d012232277c331857b00a1022e0b58657238e47ac946843d00e6022c07c896f03ae07cc86b40f9887a13448f59009008e01cc11382bd18662e3c332408b887a195c26891eb201235f40b58433238e011c8d2808a81d324dc8e9408b873e166c39d873717be0fe470b92410da6047427d402781d201fc4e580df01d21724045802700e6164489b80470caa191481884230bb235f40b586571396089c4b680f9121e04f412480fa827b3cdc4b240fb844e0a34234866481f303a4013808b1396195c07d80470caa19140b580f904f21a1207cc07f12da108c0398047206212fc2498445027a05b407c84f1097503e612485910bb2011c113896501f2199209ec287057a05da07dd1a509521a12013c0e909261724113855700e6088409e80470116272c211865702d640c42ec822d21f20cac4b680b9057a03ec2b781c1004e46946534027809a22ec26f80268383089c5528759158a0ebc4c28bc30c462eea09ec0e900fe272c06f40e980e6127c32b89cb01d2011c2118655027a1b14818864512da0bc40e0896f01c602ea0e0c6550c8a40c421182f112de0c440fd8ae280e7078c039849703d242dc160826d03e207020f1c07304fe022c0f141ef85e63dfc01d41e3892e412403982c104da0706023865717f21e144ab4073892e078c02385c90cae40ec8229031210205ac6be86550f0a12bc0fc873b0e7e151487385b5058207bc0f98d91038219bc8f086f90da60804219807284031be420e84450d22130401d904720ed07e632b8785092e011c32a84af1afa05ac8409031208a40ec2e485d903c607a485b81f11a6a16d40fc81f3028507e687387850b6a07bc86690b705821244143907b046607e4889844518c208047cb8acd1b150806042879283f31e142da81ef1b2242dc24882c703f211148058c6109e231f438d8d8b1f2e3cba0fcc78508661ad436980738e3201ca0f8c49703c60e2c07441e9892e024a0f1c5eb03c6125c6758d6903d215142da81f303d7) (ReplayFast.packedGroup 6 0xce203fcb97170d018605c807f00c2037a02fc05f014901862e482d705c61cec39583790e7203840d7807f092603e40b585bb0762111403081970186040c20d84f11a31065e03f80f9035e111416b8739076216ec6be816b0bb206cc5458d19032e13c46ec41b385ae1cec39c849701c2172413a8cf8820748f408141af850202e20d3c5d9145d068e01e8e24833f328c5bf419980b605720cac39d0bf20b4443f825f20361c5c1a041918afe4a7a0c2c06d0e8106061e682c082f70aec0284179889e15220b9c3a5216d053673f9025029904de5ee8d1b226900ce13b8032803300dc59d808115e2006409b415b827e410a00cc037027e00620acc57f1a4e0e4c8d6414f8bee326209bcd651aad04ce4b68020825f13048c583aa823f0d844b640638696018a05fc037017d03fe24b81f48123053c04840eb823e03aa009c0ff002504b61058252821f0df432b410d894e1bca085c2d1064903ae2798cef2475033e0658a9480d319840668068818f3dac8e940c5953a47640f2925f10e902de331910b1bb6029c2ab8398814b292c0978a42806b001401a8acb170102261ca82110aee43843a48d16810f195c04389891d5e02944bb89a522c200141c7821d02d62a844cd8495134a021c4c480a512ee00141c78c031036223440c87ef04a61dfc46f80c1015e10540448697114219d43f8865d0512031c0328429085e187430f82450e9e0a1c76989a7046604da055c0af2115021e05580a512ee26948b080051806206c446877f0922125c4cd808711bd029615f88df134a02944d3877705760d3c4a68dc50cc6032c8e58004814b269405282bf06ba237c6e2800505762534255896907361192055c80f014b01cc35a89a30f0618cc94485948133102c663408f874a370a045c0250f6902261c780af0545021e33080cd0b6e1a5c4d49161000901f630182c88097198c3da87bd21362264156824d050e187433c40358afa15ac5bc40318afa3562015c7890c62085c03e4025a136202c052400b840a42ec32586f680131274039849e8003002c00080c50002000c00483011dc9002600080030012339c0058035004a0a747c784710bd200bc27086fd104620bc0258191005618dc2ea86451f1602246a984571f1a14cc62f84e908561b64018402b8dfa20943ca882911021384238829d008e0c8421586d90056194c7c091570e621cdc1218e971ed9012e2f590811f161bf44148881104620bc270847100963e346a986371ad1012e043863700961a0c1738f80810f17ac95e871d0e621cdc63283b707be3e02025c5eb0bd208d41e887d90bfa1f5436a8635086e09bc7c483d31ed900c6941855d1c7500ae33e83a70e09009601a80011e92002c001800919ce11c479980870cae1cec77286fd104620bc02386570e6e420432a8f450c6e115423d8d7f0172033a004c5f30116076a001c001006a002c001928d0cae1cec0128f4911523d142378008804b0004772800b0fd606448f5829d0062390a004c3a90009000e072803500163f2c0008ce7009a4974772905b105a1f9c411882f0bca1b5c185804d1e663d244548f450c2610246818f47021614cc34c400180020bfc0008303009a12a401a800b050a3f2c13b808f015608240f584e300063e1411c808704c60e14004810f05da3e92004c3d100561e5c3cc878f0f5e1f0c41180b7025a019c8014003811e0a7c7c5800904c6000a004c29f1a5609e40128f90800312a4005800103d6002c13b8001011e008c01a80ab0c0a12a41428fcb0bea0024270804d04f20bac131804b000608ec3418098815727d47e140998bca0f441f5882310522204354871d0ca618dc3ec86031b6d0026000800b04ee0024047ce43053e394a004c0010c0a00d409382090bca26ca001cf6d053e3dd2000c4a9006a002c1428fcb04ee0bf402686ab005600240d781a30156069c7e78f8f1cb23f8411c905b104620b43e38001058609e46bc826300063dda000c3d1009a21ac3c781670001002617e84a9050a09dc01a800b0012195a025cd4d1c9a3ea47d58fad1ee20096217804a80131c74026802b0d563f2c172802504f200247e88fd3099a3e9a004c27904c601340158c1507b20024086810f10d639347b88fad01d6000a012c04d00561aac3d887b30f8620b4099810f10d6009437e8fa68017002c01ac06d0cad002e75381591d7600d476285e51d82138402390811d7a3e5c005808f1052220404c82eb1d1a0a6c1738eb881333ad475d8ec50bca489c63b828304f20262047cebb0d260f8c74682790301002e31e808f1d823b1475d8c55009a416c411882d105220bc44084570c2614cc75f81251d6a043c005893c806b056475d89cb0be23b048408f97006a3a3413b8303009a138c70e8303191210b41318306806b17c484089cb02b23e5c7608ebb006a17a426a926882b3195c2548e8d05363ae439d84a91d1a1fac8f58ec31c3a3b14018c0f90062462c02641378f0641ac0d9823f1c8d04d67cc855305360a8475840078ffe1fa41898267000e095a090c7630d22123a07bc0750ac500c60b384df086200c2073c73902f21b82067c1e3093d014e02980cf01ce469403680dd007a030439f8739094235f483c90b70df241040f740e781ce00f439f846481cf033c03680dd007a0304029873f0e6a1ce40b58d7d0582)) (q (ReplayFast.packedGroup 6 0x2b7c2cb8147051212cc25a81ed15b60fc41bf81cd05d20b7437c412b844e26ec5a6811d8a262ed204bc0550eb21e2424a8299012d03561138dbf137502de05b82bf162d02de11383bf016d010e11389bb057e2c5c10a8b4d023a28fc2928dbf17861e0c8bd8759092a2e8406a866700aa0ed415382271376155c2c38bbd031211246ff81ab15b6051c0a48ab500862ed208ec2271376458408cc525178502de05b86ec8213056c4dd86331c462f2c37c8b1702121bb40b490611b960e44177807a821318cc7118ba317862f2c7508054820718cc1ae8d3c814716b407789bb1a02330c05186b50c66383a077c0ef01020ac2077c13f20424ab45e4850d1769039e0588158817f014c3a040b793760cbc2ec8759057e2c5c10a8337179202fc0738a3f016e2e840778199179503be57087fb102e2b6c84d82d1210e093471440e793760cdc5e48215065e17640ca80dd15b62f2c1c1828b15c2205c84d880b05520da412682c31c5102fe4dd82bf162e0cdc5e482150eb20cbc2ec81e501aa2e8405b8a3f032a037456d8bcb07060a2c381836d15c102de36382bf162e176405b826f0c6218ac71485db05860b445e5836b15b502de4dd82150eb233945e58ae1102e202c9038adb1ba6125466140a3978602762928b4c812704dc29d85352145022604480928133039c32b4093812612840308227048e024e04980990cae1e1439c917a81330274049408981f2040a03ec70b0e12046202bc13f20cd015602b8b3111a62df402a800501462dec0448b8100fa089c0438099033d01f65be8055000a028c5bd80bf12260304823807d016e2bec1a7800105760a2402890b522b237ba05bc80f06aa06ba03ec00501122e04108877d00ae2cc43c1807d15f63cbc6018697229630a440e81e516d601443e781b502ae049c821859480fb015c59886330daa0d7408e821d0b523b0c5558ebb16ee0aec35f887b029601442ff807c8147015c598849700aa02dc8908f2f15f62df402b8b311226411c8a580a2816f02dc57d83c3072e059205bc055000a2df405f8057166203bc8f1405596fa015c59880b715f601540cb9161042a2e041c891d301df1984051c49116d5015602b8b3116f60154319815b0b2a1b143034055901e015404080a2816f2df4084812b101e03bc15d80b6825745843c6812b02cb0aec2a4412b869e113a084c35d0f160aec6e28178817f2df405f8afb0212089c48982bb00a202dc07790a5000a0e6c2558ad4816f014433182271226032c5c08549239a001405b803716f5042605f8afb065e015c5988087057e244c109810916fe18cc3c585a916ee05243178005208e05ec06586630956460403791cd15aa1ed40c18b81213645f44a1411d80ae2cc4319834682130cbc05f8afb057e244c043833515560aec19d805115aa15242558dc5000902fe02b8b31017e244c113875916fa021c331821506620cdc5558b7f0d8e18cc88a812a817f2df41df832f00ae2cc446980bf000a042404380dd06620cdc5558b7f0d8e065480b854916f6414c2ca410980ae2cc4040815b027e087c0e040bf8efe086419780571662228460180af0d2e0e3c40e81e50f9e06d40938165058e021a02bc41d16fa042408e8afb0efe06cc48980bf16fe098430f8037000a006c02b855721ce2e020e0c33f16d102fe5be81b31226047457d877f021207046cc80bf0aae006a0e0c08706ae06cc4898067023a2bec0848b7d083a234c28986af16ee12745d180770c3a0f5c3df86490b9601420d9c227010e06cc1ab825a83672df43ac8663044e021c08e8afb021206cc8b080051e5e41d430e861f16fe2e8c2898b768367047457d8227010e08545be87590cc604ae3af8b80823b047415f8912823b04245be82bb00a2032c331812b010e065c1ad8005216e12ac8e6811c82570aec02880cb16fa042414884c90f6a1ef45bf909b11320d7485a90b7051622cc08ecad507362e02084cb7b021214940434109883a159a051c13f2559026e04d80a3091d03166858e7f0abd004600880610c66031437080e781c20302062c011018a1cec31986e0818b0044140862d0bb2039c3f58633086e110c03980610bb21b8412780e10c8a19042d5807300c2176420e85ed0c3a1b8412786450c8208dc09e849f1ce219940f988c721ae0472048c577018901ae0c480b1243e11343e4874310c614f201dcd150076089c47b85d9065e01ac0d981af13da04fc10f809102560b1c0848558835f1dfc10c81ae836701ac3bf803b044e23dc10c832f006e27b40d7c0af18060e3c40e87cf0f7a03cc45081e500ca06d4093817c8193300c40d888d10321fbc40e88470f7a0e3c057914b0efe1a1c8e4916d21da304c33a865f0192188446e905f08e901ae0d7803b044e23dc0358b19036627b45b485750dc60f6a0d9c03b027e0cbc16381af1aca01aa0d7c1af036600ec01b89ed0456089c47b84910eae2da45848069162506ce58c8af70c3e00ec11388f7006e27b4057832f0cea22643de80f100ca2c2c8a741af957206cc0d7806a83672c6401d822711ee26dc2918a0325722bda0d7cab9163200ec11388f7006e27b40d78aaf15ee187c5b48675032222620d7c0730076089c47b89ed157201ac4db8d14832f00dc043410380c20bc2061c7110e2a11fa05cc5d9040e0ae2052c1ff065a) (ReplayFast.packedGroup 6 0x27bc0378a51011a2f8452689d1164a2b8440e88190f9e211c3f7808f083a2e4405a857f0155023e038809d044e27bc0378a51011a2f845268b2509322b8440e8815012620643f788470f9e01c423d8b91016a15fc3149173015a11dc23c863f0dfe417a046c071013a01bc528822713de023423d808f140a2ca406b8b010ee207742bf80a30cee1a3c44c88910dfe1f3c42387ef111602b40de8477054a1c9c82f86d68147198c15e8a6a811f01c48e9923f0e920af453c8a8d13c615fc697408d80e202740378a51044e27bc047841d011a29445028b29161a035c4c08b010ee219842bf8677113222443e788470fde02aa047c0710931023615e808e80df027403780a3044e01c44f780b3011a01c4113838f252a46348af91f10a4a19342498b74811b0274113807113de01bc05180b3011a438433182bd13c902ce0598005072215cc06340b38aee0e4c06340a39e7a089c03889ef141616bc87088750e92198c44580a311e60af44ed40a3857a29ba037c09d01460274113806f140e2cb44c1839523b215dc43a8b030f961fbc42180b5015711e43148de717d501be037839120fa15dc2b9800480df2954037915f1731028e0558525014502ae113852513b1028e0388227126225044e89151130502760448227013a037432b409d8b92041400040978c561be2047d23f01d1012603080488117146c02a40498092041c94780de80931fac0388227251e0122038c0890cae00f46d5406f94aa0e3c596406b81ca3e5a033c1050131018e2ec80e3040e405202fceb32259014628f80548087439c250403580be00d2012c18f0982046c59e400b801628fc012806306ae01ac4dd8051162e010c319896d0896134434e86ed17961dd407381671baa0152021c06f15b6014458b806b137600940318789001628fc0218921169a019c0388bcb0eea2282038c3570d6a1c3c1cf80be80df014403589bb004a0d5c03180ab17961ad403b8bb512da144c5a6405180d626ec0318025001628fc021892104620f0c04782bb072e2f2c0288adb0196022c3fd806703e101ae0128063001628fc0218921015e36642ab806b162e1a5405d8adb030e02da035c063004a36642ab822b06ae002c51f804312420e3c00d8775179614542c381a50d6a1344860805503162ef4361811f050601ac06290252379018e012835700c602cc5e5800b147e010c49080af178601bc58b830d177a1c343c0838f23fa20743e780250f061ad40c2839f15b6365c02a406380de02cc5e58bc3004a1ad403889bb0dda14940318b4c80e32f0c0598bcb004a14545da850b023e2d32037c2bb01662f2c1a889bb004a2f0c0378103013901be1a889bb176a05240058a3f00862484057820d00a201bc0c3818915b62ef43bc839b254100960058a3f0086248404b80a3004a26ec0058a3f012e0e545e48043124202bc0388b17066e039c06a81d300a9039e0218921162e470c40e87bd001628fc10680ed03ca039c02a40d5804a059c4dd40ab8086248458b91c3103a1f3c0058a3f111e0152038c097004a26ec0058a3f072a010c49080af041a0f0c1cb82bb15b601440c38703240e032c03888110f9e1ef40da816101d900960058a3f012e0e540218921015e083405980ab162e0aec02880cb23021ed4012869515b502ae04b800b147e02ac2bf80548157025c0218921238620740058a3f072a02aa059c00b147e010c49080a381222f0a04bcbc9001628fc02189211796028c1a88b17071e1dec8fe881d10f2025c5e180b30aea0152059cbc3008624840058a3f041a16ba04bc09721cd028e5e58bc9137634040519121162d028e0058a3f00862484057820d071e1dec8fe881d0f7a03cc29481f8812f002c51f80431242155c2c382008017002c4dd80371786010c4908097162e086406a80b31795002e0518b4d0232028c5a6811d0086025c58b80ef06ae1e2411280a3169a2484033815f01aa2f2c3ba85d90d8a01dc5d182990d5e1adc0e2862b093a18e4245800b0ade172c82b80510dda03d2077c0a3169a14a45e440d58146010c15840a3808603bc4dd80371786028c06a8043124203bc4dd80371786086c059c0b30aae1dcc2d7887d103e2b82077c097162e03bc5e191611796010c4908055231e03340f440ef81de16b40af8d010206330a077c5ad02be149c5e48cc306ae0422051c0a3179502ce05980d5812e2c5a059c043124200dc5e1821b027e087c3c0805501662ef42ad85af10fa207c06a83c717950356021892122b642f456d40b380aa00dc5e1813f043e064c0ea80d501662f2a06ac3812555022e1ab804312421e2c31783cf147e0e041cb80ed01162b6a05dc39506a22f2a05bc043124208340dd87cd0f7646040bd40b380aa02cc8738bc28167010c05980ef147d02ce2ba8351252a2c5a04bc0431242015405982bb00a2032c04b8bcb017626ec01b8bc3043602da05dc0550576010c49080510166084c8c080550576025c5e58043124202cc02880cb042602dc5e180bb0f1a1ee43db88070fde0a8c144828b15b6113c713834306ba0b0c55a8317179102ee1c083c2816f1dcc2b98dea812f010c8b080d301763402021c06100aa089c4dd875900862f2c05b82bf162e08543ba80d507923a8440e88171786213484d878902561b1424a80ff012e2e846bf8ab5147e))) (q (q (ReplayFast.packedGroup 6 0x20a053c0010285028e00082f28143000415b403f8bb200fa04ec00120f5026600091d4812700040eb408f8bb206a2046c001046501ee2ec832680f3176457640718bb22b22010c001004101be2ec8f7c80d3000447340618002411a02fc5d90cd901362ec83d6809317641ee40458bb242a2019c001058100c600088e0805f0004483402d8002248a013c0010939008e000849e8037000447e4007800e087472e4007800e009c13a8e38800f394c0138e390036004c0168e45050a39840038e63004601ec175830304c6393c7348e410db6044a011c0231c3e11b400d8013000216fc411882f0c1e11ec00440078046387c0138e39005a39141428e6108da394c00d80130bc200bc411882f1a0614cc003807b0062272c7328e3303a20bb4727403180f639a405481251c9d001e00d801306060bac1318e691c9e001c720402f8046387c0138e39050a3984236802f0036004c2f083e1232e0f9a016c02714e238e2013c023048a172411740238036080c32b802700c1006e016843d086e09e471c8023003500b601687eb1cb900b61018e1f002239a41f082791c72000426d802324d611b424e84831cc1008e72e81631521006e0088e68801f1764005805f001e008c4ca802d16ce011400d8a190c5e2bcc5518215072206545688703167215e48b9401b805a2d9c01189950066017c00581a10252082c00d8af3216e0e5c568803105160aec53a404580462654019800f00be002c0228a190252013400d8af3216e1424180807716ad006e0168b67001628642be87750002006c4864045805a2d9c01189950066003c3178af3042a01142c4806e808b003c8948032805b00b40199161155a2bcc01189951432082c007805f00162ce42bd80b51bce1f2c40c83c115461b1c70a402d811e00ca011c00f006636640118801005a1cfc5b3402d801e00cc01180371432089c486820d005a002a011c033001e00dc50c8227121a2bcc0228b6700462f7440e81911671011601980371432089c486800f1b32012411587890016161c59c8b5d016214545ab8131094a0eb47bf8aad0e7a3b2a019cb61001601c45b0800f00be002c01980450a062d5a022c78b245100ce007803315e5003e034808d14320114579800f167101165b2800b00f201145b3808f80be05ca022c08d14322d9402f800b0ede1a7c2be808f008a42dc4ca8381044e243410682b303ee0e5c568408f96ca01e4005408d96ca002c034803700f314645b040718a362652037cb39114e2d72034cdbf1329017e1aa899500160d5c2908b6480bb0004250404596ca002c50c876f0d3e04a46ea8b3880470e044008f788027004c0448fc48027008c7f68013065e017c02e8ecf008a11b47fa864519260a14187405f802601ec0b4832f010e05f42e480fd04ee04d2022cff900463fb4009807b1d9e06c40ec84710009008e07c804501f2004c197928f061d004e02f84a91fda004c733800105ee3b3c011828505d60c0c7fa8fb31ffa11b4038807880bf017c000820311c6018432b4013802609dc1d6805e802747ac7f68039000204fc04682f70396004c7fc8c1900d201ba046c27700bd01e6197869d14ba136c4e7922680e317942548fec80df25547a94061811201840608099017a1bd40104069a3d63fb4238846b1d9e0fec7fa405f8b9204d202ec00100ba02647fe405d8112000434e81330405016e59e803a80af01e411580f680871484043403396722d841138487143204041588ad1031a2d9a007c38f22a6089c48680b1185229d41df800f044e24348a9803303ca002c2bd8df48067089c486805d167100b640082bb070215f40d08397005a061c01982b3019e29d2019c771015e22e2016cad105b64554530401d80020b04007c01d0bb20064197800f20a62582007c25902aa0544658822b0ec600b4007861105b100b6658876304b2054408590ef02aa00a40fe80db05d60a5c1658286803b006419790530ab1006600e80190f460cbc01689e9027e05f40708032805b1e8c00c8227005a23d48a9801a805b007400c87a30aae010c01689e8808725142bd803a803b0064553804313d200742be803a803b2a9c3d1822711ea0064021801d13d1010e3d18037114a00644a28391255500663d1822711ea0064553806f13fe2bd44da89450afe4a7c45b86a7007500663d1822711ea0cbc5798043003204fc1d480a100ae155c05382df00ca05f2021caf30f46089c021805f00b629943d1822711ea0cbc2c3894515de08ac4ff806915d219c4071810f02a62c2c03a807904da02e202dc05b15e501be3d18d650031016e15387a30cc6016c00c803700de034c3d1822711ea2bd458886e3221901be3d1822711ea086c3318d81154e433c4a2405b8f46089c47a805b0cc62bd43bb80cb2072251202fcd651149016e106821913fd01261b0805b0c66012202dc049029e1be2024c0490df22c542fb83f302f901262f781db02fa11040d6403d80da01aa000c5c901120414030822700e200044e9806f011200f415e8105008e420403786b51c2a068c1c0808d0c3a1e0c953805b011e018404e822700e20afc4f78049020e24cc4be80930146017c18e8aa30a162712051c783254e05bc3ee813b1c420342049c071044e4a540bb837306620dd452d408fa4420572046c4d100df0afc04e822700e2) (ReplayFast.packedGroup 6 0xcc2e4808d202a2964053864f0109001604480150003000400240078006048c8b083ad01120f0c015800921ce243c0598027037e02640098007001e3ae47e0842f00d1003e1d6802b003a275401985c9011a47840514009800645841e18785016602241d6801902d6048c0138009003e17c42dd83b100661724046800f04a213c463e4009805600ec04e80330b92023415c40038166011c1f680170b9202248b083ad0f0a16d40f985450e76004405584d1001219ac02d8003011e0252004c0890022134402390810f0a16d40f98017016617242a280ab07da45841d6873b013a02842cd800904a20484097871b00cd006603581c6802f008439f90e680030e3c0004015807a195a006c3550019003e0d386b1007e0124247400d8282462c00b8b0b045600dc812817f1cfe0534022800d1b32439c87180270a8a1d443aa8015229e00642a880351cb23f3c2168371001e240c5a88a1122ba00ba00cc40101d60dda00ac03b0032005404f855f01d61744260401592921694012400d802e08ac0a08045003600542ab814d02fe462c5858127006e009c006802306a21d5c9338029013e00646538055169e2bac508802f1692013c10780b1031206da014c1110fa6104a011c027002e08ac0a08045006e39fc585859700460d9c2af402388ba36348248032801b005c1158141008a006c00a8037001a2c2c4a4922d052a008c2cb837708ba1d740384023806e0034585922d045605040228351004619c40194023813602d200ad025161608ac3c480150df2355406c86c1004e123c22f804c803708ac00b8141008a00dc585927d0f12005435a8597004e017c1bb4017845605d401c80170772092c0378026802f05d403a8017004e05c401c822b04da018c019401782ea005c87181fb006e015c0cd83510b2d005e08b81fb0eaa009c00b848f010600a200bc03900b208ac0b881750f0a1d4c0fd83670e0a031405284fc802b031430686150df500060008b05002a2bf42838054800300040598ae68003000432b401580ba006c00a802315ce005c1a68001205e0d2c043850114ce2c0c6948ba301960a0c134804b0521005e0118ae7002a1b4400d8b05002e2f9c658824d14ce032c3fa8b02802f2c1400b8023802a01740208349010d005e043852915cd005602e8015032e01ec02e801700fa2b9a00bc05d002a01440cb40159606017400a878500aa005c0118b0515fe161c87180428047001400a812d00ba159400b8b050046010a00bc05d0d8a000400b4015802a001200bc06515cd005600a8a670cc6006c0658016802b00540408ae700ba1e24045408180ba00543c48785160e2c0c00d849115f203343308055010247340024081960a017429081968083017402a8521160a1b14020806586ae405a00ac01500360194002812d010222b457c408180ca01742488ae70102022e582851d00a9020633886c5040a020457f83570159020602e849115ce006c0008b07000a3c7c581406580ba065c02a8065003601740cb801515f203341488ae700f601f6319856080f701542908b04802b1ef444c805d1606015400a9161032e2c1c0328af90cc216da032c05d0922010628f8ae6802b01543db87cb00ba00140328aff0082021c11580150eae2c1c2be807b00ba08ac3ab8b0702a604b41dd83bd033a066c0148ac303723d7a03dcb030f7a2264071920115f10106002812d16061ed44248a930766017400d81470a3e2b9c2488af9019a44943308041088e060c6c8801680cb001402a87b70f96006c2b2818900ca021c057829280cb01540028565025a1ed4431805d00ca145458280238046124428e8ae680472c0c0118af880cb01741158533000a2c1c2cb853b0b6a128c7f4405d9602019460f8b0500362c0402e811f02b61ad40028091160d0196045808680471ddc23d835500ca22648588ae70102008c03d8b0b15f9019600d80cd10f21ef442685af1d022c040328b0b15fa446c573807b83ce141c5824017a39a2c1a00acb030a021ddc3be8b05160200040f38ae680031ad42338357050600ac20e800100f60e7c35a87831c321bdc9538d55082e1b0400a802704f2385c00b807c802b0a0c20e82fd001a01f4013400d801a0054487822b008901f620e836f022a00ca03dc41d00b901de005912f103a1ef403080f08057022435a878300fa0084059874100ee014c0c5822b09a2355404b86af009a0a0c062864506890046008802a80e70224342406d811201b202dc2d500f5000e044805b0005014e0448052803f007c466402b80e609bc0548033050606fc03980891c32355401586470cd607cc812920300a6195a05ac5cb006502ce039802081530224824408f921e0262046c08903e6038c86b803280cf01ac0a280548043195c033808900ba1724023896d00421cdc1d2805d02d6023c8188d7d004600cc05480e323c2101c3524079956631da033c05d0022022432b84d10cae1cec03389cb076217c46758011011203e403c80b5016602048fa814102720a1c622808d100902d616380b3810a203a03cc5f119d603e432b903100ce0ec4008808904ee092413182ed088a01e401184070219015e2ec805680531764014407d8bb201f2000c001056102b62ec80c2814b176405240ab80020602004c001001100ae2ec802a8153000409e40838002)) (q (ReplayFast.packedGroup 3 0x16cc0b98003000a161c2ab91610012002c45d8055000e00ac0b6830f05a209dc07d807f006225ac49c81df19e226f2005c12520c2100461684b680131e1400085b302e6000c0028587001222ec092873f02d900260008173000e00ac01d806c800f000402a800302e645841c081cf00c2001c64490bf0506134403c8a41005a01dc58c4007801600c449c80c903bd00168f584a90fd60c3c689839f050e024c050809d0d9d000e39c8001843a02cc00183c30056458404483ad000a006400e8027000e000400480330b92070a002c007000645841d683c30056439c059890f0132001400e8001001300ac0df80271afa) (ReplayFast.packedGroup 1 0x42195c001800101660034029400381120004001817d04ee01ca001c7850002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29121 : (runProg 6 (evenMask 217) (s29121,get4 s29121 0) p29121).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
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
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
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
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 27] [30] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6401 := (m.poolC false [24, 27] [30] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h22 h44 h84 h86 h88 h90 h102 h104 h106 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u120 := (R u118 (R u104 (R u88 Z2901 88) 104) 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29121 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3559,Z7745,(R u1 Z3 1)⟩,⟨(R u79 Z751 79),(R Z5139 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1788,Z5966,Z1788,Z1788⟩,⟨(R u49 Z2597 49),Z6670,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3771,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z5489 u106 106),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R Z2002 u40 40),Z6091,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2920 49),Z6884,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u88 Z393 88),Z4857,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u90 Z1333 90),(R Z5721 u102 102),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2241,Z6234,Z2241,Z2241⟩,⟨(R u63 Z3127 63),Z7106,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z617 u108 108),Z5008,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1500,(R (R Z5801 u102 102) u106 106),Z1500,Z1500⟩,⟨Z2369,Z6480,Z2369,Z2369⟩,⟨(R u63 Z3274 63),Z7411,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z35,Z3620,Z35,Z35⟩,⟨(R u79 Z786 79),(R (R Z5158 u102 102) u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1821,Z5999,Z1821,Z1821⟩,⟨Z2668,Z6721,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z238 65),Z3847,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u22 Z1093 22),Z5613,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u120 120),Z6124,(R (R u104 (R Z2082 u102 102) 104) u120 120),(R (R u104 (R Z2082 u102 102) 104) u120 120)⟩,⟨Z2986,Z6921,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4886 u106 106) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1383,Z5741,Z1383,Z1383⟩,⟨(R u44 Z2258 44),Z6282,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R Z3198 u54 54),Z7136,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z671,(R Z5024 u102 102),Z671,Z671⟩,⟨Z1536,(R (R Z5820 u106 106) u120 120),Z1536,Z1536⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6518,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3351,Z7450,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3670,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5176 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1860,Z6034,Z1860,Z1860⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6768,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3885,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u120 120),Z5653,(R (R u88 (R Z1232 u86 86) 88) u120 120),(R (R u88 (R Z1232 u86 86) 88) u120 120)⟩,⟨(R u44 Z2137 44),Z6159,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3045 127),Z6978,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4918 u120 120),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1424 90),Z5762,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2327,Z6335,Z2327,Z2327⟩,⟨Z3226,Z7227,Z3226,Z3226⟩⟩,⟨⟨Z703,Z5042,Z703,Z703⟩,⟨(R Z1627 u24 24),(R Z5846 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2518 49),Z6555,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3412,Z7633,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3732,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z969,Z5444,Z969,Z969⟩,⟨(R Z1918 u102 102),Z6062,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2814 63),Z6831,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4744 u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1317 90),Z5701,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2153,Z6198,Z2153,Z2153⟩,⟨Z3089,Z7013,Z3089,Z3089⟩⟩,⟨⟨Z567,Z4987,Z567,Z567⟩,⟨(R u84 Z1440 84),(R Z5783 u120 120),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2353,Z6436,Z2353,Z2353⟩,⟨(R u127 Z3256 127),Z7256,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z5095 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1712,(R Z5870 u120 120),Z1712,Z1712⟩,⟨(R u49 Z2544 49),Z6592,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3489,Z7684,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3585,Z7763,(R u1 Z12 1)⟩,⟨(R u79 Z757 79),Z5146,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1798,Z5978,Z1798,Z1798⟩,⟨(R u113 Z2621 113),Z6691,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3799,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1023,(R Z5493 u106 106),Z1023,Z1023⟩,⟨(R u104 Z2009 104),Z6100,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2940 113),Z6901,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4862,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u90 Z1337 90),(R Z5725 u106 106),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u44 Z2246 44),Z6248,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3151 127),Z7114,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z5012 u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u22 Z1508 22),(R Z5805 u102 102),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2378,Z6491,Z2378,Z2378⟩,⟨(R u127 Z3296 127),Z7425,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3637,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z790 79),(R (R Z5162 u102 102) u120 120),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1828,Z6014,Z1828,Z1828⟩,⟨Z2681,Z6727,Z2681,Z2681⟩⟩,⟨⟨Z251,Z3861,Z251,Z251⟩,⟨(R Z1150 u24 24),(R Z5617 u102 102),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2095,Z6131,Z2095,Z2095⟩,⟨(R Z2990 u26 26),Z6936,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z472,Z4894,Z472,Z472⟩,⟨Z1390,Z5749,Z1390,Z1390⟩,⟨(R u44 Z2262 44),Z6298,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R Z3203 u54 54),Z7162,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z683,(R Z5028 u102 102),Z683,Z683⟩,⟨(R u90 Z1545 90),(R Z5825 u120 120),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6531,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3359,Z7570,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z88,Z3680,Z88,Z88⟩,⟨(R u90 (R u84 Z904 84) 90),Z5183,(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨Z1873,Z6039,Z1873,Z1873⟩,⟨(R u113 Z2738 113),Z6784,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z302 15),Z4150,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1256 u26 26),(R Z5660 u120 120),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2141,Z6170,Z2141,Z2141⟩,⟨(R u127 Z3056 127),Z6984,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4954,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u84 Z1428 84),(R Z5769 u106 106),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2339,Z6346,Z2339,Z2339⟩,⟨(R u63 Z3238 63),Z7234,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z714,Z5046,Z714,Z714⟩,⟨(R Z1631 u24 24),(R (R Z5850 u106 106) u120 120),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2527 113),Z6560,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3451,Z7643,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3739,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1000 84),(R Z5457 u106 106),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1923,Z6067,Z1923,Z1923⟩,⟨(R u127 Z2846 127),Z6838,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z354,(R Z4759 u102 102),Z354,Z354⟩,⟨(R u90 Z1321 90),Z5709,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2189,Z6203,Z2189,Z2189⟩,⟨Z3106,Z7033,Z3106,Z3106⟩⟩,⟨⟨(R u44 Z581 44),(R Z4993 u102 102),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1469,Z5788,Z1469,Z1469⟩,⟨Z2357,Z6448,Z2357,Z2357⟩,⟨(R u127 Z3260 127),Z7282,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z738 15),Z5117,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1736,Z5930,Z1736,Z1736⟩,⟨(R u49 Z2551 49),Z6608,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3498,Z7691,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,Z7812,(R u65 Z21 65)⟩,⟨(R u15 Z762 15),(R Z5150 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1809,Z5987,Z1809,Z1809⟩,⟨(R u113 Z2632 113),Z6706,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z218,Z3827,Z218,Z218⟩,⟨(R Z1070 u86 86),Z5598,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 Z2061 104),Z6106,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u113 Z2952 113),Z6907,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4868 u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1341,(R Z5732 u106 106),Z1341,Z1341⟩,⟨(R u44 Z2250 44),Z6255,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u127 Z3162 127),Z7119,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z647 79),Z5016,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u22 Z1515 22),(R (R Z5811 u102 102) u120 120),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R (R Z2396 u102 102) u106 106),Z6496,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3318,Z7431,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3644,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u79 Z794 79),Z5166,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u44 Z1838 44),Z6019,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u84 Z2688 84),Z6737,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨Z262,Z3874,Z262,Z262⟩,⟨(R u88 Z1158 88),(R Z5632 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2108,Z6136,Z2108,Z2108⟩,⟨(R u90 Z2998 90),Z6943,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R Z483 u26 26),Z4910,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1400,(R (R Z5754 u102 102) u106 106),Z1400,Z1400⟩,⟨(R u44 Z2267 44),Z6310,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨(R u118 Z3212 118),Z7177,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨Z690,Z5034,Z690,Z690⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5838 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u104 Z2494 104),Z6536,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3376,Z7578,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3697,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z935,Z5189,Z935,Z935⟩,⟨Z1887,Z6050,Z1887,Z1887⟩,⟨(R (R u118 (R Z2800 u102 102) 118) u120 120),Z6817,(R (R u118 (R Z2800 u102 102) 118) u120 120),(R (R u118 (R Z2800 u102 102) 118) u120 120)⟩⟩,⟨⟨(R u15 Z315 15),Z4574,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u90 Z1262 90),(R Z5669 u120 120),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2145,Z6182,Z2145,Z2145⟩,⟨(R u127 Z3063 127),Z6991,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4962,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u90 Z1432 90),(R Z5773 u106 106),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2344,Z6404,Z2344,Z2344⟩,⟨(R u127 Z3248 127),Z7244,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z718,(R Z5051 u120 120),Z718,Z718⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5854 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2531 113),Z6571,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3458,Z7649,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3746,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1004 84),(R Z5464 u102 102),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1942,Z6072,Z1942,Z1942⟩,⟨(R u127 Z2852 127),Z6844,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4806 u106 106),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u90 Z1325 90),Z5713,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2229,Z6218,Z2229,Z2229⟩,⟨Z3115,Z7052,Z3115,Z3115⟩⟩,⟨⟨Z593,Z5000,Z593,Z593⟩,⟨Z1481,(R Z5792 u102 102),Z1481,Z1481⟩,⟨Z2361,Z6454,Z2361,Z2361⟩,⟨(R u63 Z3266 63),Z7320,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z743 79),Z5128,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1761 u102 102),Z5955,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6619,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3531,Z7702,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3615,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u15 Z766 15),(R Z5154 u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1815,Z5992,Z1815,Z1815⟩,⟨(R u113 Z2636 113),Z6714,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3831,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1075,Z5604,Z1075,Z1075⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u120 120),Z6112,(R (R u104 (R Z2077 u102 102) 104) u120 120),(R (R u104 (R Z2077 u102 102) 104) u120 120)⟩,⟨(R u113 Z2958 113),Z6914,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4878,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1366,(R Z5736 u106 106),Z1366,Z1366⟩,⟨(R u44 Z2254 44),Z6270,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3166 127),Z7125,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z658 79),Z5020,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1529,(R (R Z5815 u102 102) u120 120),Z1529,Z1529⟩,⟨(R (R Z2400 u102 102) u106 106),Z6502,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3323,Z7441,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3661,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5172 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z1851 104),Z6028,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u49 Z2712 49),Z6753,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z275,Z3879,Z275,Z275⟩,⟨Z1181,(R Z5637 u106 106),Z1181,Z1181⟩,⟨(R Z2131 u106 106),Z6148,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u90 Z3009 90),Z6971,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4914 u106 106),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z5758 u102 102) u120 120),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2304,Z6318,Z2304,Z2304⟩,⟨(R u118 Z3220 118),Z7198,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨Z694,(R Z5038 u106 106),Z694,Z694⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5842 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2511 49),Z6546,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3394,Z7604,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3706,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z948 84),Z5432,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1897,Z6055,Z1897,Z1897⟩,⟨(R u118 (R (R Z2804 u86 86) u102 102) 118),Z6825,(R u118 (R (R Z2804 u86 86) u102 102) 118),(R u118 (R (R Z2804 u86 86) u102 102) 118)⟩⟩,⟨⟨(R u79 Z331 79),Z4733,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1268 90),(R Z5676 u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u44 Z2149 44),Z6192,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u44 Z3085 44),Z6998,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z555 79),Z4981,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1436 90),Z5777,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2349,Z6412,Z2349,Z2349⟩,⟨(R u127 Z3252 127),Z7249,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z722,(R Z5055 u120 120),Z722,Z722⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5859,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2536 113),Z6586,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3464,Z7663,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3762,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u88 (R u84 Z1009 84) 88),(R Z5477 u102 102),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R (R Z1950 u40 40) u54 54),Z6086,(R (R Z1950 u40 40) u54 54),(R (R Z1950 u40 40) u54 54)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6859,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u88 Z382 88),Z4836,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u90 Z1329 90),(R Z5717 u102 102),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R Z2236 u108 108),Z6224,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3121 u108 108),Z7067,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R Z613 u108 108),Z5004,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1495,(R (R Z5797 u102 102) u106 106),Z1495,Z1495⟩,⟨Z2365,Z6460,Z2365,Z2365⟩,⟨(R u63 Z3270 63),Z7343,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z5135 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1770,Z5960,Z1770,Z1770⟩,⟨(R u113 Z2576 113),Z6628,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3539,Z7727,Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3560,Z7755,(R u1 Z5 1)⟩,⟨(R u79 Z752 79),(R Z5141 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1789,Z5968,Z1789,Z1789⟩,⟨(R u49 Z2598 49),Z6671,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z189,Z3793,Z189,Z189⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z5490 u106 106),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u104 Z2004 104),Z6092,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2921 49),Z6889,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4859 u102 102),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u90 Z1334 90),(R (R Z5722 u102 102) u120 120),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u44 Z2243 44),Z6242,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u63 Z3128 63),Z7107,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z618,(R Z5009 u120 120),Z618,Z618⟩,⟨(R u22 Z1502 22),(R Z5802 u102 102),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2370,Z6482,Z2370,Z2370⟩,⟨(R u127 Z3291 127),Z7422,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3632,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z787 79),(R Z5159 u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1822,Z6000,Z1822,Z1822⟩,⟨(R Z2669 u20 20),Z6722,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u65 Z239 65),Z3848,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u54 54),(R Z5614 u120 120),(R (R (R u22 Z1100 22) u24 24) u54 54),(R (R (R u22 Z1100 22) u24 24) u54 54)⟩,⟨Z2083,Z6126,Z2083,Z2083⟩,⟨(R Z2987 u26 26),Z6922,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4887 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1387,Z5745,Z1387,Z1387⟩,⟨(R u44 Z2259 44),Z6284,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3200,Z7144,Z3200,Z3200⟩⟩,⟨⟨Z676,(R Z5025 u102 102),Z676,Z676⟩,⟨(R u90 Z1538 90),(R Z5821 u106 106),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6520,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3352,Z7458,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3672,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5177 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z1863 104),Z6035,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6781,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3886,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1235,(R Z5654 u102 102),Z1235,Z1235⟩,⟨(R u44 Z2138 44),Z6160,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3049 127),Z6979,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u90 Z502 90),Z4919,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u84 Z1425 84),Z5763,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2328,Z6336,Z2328,Z2328⟩,⟨(R u63 Z3232 63),Z7228,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z704,Z5043,Z704,Z704⟩,⟨(R Z1628 u24 24),(R (R Z5847 u106 106) u120 120),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2524 49),Z6556,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3417,Z7639,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3733,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z5447 u106 106),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R Z1919 u102 102),Z6063,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2815 63),Z6833,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4745,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1318 90),(R Z5702 u120 120),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2154,Z6199,Z2154,Z2154⟩,⟨(R u44 Z3091 44),Z7015,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z576,(R Z4988 u120 120),Z576,Z576⟩,⟨Z1447,Z5784,Z1447,Z1447⟩,⟨Z2354,Z6438,Z2354,Z2354⟩,⟨(R u127 Z3257 127),Z7262,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z730 15),Z5098,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1733,Z5890,Z1733,Z1733⟩,⟨(R u49 Z2545 49),Z6598,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3493,Z7686,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3589,Z7765,(R u1 Z18 1)⟩,⟨(R u15 Z759 15),Z5147,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1799,Z5980,Z1799,Z1799⟩,⟨(R u113 Z2622 113),Z6692,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3809,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u22 Z1025 22),(R Z5503 u120 120),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u104 Z2010 104),Z6102,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2943 113),Z6904,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z406,Z4863,Z406,Z406⟩,⟨(R u90 Z1338 90),Z5726,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u44 Z2247 44),Z6250,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u127 Z3152 127),Z7115,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z634 15),Z5013,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u22 Z1509 22),(R Z5806 u102 102),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2384,Z6492,Z2384,Z2384⟩,⟨(R u127 Z3297 127),Z7426,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3639,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z791 79),(R Z5163 u102 102),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u44 Z1832 44),Z6015,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u84 Z2682 84),Z6728,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u22 Z255 22),Z3866,(R u22 Z255 22),(R u22 Z255 22)⟩,⟨(R Z1153 u24 24),(R (R Z5618 u102 102) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2096,Z6132,Z2096,Z2096⟩,⟨(R Z2991 u26 26),Z6938,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z480 u26 26),Z4899,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1392,(R Z5750 u120 120),Z1392,Z1392⟩,⟨(R u44 Z2263 44),Z6301,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨(R u118 Z3208 118),Z7169,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z686,(R Z5029 u106 106),Z686,Z686⟩,⟨(R Z1550 u86 86),Z5826,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6532,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3366,Z7574,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3682,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u90 (R u84 Z905 84) 90),Z5186,(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨Z1875,Z6040,Z1875,Z1875⟩,⟨(R u113 Z2739 113),Z6790,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4154 u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1257 u26 26),Z5661,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2142,Z6172,Z2142,Z2142⟩,⟨(R u127 Z3057 127),Z6986,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4955,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u84 Z1429 84),(R Z5770 u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2340,Z6347,Z2340,Z2340⟩,⟨(R u63 Z3239 63),Z7235,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z715,Z5047,Z715,Z715⟩,⟨(R u88 Z1643 88),(R (R Z5851 u106 106) u120 120),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2528 113),Z6566,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3452,Z7644,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z163,Z3741,Z163,Z163⟩,⟨(R u88 (R u84 Z1001 84) 88),Z5460,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1929,Z6068,Z1929,Z1929⟩,⟨(R u127 Z2847 127),Z6839,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z364,Z4760,Z364,Z364⟩,⟨(R u90 Z1322 90),(R Z5710 u106 106),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u44 Z2191 44),Z6210,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3108,Z7035,Z3108,Z3108⟩⟩,⟨⟨Z582,(R Z4995 u106 106),Z582,Z582⟩,⟨Z1470,(R (R Z5789 u102 102) u106 106),Z1470,Z1470⟩,⟨Z2358,Z6450,Z2358,Z2358⟩,⟨(R u127 Z3261 127),Z7291,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z5118 u102 102),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1737,Z5938,Z1737,Z1737⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6614,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3503,Z7693,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,Z7839,(R u65 Z22 65)⟩,⟨(R u15 Z763 15),Z5151,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1812,Z5988,Z1812,Z1812⟩,⟨(R u113 Z2633 113),Z6707,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3828,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1071 u86 86),(R Z5599 u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 Z2063 104),Z6108,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u113 Z2953 113),Z6909,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4869 u102 102) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1343,(R Z5733 u106 106),Z1343,Z1343⟩,⟨(R u44 Z2251 44),Z6256,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u127 Z3163 127),Z7120,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z648 79),Z5017,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1516,(R Z5812 u102 102),Z1516,Z1516⟩,⟨(R Z2397 u106 106),Z6498,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3319,Z7433,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3645,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z810,Z5167,Z810,Z810⟩,⟨(R u104 Z1845 104),Z6020,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u84 Z2693 84),Z6744,(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨(R u22 Z263 22),Z3875,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u88 Z1159 88),(R Z5634 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2121,Z6139,Z2121,Z2121⟩,⟨Z3002,Z6945,Z3002,Z3002⟩⟩,⟨⟨(R Z484 u26 26),Z4911,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1401,(R Z5755 u102 102),Z1401,Z1401⟩,⟨Z2295,Z6311,Z2295,Z2295⟩,⟨(R u118 Z3214 118),Z7190,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z691,Z5035,Z691,Z691⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5839 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u104 Z2495 104),Z6538,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3380,Z7585,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3701,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z938 u20 20),(R Z5190 u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1893,Z6052,Z1893,Z1893⟩,⟨(R (R u118 (R Z2801 u86 86) 118) u120 120),Z6818,(R (R u118 (R Z2801 u86 86) 118) u120 120),(R (R u118 (R Z2801 u86 86) 118) u120 120)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4594 u102 102) u106 106),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u90 Z1264 90),(R Z5672 u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2146,Z6184,Z2146,Z2146⟩,⟨Z3068,Z6992,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z545 79),Z4964,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u90 Z1433 90),Z5774,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2345,Z6406,Z2345,Z2345⟩,⟨(R u127 Z3249 127),Z7245,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z719,Z5052,Z719,Z719⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5855,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2532 113),Z6572,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3460,Z7651,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3756,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u84 Z1006 84),(R Z5466 u106 106),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R Z1945 u40 40) u54 54),Z6078,(R (R Z1945 u40 40) u54 54),(R (R Z1945 u40 40) u54 54)⟩,⟨(R Z2855 u120 120),Z6845,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4827,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u90 Z1326 90),(R Z5714 u120 120),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2230,Z6219,Z2230,Z2230⟩,⟨(R Z3118 u108 108),Z7056,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z602,Z5001,Z602,Z602⟩,⟨Z1490,(R Z5794 u102 102),Z1490,Z1490⟩,⟨Z2362,Z6455,Z2362,Z2362⟩,⟨(R u63 Z3267 63),Z7331,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z5129 u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1762 u106 106),Z5956,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6620,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3533,Z7708,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3617,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z767 15),Z5155,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1817,Z5994,Z1817,Z1817⟩,⟨Z2645,Z6716,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z232 65),Z3832,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u22 Z1081 22),(R Z5605 u120 120),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6120,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z2961,Z6916,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z441 65),(R Z4883 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1371,(R Z5737 u106 106),Z1371,Z1371⟩,⟨(R u44 Z2255 44),Z6272,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3175,Z7127,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z659 79),(R Z5021 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1530,(R Z5817 u106 106),Z1530,Z1530⟩,⟨Z2401,Z6503,Z2401,Z2401⟩,⟨Z3324,Z7443,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3663,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5173 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1854,Z6030,Z1854,Z1854⟩,⟨(R u49 Z2717 49),Z6754,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z284,Z3880,Z284,Z284⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5647 u120 120),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2133 u106 106),Z6155,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3012 u106 106),Z6972,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u90 Z491 90),Z4915,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1421 90),(R Z5759 u102 102),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2318,Z6319,Z2318,Z2318⟩,⟨(R u118 Z3221 118),Z7199,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨Z695,(R (R Z5039 u106 106) u120 120),Z695,Z695⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5843 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2512 49),Z6547,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3395,Z7611,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3725,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z949 84),Z5439,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1911,Z6056,Z1911,Z1911⟩,⟨(R (R u118 (R (R Z2805 u86 86) u102 102) 118) u120 120),Z6828,(R (R u118 (R (R Z2805 u86 86) u102 102) 118) u120 120),(R (R u118 (R (R Z2805 u86 86) u102 102) 118) u120 120)⟩⟩,⟨⟨(R u79 Z340 79),Z4738,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1287,(R (R Z5690 u106 106) u120 120),Z1287,Z1287⟩,⟨(R u44 Z2150 44),Z6194,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3086,Z7000,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z556 79),(R Z4982 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u84 Z1437 84),Z5779,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2350,Z6414,Z2350,Z2350⟩,⟨(R u127 Z3253 127),Z7251,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z723,Z5091,Z723,Z723⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5863 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2540 113),Z6588,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3465,Z7674,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3763,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1010 84),(R Z5481 u106 106),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1977,Z6087,Z1977,Z1977⟩,⟨(R (R (R Z2885 u24 24) u40 40) u54 54),Z6870,(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R (R Z2885 u24 24) u40 40) u54 54)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4849,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u90 Z1330 90),(R (R Z5718 u102 102) u106 106),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R Z2237 u108 108),Z6230,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3122 u108 108),Z7070,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R Z614 u108 108),(R Z5005 u106 106),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1496,(R (R Z5798 u102 102) u106 106),Z1496,Z1496⟩,⟨Z2366,Z6463,Z2366,Z2366⟩,⟨(R u63 Z3271 63),Z7349,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z748 79),Z5136,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1783,Z5962,Z1783,Z1783⟩,⟨(R u113 Z2577 113),Z6660,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3540,Z7729,Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3561,Z7756,(R u1 Z7 1)⟩,⟨(R u79 Z753 79),Z5144,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1791,Z5970,Z1791,Z1791⟩,⟨(R u49 Z2607 49),Z6672,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨Z194,Z3794,Z194,Z194⟩,⟨(R u84 Z1016 84),(R (R Z5491 u106 106) u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u104 Z2006 104),Z6098,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2930 49),Z6890,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4860,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u90 Z1335 90),(R Z5723 u102 102),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u44 Z2244 44),Z6244,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u63 Z3139 63),Z7108,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z620 15),Z5010,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1503,(R Z5803 u102 102),Z1503,Z1503⟩,⟨Z2372,Z6484,Z2372,Z2372⟩,⟨(R u127 Z3293 127),Z7423,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3633,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z788 79),(R Z5160 u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u44 Z1826 44),Z6006,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2670 u20 20),Z6723,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨Z244,Z3849,Z244,Z244⟩,⟨(R (R (R u22 Z1102 22) u24 24) u54 54),Z5615,(R (R (R u22 Z1102 22) u24 24) u54 54),(R (R (R u22 Z1102 22) u24 24) u54 54)⟩,⟨Z2084,Z6128,Z2084,Z2084⟩,⟨(R Z2988 u26 26),Z6928,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u65 Z452 65),Z4889,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1388,(R Z5747 u120 120),Z1388,Z1388⟩,⟨(R u44 Z2260 44),Z6290,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R Z3201 u54 54),Z7151,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z677,(R (R Z5026 u102 102) u120 120),Z677,Z677⟩,⟨(R u90 Z1539 90),Z5823,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6522,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3353,Z7567,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3675,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z864,Z5178,Z864,Z864⟩,⟨(R Z1868 u108 108),Z6036,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6782,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4085 u102 102),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1248,(R Z5656 u106 106),Z1248,Z1248⟩,⟨(R u44 Z2139 44),Z6166,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3050 127),Z6981,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z507 u106 106),Z4920,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1426,Z5764,Z1426,Z1426⟩,⟨Z2330,Z6338,Z2330,Z2330⟩,⟨(R u63 Z3234 63),Z7230,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z708,(R Z5044 u120 120),Z708,Z708⟩,⟨Z1629,(R Z5848 u106 106),Z1629,Z1629⟩,⟨(R u113 Z2525 113),Z6558,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3418,Z7640,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z141,Z3735,Z141,Z141⟩,⟨(R u84 Z998 84),Z5454,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1920 u102 102),Z6064,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2820 63),Z6835,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z349,Z4749,Z349,Z349⟩,⟨(R u90 Z1319 90),Z5704,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2155,Z6200,Z2155,Z2155⟩,⟨Z3099,Z7026,Z3099,Z3099⟩⟩,⟨⟨Z579,Z4991,Z579,Z579⟩,⟨Z1452,(R Z5786 u120 120),Z1452,Z1452⟩,⟨Z2355,Z6440,Z2355,Z2355⟩,⟨(R u127 Z3258 127),Z7268,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z732 15),Z5101,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1734,Z5895,Z1734,Z1734⟩,⟨(R u49 Z2549 49),Z6599,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3495,Z7688,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,Z7767,(R u65 Z19 65)⟩,⟨(R u15 Z760 15),(R Z5148 u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1800,Z5982,Z1800,Z1800⟩,⟨(R u113 Z2623 113),Z6699,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3823,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1043,Z5505,Z1043,Z1043⟩,⟨(R u104 Z2013 104),Z6103,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u113 Z2946 113),Z6905,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4865 u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1339 90),Z5728,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u44 Z2248 44),Z6252,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3153 127),Z7117,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z5014 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1510,(R Z5807 u102 102),Z1510,Z1510⟩,⟨Z2390,Z6494,Z2390,Z2390⟩,⟨(R u127 Z3300 127),Z7428,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3641,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u79 Z792 79),(R Z5164 u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u44 Z1833 44),Z6016,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u84 Z2683 84),Z6731,(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨Z256,Z3868,Z256,Z256⟩,⟨(R Z1154 u24 24),(R Z5623 u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2104,Z6134,Z2104,Z2104⟩,⟨Z2992,Z6940,Z2992,Z2992⟩⟩,⟨⟨Z481,Z4908,Z481,Z481⟩,⟨Z1393,(R Z5751 u120 120),Z1393,Z1393⟩,⟨(R u44 Z2264 44),Z6302,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3209,Z7171,Z3209,Z3209⟩⟩,⟨⟨Z688,Z5030,Z688,Z688⟩,⟨Z1553,Z5828,Z1553,Z1553⟩,⟨Z2454,Z6534,Z2454,Z2454⟩,⟨Z3370,Z7575,Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3686,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z917,(R Z5187 u120 120),Z917,Z917⟩,⟨Z1881,Z6042,Z1881,Z1881⟩,⟨(R u113 Z2744 113),Z6806,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4423,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1259 u26 26),(R Z5663 u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2143,Z6174,Z2143,Z2143⟩,⟨(R u127 Z3061 127),Z6988,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4957 u102 102),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1430,(R (R Z5771 u106 106) u120 120),Z1430,Z1430⟩,⟨Z2342,Z6401,Z2342,Z2342⟩,⟨(R u63 Z3244 63),Z7237,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z716,Z5049,Z716,Z716⟩,⟨(R u88 Z1646 88),(R Z5852 u106 106),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2529 113),Z6567,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3455,Z7646,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3742,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z5462,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1931,Z6070,Z1931,Z1931⟩,⟨(R u127 Z2849 127),Z6840,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4761 u106 106),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u90 Z1323 90),Z5711,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u44 Z2193 44),Z6211,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3110,Z7041,Z3110,Z3110⟩⟩,⟨⟨(R u44 Z583 44),Z4996,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1471,(R Z5790 u102 102),Z1471,Z1471⟩,⟨Z2359,Z6451,Z2359,Z2359⟩,⟨(R u127 Z3263 127),Z7295,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z5120 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1759 u102 102) u106 106),Z5950,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2569 113),Z6615,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3505,Z7694,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z764 15),Z5152,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1813,Z5990,Z1813,Z1813⟩,⟨(R u113 Z2634 113),Z6708,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3829,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1072 u86 86),Z5600,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 Z2065 104),Z6110,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2955 113),Z6911,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4872 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1355,(R Z5734 u106 106),Z1355,Z1355⟩,⟨(R u44 Z2252 44),Z6260,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3164 127),Z7122,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z5018 u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u22 Z1520 22),(R Z5813 u102 102),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R Z2398 u102 102),Z6499,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3320,Z7434,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3647,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5168,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1848,Z6026,Z1848,Z1848⟩,⟨(R Z2694 u120 120),Z6747,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u22 Z267 22),Z3877,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u88 Z1161 88),(R (R Z5635 u106 106) u120 120),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2122,Z6140,Z2122,Z2122⟩,⟨(R u90 Z3004 90),Z6959,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4912 u102 102),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1404,(R Z5756 u102 102),Z1404,Z1404⟩,⟨Z2300,Z6314,Z2300,Z2300⟩,⟨(R u118 Z3217 118),Z7192,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨Z692,(R Z5036 u106 106),Z692,Z692⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5840 u106 106) u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2503 u108 108),Z6539,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3392,Z7587,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3703,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z940 u20 20),(R Z5191 u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1894,Z6053,Z1894,Z1894⟩,⟨(R (R u118 (R (R Z2802 u86 86) u102 102) 118) u120 120),Z6819,(R (R u118 (R (R Z2802 u86 86) u102 102) 118) u120 120),(R (R u118 (R (R Z2802 u86 86) u102 102) 118) u120 120)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4606 u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1265 90),(R (R Z5673 u102 102) u106 106),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u44 Z2147 44),Z6186,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3071,Z6995,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z550 79),Z4979,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 (R u84 Z1434 84) 90),Z5775,(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨Z2347,Z6408,Z2347,Z2347⟩,⟨(R u127 Z3250 127),Z7247,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z720,Z5053,Z720,Z720⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5857 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2534 113),Z6578,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3462,Z7657,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3759,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R Z5470 u120 120),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R (R Z1947 u40 40) u54 54),Z6079,(R (R Z1947 u40 40) u54 54),(R (R Z1947 u40 40) u54 54)⟩,⟨(R (R (R Z2882 u24 24) u40 40) u54 54),Z6847,(R (R (R Z2882 u24 24) u40 40) u54 54),(R (R (R Z2882 u24 24) u40 40) u54 54)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4828,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u90 Z1327 90),Z5715,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2231,Z6220,Z2231,Z2231⟩,⟨Z3119,Z7057,Z3119,Z3119⟩⟩,⟨⟨Z605,Z5002,Z605,Z605⟩,⟨Z1491,(R Z5795 u102 102),Z1491,Z1491⟩,⟨Z2363,Z6456,Z2363,Z2363⟩,⟨(R u63 Z3268 63),Z7332,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z5131 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5958,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6626,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3536,Z7709,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3618,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u15 Z768 15),Z5156,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1818,Z5995,Z1818,Z1818⟩,⟨Z2647,Z6719,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z233 65),Z3842,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u22 Z1082 22),(R Z5608 u102 102),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R (R u104 (R Z2079 u102 102) 104) u120 120),Z6121,(R (R u104 (R Z2079 u102 102) 104) u120 120),(R (R u104 (R Z2079 u102 102) 104) u120 120)⟩,⟨Z2965,Z6917,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z446 65),(R Z4884 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1381,Z5738,Z1381,Z1381⟩,⟨(R u44 Z2256 44),Z6278,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3177,Z7131,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5022 u102 102) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u90 Z1532 90),(R Z5818 u106 106),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6510,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3325,Z7444,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3665,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z5174 u106 106),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 Z1856 104),Z6031,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2719 49),Z6755,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3881,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5648,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2134 u106 106),Z6156,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3025 63),Z6974,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z496,Z4916,Z496,Z496⟩,⟨(R u90 (R u84 Z1422 84) 90),(R Z5760 u102 102),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨Z2319,Z6326,Z2319,Z2319⟩,⟨Z3222,Z7201,Z3222,Z3222⟩⟩,⟨⟨Z696,(R Z5040 u106 106),Z696,Z696⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5844 u106 106) u120 120),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2514 49),Z6548,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3397,Z7629,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3726,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z951 84),Z5441,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1912,Z6058,Z1912,Z1912⟩,⟨Z2806,Z6829,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z341 79),Z4740,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1315 90),(R Z5691 u106 106),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u44 Z2151 44),Z6195,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u44 Z3087 44),Z7006,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z557 79),Z4983,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u84 Z1438 84),(R Z5780 u120 120),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2351,Z6416,Z2351,Z2351⟩,⟨(R u127 Z3254 127),Z7253,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z5093 u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5864,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2541,Z6590,Z2541,Z2541⟩,⟨Z3467,Z7677,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z185,Z3764,Z185,Z185⟩,⟨(R u84 Z1012 84),Z5484,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1990,Z6088,Z1990,Z1990⟩,⟨Z2912,Z6873,Z2912,Z2912⟩⟩,⟨⟨(R u88 Z391 88),(R Z4850 u102 102),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u90 Z1331 90),(R Z5719 u102 102),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R Z2238 u108 108),Z6231,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3123 u108 108),Z7071,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R Z615 u108 108),Z5006,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1497,(R (R (R Z5799 u102 102) u106 106) u120 120),Z1497,Z1497⟩,⟨Z2367,Z6470,Z2367,Z2367⟩,⟨(R u63 Z3272 63),Z7359,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z749 79),Z5137,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1786,Z5963,Z1786,Z1786⟩,⟨Z2594,Z6662,Z2594,Z2594⟩,⟨Z3543,Z7731,Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3575,Z7758,(R u1 Z9 1)⟩,⟨(R u79 Z754 79),(R Z5145 u120 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1796,Z5972,Z1796,Z1796⟩,⟨(R u49 Z2610 49),Z6690,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3797,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u84 Z1020 84),(R Z5492 u106 106),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u104 Z2007 104),Z6099,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2932 49),Z6900,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4861 u106 106),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u90 Z1336 90),(R Z5724 u102 102),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u44 Z2245 44),Z6246,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3140 63),Z7110,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z621 15),Z5011,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1504,(R (R Z5804 u102 102) u120 120),Z1504,Z1504⟩,⟨Z2377,Z6490,Z2377,Z2377⟩,⟨(R u127 Z3294 127),Z7424,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3635,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u79 Z789 79),(R Z5161 u102 102),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u44 Z1827 44),Z6008,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2671 u20 20),Z6725,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨Z247,Z3854,Z247,Z247⟩,⟨Z1129,Z5616,Z1129,Z1129⟩,⟨Z2087,Z6130,Z2087,Z2087⟩,⟨(R Z2989 u26 26),Z6934,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z459,Z4890,Z459,Z459⟩,⟨Z1389,Z5748,Z1389,Z1389⟩,⟨(R u44 Z2261 44),Z6292,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R Z3202 u54 54),Z7159,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨Z682,(R Z5027 u102 102),Z682,Z682⟩,⟨Z1542,Z5824,Z1542,Z1542⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6524,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3357,Z7568,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z87,Z3677,Z87,Z87⟩,⟨(R (R Z888 u20 20) u26 26),Z5179,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1871,Z6038,Z1871,Z1871⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6783,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨Z300,(R Z4093 u106 106),Z300,Z300⟩,⟨Z1254,Z5659,Z1254,Z1254⟩,⟨(R u44 Z2140 44),Z6168,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3051 127),Z6982,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4953,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1427,(R Z5768 u106 106),Z1427,Z1427⟩,⟨Z2338,Z6339,Z2338,Z2338⟩,⟨(R u63 Z3235 63),Z7232,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z710,Z5045,Z710,Z710⟩,⟨(R Z1630 u24 24),(R Z5849 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2526 113),Z6559,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3420,Z7642,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z159,Z3737,Z159,Z159⟩,⟨(R u84 Z999 84),(R Z5455 u102 102),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1922 u102 102),Z6066,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2826 63),Z6836,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z353,Z4758,Z353,Z353⟩,⟨(R u90 Z1320 90),(R Z5708 u102 102),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2156,Z6202,Z2156,Z2156⟩,⟨Z3101,Z7031,Z3101,Z3101⟩⟩,⟨⟨(R u44 Z580 44),Z4992,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1453,(R Z5787 u120 120),Z1453,Z1453⟩,⟨Z2356,Z6446,Z2356,Z2356⟩,⟨(R u127 Z3259 127),Z7271,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z734 15),Z5116,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1735,Z5918,Z1735,Z1735⟩,⟨(R u49 Z2550 49),Z6600,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3496,Z7689,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3594,Z7807,(R u65 Z20 65)⟩,⟨(R u15 Z761 15),Z5149,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1808,Z5986,Z1808,Z1808⟩,⟨(R u113 Z2624 113),Z6700,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3826,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1063,Z5596,Z1063,Z1063⟩,⟨Z2029,Z6104,Z2029,Z2029⟩,⟨(R u113 Z2947 113),Z6906,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4866,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1340 90),Z5730,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u44 Z2249 44),Z6254,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3154 127),Z7118,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z646 79),Z5015,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u22 Z1514 22),(R Z5810 u102 102),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R (R Z2395 u102 102) u106 106),Z6495,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3317,Z7430,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3642,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z793 79),(R Z5165 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1834,Z6018,Z1834,Z1834⟩,⟨Z2687,Z6736,Z2687,Z2687⟩⟩,⟨⟨(R u22 Z261 22),Z3873,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u88 Z1156 88),Z5630,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2107,Z6135,Z2107,Z2107⟩,⟨(R u90 Z2995 90),Z6942,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R Z482 u26 26),Z4909,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1394,(R Z5753 u102 102),Z1394,Z1394⟩,⟨(R u44 Z2265 44),Z6306,(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨(R u118 Z3211 118),Z7173,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z689,Z5032,Z689,Z689⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5833,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2478 u40 40),Z6535,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3375,Z7577,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3688,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z934,Z5188,Z934,Z934⟩,⟨Z1885,Z6043,Z1885,Z1885⟩,⟨(R u113 Z2745 113),Z6807,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4518 u102 102),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1260 u26 26),(R Z5665 u106 106),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2144,Z6176,Z2144,Z2144⟩,⟨(R u127 Z3062 127),Z6989,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4959 u106 106),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u90 (R u84 Z1431 84) 90),(R Z5772 u106 106),(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨Z2343,Z6402,Z2343,Z2343⟩,⟨(R u63 Z3247 63),Z7238,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z717,Z5050,Z717,Z717⟩,⟨Z1655,Z5853,Z1655,Z1655⟩,⟨(R u113 Z2530 113),Z6568,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3456,Z7648,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3745,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z5463,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1933,Z6071,Z1933,Z1933⟩,⟨(R u127 Z2850 127),Z6842,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z375 u40 40),Z4764,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u90 Z1324 90),Z5712,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u44 Z2197 44),Z6212,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3112,Z7042,Z3112,Z3112⟩⟩,⟨⟨(R u44 Z585 44),(R Z4999 u120 120),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1478,(R Z5791 u102 102),Z1478,Z1478⟩,⟨Z2360,Z6452,Z2360,Z2360⟩,⟨(R u63 Z3265 63),Z7296,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z742 79),Z5125,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5954,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2570 113),Z6616,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3528,Z7696,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z765 15),Z5153,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1814,Z5991,Z1814,Z1814⟩,⟨(R u113 Z2635 113),Z6713,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3830,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1074 u86 86),(R Z5601 u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 Z2074 104),Z6111,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u113 Z2956 113),Z6913,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4877,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1364,(R (R Z5735 u106 106) u120 120),Z1364,Z1364⟩,⟨(R u44 Z2253 44),Z6264,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u127 Z3165 127),Z7124,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z657 79),Z5019,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u90 Z1527 90),(R (R Z5814 u102 102) u120 120),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R (R Z2399 u102 102) u106 106),Z6500,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3321,Z7440,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3651,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5170,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z1850 104),Z6027,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2700,Z6749,Z2700,Z2700⟩⟩,⟨⟨Z269,Z3878,Z269,Z269⟩,⟨(R u88 Z1162 88),(R Z5636 u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2130 u106 106),Z6146,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u90 Z3006 90),Z6970,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z486,Z4913,Z486,Z486⟩,⟨Z1413,(R Z5757 u102 102),Z1413,Z1413⟩,⟨Z2303,Z6315,Z2303,Z2303⟩,⟨(R u118 Z3218 118),Z7196,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨Z693,(R Z5037 u106 106),Z693,Z693⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5841 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2509 49),Z6540,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3393,Z7596,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3704,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z941 u20 20),Z5431,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1896,Z6054,Z1896,Z1896⟩,⟨(R (R u118 (R (R Z2803 u86 86) u102 102) 118) u120 120),Z6820,(R (R u118 (R (R Z2803 u86 86) u102 102) 118) u120 120),(R (R u118 (R (R Z2803 u86 86) u102 102) 118) u120 120)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4665 u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1267 90),(R Z5674 u102 102),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u44 Z2148 44),Z6190,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u44 Z3079 44),Z6997,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u79 Z551 79),Z4980,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 (R u84 Z1435 84) 90),(R Z5776 u120 120),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨Z2348,Z6410,Z2348,Z2348⟩,⟨(R u127 Z3251 127),Z7248,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z721,(R Z5054 u120 120),Z721,Z721⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5858,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2535 113),Z6580,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3463,Z7659,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3761,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u88 (R u84 Z1008 84) 88),(R (R Z5474 u102 102) u106 106),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R (R Z1948 u40 40) u54 54),Z6080,(R (R Z1948 u40 40) u54 54),(R (R Z1948 u40 40) u54 54)⟩,⟨(R (R (R Z2883 u24 24) u40 40) u54 54),Z6853,(R (R (R Z2883 u24 24) u40 40) u54 54),(R (R (R Z2883 u24 24) u40 40) u54 54)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4831 u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u90 Z1328 90),Z5716,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2235,Z6222,Z2235,Z2235⟩,⟨(R Z3120 u108 108),Z7064,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z612,(R Z5003 u102 102),Z612,Z612⟩,⟨Z1494,(R (R Z5796 u102 102) u106 106),Z1494,Z1494⟩,⟨Z2364,Z6459,Z2364,Z2364⟩,⟨(R u63 Z3269 63),Z7339,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z746 79),Z5134,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1765,Z5959,Z1765,Z1765⟩,⟨(R u113 Z2575 113),Z6627,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3538,Z7720,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3619,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u79 Z785 79),(R Z5157 u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u44 Z1820 44),Z5996,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2664,Z6720,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z237 65),Z3843,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u22 Z1084 22),(R Z5610 u106 106),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u120 120),Z6122,(R (R u104 (R Z2080 u102 102) 104) u120 120),(R (R u104 (R Z2080 u102 102) 104) u120 120)⟩,⟨Z2977,Z6920,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z447 65),(R Z4885 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1382,Z5739,Z1382,Z1382⟩,⟨(R u44 Z2257 44),Z6280,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3196,Z7133,Z3196,Z3196⟩⟩,⟨⟨Z669,(R Z5023 u102 102),Z669,Z669⟩,⟨(R u90 Z1533 90),(R Z5819 u106 106),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6512,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3327,Z7449,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3666,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5175 u106 106) u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z1857 104),Z6032,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2724 u54 54),Z6761,(R Z2724 u54 54),(R Z2724 u54 54)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3882,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5650 u120 120),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2135,Z6158,Z2135,Z2135⟩,⟨(R u63 Z3037 63),Z6976,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u90 Z497 90),Z4917,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1423 90),(R Z5761 u106 106),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2326,Z6334,Z2326,Z2326⟩,⟨(R u118 Z3223 118),Z7226,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨Z697,(R Z5041 u106 106),Z697,Z697⟩,⟨Z1606,(R Z5845 u106 106),Z1606,Z1606⟩,⟨(R u49 Z2515 49),Z6554,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3399,Z7631,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3729,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z952 84),Z5443,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1913,Z6060,Z1913,Z1913⟩,⟨(R u63 Z2808 63),Z6830,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4742 u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1316 90),Z5694,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u44 Z2152 44),Z6196,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u44 Z3088 44),Z7010,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨Z565,(R Z4984 u106 106),Z565,Z565⟩,⟨Z1439,Z5781,Z1439,Z1439⟩,⟨Z2352,Z6426,Z2352,Z2352⟩,⟨(R u127 Z3255 127),Z7254,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z727 15),Z5094,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5869 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2543 49),Z6591,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3488,Z7682,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3765,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z5488 u106 106),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R Z2001 u40 40),Z6090,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2917 49),Z6880,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4852 u106 106),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u90 Z1332 90),(R Z5720 u102 102),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R Z2240 u108 108),Z6232,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3126 63),Z7081,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z616 u108 108),Z5007,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1499,(R (R Z5800 u102 102) u106 106),Z1499,Z1499⟩,⟨Z2368,Z6472,Z2368,Z2368⟩,⟨(R u63 Z3273 63),Z7361,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z750 79),Z5138,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1787,Z5964,Z1787,Z1787⟩,⟨(R u49 Z2595 49),Z6664,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3553,Z7738,Z3553,Z3553⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29121 ok29121)
